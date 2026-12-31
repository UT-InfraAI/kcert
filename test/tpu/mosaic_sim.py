"""Pure-Python / NumPy Physical Mosaic MLIR Functional Simulator for Google TPU (v5e / v6e).

Models physical TPU TensorCore on-chip memories, DMA semaphores, and compute engines:
- Physical VMEM: ``16 MiB`` (``tpu_v5e``) or ``32 MiB`` (``tpu_v6e``) ``uint8`` byte array
  pre-filled with quiet ``NaN`` (``0x7FC00000``) so any missing ``tpu.vmem_zero`` /
  ``0 * NaN`` padded MXU bug fails loudly.
- 8 async DMA semaphores (``IDLE`` / ``IN_FLIGHT(buf_ids, staged_transfer)``):
  * ``tpu.enqueue_dma`` stages the transfer and marks the semaphore ``IN_FLIGHT``.
  * Reading, writing, zeroing, or reusing a VMEM buffer while ``IN_FLIGHT`` raises
    ``TpuHardwareViolation``.
  * ``tpu.wait_dma`` commits the staged transfer and returns the semaphore to ``IDLE``.
  * Exiting a kernel with any semaphore still ``IN_FLIGHT`` raises ``TpuHardwareViolation``.
- Exact BF16 RNE conversion + ``128x128`` (``tpu_v5e``) / ``256x256`` (``tpu_v6e``)
  FP32-accumulating MXU (``tpu.matmul``).
- Bit-exact ``8x128``-tiled XLU transpose (``tpu.xlu_transpose``).
- VPU reductions (``max``, ``add``) and unary/binary/scalar ops (``exp``, ``tanh``,
  ``rsqrt``, ``reciprocal`` with configurable ``[lo, hi]`` domain checking).
"""
from __future__ import annotations

from dataclasses import dataclass
import math
import re
from typing import Any, Callable
import numpy as np

from runtime.backend.mosaic_tpu import (
    MemRefType,
    ParsedForLoop,
    ParsedKernel,
    ParsedOp,
    parse_mosaic_mlir,
    validate_mosaic_mlir,
)

__all__ = [
    "TpuHardwareViolation",
    "TpuTensorCoreSim",
    "fp32_to_bf16_u16",
    "bf16_u16_to_fp32",
    "round_to_bf16_fp32",
    "execute_mosaic_mlir",
    "build_bf16_gemm_mlir",
    "build_rmsnorm_mlir",
    "build_online_softmax_mlir",
    "build_fused_online_sdpa_mlir",
]

QNAN_U32 = np.uint32(0x7FC00000)

_ARCH_SPECS: dict[str, dict[str, int]] = {
    "tpu_v5e": {
        "mxu_dim": 128,
        "vreg_sublanes": 8,
        "vreg_lanes": 128,
        "vmem_bytes": 16777216,  # 16 MiB
        "smem_bytes": 1048576,   # 1 MiB
        "dma_sems": 8,
        "vmem_align": 4096,
    },
    "tpu_v6e": {
        "mxu_dim": 256,
        "vreg_sublanes": 8,
        "vreg_lanes": 128,
        "vmem_bytes": 33554432,  # 32 MiB
        "smem_bytes": 1048576,   # 1 MiB
        "dma_sems": 8,
        "vmem_align": 4096,
    },
}

DEFAULT_VPU_DOMAINS: dict[str, tuple[float, float]] = {
    "exp": (-88.0, 88.0),
    "tanh": (-10.0, 10.0),
    "rsqrt": (1e-6, 1e6),
    "reciprocal": (1e-6, 1e6),
}


class TpuHardwareViolation(RuntimeError):
    """Raised when a Mosaic MLIR kernel violates TPU TensorCore hardware invariants."""


def fp32_to_bf16_u16(arr: np.ndarray) -> np.ndarray:
    """Exact round-to-nearest-even (RNE) conversion from FP32 to BF16 stored as uint16."""
    f32 = np.ascontiguousarray(arr, dtype=np.float32)
    u32 = f32.view(np.uint32)
    is_nan = (u32 & np.uint32(0x7FFFFFFF)) > np.uint32(0x7F800000)
    lsb = (u32 >> np.uint32(16)) & np.uint32(1)
    rounding_bias = np.uint32(0x7FFF) + lsb
    rounded = ((u32 + rounding_bias) >> np.uint32(16)).astype(np.uint16)
    nan_bf16 = ((u32 >> np.uint32(16)) | np.uint32(0x0040)).astype(np.uint16)
    return np.where(is_nan, nan_bf16, rounded)


def bf16_u16_to_fp32(u16: np.ndarray) -> np.ndarray:
    """Exact zero-extended widening from BF16 uint16 bit pattern to FP32."""
    u32 = np.asarray(u16, dtype=np.uint16).astype(np.uint32) << np.uint32(16)
    return u32.view(np.float32)


def round_to_bf16_fp32(arr: np.ndarray) -> np.ndarray:
    """Round FP32 array to BF16 (RNE) and widen back to FP32."""
    return bf16_u16_to_fp32(fp32_to_bf16_u16(arr))


def _align_up(n: int, align: int = 4096) -> int:
    return ((n + align - 1) // align) * align


def _ceil_div(a: int, b: int) -> int:
    return (a + b - 1) // b


@dataclass
class _VmemBuffer:
    name: str
    byte_offset: int
    byte_len: int
    mtype: MemRefType


@dataclass
class _InFlightDma:
    sem: int
    vmem_bufs: frozenset[str]
    num_bytes: int
    commit: Callable[[], None]


class TpuTensorCoreSim:
    """Physical TPU v5e / v6e TensorCore functional simulator."""

    def __init__(
        self,
        tpu_arch: str = "tpu_v5e",
        *,
        vpu_domains: dict[str, tuple[float, float]] | None = None,
        enforce_vpu_domains: bool = False,
    ) -> None:
        if tpu_arch not in _ARCH_SPECS:
            raise ValueError(f"unsupported tpu_arch {tpu_arch!r}")
        self.tpu_arch = tpu_arch
        self.spec = _ARCH_SPECS[tpu_arch]
        self.mxu_dim = self.spec["mxu_dim"]
        self.vreg_sublanes = self.spec["vreg_sublanes"]
        self.vreg_lanes = self.spec["vreg_lanes"]
        self.vmem_bytes = self.spec["vmem_bytes"]
        self.dma_sems = self.spec["dma_sems"]
        self.vpu_domains = dict(DEFAULT_VPU_DOMAINS if vpu_domains is None else vpu_domains)
        self.enforce_vpu_domains = enforce_vpu_domains

        # Physical uint8 VMEM pre-filled with quiet NaN (0x7FC00000)
        qnan_words = np.full(self.vmem_bytes // 4, QNAN_U32, dtype=np.uint32)
        self.vmem = qnan_words.view(np.uint8).copy()

        # Semaphore table: sem_id -> None (IDLE) or _InFlightDma
        self.semaphores: list[_InFlightDma | None] = [None] * self.dma_sems
        self.vmem_bufs: dict[str, _VmemBuffer] = {}
        self.hbm_bufs: dict[str, tuple[np.ndarray, MemRefType]] = {}
        self.stats: dict[str, int] = {
            "dma_enqueues": 0,
            "dma_waits": 0,
            "dma_bytes": 0,
            "mxu_ops": 0,
            "xlu_transposes": 0,
            "vpu_ops": 0,
        }

    def _check_not_in_flight(self, buf_name: str, context: str) -> None:
        for sem_id, entry in enumerate(self.semaphores):
            if entry is not None and buf_name in entry.vmem_bufs:
                raise TpuHardwareViolation(
                    f"{context}: VMEM buffer {buf_name!r} is IN_FLIGHT on DMA semaphore {sem_id}"
                )

    def _view_raw(self, buf: _VmemBuffer) -> np.ndarray:
        nbytes = buf.mtype.num_bytes
        raw = self.vmem[buf.byte_offset : buf.byte_offset + nbytes]
        dtype = buf.mtype.dtype
        if dtype == "bf16":
            return raw.view(np.uint16).reshape(buf.mtype.shape)
        if dtype == "f32":
            return raw.view(np.float32).reshape(buf.mtype.shape)
        if dtype == "i32":
            return raw.view(np.int32).reshape(buf.mtype.shape)
        if dtype == "u32":
            return raw.view(np.uint32).reshape(buf.mtype.shape)
        raise TpuHardwareViolation(f"unsupported dtype {dtype!r}")

    def _read_f32(self, name: str) -> np.ndarray:
        self._check_not_in_flight(name, f"read({name})")
        buf = self.vmem_bufs[name]
        view = self._view_raw(buf)
        if buf.mtype.dtype == "bf16":
            return bf16_u16_to_fp32(view)
        return view.astype(np.float32, copy=True)

    def _write_f32(self, name: str, data: np.ndarray, *, rows: int | None = None, cols: int | None = None) -> None:
        self._check_not_in_flight(name, f"write({name})")
        buf = self.vmem_bufs[name]
        view = self._view_raw(buf)
        if buf.mtype.dtype == "bf16":
            encoded = fp32_to_bf16_u16(data)
        else:
            encoded = np.asarray(data, dtype=np.float32)
        if rows is not None or cols is not None:
            r = rows if rows is not None else view.shape[0]
            c = cols if cols is not None else (view.shape[1] if view.ndim == 2 else None)
            if view.ndim == 2 and encoded.ndim == 2:
                view[:r, :c] = encoded[: min(r, encoded.shape[0]), : min(c, encoded.shape[1])]
            elif view.ndim == 2:
                view[:r, :c] = encoded[: min(r, encoded.shape[0])]
            else:
                view[:r] = encoded[: min(r, encoded.shape[0])]
        else:
            view[...] = encoded

    def _eval_index(self, expr: str, env: dict[str, int]) -> int:
        s = expr.strip()
        m = re.fullmatch(r"(%[A-Za-z_][A-Za-z0-9_]*|-?\d+)(?:\s*([+-])\s*(\d+))?", s)
        if not m:
            raise TpuHardwareViolation(f"cannot evaluate index expression {expr!r}")
        base_tok = m.group(1)
        val = env[base_tok] if base_tok.startswith("%") else int(base_tok)
        if m.group(2) is not None:
            delta = int(m.group(3))
            val = val + delta if m.group(2) == "+" else val - delta
        return val

    def _eval_indices(self, indices: tuple[str, ...] | None, ndim: int, env: dict[str, int]) -> tuple[int, ...]:
        if indices is None:
            return (0,) * ndim
        vals = tuple(self._eval_index(e, env) for e in indices)
        if len(vals) == 1 and ndim == 2:
            return (vals[0], 0)
        return vals

    def _eval_accumulate(self, acc_flag: Any, env: dict[str, int]) -> bool:
        if isinstance(acc_flag, bool):
            return acc_flag
        if isinstance(acc_flag, str):
            m = re.fullmatch(r"\(\s*(%[A-Za-z_][A-Za-z0-9_]*)\s*>\s*(-?\d+)\s*\)", acc_flag)
            if m:
                return env[m.group(1)] > int(m.group(2))
        raise TpuHardwareViolation(f"invalid accumulate flag {acc_flag!r}")

    def _get_storage(self, name: str) -> tuple[np.ndarray, MemRefType, bool]:
        if name in self.vmem_bufs:
            buf = self.vmem_bufs[name]
            return self._view_raw(buf), buf.mtype, True
        if name in self.hbm_bufs:
            arr, mtype = self.hbm_bufs[name]
            return arr, mtype, False
        raise TpuHardwareViolation(f"unknown buffer {name!r}")

    def _exec_vmem_alloc(self, op: ParsedOp) -> None:
        assert op.result is not None and op.result_type is not None
        offset = int(op.attrs["byte_offset"])
        length = int(op.attrs["byte_len"])
        if offset < 0 or length <= 0 or offset + length > self.vmem_bytes:
            raise TpuHardwareViolation(
                f"VMEM allocation {op.result} [{offset}, {offset + length}) out of {self.tpu_arch} bounds"
            )
        if offset % 4096 != 0 or length % 4096 != 0:
            raise TpuHardwareViolation(f"VMEM allocation {op.result} must be 4096-byte aligned")
        for other in self.vmem_bufs.values():
            if offset < other.byte_offset + other.byte_len and other.byte_offset < offset + length:
                raise TpuHardwareViolation(f"VMEM allocation {op.result} overlaps {other.name}")
        self.vmem_bufs[op.result] = _VmemBuffer(op.result, offset, length, op.result_type)

    def _exec_vmem_zero(self, op: ParsedOp) -> None:
        name = op.operands[0]
        self._check_not_in_flight(name, "tpu.vmem_zero")
        buf = self.vmem_bufs[name]
        self.vmem[buf.byte_offset : buf.byte_offset + buf.byte_len] = 0

    def _exec_enqueue_dma(self, op: ParsedOp, env: dict[str, int]) -> None:
        src_name, dst_name = op.operands
        sem = int(op.attrs["sem"])
        if not (0 <= sem < self.dma_sems):
            raise TpuHardwareViolation(f"DMA semaphore {sem} out of range 0..{self.dma_sems - 1}")
        if self.semaphores[sem] is not None:
            raise TpuHardwareViolation(f"DMA semaphore {sem} already IN_FLIGHT")

        src_arr, src_ty, src_is_vmem = self._get_storage(src_name)
        dst_arr, dst_ty, dst_is_vmem = self._get_storage(dst_name)
        vmem_involved: set[str] = set()
        if src_is_vmem:
            self._check_not_in_flight(src_name, "tpu.enqueue_dma(src)")
            vmem_involved.add(src_name)
        if dst_is_vmem:
            self._check_not_in_flight(dst_name, "tpu.enqueue_dma(dst)")
            vmem_involved.add(dst_name)

        src_off = self._eval_indices(op.src_indices, src_arr.ndim, env)
        dst_off = self._eval_indices(op.dst_indices, dst_arr.ndim, env)

        if src_arr.ndim == 1 and dst_arr.ndim == 1:
            req_rows = int(op.attrs.get("rows", min(src_arr.shape[0] - src_off[0], dst_arr.shape[0] - dst_off[0])))
            valid_r = max(0, min(req_rows, src_arr.shape[0] - src_off[0], dst_arr.shape[0] - dst_off[0]))
            staged = src_arr[src_off[0] : src_off[0] + valid_r].copy()
            nbytes = int(staged.nbytes)

            def _commit_1d() -> None:
                if valid_r > 0:
                    dst_arr[dst_off[0] : dst_off[0] + valid_r] = staged

            commit_fn = _commit_1d
        elif src_arr.ndim == 2 and dst_arr.ndim == 2:
            req_r = int(op.attrs.get("rows", min(src_arr.shape[0] - src_off[0], dst_arr.shape[0] - dst_off[0])))
            req_c = int(op.attrs.get("cols", min(src_arr.shape[1] - src_off[1], dst_arr.shape[1] - dst_off[1])))
            valid_r = max(0, min(req_r, src_arr.shape[0] - src_off[0], dst_arr.shape[0] - dst_off[0]))
            valid_c = max(0, min(req_c, src_arr.shape[1] - src_off[1], dst_arr.shape[1] - dst_off[1]))
            staged = src_arr[src_off[0] : src_off[0] + valid_r, src_off[1] : src_off[1] + valid_c].copy()
            nbytes = int(staged.nbytes)

            def _commit_2d() -> None:
                if valid_r > 0 and valid_c > 0:
                    dst_arr[dst_off[0] : dst_off[0] + valid_r, dst_off[1] : dst_off[1] + valid_c] = staged

            commit_fn = _commit_2d
        else:
            raise TpuHardwareViolation(f"DMA rank mismatch: {src_arr.shape} -> {dst_arr.shape}")

        self.semaphores[sem] = _InFlightDma(
            sem=sem,
            vmem_bufs=frozenset(vmem_involved),
            num_bytes=nbytes,
            commit=commit_fn,
        )
        self.stats["dma_enqueues"] += 1

    def _exec_wait_dma(self, op: ParsedOp) -> None:
        sem = int(op.attrs["sem"])
        if not (0 <= sem < self.dma_sems):
            raise TpuHardwareViolation(f"DMA semaphore {sem} out of range")
        entry = self.semaphores[sem]
        if entry is None:
            raise TpuHardwareViolation(f"tpu.wait_dma on IDLE semaphore {sem}")
        entry.commit()
        self.semaphores[sem] = None
        self.stats["dma_waits"] += 1
        self.stats["dma_bytes"] += entry.num_bytes

    def _exec_matmul(self, op: ParsedOp, env: dict[str, int]) -> None:
        lhs_name, rhs_name, acc_name = op.operands
        self._check_not_in_flight(lhs_name, "tpu.matmul(lhs)")
        self._check_not_in_flight(rhs_name, "tpu.matmul(rhs)")
        self._check_not_in_flight(acc_name, "tpu.matmul(acc)")

        m = int(op.attrs["m"])
        n = int(op.attrs["n"])
        k = int(op.attrs["k"])
        if not (1 <= m <= self.mxu_dim and 1 <= n <= self.mxu_dim and 1 <= k <= self.mxu_dim):
            raise TpuHardwareViolation(
                f"tpu.matmul tile ({m}, {n}, {k}) exceeds {self.tpu_arch} MXU dimension {self.mxu_dim}"
            )
        accumulate = self._eval_accumulate(op.attrs.get("accumulate", False), env)

        lhs_raw = self._view_raw(self.vmem_bufs[lhs_name])[:m, :k]
        rhs_raw = self._view_raw(self.vmem_bufs[rhs_name])[:k, :n]
        acc_view = self._view_raw(self.vmem_bufs[acc_name])

        # Exact BF16 widened to FP32, accumulated in FP32
        lhs_f32 = bf16_u16_to_fp32(lhs_raw)
        rhs_f32 = bf16_u16_to_fp32(rhs_raw)
        prod = np.matmul(lhs_f32, rhs_f32, dtype=np.float32)
        if accumulate:
            acc_view[:m, :n] = (acc_view[:m, :n] + prod).astype(np.float32)
        else:
            acc_view[:m, :n] = prod.astype(np.float32)
        self.stats["mxu_ops"] += 1

    def _exec_xlu_transpose(self, op: ParsedOp) -> None:
        src_name, dst_name = op.operands
        self._check_not_in_flight(src_name, "tpu.xlu_transpose(src)")
        self._check_not_in_flight(dst_name, "tpu.xlu_transpose(dst)")
        src_view = self._view_raw(self.vmem_bufs[src_name])
        dst_view = self._view_raw(self.vmem_bufs[dst_name])
        rows = int(op.attrs.get("rows", src_view.shape[0]))
        cols = int(op.attrs.get("cols", src_view.shape[1]))

        # Bit-exact 8x128-tiled XLU transpose (preserves NaN/Inf bit patterns verbatim)
        src_bits = src_view[:rows, :cols]
        out_bits = dst_view[:cols, :rows]
        sub = self.vreg_sublanes  # 8
        lane = self.vreg_lanes    # 128
        for r0 in range(0, rows, sub):
            r1 = min(r0 + sub, rows)
            for c0 in range(0, cols, lane):
                c1 = min(c0 + lane, cols)
                out_bits[c0:c1, r0:r1] = src_bits[r0:r1, c0:c1].T
        self.stats["xlu_transposes"] += 1

    def _exec_vpu_reduce(self, op: ParsedOp) -> None:
        src_name, dst_name = op.operands
        src_f32 = self._read_f32(src_name)
        self._check_not_in_flight(dst_name, "tpu.vpu_reduce(dst)")
        rop = op.attrs["op"]
        axis = int(op.attrs.get("axis", 1))
        rows = int(op.attrs.get("rows", src_f32.shape[0]))
        cols = int(op.attrs.get("cols", src_f32.shape[1] if src_f32.ndim == 2 else 1))
        sub = src_f32[:rows, :cols] if src_f32.ndim == 2 else src_f32[:rows]
        if rop == "max":
            res = np.max(sub, axis=axis, keepdims=True).astype(np.float32)
        elif rop == "add":
            res = np.sum(sub, axis=axis, keepdims=True, dtype=np.float32)
        else:
            raise TpuHardwareViolation(f"unsupported vpu_reduce op {rop!r}")
        dst_buf = self.vmem_bufs[dst_name]
        dst_view = self._view_raw(dst_buf)
        if dst_view.ndim == 1:
            res = res.reshape(-1)
            dst_view[: res.shape[0]] = res
        else:
            dst_view[: res.shape[0], : res.shape[1]] = res
        self.stats["vpu_ops"] += 1

    def _check_domain(self, uop: str, x: np.ndarray, attrs: dict[str, Any]) -> None:
        lo = attrs.get("domain_lo")
        hi = attrs.get("domain_hi")
        if lo is None and hi is None:
            if not self.enforce_vpu_domains or uop not in self.vpu_domains:
                return
            lo, hi = self.vpu_domains[uop]
        if np.any(np.isnan(x)):
            raise TpuHardwareViolation(f"tpu.vpu_unary({uop}): NaN input violates domain [{lo}, {hi}]")
        if lo is not None and bool(np.any(x < float(lo))):
            raise TpuHardwareViolation(
                f"tpu.vpu_unary({uop}): min input {float(np.min(x))} < domain_lo {lo}"
            )
        if hi is not None and bool(np.any(x > float(hi))):
            raise TpuHardwareViolation(
                f"tpu.vpu_unary({uop}): max input {float(np.max(x))} > domain_hi {hi}"
            )

    def _exec_vpu_unary(self, op: ParsedOp) -> None:
        src_name, dst_name = op.operands
        src_f32 = self._read_f32(src_name)
        uop = op.attrs["op"]
        rows = op.attrs.get("rows")
        cols = op.attrs.get("cols")
        if rows is not None or cols is not None:
            dst_shape = self.vmem_bufs[dst_name].mtype.shape
            r = int(rows) if rows is not None else dst_shape[0]
            c = int(cols) if cols is not None else (dst_shape[1] if len(dst_shape) == 2 else None)
            if src_f32.ndim == 2:
                sub = src_f32[: min(r, src_f32.shape[0]), : min(c, src_f32.shape[1])]
            else:
                sub = src_f32[: min(r, src_f32.shape[0])]
        else:
            r, c = None, None
            sub = src_f32

        self._check_domain(uop, sub, op.attrs)

        with np.errstate(all="ignore"):
            if uop == "exp":
                out = np.exp(sub, dtype=np.float32)
            elif uop == "tanh":
                out = np.tanh(sub, dtype=np.float32)
            elif uop == "rsqrt":
                out = (np.float32(1.0) / np.sqrt(sub, dtype=np.float32)).astype(np.float32)
            elif uop == "reciprocal":
                out = (np.float32(1.0) / sub).astype(np.float32)
            elif uop == "neg":
                out = (-sub).astype(np.float32)
            elif uop == "abs":
                out = np.abs(sub).astype(np.float32)
            elif uop == "sqrt":
                out = np.sqrt(sub, dtype=np.float32)
            elif uop in ("cast_bf16", "cast_f32", "copy"):
                out = sub.astype(np.float32, copy=True)
            else:
                raise TpuHardwareViolation(f"unsupported vpu_unary op {uop!r}")

        self._write_f32(dst_name, out, rows=r, cols=c)
        self.stats["vpu_ops"] += 1

    def _exec_vpu_binary(self, op: ParsedOp) -> None:
        lhs_name, rhs_name, dst_name = op.operands
        lhs = self._read_f32(lhs_name)
        rhs = self._read_f32(rhs_name)
        bop = op.attrs["op"]
        rows = op.attrs.get("rows")
        cols = op.attrs.get("cols")
        if rows is not None or cols is not None:
            r = int(rows) if rows is not None else max(lhs.shape[0], rhs.shape[0])
            c = int(cols) if cols is not None else (
                max(lhs.shape[1], rhs.shape[1]) if (lhs.ndim == 2 and rhs.ndim == 2) else None
            )
            lhs_s = lhs[: min(r, lhs.shape[0]), : min(c, lhs.shape[1])] if lhs.ndim == 2 else lhs[: min(r, lhs.shape[0])]
            rhs_s = rhs[: min(r, rhs.shape[0]), : min(c, rhs.shape[1])] if rhs.ndim == 2 else rhs[: min(r, rhs.shape[0])]
        else:
            r, c = None, None
            lhs_s, rhs_s = lhs, rhs

        with np.errstate(all="ignore"):
            if bop == "add":
                out = (lhs_s + rhs_s).astype(np.float32)
            elif bop == "sub":
                out = (lhs_s - rhs_s).astype(np.float32)
            elif bop == "mul":
                out = (lhs_s * rhs_s).astype(np.float32)
            elif bop == "div":
                out = (lhs_s / rhs_s).astype(np.float32)
            elif bop == "max":
                out = np.maximum(lhs_s, rhs_s).astype(np.float32)
            elif bop == "min":
                out = np.minimum(lhs_s, rhs_s).astype(np.float32)
            else:
                raise TpuHardwareViolation(f"unsupported vpu_binary op {bop!r}")

        self._write_f32(dst_name, out, rows=r, cols=c)
        self.stats["vpu_ops"] += 1

    def _exec_vpu_scalar(self, op: ParsedOp) -> None:
        sop = op.attrs["op"]
        val = np.float32(op.attrs["value"])
        rows = op.attrs.get("rows")
        cols = op.attrs.get("cols")
        if sop == "fill":
            dst_name = op.operands[-1]
            dst_ty = self.vmem_bufs[dst_name].mtype
            r = int(rows) if rows is not None else dst_ty.shape[0]
            c = int(cols) if cols is not None else (dst_ty.shape[1] if len(dst_ty.shape) == 2 else None)
            shape = (r, c) if c is not None else (r,)
            out = np.full(shape, val, dtype=np.float32)
            self._write_f32(dst_name, out, rows=rows, cols=cols)
            self.stats["vpu_ops"] += 1
            return

        src_name, dst_name = op.operands
        src = self._read_f32(src_name)
        if rows is not None or cols is not None:
            r = int(rows) if rows is not None else src.shape[0]
            c = int(cols) if cols is not None else (src.shape[1] if src.ndim == 2 else None)
            sub = src[:r, :c] if src.ndim == 2 else src[:r]
        else:
            r, c = None, None
            sub = src

        with np.errstate(all="ignore"):
            if sop == "add":
                out = (sub + val).astype(np.float32)
            elif sop == "sub":
                out = (sub - val).astype(np.float32)
            elif sop == "mul":
                out = (sub * val).astype(np.float32)
            elif sop == "div":
                out = (sub / val).astype(np.float32)
            elif sop == "max":
                out = np.maximum(sub, val).astype(np.float32)
            elif sop == "min":
                out = np.minimum(sub, val).astype(np.float32)
            else:
                raise TpuHardwareViolation(f"unsupported vpu_scalar op {sop!r}")

        self._write_f32(dst_name, out, rows=r, cols=c)
        self.stats["vpu_ops"] += 1

    def _exec_stmts(self, stmts: tuple[ParsedOp | ParsedForLoop, ...], env: dict[str, int]) -> bool:
        for stmt in stmts:
            if isinstance(stmt, ParsedForLoop):
                for iv_val in range(stmt.start, stmt.stop, stmt.step):
                    env[stmt.iv] = iv_val
                    if self._exec_stmts(stmt.body, env):
                        return True
                env.pop(stmt.iv, None)
                continue

            op = stmt.op
            if op == "tpu.vmem_alloc":
                self._exec_vmem_alloc(stmt)
            elif op == "tpu.vmem_zero":
                self._exec_vmem_zero(stmt)
            elif op == "tpu.enqueue_dma":
                self._exec_enqueue_dma(stmt, env)
            elif op == "tpu.wait_dma":
                self._exec_wait_dma(stmt)
            elif op == "tpu.matmul":
                self._exec_matmul(stmt, env)
            elif op == "tpu.xlu_transpose":
                self._exec_xlu_transpose(stmt)
            elif op == "tpu.vpu_reduce":
                self._exec_vpu_reduce(stmt)
            elif op == "tpu.vpu_unary":
                self._exec_vpu_unary(stmt)
            elif op == "tpu.vpu_binary":
                self._exec_vpu_binary(stmt)
            elif op == "tpu.vpu_scalar":
                self._exec_vpu_scalar(stmt)
            elif op == "return":
                pending = [i for i, s in enumerate(self.semaphores) if s is not None]
                if pending:
                    raise TpuHardwareViolation(
                        f"kernel returned with DMA semaphores still IN_FLIGHT: {pending}"
                    )
                return True
            else:
                raise TpuHardwareViolation(f"unsupported op {op!r}")
        return False

    def run(
        self,
        code: str,
        hbm_args: dict[str, np.ndarray],
        *,
        validate: bool = True,
    ) -> dict[str, np.ndarray]:
        """Execute Mosaic MLIR on this TensorCore simulator and return HBM buffers."""
        if validate:
            validate_mosaic_mlir(code, tpu_arch=self.tpu_arch)
        parsed: ParsedKernel = parse_mosaic_mlir(code)

        self.hbm_bufs.clear()
        self.vmem_bufs.clear()
        self.semaphores = [None] * self.dma_sems

        for arg_name, mtype in parsed.args:
            key = arg_name.lstrip("%")
            if arg_name in hbm_args:
                raw_in = hbm_args[arg_name]
            elif key in hbm_args:
                raw_in = hbm_args[key]
            else:
                raise ValueError(f"missing HBM argument {arg_name!r}")
            arr = np.asarray(raw_in)
            if arr.shape != mtype.shape:
                raise ValueError(f"argument {arg_name} shape {arr.shape} != expected {mtype.shape}")
            if mtype.dtype == "bf16":
                stored = fp32_to_bf16_u16(arr) if arr.dtype != np.uint16 else arr.copy()
            elif mtype.dtype == "f32":
                stored = np.ascontiguousarray(arr, dtype=np.float32).copy()
            elif mtype.dtype == "i32":
                stored = np.ascontiguousarray(arr, dtype=np.int32).copy()
            else:
                stored = np.ascontiguousarray(arr, dtype=np.uint32).copy()
            self.hbm_bufs[arg_name] = (stored, mtype)

        self._exec_stmts(parsed.body, {})

        pending = [i for i, s in enumerate(self.semaphores) if s is not None]
        if pending:
            raise TpuHardwareViolation(f"kernel exited with DMA semaphores still IN_FLIGHT: {pending}")

        outputs: dict[str, np.ndarray] = {}
        for arg_name, (stored, mtype) in self.hbm_bufs.items():
            out_arr = bf16_u16_to_fp32(stored) if mtype.dtype == "bf16" else stored.copy()
            outputs[arg_name] = out_arr
            outputs[arg_name.lstrip("%")] = out_arr
        return outputs


def execute_mosaic_mlir(
    code: str,
    hbm_args: dict[str, np.ndarray],
    *,
    tpu_arch: str = "tpu_v5e",
    validate: bool = True,
    vpu_domains: dict[str, tuple[float, float]] | None = None,
    enforce_vpu_domains: bool = False,
) -> tuple[dict[str, np.ndarray], TpuTensorCoreSim]:
    """Convenience wrapper: instantiate ``TpuTensorCoreSim`` and run ``code``."""
    sim = TpuTensorCoreSim(
        tpu_arch=tpu_arch,
        vpu_domains=vpu_domains,
        enforce_vpu_domains=enforce_vpu_domains,
    )
    outputs = sim.run(code, hbm_args, validate=validate)
    return outputs, sim


# ---------------------------------------------------------------------------
# Deterministic Mosaic MLIR builders for the 4 anchor kernels (v5e & v6e)
# ---------------------------------------------------------------------------


class _VmemBumpAlloc:
    """4096-byte aligned non-overlapping VMEM allocator for Mosaic MLIR emission."""

    def __init__(self) -> None:
        self.offset = 0
        self.lines: list[str] = []

    def alloc(self, name: str, shape: tuple[int, ...], dtype: str) -> str:
        itemsize = 2 if dtype == "bf16" else 4
        nbytes = itemsize
        for d in shape:
            nbytes *= d
        blen = _align_up(nbytes, 4096)
        shape_str = "x".join(str(d) for d in shape)
        self.lines.append(
            f"    {name} = tpu.vmem_alloc {{byte_offset = {self.offset}, byte_len = {blen}}} "
            f": memref<{shape_str}x{dtype}, #tpu.vmem>"
        )
        self.offset += blen
        return name


def build_bf16_gemm_mlir(
    m: int,
    n: int,
    k: int,
    *,
    tpu_arch: str = "tpu_v5e",
    zero_pad: bool = True,
) -> str:
    """Build deterministic Mosaic MLIR for BF16 GEMM (M x K @ K x N -> M x N FP32)."""
    tile = _ARCH_SPECS[tpu_arch]["mxu_dim"]
    m_pad = _ceil_div(m, tile) * tile
    n_pad = _ceil_div(n, tile) * tile
    k_pad = _ceil_div(k, tile) * tile

    va = _VmemBumpAlloc()
    va.alloc("%a_tile", (tile, tile), "bf16")
    va.alloc("%b_tile", (tile, tile), "bf16")
    va.alloc("%c_tile", (tile, tile), "f32")

    lines = [
        "module {",
        f"  func.func @tpu_bf16_gemm(%A: memref<{m}x{k}xbf16>, %B: memref<{k}x{n}xbf16>, %C: memref<{m}x{n}xf32>) {{",
        *va.lines,
        f"    scf.for %mi = 0 to {m_pad} step {tile} {{",
        f"      scf.for %ni = 0 to {n_pad} step {tile} {{",
        "        tpu.vmem_zero %c_tile",
        f"        scf.for %ki = 0 to {k_pad} step {tile} {{",
    ]
    if zero_pad:
        lines.append("          tpu.vmem_zero %a_tile")
        lines.append("          tpu.vmem_zero %b_tile")
    lines.extend([
        f"          tpu.enqueue_dma %A[%mi, %ki], %a_tile[0, 0] {{rows = {tile}, cols = {tile}, sem = 0}}",
        f"          tpu.enqueue_dma %B[%ki, %ni], %b_tile[0, 0] {{rows = {tile}, cols = {tile}, sem = 1}}",
        "          tpu.wait_dma {sem = 0}",
        "          tpu.wait_dma {sem = 1}",
        f"          tpu.matmul %a_tile, %b_tile, %c_tile {{m = {tile}, n = {tile}, k = {tile}, accumulate = true}}",
        "        }",
        f"        tpu.enqueue_dma %c_tile[0, 0], %C[%mi, %ni] {{rows = {tile}, cols = {tile}, sem = 2}}",
        "        tpu.wait_dma {sem = 2}",
        "      }",
        "    }",
        "    return",
        "  }",
        "}",
    ])
    return "\n".join(lines) + "\n"


def build_rmsnorm_mlir(
    rows: int,
    cols: int,
    *,
    eps: float = 1e-5,
    tpu_arch: str = "tpu_v5e",
) -> str:
    """Build deterministic Mosaic MLIR for RMSNorm (M x D FP32 + weight 1 x D FP32)."""
    tile_m = min(_ARCH_SPECS[tpu_arch]["mxu_dim"], max(8, _ceil_div(rows, 8) * 8))
    if rows > _ARCH_SPECS[tpu_arch]["mxu_dim"]:
        tile_m = _ARCH_SPECS[tpu_arch]["mxu_dim"]
    m_pad = _ceil_div(rows, tile_m) * tile_m
    inv_d = 1.0 / float(cols)

    va = _VmemBumpAlloc()
    va.alloc("%x_tile", (tile_m, cols), "f32")
    va.alloc("%w_tile", (1, cols), "f32")
    va.alloc("%x_sq", (tile_m, cols), "f32")
    va.alloc("%row_sum", (tile_m, 1), "f32")
    va.alloc("%row_mean", (tile_m, 1), "f32")
    va.alloc("%row_var", (tile_m, 1), "f32")
    va.alloc("%inv_rms", (tile_m, 1), "f32")
    va.alloc("%normed", (tile_m, cols), "f32")
    va.alloc("%y_tile", (tile_m, cols), "f32")

    lines = [
        "module {",
        f"  func.func @tpu_rmsnorm(%X: memref<{rows}x{cols}xf32>, %W: memref<1x{cols}xf32>, %Y: memref<{rows}x{cols}xf32>) {{",
        *va.lines,
        "    tpu.vmem_zero %w_tile",
        f"    tpu.enqueue_dma %W[0, 0], %w_tile[0, 0] {{rows = 1, cols = {cols}, sem = 0}}",
        "    tpu.wait_dma {sem = 0}",
        f"    scf.for %mi = 0 to {m_pad} step {tile_m} {{",
        "      tpu.vmem_zero %x_tile",
        f"      tpu.enqueue_dma %X[%mi, 0], %x_tile[0, 0] {{rows = {tile_m}, cols = {cols}, sem = 1}}",
        "      tpu.wait_dma {sem = 1}",
        "      tpu.vpu_binary %x_tile, %x_tile, %x_sq {op = \"mul\"}",
        f"      tpu.vpu_reduce %x_sq, %row_sum {{op = \"add\", axis = 1, rows = {tile_m}, cols = {cols}}}",
        f"      tpu.vpu_scalar %row_sum, %row_mean {{op = \"mul\", value = {inv_d:.12g}}}",
        f"      tpu.vpu_scalar %row_mean, %row_var {{op = \"add\", value = {eps:.12g}}}",
        "      tpu.vpu_unary %row_var, %inv_rms {op = \"rsqrt\", domain_lo = 1e-6, domain_hi = 1e6}",
        "      tpu.vpu_binary %x_tile, %inv_rms, %normed {op = \"mul\"}",
        "      tpu.vpu_binary %normed, %w_tile, %y_tile {op = \"mul\"}",
        f"      tpu.enqueue_dma %y_tile[0, 0], %Y[%mi, 0] {{rows = {tile_m}, cols = {cols}, sem = 2}}",
        "      tpu.wait_dma {sem = 2}",
        "    }",
        "    return",
        "  }",
        "}",
    ]
    return "\n".join(lines) + "\n"


def build_online_softmax_mlir(
    rows: int,
    cols: int,
    *,
    tpu_arch: str = "tpu_v5e",
) -> str:
    """Build deterministic Mosaic MLIR for Online Softmax (M x N FP32) with tiled online pass."""
    tile = _ARCH_SPECS[tpu_arch]["mxu_dim"]
    tile_m = min(tile, rows)
    tile_n = min(tile, cols)
    m_pad = _ceil_div(rows, tile_m) * tile_m
    full_n = (cols // tile_n) * tile_n
    rem_n = cols - full_n

    va = _VmemBumpAlloc()
    va.alloc("%x_tile", (tile_m, tile_n), "f32")
    va.alloc("%m_run", (tile_m, 1), "f32")
    va.alloc("%m_tile", (tile_m, 1), "f32")
    va.alloc("%m_new", (tile_m, 1), "f32")
    va.alloc("%m_diff", (tile_m, 1), "f32")
    va.alloc("%alpha", (tile_m, 1), "f32")
    va.alloc("%l_run", (tile_m, 1), "f32")
    va.alloc("%l_scaled", (tile_m, 1), "f32")
    va.alloc("%l_tile", (tile_m, 1), "f32")
    va.alloc("%inv_l", (tile_m, 1), "f32")
    va.alloc("%shifted", (tile_m, tile_n), "f32")
    va.alloc("%exp_tile", (tile_m, tile_n), "f32")
    va.alloc("%out_tile", (tile_m, tile_n), "f32")

    def _emit_pass1_tile(col_expr: str, active_cols: int, indent: str) -> list[str]:
        return [
            f"{indent}tpu.vmem_zero %x_tile",
            f"{indent}tpu.enqueue_dma %X[%mi, {col_expr}], %x_tile[0, 0] {{rows = {tile_m}, cols = {active_cols}, sem = 0}}",
            f"{indent}tpu.wait_dma {{sem = 0}}",
            f"{indent}tpu.vpu_reduce %x_tile, %m_tile {{op = \"max\", axis = 1, rows = {tile_m}, cols = {active_cols}}}",
            f"{indent}tpu.vpu_binary %m_run, %m_tile, %m_new {{op = \"max\"}}",
            f"{indent}tpu.vpu_binary %m_run, %m_new, %m_diff {{op = \"sub\"}}",
            f"{indent}tpu.vpu_unary %m_diff, %alpha {{op = \"exp\"}}",
            f"{indent}tpu.vpu_binary %l_run, %alpha, %l_scaled {{op = \"mul\"}}",
            f"{indent}tpu.vpu_binary %x_tile, %m_new, %shifted {{op = \"sub\", rows = {tile_m}, cols = {active_cols}}}",
            f"{indent}tpu.vpu_unary %shifted, %exp_tile {{op = \"exp\", rows = {tile_m}, cols = {active_cols}}}",
            f"{indent}tpu.vpu_reduce %exp_tile, %l_tile {{op = \"add\", axis = 1, rows = {tile_m}, cols = {active_cols}}}",
            f"{indent}tpu.vpu_binary %l_scaled, %l_tile, %l_run {{op = \"add\"}}",
            f"{indent}tpu.vpu_unary %m_new, %m_run {{op = \"copy\"}}",
        ]

    def _emit_pass2_tile(col_expr: str, active_cols: int, indent: str) -> list[str]:
        return [
            f"{indent}tpu.vmem_zero %x_tile",
            f"{indent}tpu.enqueue_dma %X[%mi, {col_expr}], %x_tile[0, 0] {{rows = {tile_m}, cols = {active_cols}, sem = 1}}",
            f"{indent}tpu.wait_dma {{sem = 1}}",
            f"{indent}tpu.vpu_binary %x_tile, %m_run, %shifted {{op = \"sub\", rows = {tile_m}, cols = {active_cols}}}",
            f"{indent}tpu.vpu_unary %shifted, %exp_tile {{op = \"exp\", rows = {tile_m}, cols = {active_cols}}}",
            f"{indent}tpu.vpu_binary %exp_tile, %inv_l, %out_tile {{op = \"mul\", rows = {tile_m}, cols = {active_cols}}}",
            f"{indent}tpu.enqueue_dma %out_tile[0, 0], %Y[%mi, {col_expr}] {{rows = {tile_m}, cols = {active_cols}, sem = 2}}",
            f"{indent}tpu.wait_dma {{sem = 2}}",
        ]

    lines = [
        "module {",
        f"  func.func @tpu_online_softmax(%X: memref<{rows}x{cols}xf32>, %Y: memref<{rows}x{cols}xf32>) {{",
        *va.lines,
        f"    scf.for %mi = 0 to {m_pad} step {tile_m} {{",
        "      tpu.vpu_scalar %m_run {op = \"fill\", value = -1.0e30}",
        "      tpu.vmem_zero %l_run",
    ]
    if full_n > 0:
        lines.append(f"      scf.for %ni = 0 to {full_n} step {tile_n} {{")
        lines.extend(_emit_pass1_tile("%ni", tile_n, "        "))
        lines.append("      }")
    if rem_n > 0:
        lines.extend(_emit_pass1_tile(str(full_n), rem_n, "      "))
    lines.append("      tpu.vpu_unary %l_run, %inv_l {op = \"reciprocal\", domain_lo = 1e-6, domain_hi = 1e6}")
    if full_n > 0:
        lines.append(f"      scf.for %ni = 0 to {full_n} step {tile_n} {{")
        lines.extend(_emit_pass2_tile("%ni", tile_n, "        "))
        lines.append("      }")
    if rem_n > 0:
        lines.extend(_emit_pass2_tile(str(full_n), rem_n, "      "))
    lines.extend([
        "    }",
        "    return",
        "  }",
        "}",
    ])
    return "\n".join(lines) + "\n"


def build_fused_online_sdpa_mlir(
    q_len: int,
    kv_len: int,
    head_dim: int,
    *,
    tpu_arch: str = "tpu_v5e",
) -> str:
    """Build deterministic Mosaic MLIR for Fused Online SDPA (FlashAttention-2 style).

    Exercises MXU (``Q @ K^T`` and ``P @ V``), XLU transpose (``K -> K^T``),
    VPU online softmax reductions, and async DMA semaphores.
    """
    tile = _ARCH_SPECS[tpu_arch]["mxu_dim"]
    if head_dim > tile:
        raise ValueError(f"head_dim ({head_dim}) > mxu_dim ({tile}) for {tpu_arch}")
    tile_q = min(tile, q_len)
    tile_kv = min(tile, kv_len)
    q_pad = _ceil_div(q_len, tile_q) * tile_q
    full_kv = (kv_len // tile_kv) * tile_kv
    rem_kv = kv_len - full_kv
    scale = 1.0 / math.sqrt(float(head_dim))

    va = _VmemBumpAlloc()
    va.alloc("%q_tile", (tile_q, head_dim), "bf16")
    va.alloc("%k_tile", (tile_kv, head_dim), "bf16")
    va.alloc("%kt_tile", (head_dim, tile_kv), "bf16")
    va.alloc("%v_tile", (tile_kv, head_dim), "bf16")
    va.alloc("%s_tile", (tile_q, tile_kv), "f32")
    va.alloc("%p_f32", (tile_q, tile_kv), "f32")
    va.alloc("%p_bf16", (tile_q, tile_kv), "bf16")
    va.alloc("%o_acc", (tile_q, head_dim), "f32")
    va.alloc("%o_out", (tile_q, head_dim), "f32")
    va.alloc("%m_run", (tile_q, 1), "f32")
    va.alloc("%m_tile", (tile_q, 1), "f32")
    va.alloc("%m_new", (tile_q, 1), "f32")
    va.alloc("%m_diff", (tile_q, 1), "f32")
    va.alloc("%alpha", (tile_q, 1), "f32")
    va.alloc("%l_run", (tile_q, 1), "f32")
    va.alloc("%l_scaled", (tile_q, 1), "f32")
    va.alloc("%l_tile", (tile_q, 1), "f32")
    va.alloc("%inv_l", (tile_q, 1), "f32")

    def _emit_kv_block(kv_expr: str, active_kv: int, indent: str) -> list[str]:
        return [
            f"{indent}tpu.vmem_zero %k_tile",
            f"{indent}tpu.vmem_zero %v_tile",
            f"{indent}tpu.enqueue_dma %K[{kv_expr}, 0], %k_tile[0, 0] {{rows = {active_kv}, cols = {head_dim}, sem = 1}}",
            f"{indent}tpu.enqueue_dma %V[{kv_expr}, 0], %v_tile[0, 0] {{rows = {active_kv}, cols = {head_dim}, sem = 2}}",
            f"{indent}tpu.wait_dma {{sem = 1}}",
            f"{indent}tpu.wait_dma {{sem = 2}}",
            f"{indent}tpu.xlu_transpose %k_tile, %kt_tile {{rows = {active_kv}, cols = {head_dim}}}",
            f"{indent}tpu.matmul %q_tile, %kt_tile, %s_tile {{m = {tile_q}, n = {active_kv}, k = {head_dim}, accumulate = false}}",
            f"{indent}tpu.vpu_scalar %s_tile, %s_tile {{op = \"mul\", value = {scale:.12g}, rows = {tile_q}, cols = {active_kv}}}",
            f"{indent}tpu.vpu_reduce %s_tile, %m_tile {{op = \"max\", axis = 1, rows = {tile_q}, cols = {active_kv}}}",
            f"{indent}tpu.vpu_binary %m_run, %m_tile, %m_new {{op = \"max\"}}",
            f"{indent}tpu.vpu_binary %m_run, %m_new, %m_diff {{op = \"sub\"}}",
            f"{indent}tpu.vpu_unary %m_diff, %alpha {{op = \"exp\"}}",
            f"{indent}tpu.vpu_binary %l_run, %alpha, %l_scaled {{op = \"mul\"}}",
            f"{indent}tpu.vpu_binary %o_acc, %alpha, %o_acc {{op = \"mul\"}}",
            f"{indent}tpu.vpu_binary %s_tile, %m_new, %p_f32 {{op = \"sub\", rows = {tile_q}, cols = {active_kv}}}",
            f"{indent}tpu.vpu_unary %p_f32, %p_f32 {{op = \"exp\", rows = {tile_q}, cols = {active_kv}}}",
            f"{indent}tpu.vpu_reduce %p_f32, %l_tile {{op = \"add\", axis = 1, rows = {tile_q}, cols = {active_kv}}}",
            f"{indent}tpu.vpu_binary %l_scaled, %l_tile, %l_run {{op = \"add\"}}",
            f"{indent}tpu.vpu_unary %m_new, %m_run {{op = \"copy\"}}",
            f"{indent}tpu.vmem_zero %p_bf16",
            f"{indent}tpu.vpu_unary %p_f32, %p_bf16 {{op = \"cast_bf16\", rows = {tile_q}, cols = {active_kv}}}",
            f"{indent}tpu.matmul %p_bf16, %v_tile, %o_acc {{m = {tile_q}, n = {head_dim}, k = {active_kv}, accumulate = true}}",
        ]

    lines = [
        "module {",
        f"  func.func @tpu_fused_online_sdpa("
        f"%Q: memref<{q_len}x{head_dim}xbf16>, "
        f"%K: memref<{kv_len}x{head_dim}xbf16>, "
        f"%V: memref<{kv_len}x{head_dim}xbf16>, "
        f"%O: memref<{q_len}x{head_dim}xf32>) {{",
        *va.lines,
        f"    scf.for %qi = 0 to {q_pad} step {tile_q} {{",
        "      tpu.vmem_zero %q_tile",
        f"      tpu.enqueue_dma %Q[%qi, 0], %q_tile[0, 0] {{rows = {tile_q}, cols = {head_dim}, sem = 0}}",
        "      tpu.wait_dma {sem = 0}",
        "      tpu.vmem_zero %o_acc",
        "      tpu.vpu_scalar %m_run {op = \"fill\", value = -1.0e30}",
        "      tpu.vmem_zero %l_run",
    ]
    if full_kv > 0:
        lines.append(f"      scf.for %kvi = 0 to {full_kv} step {tile_kv} {{")
        lines.extend(_emit_kv_block("%kvi", tile_kv, "        "))
        lines.append("      }")
    if rem_kv > 0:
        lines.extend(_emit_kv_block(str(full_kv), rem_kv, "      "))
    lines.extend([
        "      tpu.vpu_unary %l_run, %inv_l {op = \"reciprocal\", domain_lo = 1e-6, domain_hi = 1e6}",
        "      tpu.vpu_binary %o_acc, %inv_l, %o_out {op = \"mul\"}",
        f"      tpu.enqueue_dma %o_out[0, 0], %O[%qi, 0] {{rows = {tile_q}, cols = {head_dim}, sem = 3}}",
        "      tpu.wait_dma {sem = 3}",
        "    }",
        "    return",
        "  }",
        "}",
    ])
    return "\n".join(lines) + "\n"
