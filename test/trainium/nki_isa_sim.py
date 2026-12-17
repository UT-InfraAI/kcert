"""Pure-Python / NumPy NKI Beta 2 Functional ISA Simulator for AWS Trainium (NCv2 / trn1).

Models physical NeuronCore v2 on-chip memories and hardware invariants:
- SBUF: 128 partitions x 196,608 bytes (24 MiB), pre-filled with quiet NaN (0x7FC00000)
  so any missing ``nisa.memset(0.0)`` or ``oob_mode.skip`` padding bug triggers ``0 * NaN``.
- PSUM: 8 banks x 128 partitions x 512 FP32 elements (2 MiB), governed by the
  ``EMPTY -> OVERWRITTEN(accumulate=False) -> ACCUM(accumulate=True)* -> DRAINED``
  bank automaton.
- NCv2 engine port rules:
  * GpSimd engine cannot read or write PSUM.
  * Scalar engine cannot execute ``nisa.tensor_copy`` on ``nc_v2`` (``trn1``).
  * ``nisa.tensor_tensor`` cannot consume two PSUM operands simultaneously.
  * Tensor Engine ``nisa.nc_transpose`` on ``nc_v2`` executes systolic ``I @ X``,
    propagating ``0 * NaN`` / ``0 * Inf`` across columns (unlike bit-exact Vector transpose).
"""
from __future__ import annotations

from contextlib import contextmanager
from dataclasses import dataclass
import math
from types import SimpleNamespace
from typing import Any, Callable, Iterator
import numpy as np

__all__ = [
    "TrnHardwareViolation",
    "SimDType",
    "SimTensor",
    "NeuronCoreSim",
    "nki",
    "nl",
    "nisa",
    "fp32_to_bf16_u16",
    "bf16_u16_to_fp32",
    "round_to_bf16_fp32",
    "as_hbm_tensor",
    "to_numpy_fp32",
]

SBUF_PARTITIONS = 128
SBUF_PARTITION_BYTES = 196608
PSUM_BANKS = 8
PSUM_BANK_FP32_ELEMS = 512
PSUM_BANK_BYTES = PSUM_BANK_FP32_ELEMS * 4  # 2048 bytes
QNAN_U32 = np.uint32(0x7FC00000)


class TrnHardwareViolation(RuntimeError):
    """Raised when a kernel violates Trainium (trn1 ∩ trn2) hardware constraints."""


@dataclass(frozen=True)
class SimDType:
    name: str
    itemsize: int
    np_storage_dtype: Any

    def __str__(self) -> str:
        return self.name


FLOAT32 = SimDType("float32", 4, np.float32)
BFLOAT16 = SimDType("bfloat16", 2, np.uint16)
FLOAT16 = SimDType("float16", 2, np.float16)
INT32 = SimDType("int32", 4, np.int32)
UINT32 = SimDType("uint32", 4, np.uint32)
INT8 = SimDType("int8", 1, np.int8)
UINT8 = SimDType("uint8", 1, np.uint8)


def fp32_to_bf16_u16(arr: np.ndarray) -> np.ndarray:
    """Bit-exact IEEE-754 RNE conversion from FP32 to BF16 stored as uint16."""
    f32 = np.asarray(arr, dtype=np.float32)
    u32 = f32.view(np.uint32)
    is_nan = (u32 & np.uint32(0x7FFFFFFF)) > np.uint32(0x7F800000)
    lsb = (u32 >> np.uint32(16)) & np.uint32(1)
    rounding_bias = np.uint32(0x7FFF) + lsb
    rounded = ((u32 + rounding_bias) >> np.uint32(16)).astype(np.uint16)
    nan_q = ((u32 >> np.uint32(16)) | np.uint32(0x0040)).astype(np.uint16)
    return np.where(is_nan, nan_q, rounded)


def bf16_u16_to_fp32(u16: np.ndarray) -> np.ndarray:
    """Exact widening from BF16 uint16 bit pattern to FP32."""
    u32 = np.asarray(u16, dtype=np.uint16).astype(np.uint32) << np.uint32(16)
    return u32.view(np.float32)


def round_to_bf16_fp32(arr: np.ndarray) -> np.ndarray:
    """Round FP32 values to BF16 RNE and widen back to FP32."""
    return bf16_u16_to_fp32(fp32_to_bf16_u16(arr))


def _normalize_dtype(dtype: Any) -> SimDType:
    if isinstance(dtype, SimDType):
        return dtype
    if dtype in (np.float32, float, "float32", "fp32"):
        return FLOAT32
    if dtype in ("bfloat16", "bf16"):
        return BFLOAT16
    if dtype in (np.float16, "float16", "fp16"):
        return FLOAT16
    if dtype in (np.int32, int, "int32"):
        return INT32
    if dtype in (np.uint32, "uint32"):
        return UINT32
    if dtype in (np.int8, "int8"):
        return INT8
    if dtype in (np.uint8, "uint8"):
        return UINT8
    raise TrnHardwareViolation(f"unsupported dtype: {dtype!r}")


_ACTIVE_SIM: "NeuronCoreSim | None" = None


def _get_sim() -> "NeuronCoreSim":
    global _ACTIVE_SIM
    if _ACTIVE_SIM is None:
        _ACTIVE_SIM = NeuronCoreSim()
    return _ACTIVE_SIM


class SimTensor:
    """Simulated NKI tensor backed by HBM, physical SBUF bytes, or physical PSUM banks."""

    def __init__(
        self,
        shape: tuple[int, ...],
        dtype: SimDType,
        buffer: str,
        *,
        address: tuple[int, int] | None = None,
        hbm_data: np.ndarray | None = None,
        sim: "NeuronCoreSim | None" = None,
    ) -> None:
        self.shape = tuple(int(d) for d in shape)
        self.dtype = _normalize_dtype(dtype)
        self.buffer = buffer
        self.address = address
        self._hbm_data = hbm_data
        self._sim = sim

    @property
    def bank_id(self) -> int | None:
        if self.buffer != "psum" or self.address is None:
            return None
        return self.address[1] // PSUM_BANK_BYTES

    def _p_and_f(self) -> tuple[int, int]:
        if len(self.shape) == 0:
            return (1, 1)
        if len(self.shape) == 1:
            return (self.shape[0], 1)
        return (self.shape[0], int(math.prod(self.shape[1:])))

    def read_fp32(self) -> np.ndarray:
        """Read tensor contents as an FP32 NumPy array of shape ``self.shape``."""
        if self.buffer == "hbm":
            assert self._hbm_data is not None
            if self.dtype is BFLOAT16:
                return bf16_u16_to_fp32(self._hbm_data)
            return np.asarray(self._hbm_data, dtype=np.float32).copy()

        assert self._sim is not None and self.address is not None
        p_off, f_byte_off = self.address
        p_len, f_elems = self._p_and_f()
        if self.buffer == "sbuf":
            f_byte_len = f_elems * self.dtype.itemsize
            raw = self._sim.sbuf[p_off : p_off + p_len, f_byte_off : f_byte_off + f_byte_len]
            raw_c = np.ascontiguousarray(raw)
            if self.dtype is BFLOAT16:
                u16 = raw_c.view(np.uint16).reshape(self.shape)
                return bf16_u16_to_fp32(u16)
            arr = raw_c.view(self.dtype.np_storage_dtype).reshape(self.shape)
            return arr.astype(np.float32, copy=True)

        if self.buffer == "psum":
            bank = f_byte_off // PSUM_BANK_BYTES
            elem_off = (f_byte_off % PSUM_BANK_BYTES) // 4
            arr = self._sim.psum[bank, p_off : p_off + p_len, elem_off : elem_off + f_elems]
            return arr.reshape(self.shape).copy()

        raise TrnHardwareViolation(f"unknown buffer kind: {self.buffer!r}")

    def read_raw_u32(self) -> np.ndarray:
        """Read raw uint32 bit patterns (for FP32 bit-exact NaN/Inf inspection)."""
        return self.read_fp32().view(np.uint32)

    def write_fp32(self, values: np.ndarray) -> None:
        """Write FP32 NumPy array into backing storage with exact dtype conversion."""
        arr = np.asarray(values, dtype=np.float32)
        if arr.shape != self.shape:
            arr = np.broadcast_to(arr, self.shape)
        arr = np.ascontiguousarray(arr)

        if self.buffer == "hbm":
            assert self._hbm_data is not None
            if self.dtype is BFLOAT16:
                self._hbm_data[...] = fp32_to_bf16_u16(arr)
            else:
                self._hbm_data[...] = arr.astype(self.dtype.np_storage_dtype)
            return

        assert self._sim is not None and self.address is not None
        p_off, f_byte_off = self.address
        p_len, f_elems = self._p_and_f()
        if self.buffer == "sbuf":
            f_byte_len = f_elems * self.dtype.itemsize
            if self.dtype is BFLOAT16:
                encoded = fp32_to_bf16_u16(arr)
            else:
                encoded = arr.astype(self.dtype.np_storage_dtype)
            raw_bytes = np.ascontiguousarray(encoded).view(np.uint8).reshape(p_len, f_byte_len)
            self._sim.sbuf[p_off : p_off + p_len, f_byte_off : f_byte_off + f_byte_len] = raw_bytes
            return

        if self.buffer == "psum":
            bank = f_byte_off // PSUM_BANK_BYTES
            elem_off = (f_byte_off % PSUM_BANK_BYTES) // 4
            self._sim.psum[bank, p_off : p_off + p_len, elem_off : elem_off + f_elems] = arr.reshape(p_len, f_elems)
            return

        raise TrnHardwareViolation(f"unknown buffer kind: {self.buffer!r}")

    def __getitem__(self, key: Any) -> "SimTensor":
        if self.buffer == "hbm":
            assert self._hbm_data is not None
            sliced = self._hbm_data[key]
            return SimTensor(sliced.shape, self.dtype, "hbm", hbm_data=sliced, sim=self._sim)

        assert self._sim is not None and self.address is not None
        if not isinstance(key, tuple):
            key = (key,)
        if len(key) != 2 or len(self.shape) != 2:
            raise TrnHardwareViolation("SBUF/PSUM slicing in simulator requires 2D (p_slice, f_slice)")
        p_slice, f_slice = key
        p_start, p_stop, p_step = p_slice.indices(self.shape[0]) if isinstance(p_slice, slice) else (int(p_slice), int(p_slice) + 1, 1)
        f_start, f_stop, f_step = f_slice.indices(self.shape[1]) if isinstance(f_slice, slice) else (int(f_slice), int(f_slice) + 1, 1)
        if p_step != 1 or f_step != 1:
            raise TrnHardwareViolation("non-unit slice stride not supported on SBUF/PSUM views")
        p_len = max(0, p_stop - p_start)
        f_len = max(0, f_stop - f_start)
        new_addr = (self.address[0] + p_start, self.address[1] + f_start * self.dtype.itemsize)
        return SimTensor((p_len, f_len), self.dtype, self.buffer, address=new_addr, sim=self._sim)


class NeuronCoreSim:
    """Stateful NCv2 (trn1) NeuronCore hardware simulator."""

    DEFAULT_LUT_DOMAINS: dict[str, tuple[float, float]] = {
        "exp": (-88.0, 88.0),
        "tanh": (-20.0, 20.0),
        "silu": (-88.0, 88.0),
        "rsqrt": (1e-6, 1e6),
        "reciprocal": (1e-6, 1e6),
        "sqrt": (0.0, 1e6),
    }

    def __init__(
        self,
        *,
        nc_arch: str = "nc_v2",
        enforce_lut_domains: bool = False,
        lut_domains: dict[str, tuple[float, float]] | None = None,
    ) -> None:
        self.nc_arch = nc_arch
        self.enforce_lut_domains = enforce_lut_domains
        self.lut_domains = dict(self.DEFAULT_LUT_DOMAINS)
        if lut_domains:
            self.lut_domains.update(lut_domains)
        self.sbuf = np.empty((SBUF_PARTITIONS, SBUF_PARTITION_BYTES), dtype=np.uint8)
        self.psum = np.empty((PSUM_BANKS, SBUF_PARTITIONS, PSUM_BANK_FP32_ELEMS), dtype=np.float32)
        self.psum_state: list[str] = ["EMPTY"] * PSUM_BANKS
        self.op_counts: dict[str, int] = {}
        self.reset()

    def reset(self) -> None:
        """Reset SBUF and PSUM to uninitialized NaN (0x7FC00000) and reset bank automaton."""
        nan_words = np.full(
            (SBUF_PARTITIONS, SBUF_PARTITION_BYTES // 4),
            QNAN_U32,
            dtype=np.uint32,
        )
        self.sbuf[...] = nan_words.view(np.uint8)
        self.psum[...] = np.full(
            (PSUM_BANKS, SBUF_PARTITIONS, PSUM_BANK_FP32_ELEMS),
            QNAN_U32,
            dtype=np.uint32,
        ).view(np.float32)
        self.psum_state = ["EMPTY"] * PSUM_BANKS
        self.op_counts.clear()

    def _bump(self, op: str) -> None:
        self.op_counts[op] = self.op_counts.get(op, 0) + 1

    @contextmanager
    def activate(self) -> Iterator["NeuronCoreSim"]:
        global _ACTIVE_SIM
        prev = _ACTIVE_SIM
        _ACTIVE_SIM = self
        try:
            yield self
        finally:
            _ACTIVE_SIM = prev

    def allocate(
        self,
        shape: tuple[int, ...],
        dtype: Any = FLOAT32,
        *,
        buffer: str = "sbuf",
        address: tuple[int, int] | None = None,
    ) -> SimTensor:
        dt = _normalize_dtype(dtype)
        shape_t = tuple(int(d) for d in (shape if isinstance(shape, (tuple, list)) else (shape,)))
        if any(d <= 0 for d in shape_t):
            raise TrnHardwareViolation(f"tensor shape must be positive, got {shape_t}")

        if buffer == "hbm":
            if dt is BFLOAT16:
                backing = np.zeros(shape_t, dtype=np.uint16)
            else:
                backing = np.zeros(shape_t, dtype=dt.np_storage_dtype)
            return SimTensor(shape_t, dt, "hbm", hbm_data=backing, sim=self)

        if address is None or len(address) != 2:
            raise TrnHardwareViolation(f"{buffer} allocation requires explicit address=(p_off, f_byte_off)")
        p_off, f_byte_off = int(address[0]), int(address[1])
        p_len = shape_t[0]
        f_elems = int(math.prod(shape_t[1:])) if len(shape_t) > 1 else 1
        f_byte_len = f_elems * dt.itemsize

        if p_off < 0 or p_off + p_len > SBUF_PARTITIONS:
            raise TrnHardwareViolation(
                f"{buffer} partition range [{p_off}, {p_off + p_len}) exceeds {SBUF_PARTITIONS}"
            )
        if f_byte_off < 0:
            raise TrnHardwareViolation(f"{buffer} free-dim byte offset {f_byte_off} < 0")

        if buffer == "sbuf":
            if f_byte_off + f_byte_len > SBUF_PARTITION_BYTES:
                raise TrnHardwareViolation(
                    f"SBUF free-dim byte range [{f_byte_off}, {f_byte_off + f_byte_len}) "
                    f"exceeds {SBUF_PARTITION_BYTES}"
                )
            return SimTensor(shape_t, dt, "sbuf", address=(p_off, f_byte_off), sim=self)

        if buffer == "psum":
            if dt is not FLOAT32:
                raise TrnHardwareViolation(f"PSUM requires float32, got {dt}")
            bank_id = f_byte_off // PSUM_BANK_BYTES
            in_bank_off = f_byte_off % PSUM_BANK_BYTES
            if not (0 <= bank_id < PSUM_BANKS):
                raise TrnHardwareViolation(f"PSUM bank_id {bank_id} out of range 0..{PSUM_BANKS - 1}")
            if f_elems > PSUM_BANK_FP32_ELEMS:
                raise TrnHardwareViolation(f"PSUM free-dim elems {f_elems} > {PSUM_BANK_FP32_ELEMS}")
            if in_bank_off + f_byte_len > PSUM_BANK_BYTES:
                raise TrnHardwareViolation(
                    f"PSUM allocation crosses bank boundary: bank={bank_id}, "
                    f"in_bank_off={in_bank_off}, bytes={f_byte_len} > {PSUM_BANK_BYTES}"
                )
            return SimTensor(shape_t, dt, "psum", address=(p_off, f_byte_off), sim=self)

        raise TrnHardwareViolation(f"unknown buffer: {buffer!r}")

    def _check_gpsimd_psum(self, engine: str, *tensors: SimTensor | None) -> None:
        if engine == "gpsimd":
            for t in tensors:
                if t is not None and t.buffer == "psum":
                    raise TrnHardwareViolation("GpSimd engine cannot access PSUM on NCv2/NCv3")

    def _check_psum_readable(self, t: SimTensor) -> None:
        if t.buffer == "psum":
            bank = t.bank_id
            assert bank is not None
            if self.psum_state[bank] == "EMPTY":
                raise TrnHardwareViolation(
                    f"reading uninitialized PSUM bank {bank} (state=EMPTY); must seed with nc_matmul(accumulate=False)"
                )

    def nc_matmul(
        self,
        dst: SimTensor,
        stationary: SimTensor,
        moving: SimTensor,
        *,
        accumulate: bool = False,
    ) -> None:
        self._bump("nc_matmul")
        if dst.buffer != "psum":
            raise TrnHardwareViolation("nc_matmul dst must be in PSUM")
        if stationary.buffer != "sbuf" or moving.buffer != "sbuf":
            raise TrnHardwareViolation("nc_matmul stationary and moving operands must be in SBUF")
        if len(stationary.shape) != 2 or len(moving.shape) != 2 or len(dst.shape) != 2:
            raise TrnHardwareViolation("nc_matmul requires 2D tensors")

        k_p, m_f = stationary.shape
        k_p2, n_f = moving.shape
        m_p, n_f2 = dst.shape
        if k_p != k_p2 or m_f != m_p or n_f != n_f2:
            raise TrnHardwareViolation(
                f"nc_matmul shape mismatch: stationary={stationary.shape}, moving={moving.shape}, dst={dst.shape}"
            )
        if k_p > 128 or m_f > 128 or n_f > 512:
            raise TrnHardwareViolation(
                f"nc_matmul tile exceeds systolic limits (128x128x512): K={k_p}, M={m_f}, N={n_f}"
            )

        bank = dst.bank_id
        assert bank is not None
        if accumulate:
            if self.psum_state[bank] not in ("OVERWRITTEN", "ACCUM"):
                raise TrnHardwareViolation(
                    f"nc_matmul(accumulate=True) on PSUM bank {bank} in state {self.psum_state[bank]!r} "
                    "(trn1/trn2 UB: bank must be seeded by nc_matmul(accumulate=False) first)"
                )
            self.psum_state[bank] = "ACCUM"
        else:
            self.psum_state[bank] = "OVERWRITTEN"

        # Systolic matmul: stationary[K_p, M_f]^T @ moving[K_p, N_f] -> dst[M_p, N_f] in FP32
        s_fp32 = stationary.read_fp32()
        m_fp32 = moving.read_fp32()
        prod = np.matmul(s_fp32.T, m_fp32).astype(np.float32)
        if accumulate:
            prev = dst.read_fp32()
            dst.write_fp32((prev + prod).astype(np.float32))
        else:
            dst.write_fp32(prod)

    def dma_copy(self, dst: SimTensor, src: SimTensor, *, oob_mode: str = "error") -> None:
        self._bump("dma_copy")
        if dst.buffer == "psum" or src.buffer == "psum":
            raise TrnHardwareViolation("dma_copy does not directly access PSUM; drain PSUM to SBUF first")
        if src.shape == dst.shape:
            dst.write_fp32(src.read_fp32())
            return
        if oob_mode == "error":
            raise TrnHardwareViolation(f"dma_copy shape mismatch with oob_mode=error: src={src.shape}, dst={dst.shape}")
        if oob_mode != "skip":
            raise TrnHardwareViolation(f"unsupported oob_mode: {oob_mode!r}")
        if len(src.shape) != 2 or len(dst.shape) != 2:
            raise TrnHardwareViolation("dma_copy oob_mode=skip requires 2D tensors")
        # Copy only overlapping prefix; leave all remaining bytes in dst untouched!
        p_copy = min(src.shape[0], dst.shape[0])
        f_copy = min(src.shape[1], dst.shape[1])
        if p_copy > 0 and f_copy > 0:
            dst[0:p_copy, 0:f_copy].write_fp32(src[0:p_copy, 0:f_copy].read_fp32())

    def memset(self, dst: SimTensor, value: float = 0.0, *, engine: str = "vector") -> None:
        self._bump("memset")
        self._check_gpsimd_psum(engine, dst)
        arr = np.full(dst.shape, float(value), dtype=np.float32)
        dst.write_fp32(arr)
        if dst.buffer == "psum" and dst.bank_id is not None:
            # memset does NOT seed the nc_matmul PSUM accumulation automaton:
            # calling nc_matmul(..., accumulate=True) after memset is trn2 UB.
            self.psum_state[dst.bank_id] = "MEMSET_NON_MATMUL"

    def nc_transpose(self, dst: SimTensor, data: SimTensor, *, engine: str = "vector") -> None:
        self._bump("nc_transpose")
        self._check_gpsimd_psum(engine, dst, data)
        self._check_psum_readable(data)
        if len(data.shape) != 2 or len(dst.shape) != 2:
            raise TrnHardwareViolation("nc_transpose requires 2D tensors")
        if dst.shape != (data.shape[1], data.shape[0]):
            raise TrnHardwareViolation(f"nc_transpose shape mismatch: data={data.shape}, dst={dst.shape}")
        x = data.read_fp32()
        if engine == "tensor" and self.nc_arch == "nc_v2":
            # NCv2 Tensor Engine transpose executes systolic I @ X:
            # 0.0 * NaN = NaN and 0.0 * Inf = NaN corrupt entire columns!
            ident = np.eye(x.shape[0], dtype=np.float32)
            with np.errstate(invalid="ignore", over="ignore"):
                corrupted = np.matmul(ident, x).astype(np.float32)
            dst.write_fp32(corrupted.T)
        else:
            dst.write_fp32(x.T.copy())

    def tensor_copy(self, dst: SimTensor, src: SimTensor, *, engine: str = "vector") -> None:
        self._bump("tensor_copy")
        if self.nc_arch == "nc_v2" and engine == "scalar":
            raise TrnHardwareViolation("nisa.tensor_copy(..., engine=nisa.engine.scalar) is unsupported on nc_v2 (trn1)")
        self._check_gpsimd_psum(engine, dst, src)
        self._check_psum_readable(src)
        if dst.shape != src.shape:
            raise TrnHardwareViolation(f"tensor_copy shape mismatch: src={src.shape}, dst={dst.shape}")
        dst.write_fp32(src.read_fp32())
        if src.buffer == "psum" and dst.buffer == "sbuf" and src.bank_id is not None:
            self.psum_state[src.bank_id] = "DRAINED"

    def tensor_reduce(
        self,
        dst: SimTensor,
        op: str,
        data: SimTensor,
        axis: int = 1,
        *,
        negate: bool = False,
        keepdims: bool = True,
        engine: str = "vector",
    ) -> None:
        self._bump("tensor_reduce")
        self._check_gpsimd_psum(engine, dst, data)
        self._check_psum_readable(data)
        x = data.read_fp32()
        if op in ("max", "maximum"):
            res = np.max(x, axis=axis, keepdims=keepdims).astype(np.float32)
        elif op in ("add", "sum"):
            res = np.sum(x, axis=axis, keepdims=keepdims, dtype=np.float32)
        elif op in ("min", "minimum"):
            res = np.min(x, axis=axis, keepdims=keepdims).astype(np.float32)
        else:
            raise TrnHardwareViolation(f"unsupported tensor_reduce op: {op!r}")
        if negate:
            res = (-res).astype(np.float32)
        dst.write_fp32(res)

    def _apply_binary(self, op: str, a: np.ndarray, b: np.ndarray) -> np.ndarray:
        if op == "add":
            return (a + b).astype(np.float32)
        if op == "subtract":
            return (a - b).astype(np.float32)
        if op == "multiply":
            return (a * b).astype(np.float32)
        if op == "maximum":
            return np.maximum(a, b).astype(np.float32)
        if op == "minimum":
            return np.minimum(a, b).astype(np.float32)
        raise TrnHardwareViolation(f"unsupported binary op: {op!r}")

    def tensor_tensor(
        self,
        dst: SimTensor,
        data1: SimTensor,
        data2: SimTensor,
        op: str,
        *,
        engine: str = "vector",
    ) -> None:
        self._bump("tensor_tensor")
        self._check_gpsimd_psum(engine, dst, data1, data2)
        if data1.buffer == "psum" and data2.buffer == "psum":
            raise TrnHardwareViolation("nisa.tensor_tensor cannot take two PSUM operands on NCv2")
        self._check_psum_readable(data1)
        self._check_psum_readable(data2)
        a = data1.read_fp32()
        b = data2.read_fp32()
        dst.write_fp32(self._apply_binary(op, a, b))

    def tensor_scalar(
        self,
        dst: SimTensor,
        data: SimTensor,
        op0: str,
        operand0: float | SimTensor,
        *,
        op1: str | None = None,
        operand1: float | SimTensor | None = None,
        reverse0: bool = False,
        reverse1: bool = False,
        engine: str = "vector",
    ) -> None:
        self._bump("tensor_scalar")
        op0_t = operand0 if isinstance(operand0, SimTensor) else None
        op1_t = operand1 if isinstance(operand1, SimTensor) else None
        self._check_gpsimd_psum(engine, dst, data, op0_t, op1_t)
        self._check_psum_readable(data)
        if op0_t is not None:
            self._check_psum_readable(op0_t)
        if op1_t is not None:
            self._check_psum_readable(op1_t)

        x = data.read_fp32()
        v0 = operand0.read_fp32() if isinstance(operand0, SimTensor) else np.float32(operand0)
        res = self._apply_binary(op0, v0, x) if reverse0 else self._apply_binary(op0, x, v0)
        if op1 is not None and operand1 is not None:
            v1 = operand1.read_fp32() if isinstance(operand1, SimTensor) else np.float32(operand1)
            res = self._apply_binary(op1, v1, res) if reverse1 else self._apply_binary(op1, res, v1)
        dst.write_fp32(res)

    def activation(
        self,
        dst: SimTensor,
        op: str,
        data: SimTensor,
        *,
        bias: float | SimTensor | None = None,
        scale: float | SimTensor = 1.0,
        engine: str = "scalar",
    ) -> None:
        self._bump("activation")
        bias_t = bias if isinstance(bias, SimTensor) else None
        scale_t = scale if isinstance(scale, SimTensor) else None
        self._check_gpsimd_psum(engine, dst, data, bias_t, scale_t)
        self._check_psum_readable(data)
        x = data.read_fp32()
        s = scale.read_fp32() if isinstance(scale, SimTensor) else np.float32(scale)
        x = (x * s).astype(np.float32)
        if bias is not None:
            b = bias.read_fp32() if isinstance(bias, SimTensor) else np.float32(bias)
            x = (x + b).astype(np.float32)

        if self.enforce_lut_domains and op in self.lut_domains:
            lo, hi = self.lut_domains[op]
            if np.any(np.isnan(x)) or np.any(x < lo) or np.any(x > hi):
                raise TrnHardwareViolation(
                    f"nisa.activation(op={op!r}) input outside Scalar LUT domain [{lo}, {hi}]: "
                    f"min={float(np.nanmin(x))}, max={float(np.nanmax(x))}"
                )

        with np.errstate(over="ignore", divide="ignore", invalid="ignore"):
            if op == "exp":
                res = np.exp(x).astype(np.float32)
            elif op == "tanh":
                res = np.tanh(x).astype(np.float32)
            elif op == "silu":
                res = (x / (np.float32(1.0) + np.exp(-x))).astype(np.float32)
            elif op == "rsqrt":
                res = (np.float32(1.0) / np.sqrt(x)).astype(np.float32)
            elif op == "reciprocal":
                res = (np.float32(1.0) / x).astype(np.float32)
            elif op == "sqrt":
                res = np.sqrt(x).astype(np.float32)
            else:
                raise TrnHardwareViolation(f"unsupported activation op: {op!r}")
        dst.write_fp32(res)

    def reciprocal(self, dst: SimTensor, data: SimTensor, *, engine: str = "vector") -> None:
        self._bump("reciprocal")
        self._check_gpsimd_psum(engine, dst, data)
        self._check_psum_readable(data)
        x = data.read_fp32()
        with np.errstate(divide="ignore", invalid="ignore"):
            res = (np.float32(1.0) / x).astype(np.float32)
        dst.write_fp32(res)


# ---------------------------------------------------------------------------
# Public NKI Beta 2 Shim Modules (nki, nl, nisa)
# ---------------------------------------------------------------------------

def _jit(fn: Callable[..., Any] | None = None, **_kwargs: Any) -> Any:
    def _decorate(f: Callable[..., Any]) -> Callable[..., Any]:
        def _wrapped(*args: Any, **kwargs: Any) -> Any:
            sim = _get_sim()
            sim.reset()
            return f(*args, **kwargs)
        _wrapped.__name__ = f.__name__
        _wrapped.__doc__ = f.__doc__
        _wrapped._is_nki_jit = True  # type: ignore[attr-defined]
        return _wrapped
    if fn is not None:
        return _decorate(fn)
    return _decorate


def _ndarray(
    shape: tuple[int, ...],
    dtype: Any = FLOAT32,
    *,
    buffer: str = "sbuf",
    address: tuple[int, int] | None = None,
) -> SimTensor:
    return _get_sim().allocate(shape, dtype, buffer=buffer, address=address)


def _affine_range(*args: int) -> range:
    return range(*args)


nki = SimpleNamespace(jit=_jit)

nl = SimpleNamespace(
    # Buffers
    hbm="hbm",
    sbuf="sbuf",
    psum="psum",
    shared_hbm="hbm",
    # Dtypes
    float32=FLOAT32,
    bfloat16=BFLOAT16,
    float16=FLOAT16,
    int32=INT32,
    uint32=UINT32,
    int8=INT8,
    uint8=UINT8,
    # Ops
    add="add",
    subtract="subtract",
    multiply="multiply",
    maximum="maximum",
    minimum="minimum",
    max="max",
    min="min",
    exp="exp",
    tanh="tanh",
    silu="silu",
    rsqrt="rsqrt",
    reciprocal="reciprocal",
    sqrt="sqrt",
    # Constructors / loops
    ndarray=_ndarray,
    affine_range=_affine_range,
    sequential_range=_affine_range,
)

nisa = SimpleNamespace(
    engine=SimpleNamespace(
        unknown="unknown",
        tensor="tensor",
        vector="vector",
        scalar="scalar",
        gpsimd="gpsimd",
        dma="dma",
    ),
    oob_mode=SimpleNamespace(
        error="error",
        skip="skip",
    ),
    nc_matmul=lambda dst, stationary, moving, *, accumulate=False: _get_sim().nc_matmul(
        dst, stationary, moving, accumulate=accumulate
    ),
    dma_copy=lambda dst, src, *, oob_mode="error": _get_sim().dma_copy(dst, src, oob_mode=oob_mode),
    memset=lambda dst, value=0.0, *, engine="vector": _get_sim().memset(dst, value=value, engine=engine),
    nc_transpose=lambda dst, data, *, engine="vector": _get_sim().nc_transpose(dst, data, engine=engine),
    tensor_copy=lambda dst, src, *, engine="vector": _get_sim().tensor_copy(dst, src, engine=engine),
    tensor_reduce=lambda dst, op, data, axis=1, *, negate=False, keepdims=True, engine="vector": _get_sim().tensor_reduce(
        dst, op, data, axis=axis, negate=negate, keepdims=keepdims, engine=engine
    ),
    tensor_tensor=lambda dst, data1, data2, op, *, engine="vector": _get_sim().tensor_tensor(
        dst, data1, data2, op, engine=engine
    ),
    tensor_scalar=lambda dst, data, op0, operand0, *, op1=None, operand1=None, reverse0=False, reverse1=False, engine="vector": _get_sim().tensor_scalar(
        dst, data, op0, operand0, op1=op1, operand1=operand1, reverse0=reverse0, reverse1=reverse1, engine=engine
    ),
    activation=lambda dst, op, data, *, bias=None, scale=1.0, engine="scalar": _get_sim().activation(
        dst, op, data, bias=bias, scale=scale, engine=engine
    ),
    reciprocal=lambda dst, data, *, engine="vector": _get_sim().reciprocal(dst, data, engine=engine),
)


def as_hbm_tensor(arr: np.ndarray, dtype: SimDType = FLOAT32) -> SimTensor:
    """Wrap a NumPy array as an HBM SimTensor with exact dtype representation."""
    dt = _normalize_dtype(dtype)
    a = np.asarray(arr)
    if dt is BFLOAT16:
        data = fp32_to_bf16_u16(a.astype(np.float32))
    else:
        data = np.ascontiguousarray(a.astype(dt.np_storage_dtype))
    return SimTensor(data.shape, dt, "hbm", hbm_data=data, sim=_get_sim())


def to_numpy_fp32(tensor: SimTensor) -> np.ndarray:
    """Extract an HBM/SBUF/PSUM SimTensor as FP32 NumPy array."""
    return tensor.read_fp32()
