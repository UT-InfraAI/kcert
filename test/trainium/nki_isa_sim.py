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
    "fp32_to_fp8_e4m3fn_u8",
    "fp8_e4m3fn_u8_to_fp32",
    "round_to_fp8_e4m3fn_fp32",
    "as_hbm_tensor",
    "to_numpy_fp32",
]

SBUF_PARTITIONS = 128
SBUF_PARTITION_BYTES = 196608
SBUF_PARTITION_BYTES_BY_ARCH: dict[str, int] = {
    "nc_v2": 196608,
    "nc_v3": 229376,
}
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
FLOAT8_E4M3FN = SimDType("float8_e4m3fn", 1, np.uint8)
INT32 = SimDType("int32", 4, np.int32)
UINT32 = SimDType("uint32", 4, np.uint32)
INT8 = SimDType("int8", 1, np.int8)
UINT8 = SimDType("uint8", 1, np.uint8)


def _build_fp8_e4m3fn_lut() -> np.ndarray:
    """Exact 256-entry OCP float8_e4m3fn -> FP32 lookup table (1s, 4e bias=7, 3m, no Inf)."""
    lut = np.empty(256, dtype=np.float32)
    for b in range(256):
        sign = -1.0 if (b & 0x80) else 1.0
        exp = (b >> 3) & 0x0F
        mant = b & 0x07
        if exp == 0x0F and mant == 0x07:
            lut[b] = np.float32(np.nan)
        elif exp == 0:
            lut[b] = np.float32(sign * (mant / 8.0) * (2.0 ** -6))
        else:
            lut[b] = np.float32(sign * (1.0 + mant / 8.0) * (2.0 ** (exp - 7)))
    return lut


_FP8_E4M3FN_LUT = _build_fp8_e4m3fn_lut()
_FP8_E4M3FN_FINITE_POS_VALS = _FP8_E4M3FN_LUT[:127].astype(np.float64)


def fp8_e4m3fn_u8_to_fp32(u8: np.ndarray) -> np.ndarray:
    """Exact widening from OCP float8_e4m3fn uint8 bit pattern to FP32."""
    return _FP8_E4M3FN_LUT[np.asarray(u8, dtype=np.uint8)]


def fp32_to_fp8_e4m3fn_u8(arr: np.ndarray) -> np.ndarray:
    """Exact RNE conversion from FP32 to OCP float8_e4m3fn stored as uint8."""
    f32 = np.ascontiguousarray(arr, dtype=np.float32)
    flat = f32.ravel()
    out = np.empty(flat.size, dtype=np.uint8)
    sign_bits = (flat.view(np.uint32) >> np.uint32(24)) & np.uint32(0x80)
    abs_vals = np.abs(flat.astype(np.float64))
    is_nan = np.isnan(flat)
    # Clamp finite magnitudes > 448.0 to max finite (0x7E = 448.0); Inf -> NaN (0x7F)
    is_inf = np.isinf(flat)
    idx = np.searchsorted(_FP8_E4M3FN_FINITE_POS_VALS, abs_vals, side="left")
    idx_hi = np.minimum(idx, 126)
    idx_lo = np.maximum(idx_hi - 1, 0)
    v_lo = _FP8_E4M3FN_FINITE_POS_VALS[idx_lo]
    v_hi = _FP8_E4M3FN_FINITE_POS_VALS[idx_hi]
    d_lo = np.abs(abs_vals - v_lo)
    d_hi = np.abs(v_hi - abs_vals)
    # Round-to-nearest-even on ties
    choose_hi = (d_hi < d_lo) | ((d_hi == d_lo) & ((idx_hi & 1) == 0))
    mag_code = np.where(choose_hi, idx_hi, idx_lo).astype(np.uint8)
    mag_code = np.where(abs_vals >= 448.0, np.uint8(0x7E), mag_code)
    out = (sign_bits.astype(np.uint8) | mag_code)
    out = np.where(is_nan | is_inf, (sign_bits.astype(np.uint8) | np.uint8(0x7F)), out)
    return out.reshape(f32.shape)


def round_to_fp8_e4m3fn_fp32(arr: np.ndarray) -> np.ndarray:
    """Round FP32 values to OCP float8_e4m3fn RNE and widen back to FP32."""
    return fp8_e4m3fn_u8_to_fp32(fp32_to_fp8_e4m3fn_u8(arr))


def fp32_to_bf16_u16(arr: np.ndarray) -> np.ndarray:
    """Bit-exact IEEE-754 RNE conversion from FP32 to BF16 stored as uint16."""
    f32 = np.ascontiguousarray(arr, dtype=np.float32)
    u32 = f32.view(np.uint32)
    is_nan = (u32 & np.uint32(0x7FFFFFFF)) > np.uint32(0x7F800000)
    lsb = (u32 >> np.uint32(16)) & np.uint32(1)
    rounding_bias = np.uint32(0x7FFF) + lsb
    rounded = ((u32 + rounding_bias) >> np.uint32(16)).astype(np.uint16)
    nan_q = ((u32 >> np.uint32(16)) | np.uint32(0x0040)).astype(np.uint16)
    return np.where(is_nan, nan_q, rounded)


def bf16_u16_to_fp32(u16: np.ndarray) -> np.ndarray:
    """Exact widening from BF16 uint16 bit pattern to FP32."""
    u32 = np.ascontiguousarray(u16, dtype=np.uint16).astype(np.uint32) << np.uint32(16)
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
    if dtype in ("float8_e4m3fn", "float8_e4m3", "fp8_e4m3fn"):
        return FLOAT8_E4M3FN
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
            if self.dtype is FLOAT8_E4M3FN:
                return fp8_e4m3fn_u8_to_fp32(self._hbm_data)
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
            if self.dtype is FLOAT8_E4M3FN:
                u8 = raw_c.view(np.uint8).reshape(self.shape)
                return fp8_e4m3fn_u8_to_fp32(u8)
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
            elif self.dtype is FLOAT8_E4M3FN:
                self._hbm_data[...] = fp32_to_fp8_e4m3fn_u8(arr)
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
            elif self.dtype is FLOAT8_E4M3FN:
                encoded = fp32_to_fp8_e4m3fn_u8(arr)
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
            key_tuple = key if isinstance(key, tuple) else (key,)
            if len(key_tuple) > len(self.shape):
                raise TrnHardwareViolation(
                    f"HBM index rank {len(key_tuple)} exceeds tensor rank {len(self.shape)} for shape {self.shape}"
                )
            for axis, k in enumerate(key_tuple):
                dim = self.shape[axis]
                if isinstance(k, (int, np.integer)):
                    idx = int(k)
                    if not (0 <= idx < dim):
                        raise TrnHardwareViolation(
                            f"HBM index {idx} out of bounds for axis {axis} with dim {dim} in shape {self.shape}"
                        )
                elif isinstance(k, slice):
                    if k.step not in (None, 1):
                        raise TrnHardwareViolation("non-unit slice stride not supported on HBM views")
                else:
                    raise TrnHardwareViolation(f"unsupported HBM index type on axis {axis}: {type(k).__name__}")
            try:
                sliced = self._hbm_data[key]
            except IndexError as exc:
                raise TrnHardwareViolation(f"invalid HBM slice {key!r} for shape {self.shape}: {exc}") from exc
            if not isinstance(sliced, np.ndarray) or sliced.ndim == 0:
                raise TrnHardwareViolation(
                    f"HBM slice {key!r} on shape {self.shape} produced a scalar; expected tensor view (ndim >= 1)"
                )
            if any(d <= 0 for d in sliced.shape):
                raise TrnHardwareViolation(
                    f"HBM slice {key!r} on shape {self.shape} produced empty shape {sliced.shape}"
                )
            return SimTensor(sliced.shape, self.dtype, "hbm", hbm_data=sliced, sim=self._sim)

        assert self._sim is not None and self.address is not None
        if not isinstance(key, tuple):
            key = (key,)
        if len(key) == 3 and len(self.shape) == 3:
            p_slice, mid_key, f_slice = key
            if isinstance(p_slice, slice):
                p_start, p_stop, p_step = p_slice.indices(self.shape[0])
            else:
                p_idx = int(p_slice)
                if not (0 <= p_idx < self.shape[0]):
                    raise TrnHardwareViolation(f"SBUF partition index {p_idx} out of bounds for dim {self.shape[0]}")
                p_start, p_stop, p_step = p_idx, p_idx + 1, 1
            if isinstance(f_slice, slice):
                f_start, f_stop, f_step = f_slice.indices(self.shape[2])
            else:
                f_idx = int(f_slice)
                if not (0 <= f_idx < self.shape[2]):
                    raise TrnHardwareViolation(f"SBUF free index {f_idx} out of bounds for dim {self.shape[2]}")
                f_start, f_stop, f_step = f_idx, f_idx + 1, 1
            if p_step != 1 or f_step != 1:
                raise TrnHardwareViolation("non-unit slice stride not supported on SBUF/PSUM views")
            p_len = max(0, p_stop - p_start)
            f_len = max(0, f_stop - f_start)
            if isinstance(mid_key, (int, np.integer)):
                mid_idx = int(mid_key)
                if not (0 <= mid_idx < self.shape[1]):
                    raise TrnHardwareViolation(f"3D SBUF slice index {mid_idx} out of bounds for dim {self.shape[1]}")
                if p_len == 0 or f_len == 0:
                    raise TrnHardwareViolation(f"3D {self.buffer} slice produced empty shape ({p_len}, {f_len})")
                new_addr = (
                    self.address[0] + p_start,
                    self.address[1] + (mid_idx * self.shape[2] + f_start) * self.dtype.itemsize,
                )
                return SimTensor((p_len, f_len), self.dtype, self.buffer, address=new_addr, sim=self._sim)
            if isinstance(mid_key, slice):
                mid_start, mid_stop, mid_step = mid_key.indices(self.shape[1])
                if mid_step != 1:
                    raise TrnHardwareViolation("non-unit slice stride not supported on SBUF/PSUM views")
                mid_len = max(0, mid_stop - mid_start)
                if p_len == 0 or mid_len == 0 or f_len == 0:
                    raise TrnHardwareViolation(
                        f"3D {self.buffer} slice produced empty shape ({p_len}, {mid_len}, {f_len})"
                    )
                if mid_len > 1 and (f_start != 0 or f_len != self.shape[2]):
                    raise TrnHardwareViolation(
                        "3D SBUF/PSUM multi-strip slice requires full inner free dimension"
                    )
                new_addr = (
                    self.address[0] + p_start,
                    self.address[1] + (mid_start * self.shape[2] + f_start) * self.dtype.itemsize,
                )
                return SimTensor((p_len, mid_len, f_len), self.dtype, self.buffer, address=new_addr, sim=self._sim)
            raise TrnHardwareViolation(f"unsupported 3D {self.buffer} middle index type: {type(mid_key).__name__}")
        if len(key) != 2 or len(self.shape) != 2:
            raise TrnHardwareViolation("SBUF/PSUM slicing in simulator requires 2D (p_slice, f_slice)")
        p_slice, f_slice = key
        if isinstance(p_slice, slice):
            p_start, p_stop, p_step = p_slice.indices(self.shape[0])
        else:
            p_idx = int(p_slice)
            if not (0 <= p_idx < self.shape[0]):
                raise TrnHardwareViolation(f"{self.buffer} partition index {p_idx} out of bounds for dim {self.shape[0]}")
            p_start, p_stop, p_step = p_idx, p_idx + 1, 1
        if isinstance(f_slice, slice):
            f_start, f_stop, f_step = f_slice.indices(self.shape[1])
        else:
            f_idx = int(f_slice)
            if not (0 <= f_idx < self.shape[1]):
                raise TrnHardwareViolation(f"{self.buffer} free index {f_idx} out of bounds for dim {self.shape[1]}")
            f_start, f_stop, f_step = f_idx, f_idx + 1, 1
        if p_step != 1 or f_step != 1:
            raise TrnHardwareViolation("non-unit slice stride not supported on SBUF/PSUM views")
        p_len = max(0, p_stop - p_start)
        f_len = max(0, f_stop - f_start)
        if p_len == 0 or f_len == 0:
            raise TrnHardwareViolation(f"{self.buffer} slice produced empty shape ({p_len}, {f_len})")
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
        lnc: int = 1,
        enforce_lut_domains: bool = False,
        lut_domains: dict[str, tuple[float, float]] | None = None,
    ) -> None:
        if nc_arch not in SBUF_PARTITION_BYTES_BY_ARCH:
            raise TrnHardwareViolation(f"unsupported nc_arch: {nc_arch!r}")
        if lnc not in (1, 2) or (lnc == 2 and nc_arch != "nc_v3"):
            raise TrnHardwareViolation(f"invalid lnc={lnc} for nc_arch={nc_arch!r}")
        self.nc_arch = nc_arch
        self.lnc = lnc
        self.program_id_0: int = 0
        self.core_barrier_count: int = 0
        self.sbuf_partition_bytes = SBUF_PARTITION_BYTES_BY_ARCH[nc_arch]
        self.enforce_lut_domains = enforce_lut_domains
        self.lut_domains = dict(self.DEFAULT_LUT_DOMAINS)
        if lut_domains:
            self.lut_domains.update(lut_domains)
        self.sbuf = np.empty((SBUF_PARTITIONS, self.sbuf_partition_bytes), dtype=np.uint8)
        self.psum = np.empty((PSUM_BANKS, SBUF_PARTITIONS, PSUM_BANK_FP32_ELEMS), dtype=np.float32)
        self.psum_state: list[str] = ["EMPTY"] * PSUM_BANKS
        self.op_counts: dict[str, int] = {}
        self._shared_hbm_slots: list[SimTensor] | None = None
        self._shared_hbm_idx: int = 0
        self.reset()

    def _reset_memories(self) -> None:
        """Reset SBUF and PSUM to uninitialized NaN (0x7FC00000) and reset bank automaton."""
        nan_words = np.full(
            (SBUF_PARTITIONS, self.sbuf_partition_bytes // 4),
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

    def reset(self) -> None:
        """Reset SBUF/PSUM memories, bank automaton, and op/barrier counters."""
        self._reset_memories()
        self.op_counts.clear()
        self.core_barrier_count = 0

    def program_id(self, axis: int = 0) -> int:
        if axis != 0:
            raise TrnHardwareViolation(f"nl.program_id only supports axis=0 in simulator (got {axis})")
        return self.program_id_0

    def core_barrier(self, data: Any = None, cores: tuple[int, ...] | list[int] = (0, 1)) -> None:
        self._bump("core_barrier")
        if self.nc_arch != "nc_v3" or self.lnc != 2:
            raise TrnHardwareViolation("nisa.core_barrier requires nc_v3 with LNC=2")
        if tuple(cores) != (0, 1):
            raise TrnHardwareViolation(f"nisa.core_barrier cores must be (0, 1), got {cores!r}")
        self.core_barrier_count += 1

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

        if buffer in ("hbm", "shared_hbm"):
            if buffer == "shared_hbm" and self._shared_hbm_slots is not None:
                if self._shared_hbm_idx < len(self._shared_hbm_slots):
                    slot = self._shared_hbm_slots[self._shared_hbm_idx]
                    if slot.shape != shape_t or slot.dtype != dt:
                        raise TrnHardwareViolation(
                            f"shared_hbm allocation mismatch across SPMD cores: "
                            f"expected ({slot.shape}, {slot.dtype}), got ({shape_t}, {dt})"
                        )
                    self._shared_hbm_idx += 1
                    return slot
                if dt is BFLOAT16:
                    backing = np.zeros(shape_t, dtype=np.uint16)
                else:
                    backing = np.zeros(shape_t, dtype=dt.np_storage_dtype)
                slot = SimTensor(shape_t, dt, "hbm", hbm_data=backing, sim=self)
                self._shared_hbm_slots.append(slot)
                self._shared_hbm_idx += 1
                return slot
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
            if f_byte_off + f_byte_len > self.sbuf_partition_bytes:
                raise TrnHardwareViolation(
                    f"SBUF free-dim byte range [{f_byte_off}, {f_byte_off + f_byte_len}) "
                    f"exceeds {self.sbuf_partition_bytes} on {self.nc_arch}"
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
        perf_mode: str = "none",
    ) -> None:
        self._bump("nc_matmul")
        if dst.buffer != "psum":
            raise TrnHardwareViolation("nc_matmul dst must be in PSUM")
        if stationary.buffer != "sbuf" or moving.buffer != "sbuf":
            raise TrnHardwareViolation("nc_matmul stationary and moving operands must be in SBUF")

        if perf_mode == "double_row":
            if self.nc_arch != "nc_v3":
                raise TrnHardwareViolation("nc_matmul perf_mode=double_row requires nc_v3 (trn2)")
            if len(dst.shape) != 2:
                raise TrnHardwareViolation("nc_matmul double_row dst must be 2D")
            if len(stationary.shape) == 3 and len(moving.shape) == 3:
                k_half, two_s, m_f = stationary.shape
                k_half2, two_m, n_f = moving.shape
                m_p, n_f2 = dst.shape
                if two_s != 2 or two_m != 2 or k_half != k_half2 or m_f != m_p or n_f != n_f2:
                    raise TrnHardwareViolation(
                        f"nc_matmul double_row shape mismatch: stationary={stationary.shape}, "
                        f"moving={moving.shape}, dst={dst.shape}"
                    )
                if k_half > 128 or m_f > 128 or n_f > 512:
                    raise TrnHardwareViolation(
                        f"nc_matmul double_row tile exceeds limits (K<=256, M<=128, N<=512): "
                        f"K={2 * k_half}, M={m_f}, N={n_f}"
                    )
                bank = dst.bank_id
                assert bank is not None
                if accumulate:
                    if self.psum_state[bank] not in ("OVERWRITTEN", "ACCUM"):
                        raise TrnHardwareViolation(
                            f"nc_matmul(accumulate=True) on PSUM bank {bank} in state {self.psum_state[bank]!r}"
                        )
                    self.psum_state[bank] = "ACCUM"
                else:
                    self.psum_state[bank] = "OVERWRITTEN"
                s_fp32 = stationary.read_fp32()
                m_fp32 = moving.read_fp32()
                prod = (
                    np.matmul(s_fp32[:, 0, :].T, m_fp32[:, 0, :])
                    + np.matmul(s_fp32[:, 1, :].T, m_fp32[:, 1, :])
                ).astype(np.float32)
                if accumulate:
                    prev = dst.read_fp32()
                    dst.write_fp32((prev + prod).astype(np.float32))
                else:
                    dst.write_fp32(prod)
                return
            raise TrnHardwareViolation(
                f"nc_matmul double_row requires 3D (K_half, 2, M_f) and (K_half, 2, N_f) operands, "
                f"got {stationary.shape} and {moving.shape}"
            )
        elif perf_mode != "none":
            raise TrnHardwareViolation(f"unsupported nc_matmul perf_mode: {perf_mode!r}")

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
        if dst.buffer not in ("sbuf", "psum"):
            raise TrnHardwareViolation(f"nisa.memset requires SBUF or PSUM dst, got {dst.buffer!r}")
        self._check_gpsimd_psum(engine, dst)
        arr = np.full(dst.shape, np.float32(float(value)), dtype=np.float32)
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
        if engine == "vector" and (data.shape[0] > 32 or data.shape[1] > 32):
            raise TrnHardwareViolation(
                f"nisa.nc_transpose(..., engine=nisa.engine.vector) only supports shapes <= (32, 32), got {data.shape}"
            )
        if engine == "tensor" and self.nc_arch == "nc_v2":
            if dst.buffer != "psum" or dst.dtype is not FLOAT32:
                raise TrnHardwareViolation(
                    f"nisa.nc_transpose(..., engine=nisa.engine.tensor) on nc_v2 requires float32 PSUM dst, "
                    f"got buffer={dst.buffer!r}, dtype={dst.dtype}"
                )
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
        if dst.buffer == "psum" and dst.bank_id is not None:
            self.psum_state[dst.bank_id] = "OVERWRITTEN"

    def nc_stream_shuffle(
        self,
        dst: SimTensor,
        src: SimTensor,
        shuffle_mask: list[int] | tuple[int, ...],
    ) -> None:
        self._bump("nc_stream_shuffle")
        if dst.buffer != "sbuf" or src.buffer != "sbuf":
            raise TrnHardwareViolation("nisa.nc_stream_shuffle requires SBUF src and dst tensors")
        mask = list(shuffle_mask)
        if len(mask) != 32:
            raise TrnHardwareViolation(f"nisa.nc_stream_shuffle requires len(shuffle_mask) == 32, got {len(mask)}")
        if dst.shape[0] != 32 or dst.shape[1:] != src.shape[1:]:
            raise TrnHardwareViolation(
                f"nisa.nc_stream_shuffle shape mismatch: src={src.shape}, dst={dst.shape}"
            )
        s_fp32 = src.read_fp32()
        out = np.zeros(dst.shape, dtype=np.float32)
        for i, m in enumerate(mask):
            if m == 255:
                out[i] = 0.0
            elif 0 <= m < src.shape[0]:
                out[i] = s_fp32[m]
            else:
                raise TrnHardwareViolation(
                    f"nisa.nc_stream_shuffle shuffle_mask[{i}]={m} out of range 0..{src.shape[0] - 1}"
                )
        dst.write_fp32(out)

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

    @staticmethod
    def _align_partition_operand(val: np.ndarray | np.floating, target_shape: tuple[int, ...]) -> np.ndarray | np.floating:
        """Broadcast (P, 1) or (P,) per-partition operands cleanly against (P, F, ...)."""
        if isinstance(val, np.ndarray) and len(target_shape) >= 2:
            if val.ndim == 2 and val.shape == (target_shape[0], 1) and len(target_shape) > 2:
                return val.reshape((target_shape[0],) + (1,) * (len(target_shape) - 1))
            if val.ndim == 1 and val.shape[0] == target_shape[0]:
                return val.reshape((target_shape[0],) + (1,) * (len(target_shape) - 1))
        return val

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
        if data.buffer == "psum":
            if engine != "vector":
                raise TrnHardwareViolation(
                    f"nisa.tensor_scalar reading PSUM requires engine=nisa.engine.vector, got {engine!r}"
                )
            if (op0_t is not None and op0_t.buffer == "psum") or (op1_t is not None and op1_t.buffer == "psum"):
                raise TrnHardwareViolation("nisa.tensor_scalar cannot read two PSUM operands simultaneously")
            bank = data.bank_id
            assert bank is not None
            if self.psum_state[bank] not in ("OVERWRITTEN", "ACCUM"):
                raise TrnHardwareViolation(
                    f"nisa.tensor_scalar cannot drain PSUM bank {bank} in state {self.psum_state[bank]!r} "
                    "(must be seeded by nc_matmul and not yet drained)"
                )
        self._check_psum_readable(data)
        if op0_t is not None:
            self._check_psum_readable(op0_t)
        if op1_t is not None:
            self._check_psum_readable(op1_t)

        x = data.read_fp32()
        v0: np.ndarray | np.floating = operand0.read_fp32() if isinstance(operand0, SimTensor) else np.float32(operand0)
        v0 = self._align_partition_operand(v0, x.shape)
        res = self._apply_binary(op0, v0, x) if reverse0 else self._apply_binary(op0, x, v0)
        if op1 is not None and operand1 is not None:
            v1: np.ndarray | np.floating = operand1.read_fp32() if isinstance(operand1, SimTensor) else np.float32(operand1)
            v1 = self._align_partition_operand(v1, res.shape)
            res = self._apply_binary(op1, v1, res) if reverse1 else self._apply_binary(op1, res, v1)
        dst.write_fp32(res)
        if data.buffer == "psum" and data.bank_id is not None:
            self.psum_state[data.bank_id] = "DRAINED"

    def _compute_activation_fp32(
        self,
        op: str,
        data: SimTensor,
        *,
        bias: float | SimTensor | None = None,
        scale: float | SimTensor = 1.0,
    ) -> np.ndarray:
        x = data.read_fp32()
        if isinstance(scale, SimTensor):
            if scale.dtype != FLOAT32:
                raise TrnHardwareViolation(
                    f"nisa.activation(..., scale=...) tensor scale must have dtype nl.float32, got {scale.dtype}"
                )
            if len(data.shape) < 1 or scale.shape != (data.shape[0], 1):
                raise TrnHardwareViolation(
                    f"nisa.activation(..., scale=...) tensor scale must have shape ({data.shape[0]}, 1), got {scale.shape}"
                )
        s: np.ndarray | np.floating = scale.read_fp32() if isinstance(scale, SimTensor) else np.float32(scale)
        s = self._align_partition_operand(s, x.shape)
        x = (x * s).astype(np.float32)
        if bias is not None:
            b: np.ndarray | np.floating = bias.read_fp32() if isinstance(bias, SimTensor) else np.float32(bias)
            b = self._align_partition_operand(b, x.shape)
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
                return np.exp(x).astype(np.float32)
            if op == "tanh":
                return np.tanh(x).astype(np.float32)
            if op == "silu":
                return (x / (np.float32(1.0) + np.exp(-x))).astype(np.float32)
            if op == "rsqrt":
                return (np.float32(1.0) / np.sqrt(x)).astype(np.float32)
            if op == "reciprocal":
                return (np.float32(1.0) / x).astype(np.float32)
            if op == "sqrt":
                return np.sqrt(x).astype(np.float32)
            if op == "square":
                return (x * x).astype(np.float32)
            if op == "copy":
                return x
            raise TrnHardwareViolation(f"unsupported activation op: {op!r}")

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
        res = self._compute_activation_fp32(op, data, bias=bias, scale=scale)
        dst.write_fp32(res)
        if data.buffer == "psum" and dst.buffer == "sbuf" and data.bank_id is not None:
            self.psum_state[data.bank_id] = "DRAINED"

    def activation_reduce(
        self,
        dst: SimTensor,
        op: str,
        data: SimTensor,
        reduce_op: str,
        reduce_res: SimTensor,
        *,
        bias: float | SimTensor | None = None,
        scale: float | SimTensor = 1.0,
        engine: str = "scalar",
    ) -> None:
        self._bump("activation_reduce")
        bias_t = bias if isinstance(bias, SimTensor) else None
        scale_t = scale if isinstance(scale, SimTensor) else None
        self._check_gpsimd_psum(engine, dst, data, reduce_res, bias_t, scale_t)
        self._check_psum_readable(data)
        if bias_t is not None:
            self._check_psum_readable(bias_t)
        if scale_t is not None:
            self._check_psum_readable(scale_t)

        # Compute activation in FP32, reduce pre-cast FP32 values into reduce_res,
        # and only then cast/write dst (preserving FP32 reduction precision when dst is BF16).
        res_fp32 = self._compute_activation_fp32(op, data, bias=bias, scale=scale)
        if reduce_op in ("max", "maximum"):
            red = np.max(res_fp32, axis=1, keepdims=True).astype(np.float32)
        elif reduce_op in ("add", "sum"):
            red = np.sum(res_fp32, axis=1, keepdims=True, dtype=np.float32)
        elif reduce_op in ("min", "minimum"):
            red = np.min(res_fp32, axis=1, keepdims=True).astype(np.float32)
        else:
            raise TrnHardwareViolation(f"unsupported activation_reduce reduce_op: {reduce_op!r}")

        reduce_res.write_fp32(red)
        dst.write_fp32(res_fp32)
        if data.buffer == "psum" and dst.buffer == "sbuf" and data.bank_id is not None:
            self.psum_state[data.bank_id] = "DRAINED"

    def reciprocal(self, dst: SimTensor, data: SimTensor, *, engine: str = "vector") -> None:
        self._bump("reciprocal")
        self._check_gpsimd_psum(engine, dst, data)
        self._check_psum_readable(data)
        x = data.read_fp32()
        with np.errstate(divide="ignore", invalid="ignore"):
            res = (np.float32(1.0) / x).astype(np.float32)
        dst.write_fp32(res)

    def affine_select(
        self,
        dst: SimTensor,
        pattern: list[list[int]] | tuple[tuple[int, int], ...],
        channel_multiplier: int,
        on_true_tile: SimTensor,
        on_false_value: float,
        *,
        cmp_op: str = "equal",
        offset: int = 0,
    ) -> None:
        self._bump("affine_select")
        self._check_gpsimd_psum("gpsimd", dst, on_true_tile)
        if dst.buffer != "sbuf" or on_true_tile.buffer != "sbuf":
            raise TrnHardwareViolation("nisa.affine_select requires SBUF dst and on_true_tile")
        if dst.shape != on_true_tile.shape or len(dst.shape) < 2:
            raise TrnHardwareViolation(
                f"nisa.affine_select shape mismatch: dst={dst.shape}, on_true_tile={on_true_tile.shape}"
            )
        pats = [[int(p[0]), int(p[1])] for p in pattern]
        while len(pats) < 4:
            pats.insert(0, [0, 1])
        if len(pats) > 4:
            raise TrnHardwareViolation(f"nisa.affine_select pattern exceeds 4D: {pats!r}")
        (sw, nw), (sz, nz), (sy, ny), (sx, nx) = pats
        p_dim = dst.shape[0]
        f_elems = int(np.prod(dst.shape[1:]))
        if nw * nz * ny * nx != f_elems:
            raise TrnHardwareViolation(
                f"nisa.affine_select pattern count {nw * nz * ny * nx} != free elems {f_elems}"
            )
        ch = (np.arange(p_dim, dtype=np.int64) * int(channel_multiplier)).reshape(p_dim, 1, 1, 1, 1)
        vw = (np.arange(nw, dtype=np.int64) * sw).reshape(1, nw, 1, 1, 1)
        vz = (np.arange(nz, dtype=np.int64) * sz).reshape(1, 1, nz, 1, 1)
        vy = (np.arange(ny, dtype=np.int64) * sy).reshape(1, 1, 1, ny, 1)
        vx = (np.arange(nx, dtype=np.int64) * sx).reshape(1, 1, 1, 1, nx)
        aff = (int(offset) + ch + vw + vz + vy + vx).reshape(dst.shape)
        if cmp_op == "equal":
            pred = aff == 0
        elif cmp_op == "not_equal":
            pred = aff != 0
        elif cmp_op == "greater":
            pred = aff > 0
        elif cmp_op == "greater_equal":
            pred = aff >= 0
        elif cmp_op == "less":
            pred = aff < 0
        elif cmp_op == "less_equal":
            pred = aff <= 0
        else:
            raise TrnHardwareViolation(f"unsupported affine_select cmp_op: {cmp_op!r}")
        src_arr = on_true_tile.read_fp32()
        out = np.where(pred, src_arr, np.float32(on_false_value)).astype(np.float32)
        dst.write_fp32(out)

    def tensor_tensor_scan(
        self,
        dst: SimTensor,
        data0: SimTensor,
        data1: SimTensor,
        initial: float | SimTensor,
        op0: str,
        op1: str,
        *,
        reverse0: bool = False,
        reverse1: bool = False,
        engine: str = "vector",
    ) -> None:
        """Vector Engine associative/affine scan along the free dimension (axis=1).

        Computes:
            res[:, 0] = op1(op0(initial[:, 0], data0[:, 0]), data1[:, 0])
            res[:, i] = op1(op0(res[:, i - 1], data0[:, i]), data1[:, i])  for i >= 1
        """
        self._bump("tensor_tensor_scan")
        init_t = initial if isinstance(initial, SimTensor) else None
        self._check_gpsimd_psum(engine, dst, data0, data1, init_t)
        if data0.buffer == "psum" and data1.buffer == "psum":
            raise TrnHardwareViolation("nisa.tensor_tensor_scan cannot take two PSUM operands on NCv2")
        self._check_psum_readable(data0)
        self._check_psum_readable(data1)
        if init_t is not None:
            self._check_psum_readable(init_t)
        if len(data0.shape) != 2 or len(data1.shape) != 2 or len(dst.shape) != 2:
            raise TrnHardwareViolation(
                f"nisa.tensor_tensor_scan requires 2D tensors, got data0={data0.shape}, data1={data1.shape}, dst={dst.shape}"
            )
        if data0.shape != data1.shape or dst.shape != data0.shape:
            raise TrnHardwareViolation(
                f"nisa.tensor_tensor_scan shape mismatch: data0={data0.shape}, data1={data1.shape}, dst={dst.shape}"
            )
        p_dim, f_dim = data0.shape
        d0 = data0.read_fp32()
        d1 = data1.read_fp32()
        if init_t is not None:
            init_arr = init_t.read_fp32()
            if init_arr.shape == (p_dim, 1):
                state = init_arr[:, 0].astype(np.float32, copy=True)
            elif init_arr.shape == (p_dim,):
                state = init_arr.astype(np.float32, copy=True)
            else:
                raise TrnHardwareViolation(
                    f"nisa.tensor_tensor_scan initial shape mismatch: expected ({p_dim}, 1), got {init_arr.shape}"
                )
        else:
            state = np.full((p_dim,), np.float32(initial), dtype=np.float32)

        out = np.empty((p_dim, f_dim), dtype=np.float32)
        for col in range(f_dim):
            c0 = d0[:, col]
            c1 = d1[:, col]
            t0 = self._apply_binary(op0, c0, state) if reverse0 else self._apply_binary(op0, state, c0)
            state = self._apply_binary(op1, c1, t0) if reverse1 else self._apply_binary(op1, t0, c1)
            out[:, col] = state
        dst.write_fp32(out)


# ---------------------------------------------------------------------------
# Public NKI Beta 2 Shim Modules (nki, nl, nisa)
# ---------------------------------------------------------------------------

class _JitKernel:
    def __init__(self, fn: Callable[..., Any]) -> None:
        self._fn = fn
        self.__name__ = fn.__name__
        self.__doc__ = fn.__doc__
        self._is_nki_jit = True

    def _run_spmd(self, grid: int, args: tuple[Any, ...], kwargs: dict[str, Any]) -> Any:
        sim = _get_sim()
        sim.reset()
        if grid == 1:
            sim.program_id_0 = 0
            return self._fn(*args, **kwargs)
        if grid == 2:
            if sim.nc_arch != "nc_v3":
                raise TrnHardwareViolation(f"LNC=2 SPMD launch requires nc_v3, got {sim.nc_arch!r}")
            prev_lnc = sim.lnc
            sim.lnc = 2
            sim._shared_hbm_slots = []
            res = None
            try:
                for cid in (0, 1):
                    sim._reset_memories()
                    sim.program_id_0 = cid
                    sim._shared_hbm_idx = 0
                    res = self._fn(*args, **kwargs)
            finally:
                sim.program_id_0 = 0
                sim.lnc = prev_lnc
                sim._shared_hbm_slots = None
                sim._shared_hbm_idx = 0
            return res
        raise TrnHardwareViolation(f"unsupported SPMD grid size {grid} (must be 1 or 2)")

    def __call__(self, *args: Any, **kwargs: Any) -> Any:
        sim = _get_sim()
        return self._run_spmd(sim.lnc, args, kwargs)

    def __getitem__(self, grid: int) -> Callable[..., Any]:
        g = int(grid)
        return lambda *args, **kwargs: self._run_spmd(g, args, kwargs)


def _jit(fn: Callable[..., Any] | None = None, **_kwargs: Any) -> Any:
    def _decorate(f: Callable[..., Any]) -> _JitKernel:
        return _JitKernel(f)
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
    shared_hbm="shared_hbm",
    # Dtypes
    float32=FLOAT32,
    bfloat16=BFLOAT16,
    float16=FLOAT16,
    float8_e4m3fn=FLOAT8_E4M3FN,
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
    square="square",
    copy="copy",
    equal="equal",
    not_equal="not_equal",
    greater="greater",
    greater_equal="greater_equal",
    less="less",
    less_equal="less_equal",
    # Constructors / loops / SPMD
    ndarray=_ndarray,
    affine_range=_affine_range,
    static_range=_affine_range,
    sequential_range=_affine_range,
    program_id=lambda axis=0: _get_sim().program_id(axis),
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
    unknown_engine="unknown",
    tensor_engine="tensor",
    vector_engine="vector",
    scalar_engine="scalar",
    gpsimd_engine="gpsimd",
    dma_engine="dma",
    oob_mode=SimpleNamespace(
        error="error",
        skip="skip",
    ),
    matmul_perf_mode=SimpleNamespace(
        none="none",
        double_row="double_row",
    ),
    nc_matmul=lambda dst, stationary, moving, *, accumulate=False, perf_mode="none": _get_sim().nc_matmul(
        dst, stationary, moving, accumulate=accumulate, perf_mode=perf_mode
    ),
    core_barrier=lambda data=None, cores=(0, 1): _get_sim().core_barrier(data=data, cores=cores),
    dma_copy=lambda dst, src, *, oob_mode="error": _get_sim().dma_copy(dst, src, oob_mode=oob_mode),
    memset=lambda dst, value=0.0, *, engine="vector": _get_sim().memset(dst, value=value, engine=engine),
    nc_transpose=lambda dst, data, *, engine="vector": _get_sim().nc_transpose(dst, data, engine=engine),
    nc_stream_shuffle=lambda dst, src, shuffle_mask: _get_sim().nc_stream_shuffle(dst, src, shuffle_mask),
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
    activation_reduce=lambda dst, op, data, reduce_op, reduce_res, *, bias=None, scale=1.0, engine="scalar": _get_sim().activation_reduce(
        dst, op, data, reduce_op, reduce_res, bias=bias, scale=scale, engine=engine
    ),
    reciprocal=lambda dst, data, *, engine="vector": _get_sim().reciprocal(dst, data, engine=engine),
    affine_select=lambda dst, pattern, channel_multiplier, on_true_tile, on_false_value, *, cmp_op="equal", offset=0: _get_sim().affine_select(
        dst, pattern, channel_multiplier, on_true_tile, on_false_value, cmp_op=cmp_op, offset=offset
    ),
    tensor_tensor_scan=lambda dst, data0, data1, initial, op0, op1, *, reverse0=False, reverse1=False, engine="vector": _get_sim().tensor_tensor_scan(
        dst, data0, data1, initial, op0, op1, reverse0=reverse0, reverse1=reverse1, engine=engine
    ),
)


def as_hbm_tensor(arr: np.ndarray, dtype: SimDType = FLOAT32) -> SimTensor:
    """Wrap a NumPy array as an HBM SimTensor with exact dtype representation."""
    dt = _normalize_dtype(dtype)
    a = np.asarray(arr)
    if dt is BFLOAT16:
        data = fp32_to_bf16_u16(a.astype(np.float32))
    elif dt is FLOAT8_E4M3FN:
        data = fp32_to_fp8_e4m3fn_u8(a.astype(np.float32))
    else:
        data = np.ascontiguousarray(a.astype(dt.np_storage_dtype))
    return SimTensor(data.shape, dt, "hbm", hbm_data=data, sim=_get_sim())


def to_numpy_fp32(tensor: SimTensor) -> np.ndarray:
    """Extract an HBM/SBUF/PSUM SimTensor as FP32 NumPy array."""
    return tensor.read_fp32()
