"""PyTorch multi-GPU NVLink execution runtime & CollectiveFloatBounds helpers.

Bridges KCert's certified cubins and ``runtime/launch/multigpu.py``
(``MultiGpuLaunchContract``, ``SignalEpochManager``, ``check_p2p_topology``,
``LaunchWatchdog``) to live PyTorch CUDA tensors across GPUs ``0..W-1``.

Also provides Python numerical envelope helpers matching
``src/analyses/collective/CollectiveFloatBounds.v``.
"""
from __future__ import annotations

import ctypes
from dataclasses import dataclass
import hashlib
import logging
from pathlib import Path
from typing import Any, Sequence

try:
    import torch
except ImportError:  # pragma: no cover - torch is installed in kdsl-venv
    torch = None  # type: ignore[assignment]

from runtime.launch.cooperative import (
    COUNTER_ALIGNMENT,
    COUNTER_BYTES,
    CUDA_ERROR_COOPERATIVE_LAUNCH_TOO_LARGE,
    LaunchWatchdog,
)
from runtime.launch.multigpu import (
    SIGNAL_ALIGNMENT,
    MultiGpuLaunchContract,
    MultiGpuPlanRejected,
    SignalEpochManager,
    check_p2p_topology,
    check_per_device_cooperative_capacity,
    load_cuda_driver,
)

_LOGGER = logging.getLogger(__name__)

# CUDA Driver API constants
CUDA_SUCCESS = 0
CUDA_ERROR_PEER_ACCESS_ALREADY_ENABLED = 704
CU_DEVICE_ATTRIBUTE_MAX_SHARED_MEMORY_PER_BLOCK_OPTIN = 97
CU_FUNC_ATTRIBUTE_SHARED_SIZE_BYTES = 1
CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES = 8

# ---------------------------------------------------------------------------
# CollectiveFloatBounds numerical envelope constants & helpers
# Mirrors src/analyses/collective/CollectiveFloatBounds.v
# ---------------------------------------------------------------------------

U_F32: float = 2.0 ** -24
"""IEEE 754 binary32 RNE unit roundoff u = 2^-24."""

ETA_F32: float = 2.0 ** -149
"""IEEE 754 binary32 subnormal underflow quantum 2^-149 (conservatively bounds Flocq eta = 2^-150)."""

FTZ_F32: float = 2.0 ** -126
"""IEEE 754 binary32 flush-to-zero threshold (minimum positive normal 2^-126)."""


def gamma_f32(n: int) -> float:
    """Higham relative error factor gamma_n = (n * u) / (1 - n * u) for binary32."""
    if not isinstance(n, int) or isinstance(n, bool) or n < 0:
        raise ValueError(f"gamma_f32 requires a non-negative integer n, got {n!r}")
    nu = n * U_F32
    if nu >= 1.0:
        raise ValueError(f"gamma_f32 condition n * U_F32 < 1 violated for n={n}")
    return nu / (1.0 - nu)


def atomic_f32_envelope(n: int, sum_abs: float) -> float:
    """Order-independent binary32 reduction envelope matching ``atomic_f32_envelope``."""
    if not isinstance(n, int) or isinstance(n, bool) or n < 0:
        raise ValueError(f"atomic_f32_envelope requires a non-negative integer n, got {n!r}")
    if sum_abs < 0.0:
        raise ValueError(f"atomic_f32_envelope requires sum_abs >= 0, got {sum_abs!r}")
    nu = n * U_F32
    if nu >= 1.0:
        raise ValueError(f"atomic_f32_envelope condition n * U_F32 < 1 violated for n={n}")
    return gamma_f32(n) * float(sum_abs) + (n / (1.0 - nu)) * ETA_F32


def tree_f32_envelope(
    depth: int,
    num_ops: int,
    sum_abs: float,
    *,
    ftz: bool = False,
) -> float:
    """General binary reduction tree envelope matching ``CollectiveFloatBounds.tree_f32_envelope``."""
    if not isinstance(depth, int) or isinstance(depth, bool) or depth < 0:
        raise ValueError(f"tree_f32_envelope requires non-negative depth, got {depth!r}")
    if not isinstance(num_ops, int) or isinstance(num_ops, bool) or num_ops < 0:
        raise ValueError(f"tree_f32_envelope requires non-negative num_ops, got {num_ops!r}")
    if sum_abs < 0.0:
        raise ValueError(f"tree_f32_envelope requires sum_abs >= 0, got {sum_abs!r}")
    du = depth * U_F32
    if du >= 1.0:
        raise ValueError(f"tree_f32_envelope condition depth * U_F32 < 1 violated for depth={depth}")
    underflow = FTZ_F32 if ftz else ETA_F32
    return gamma_f32(depth) * float(sum_abs) + (num_ops / (1.0 - du)) * underflow


def gemm_collective_error_bound(
    W: int,
    K: int,
    max_abs_dot_per_rank: float,
    max_abs_sum_exact: float,
    *,
    ftz: bool = False,
    tree_depth: int | None = None,
) -> dict[str, float]:
    """End-to-end Tier 2 per-rank GEMM + Tier 3 collective error bound.

    Instantiates ``CollectiveFloatBounds.gemm_collective_error_compose``:
      ``|reduced - sum exact| <= (1 + eps_coll) * (W * eps_local) + eps_coll * max_abs_sum_exact + delta``
    with Higham per-rank GEMM bound ``eps_local`` over reduction length ``K`` and
    collective relative factor ``eps_coll = gamma_f32(depth)`` (default ``depth = W - 1``).
    """
    if not isinstance(W, int) or isinstance(W, bool) or W < 1:
        raise ValueError(f"gemm_collective_error_bound requires W >= 1, got {W!r}")
    if not isinstance(K, int) or isinstance(K, bool) or K < 0:
        raise ValueError(f"gemm_collective_error_bound requires K >= 0, got {K!r}")
    if max_abs_dot_per_rank < 0.0:
        raise ValueError(
            f"gemm_collective_error_bound requires max_abs_dot_per_rank >= 0, got {max_abs_dot_per_rank!r}"
        )
    if max_abs_sum_exact < 0.0:
        raise ValueError(
            f"gemm_collective_error_bound requires max_abs_sum_exact >= 0, got {max_abs_sum_exact!r}"
        )

    depth = (W - 1) if tree_depth is None else tree_depth
    if not isinstance(depth, int) or isinstance(depth, bool) or depth < 0:
        raise ValueError(f"gemm_collective_error_bound requires non-negative tree_depth, got {depth!r}")

    ku = K * U_F32
    du = depth * U_F32
    if ku >= 1.0:
        raise ValueError(f"Higham condition K * U_F32 < 1 violated for K={K}")
    if du >= 1.0:
        raise ValueError(f"Higham condition depth * U_F32 < 1 violated for depth={depth}")

    underflow = FTZ_F32 if ftz else ETA_F32
    eps_local = gamma_f32(K) * float(max_abs_dot_per_rank) + (K / (1.0 - ku)) * underflow
    eps_coll = gamma_f32(depth)
    delta = ((W - 1) / (1.0 - du)) * underflow

    composed_local_term = (1.0 + eps_coll) * (W * eps_local)
    collective_term = eps_coll * float(max_abs_sum_exact)
    total_error_bound = composed_local_term + collective_term + delta

    return {
        "W": float(W),
        "K": float(K),
        "depth": float(depth),
        "eps_local": eps_local,
        "eps_coll": eps_coll,
        "delta": delta,
        "composed_local_term": composed_local_term,
        "collective_term": collective_term,
        "total_error_bound": total_error_bound,
        "envelope": total_error_bound,
    }


# ---------------------------------------------------------------------------
# CUDA Driver bindings for PyTorch multi-GPU launch
# ---------------------------------------------------------------------------


def _check_cuda(result: int, what: str) -> None:
    if result != CUDA_SUCCESS:
        raise RuntimeError(f"multigpu_torch: {what}: CUDA error code {result}")


def _save_current_context(cuda: Any) -> tuple[bool, ctypes.c_void_p | None]:
    """Capture the caller's active CUcontext if ``cuCtxGetCurrent`` is available."""
    if not hasattr(cuda, "cuCtxGetCurrent"):
        return False, None
    prev = ctypes.c_void_p()
    res = cuda.cuCtxGetCurrent(ctypes.byref(prev))
    if res != CUDA_SUCCESS:
        return False, None
    return True, prev


def _restore_current_context(
    cuda: Any, has_saved: bool, saved_ctx: ctypes.c_void_p | None
) -> None:
    """Restore a previously saved CUcontext (no-op if unavailable)."""
    if has_saved and saved_ctx is not None:
        cuda.cuCtxSetCurrent(saved_ctx)


def _bind_torch_driver(cuda: Any) -> None:
    """Bind additional CUDA Driver API entry points needed beyond ``runtime.launch.multigpu``."""
    if getattr(cuda, "_kdsl_multigpu_torch_bound", False):
        return

    cuda.cuDeviceGet.argtypes = [ctypes.POINTER(ctypes.c_int), ctypes.c_int]
    cuda.cuDeviceGet.restype = ctypes.c_int

    cuda.cuDevicePrimaryCtxRetain.argtypes = [ctypes.POINTER(ctypes.c_void_p), ctypes.c_int]
    cuda.cuDevicePrimaryCtxRetain.restype = ctypes.c_int

    if hasattr(cuda, "cuDevicePrimaryCtxRelease_v2"):
        cuda.cuDevicePrimaryCtxRelease_v2.argtypes = [ctypes.c_int]
        cuda.cuDevicePrimaryCtxRelease_v2.restype = ctypes.c_int

    cuda.cuCtxGetCurrent.argtypes = [ctypes.POINTER(ctypes.c_void_p)]
    cuda.cuCtxGetCurrent.restype = ctypes.c_int

    cuda.cuCtxEnablePeerAccess.argtypes = [ctypes.c_void_p, ctypes.c_uint]
    cuda.cuCtxEnablePeerAccess.restype = ctypes.c_int

    cuda.cuCtxSynchronize.argtypes = []
    cuda.cuCtxSynchronize.restype = ctypes.c_int

    cuda.cuModuleLoadData.argtypes = [ctypes.POINTER(ctypes.c_void_p), ctypes.c_void_p]
    cuda.cuModuleLoadData.restype = ctypes.c_int

    cuda.cuModuleUnload.argtypes = [ctypes.c_void_p]
    cuda.cuModuleUnload.restype = ctypes.c_int

    cuda.cuModuleGetFunction.argtypes = [
        ctypes.POINTER(ctypes.c_void_p),
        ctypes.c_void_p,
        ctypes.c_char_p,
    ]
    cuda.cuModuleGetFunction.restype = ctypes.c_int

    cuda.cuLaunchKernel.argtypes = [
        ctypes.c_void_p,
        ctypes.c_uint,
        ctypes.c_uint,
        ctypes.c_uint,
        ctypes.c_uint,
        ctypes.c_uint,
        ctypes.c_uint,
        ctypes.c_uint,
        ctypes.c_void_p,
        ctypes.POINTER(ctypes.c_void_p),
        ctypes.POINTER(ctypes.c_void_p),
    ]
    cuda.cuLaunchKernel.restype = ctypes.c_int

    cuda.cuMemAlloc_v2.argtypes = [ctypes.POINTER(ctypes.c_uint64), ctypes.c_size_t]
    cuda.cuMemAlloc_v2.restype = ctypes.c_int

    cuda.cuMemFree_v2.argtypes = [ctypes.c_uint64]
    cuda.cuMemFree_v2.restype = ctypes.c_int

    cuda.cuFuncGetAttribute.argtypes = [ctypes.POINTER(ctypes.c_int), ctypes.c_int, ctypes.c_void_p]
    cuda.cuFuncGetAttribute.restype = ctypes.c_int

    cuda.cuFuncSetAttribute.argtypes = [ctypes.c_void_p, ctypes.c_int, ctypes.c_int]
    cuda.cuFuncSetAttribute.restype = ctypes.c_int

    cuda._kdsl_multigpu_torch_bound = True


def _require_torch() -> Any:
    if torch is None:
        raise RuntimeError("multigpu_torch requires PyTorch with CUDA support")
    if not torch.cuda.is_available():
        raise RuntimeError("multigpu_torch requires CUDA-capable GPUs")
    return torch


def _alloc_aligned_i32_tensor(
    num_i32: int,
    device: str,
    alignment: int = SIGNAL_ALIGNMENT,
) -> tuple[Any, Any]:
    """Allocate a zero-initialized contiguous int32 tensor aligned to ``alignment`` bytes."""
    th = _require_torch()
    if alignment <= 0 or alignment % 4 != 0:
        raise ValueError(f"alignment must be a positive multiple of 4, got {alignment}")
    if num_i32 <= 0:
        raise ValueError(f"num_i32 must be positive, got {num_i32}")
    pad_words = alignment // 4
    backing = th.zeros(num_i32 + pad_words, dtype=th.int32, device=device)
    base_ptr = backing.data_ptr()
    offset_bytes = (alignment - (base_ptr % alignment)) % alignment
    offset_words = offset_bytes // 4
    view = backing[offset_words : offset_words + num_i32]
    if view.data_ptr() % alignment != 0:
        raise RuntimeError(
            f"Failed to align tensor on {device} to {alignment} bytes (ptr=0x{view.data_ptr():x})"
        )
    return view, backing


def _ptr_to_signed_i64(ptr: int) -> int:
    return ctypes.c_int64(int(ptr)).value


def _pack_kernel_arg(abi_type: str, value: Any) -> Any:
    """Convert a ``(abi_type, value)`` pair into a properly sized ctypes scalar."""
    if abi_type == "pointer":
        return ctypes.c_uint64(int(value))
    if abi_type in ("i32", "u32"):
        iv = int(value)
        if iv >= (1 << 31):
            return ctypes.c_uint32(iv)
        return ctypes.c_int32(iv)
    if abi_type in ("i64", "index64", "u64"):
        iv = int(value)
        if iv >= (1 << 63):
            return ctypes.c_uint64(iv)
        return ctypes.c_int64(iv)
    if abi_type == "f32":
        return ctypes.c_float(float(value))
    if abi_type == "f64":
        return ctypes.c_double(float(value))
    if abi_type in ("i16", "u16"):
        return ctypes.c_uint16(int(value))
    if abi_type in ("i8", "u8", "i1"):
        return ctypes.c_uint8(int(value))
    raise ValueError(f"Unsupported kernel argument ABI type: {abi_type!r}")


def _resolve_stream_ptr(stream: Any) -> ctypes.c_void_p:
    if stream is None:
        return ctypes.c_void_p(0)
    if isinstance(stream, ctypes.c_void_p):
        return stream
    if hasattr(stream, "cuda_stream"):
        return ctypes.c_void_p(int(stream.cuda_stream))
    return ctypes.c_void_p(int(stream))


class MultiGpuLoadedKernel:
    """Per-device loaded ``(CUmodule, CUfunction)`` handles for one certified cubin."""

    def __init__(
        self,
        cuda: Any,
        device_ids: tuple[int, ...],
        cubin_path: Path,
        entry_point: str,
        cubin_sha256: str,
        modules: dict[int, ctypes.c_void_p],
        functions: dict[int, ctypes.c_void_p],
        configured_dynamic_smem: int = 0,
    ) -> None:
        self._cuda = cuda
        self.device_ids = device_ids
        self.cubin_path = cubin_path
        self.entry_point = entry_point
        self.cubin_sha256 = cubin_sha256
        self.modules = modules
        self.functions = functions
        self._configured_dynamic_smem = configured_dynamic_smem
        self.unloaded = False

    def function_for(self, device_id: int) -> ctypes.c_void_p:
        if self.unloaded:
            raise RuntimeError(f"Kernel {self.entry_point!r} has already been unloaded")
        return self.functions[device_id]

    def ensure_dynamic_smem(self, requested_bytes: int) -> None:
        if requested_bytes <= self._configured_dynamic_smem:
            return
        th = _require_torch()
        for dev in self.device_ids:
            th.cuda.set_device(dev)
            fn = self.function_for(dev)
            maximum = ctypes.c_int()
            static = ctypes.c_int()
            _check_cuda(
                self._cuda.cuDeviceGetAttribute(
                    ctypes.byref(maximum),
                    CU_DEVICE_ATTRIBUTE_MAX_SHARED_MEMORY_PER_BLOCK_OPTIN,
                    int(dev),
                ),
                f"cuDeviceGetAttribute(MAX_SHARED_MEMORY_PER_BLOCK_OPTIN, dev={dev})",
            )
            _check_cuda(
                self._cuda.cuFuncGetAttribute(
                    ctypes.byref(static),
                    CU_FUNC_ATTRIBUTE_SHARED_SIZE_BYTES,
                    fn,
                ),
                f"cuFuncGetAttribute(SHARED_SIZE_BYTES, dev={dev})",
            )
            if requested_bytes > maximum.value - static.value:
                raise MultiGpuPlanRejected(
                    f"multigpu_torch: device {dev} dynamic_smem_bytes={requested_bytes} "
                    f"exceeds opt-in limit {maximum.value - static.value}"
                )
            _check_cuda(
                self._cuda.cuFuncSetAttribute(
                    fn,
                    CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES,
                    int(requested_bytes),
                ),
                f"cuFuncSetAttribute(MAX_DYNAMIC_SHARED_SIZE_BYTES, dev={dev})",
            )
        self._configured_dynamic_smem = int(requested_bytes)

    def unload(self) -> None:
        """Unload every per-device CUmodule cleanly (idempotent)."""
        if self.unloaded:
            return
        th = _require_torch()
        errors: list[str] = []
        for dev in self.device_ids:
            mod = self.modules.get(dev)
            if mod and mod.value:
                th.cuda.set_device(dev)
                res = self._cuda.cuModuleUnload(mod)
                if res != CUDA_SUCCESS:
                    errors.append(f"dev={dev}: code {res}")
                self.modules[dev] = ctypes.c_void_p(0)
        self.unloaded = True
        if errors:
            raise RuntimeError("multigpu_torch: cuModuleUnload failed: " + ", ".join(errors))


@dataclass
class MultiGpuWorkspace:
    """Symmetric per-GPU PyTorch workspace validated under ``MultiGpuLaunchContract``."""

    device_ids: tuple[int, ...]
    buf_bytes: int
    num_signal_channels: int
    max_ep_per_launch: int
    signal_stride_bytes: int
    signal_bytes: int
    cooperative: bool
    payload_bufs: list[Any]
    signal_bufs: list[Any]
    grid_counters: list[Any]
    peer_buf_ptrs_dev: dict[int, Any]
    sig_buf_ptrs_dev: dict[int, Any]
    contract: MultiGpuLaunchContract
    epoch_manager: SignalEpochManager
    validation_report: dict[str, Any]
    _signal_backings: list[Any]
    _counter_backings: list[Any]
    closed: bool = False

    def close(self) -> None:
        """Mark this workspace closed so subsequent launches are rejected."""
        self.closed = True

    @property
    def world_size(self) -> int:
        return len(self.device_ids)

    @property
    def payload_ptrs(self) -> tuple[int, ...]:
        return tuple(int(t.data_ptr()) for t in self.payload_bufs)

    @property
    def signal_ptrs(self) -> tuple[int, ...]:
        return tuple(int(t.data_ptr()) for t in self.signal_bufs)

    @property
    def grid_counter_ptrs(self) -> tuple[int, ...]:
        return tuple(int(t.data_ptr()) for t in self.grid_counters)

    @property
    def peer_buf_table_ptrs(self) -> tuple[int, ...]:
        return tuple(int(self.peer_buf_ptrs_dev[d].data_ptr()) for d in self.device_ids)

    @property
    def sig_buf_table_ptrs(self) -> tuple[int, ...]:
        return tuple(int(self.sig_buf_ptrs_dev[d].data_ptr()) for d in self.device_ids)

    def prepare_epoch(self) -> tuple[int, int]:
        """Validate anti-ABA bounds and return ``(launch_gen, epoch_base)``."""
        return self.epoch_manager.prepare_launch()

    def commit_epoch(self) -> int:
        """Advance ``launch_gen`` after enqueuing a launch (zero host sync)."""
        return self.epoch_manager.commit_launch()

    def reset_epochs(
        self,
        context: MultiGpuTorchContext,
        streams: Sequence[Any] | None = None,
    ) -> None:
        """All-rank host sync + signal-buffer zero + epoch-space reset."""
        stream_ptrs = context._resolve_streams(streams)
        ctxs = [context.primary_contexts[d] for d in self.device_ids]
        self.epoch_manager.reset_after_all_rank_sync(
            context.cuda,
            streams=stream_ptrs,
            signal_bases=self.signal_ptrs,
            signal_bytes=self.signal_bytes,
            contexts=ctxs,
        )


class MultiGpuTorchContext:
    """Multi-GPU PyTorch + CUDA Driver execution context over NVLink P2P."""

    def __init__(
        self,
        device_ids: Sequence[int] = (0, 1),
        *,
        require_native_atomics: bool = True,
        require_multicast: bool = False,
        enable_p2p: bool = True,
    ) -> None:
        th = _require_torch()
        ids = tuple(int(d) for d in device_ids)
        if not ids:
            raise MultiGpuPlanRejected("multigpu_torch: device_ids must be non-empty")
        if len(set(ids)) != len(ids):
            raise MultiGpuPlanRejected(f"multigpu_torch: duplicate device IDs in {ids}")
        available = th.cuda.device_count()
        if any(d < 0 or d >= available for d in ids):
            raise MultiGpuPlanRejected(
                f"multigpu_torch: device_ids {ids} out of range for {available} visible GPUs"
            )

        self.device_ids = ids
        self.require_native_atomics = bool(require_native_atomics)
        self.require_multicast = bool(require_multicast)
        self.cuda = load_cuda_driver()
        _bind_torch_driver(self.cuda)

        # Initialize each GPU's PyTorch primary CUDA context first and record its CUcontext.
        self.primary_contexts: dict[int, ctypes.c_void_p] = {}
        for dev in self.device_ids:
            th.cuda.set_device(dev)
            _ = th.empty(1, device=f"cuda:{dev}")
            ctx = ctypes.c_void_p()
            _check_cuda(self.cuda.cuCtxGetCurrent(ctypes.byref(ctx)), f"cuCtxGetCurrent(dev={dev})")
            if not ctx.value:
                raise RuntimeError(f"multigpu_torch: PyTorch primary context on GPU {dev} is null")
            self.primary_contexts[dev] = ctx
            # Confirm PyTorch exposes a valid stream handle on this device.
            _ = int(th.cuda.current_stream(dev).cuda_stream)

        # Validate NVLink / P2P topology via runtime/launch/multigpu.py.
        self.topology = check_p2p_topology(
            self.cuda,
            self.device_ids,
            require_native_atomics=self.require_native_atomics,
            require_multicast=self.require_multicast,
        )

        # Enable bidirectional P2P access across all distinct device pairs.
        if enable_p2p and len(self.device_ids) > 1:
            for src in self.device_ids:
                th.cuda.set_device(src)
                for dst in self.device_ids:
                    if src == dst:
                        continue
                    res = self.cuda.cuCtxEnablePeerAccess(self.primary_contexts[dst], 0)
                    if res not in (CUDA_SUCCESS, CUDA_ERROR_PEER_ACCESS_ALREADY_ENABLED):
                        _check_cuda(res, f"cuCtxEnablePeerAccess({src} -> {dst})")

        self._kernel_cache: dict[tuple[Path, str, int, int], MultiGpuLoadedKernel] = {}
        self._coop_capacity_checked: set[tuple[str, str, tuple[int, int, int], tuple[int, int, int], int]] = set()
        self._internal_grid_counters: list[Any] | None = None
        self._internal_counter_backings: list[Any] = []

    @property
    def world_size(self) -> int:
        return len(self.device_ids)

    def __enter__(self) -> MultiGpuTorchContext:
        return self

    def __exit__(self, *exc: Any) -> bool:
        self.close()
        return False

    def close(self) -> None:
        """Unload all cached cubins held by this context."""
        for kernel in list(self._kernel_cache.values()):
            if not kernel.unloaded:
                kernel.unload()
        self._kernel_cache.clear()

    def _resolve_streams(self, streams: Sequence[Any] | None) -> list[ctypes.c_void_p]:
        th = _require_torch()
        if streams is None:
            return [
                ctypes.c_void_p(int(th.cuda.current_stream(dev).cuda_stream))
                for dev in self.device_ids
            ]
        if len(streams) != len(self.device_ids):
            raise ValueError(
                f"Expected {len(self.device_ids)} streams for devices {self.device_ids}, got {len(streams)}"
            )
        return [_resolve_stream_ptr(s) for s in streams]

    def _ensure_internal_grid_counters(self) -> tuple[int, ...]:
        if self._internal_grid_counters is None:
            counters: list[Any] = []
            backings: list[Any] = []
            for dev in self.device_ids:
                view, backing = _alloc_aligned_i32_tensor(
                    COUNTER_BYTES // 4, f"cuda:{dev}", alignment=COUNTER_ALIGNMENT
                )
                counters.append(view)
                backings.append(backing)
            self._internal_grid_counters = counters
            self._internal_counter_backings = backings
        return tuple(int(c.data_ptr()) for c in self._internal_grid_counters)

    def load_cubin(
        self,
        cubin_path: Path,
        entry_point: str,
        *,
        expected_sha256: str | None = None,
        dynamic_smem_bytes: int = 0,
    ) -> MultiGpuLoadedKernel:
        """Load a certified cubin onto every device in ``self.device_ids``."""
        th = _require_torch()
        resolved = Path(cubin_path).expanduser().resolve()
        st = resolved.stat()
        cache_key = (resolved, entry_point, st.st_mtime_ns, st.st_size)
        cached = self._kernel_cache.get(cache_key)
        if cached is not None and not cached.unloaded:
            if expected_sha256 is not None and cached.cubin_sha256 != expected_sha256:
                raise ValueError(
                    f"Cached cubin SHA256 mismatch: expected {expected_sha256}, got {cached.cubin_sha256}"
                )
            if dynamic_smem_bytes > 0:
                cached.ensure_dynamic_smem(dynamic_smem_bytes)
            return cached

        cubin_bytes = resolved.read_bytes()
        digest = hashlib.sha256(cubin_bytes).hexdigest()
        if expected_sha256 is not None and digest != expected_sha256:
            raise ValueError(
                f"Cubin SHA256 mismatch for {resolved}: expected {expected_sha256}, got {digest}"
            )

        raw_buf = ctypes.create_string_buffer(cubin_bytes, len(cubin_bytes))
        raw_ptr = ctypes.cast(raw_buf, ctypes.c_void_p)
        entry_bytes = entry_point.encode("utf-8")

        modules: dict[int, ctypes.c_void_p] = {}
        functions: dict[int, ctypes.c_void_p] = {}
        try:
            for dev in self.device_ids:
                th.cuda.set_device(dev)
                mod = ctypes.c_void_p()
                _check_cuda(
                    self.cuda.cuModuleLoadData(ctypes.byref(mod), raw_ptr),
                    f"cuModuleLoadData(dev={dev}, path={resolved})",
                )
                modules[dev] = mod
                fn = ctypes.c_void_p()
                _check_cuda(
                    self.cuda.cuModuleGetFunction(ctypes.byref(fn), mod, entry_bytes),
                    f"cuModuleGetFunction(dev={dev}, entry={entry_point})",
                )
                functions[dev] = fn
        except Exception:
            for dev, mod in modules.items():
                if mod.value:
                    th.cuda.set_device(dev)
                    self.cuda.cuModuleUnload(mod)
            raise

        loaded = MultiGpuLoadedKernel(
            cuda=self.cuda,
            device_ids=self.device_ids,
            cubin_path=resolved,
            entry_point=entry_point,
            cubin_sha256=digest,
            modules=modules,
            functions=functions,
        )
        if dynamic_smem_bytes > 0:
            loaded.ensure_dynamic_smem(dynamic_smem_bytes)
        self._kernel_cache[cache_key] = loaded
        return loaded

    def allocate_workspace(
        self,
        buf_bytes: int,
        num_signal_channels: int,
        max_ep_per_launch: int,
        *,
        cooperative: bool = True,
        signal_stride_bytes: int = SIGNAL_ALIGNMENT,
        buf_slots: int | None = None,
        require_native_atomics: bool | None = None,
        require_multicast: bool | None = None,
    ) -> MultiGpuWorkspace:
        """Allocate and validate symmetric PyTorch buffers, aligned signals, and pointer tables."""
        th = _require_torch()
        if buf_bytes <= 0:
            raise MultiGpuPlanRejected(f"multigpu_torch: buf_bytes must be > 0, got {buf_bytes}")
        if num_signal_channels < 1:
            raise MultiGpuPlanRejected(
                f"multigpu_torch: num_signal_channels must be >= 1, got {num_signal_channels}"
            )
        if max_ep_per_launch < 1:
            raise MultiGpuPlanRejected(
                f"multigpu_torch: max_ep_per_launch must be >= 1, got {max_ep_per_launch}"
            )
        if signal_stride_bytes < SIGNAL_ALIGNMENT or signal_stride_bytes % SIGNAL_ALIGNMENT != 0:
            raise MultiGpuPlanRejected(
                f"multigpu_torch: signal_stride_bytes={signal_stride_bytes} must be a positive "
                f"multiple of {SIGNAL_ALIGNMENT}"
            )

        signal_bytes = num_signal_channels * signal_stride_bytes
        signal_i32_count = signal_bytes // 4

        payload_bufs: list[Any] = []
        signal_bufs: list[Any] = []
        signal_backings: list[Any] = []
        grid_counters: list[Any] = []
        counter_backings: list[Any] = []

        for dev in self.device_ids:
            device_str = f"cuda:{dev}"
            th.cuda.set_device(dev)
            payload_bufs.append(th.empty(buf_bytes, dtype=th.uint8, device=device_str))

            sig_view, sig_backing = _alloc_aligned_i32_tensor(
                signal_i32_count, device_str, alignment=SIGNAL_ALIGNMENT
            )
            signal_bufs.append(sig_view)
            signal_backings.append(sig_backing)

            cnt_view, cnt_backing = _alloc_aligned_i32_tensor(
                COUNTER_BYTES // 4, device_str, alignment=COUNTER_ALIGNMENT
            )
            grid_counters.append(cnt_view)
            counter_backings.append(cnt_backing)

        payload_ptrs_i64 = [_ptr_to_signed_i64(t.data_ptr()) for t in payload_bufs]
        signal_ptrs_i64 = [_ptr_to_signed_i64(t.data_ptr()) for t in signal_bufs]

        peer_buf_ptrs_dev: dict[int, Any] = {}
        sig_buf_ptrs_dev: dict[int, Any] = {}
        for dev in self.device_ids:
            device_str = f"cuda:{dev}"
            th.cuda.set_device(dev)
            peer_buf_ptrs_dev[dev] = th.tensor(payload_ptrs_i64, dtype=th.int64, device=device_str)
            sig_buf_ptrs_dev[dev] = th.tensor(signal_ptrs_i64, dtype=th.int64, device=device_str)

        contract = MultiGpuLaunchContract(
            world_size=len(self.device_ids),
            buf_slots=buf_slots if buf_slots is not None else max(1, buf_bytes // 4),
            num_channels=num_signal_channels,
            signal_bases=tuple(int(t.data_ptr()) for t in signal_bufs),
            payload_bases=tuple(int(t.data_ptr()) for t in payload_bufs),
            payload_bytes=buf_bytes,
            device_ids=self.device_ids,
            payload_extents=tuple(buf_bytes for _ in self.device_ids),
            signal_stride_bytes=signal_stride_bytes,
            signal_bytes=signal_bytes,
            launch_gen=0,
            max_ep_per_launch=max_ep_per_launch,
            require_native_atomics=(
                self.require_native_atomics
                if require_native_atomics is None
                else bool(require_native_atomics)
            ),
            require_multicast=(
                self.require_multicast
                if require_multicast is None
                else bool(require_multicast)
            ),
        )
        validation_report = contract.validate(cuda=self.cuda)
        epoch_manager = SignalEpochManager(
            world_size=len(self.device_ids),
            num_channels=num_signal_channels,
            max_ep_per_launch=max_ep_per_launch,
        )

        return MultiGpuWorkspace(
            device_ids=self.device_ids,
            buf_bytes=buf_bytes,
            num_signal_channels=num_signal_channels,
            max_ep_per_launch=max_ep_per_launch,
            signal_stride_bytes=signal_stride_bytes,
            signal_bytes=signal_bytes,
            cooperative=bool(cooperative),
            payload_bufs=payload_bufs,
            signal_bufs=signal_bufs,
            grid_counters=grid_counters,
            peer_buf_ptrs_dev=peer_buf_ptrs_dev,
            sig_buf_ptrs_dev=sig_buf_ptrs_dev,
            contract=contract,
            epoch_manager=epoch_manager,
            validation_report=validation_report,
            _signal_backings=signal_backings,
            _counter_backings=counter_backings,
        )

    def synchronize(
        self,
        streams: Sequence[Any] | None = None,
        *,
        watchdog_seconds: float = 30.0,
        watchdog_label: str = "multigpu-torch-sync",
    ) -> None:
        """Synchronize all participating rank streams under ``LaunchWatchdog`` protection."""
        th = _require_torch()
        stream_ptrs = self._resolve_streams(streams)
        with LaunchWatchdog(watchdog_label, seconds=watchdog_seconds):
            for rank, dev in enumerate(self.device_ids):
                th.cuda.set_device(dev)
                _check_cuda(
                    self.cuda.cuStreamSynchronize(stream_ptrs[rank]),
                    f"cuStreamSynchronize(rank={rank}, dev={dev})",
                )

    def launch_kernel(
        self,
        loaded: MultiGpuLoadedKernel,
        binding: dict[str, Any],
        kernel_args_per_rank: list[list[tuple[str, Any]]],
        *,
        streams: list[int] | None = None,
        workspace: MultiGpuWorkspace | None = None,
        synchronize: bool = False,
        watchdog_seconds: float = 30.0,
        watchdog_label: str = "multigpu-torch-launch",
    ) -> None:
        """Validate co-residency (when required) and launch across all ``W`` GPUs."""
        th = _require_torch()
        if loaded.unloaded:
            raise RuntimeError("Cannot launch unloaded MultiGpuLoadedKernel")
        if workspace is not None and getattr(workspace, "closed", False):
            raise RuntimeError("Cannot launch on closed MultiGpuWorkspace")
        w = len(self.device_ids)
        if len(kernel_args_per_rank) != w:
            raise ValueError(
                f"Expected kernel_args_per_rank of length {w}, got {len(kernel_args_per_rank)}"
            )
        if loaded.device_ids != self.device_ids:
            raise ValueError(
                f"Loaded kernel devices {loaded.device_ids} differ from context devices {self.device_ids}"
            )

        grid_dim = tuple(int(v) for v in binding["grid_dim"])
        block_dim = tuple(int(v) for v in binding["block_dim"])
        if len(grid_dim) != 3 or len(block_dim) != 3:
            raise ValueError("binding grid_dim and block_dim must each have 3 elements")
        dynamic_smem = int(binding.get("dynamic_smem_bytes", 0))
        uses_grid_barrier = bool(binding.get("cooperative", False))
        needs_coresidency = bool(binding.get("requires_coresidency", uses_grid_barrier))

        orig_dev = th.cuda.current_device()
        has_saved_ctx, saved_ctx = _save_current_context(self.cuda)
        try:
            if dynamic_smem > 0:
                loaded.ensure_dynamic_smem(dynamic_smem)

            stream_ptrs = self._resolve_streams(streams)

            # Enforce per-device cooperative capacity on ALL ranks before enqueuing ANY rank.
            # Cached per immutable (cubin_sha256, entry_point, grid_dim, block_dim, dynamic_smem)
            # so back-to-back launches avoid redundant driver occupancy queries.
            if needs_coresidency:
                cap_key = (loaded.cubin_sha256, loaded.entry_point, grid_dim, block_dim, dynamic_smem)
                if cap_key not in self._coop_capacity_checked:
                    for dev in self.device_ids:
                        th.cuda.set_device(dev)
                        check_per_device_cooperative_capacity(
                            self.cuda,
                            dev,
                            loaded.function_for(dev),
                            binding,
                            context=self.primary_contexts[dev],
                        )
                    self._coop_capacity_checked.add(cap_key)

            # Pack per-rank arguments and identify per-rank cooperative grid-barrier counters.
            declared_abi = binding.get("argument_abi")
            packed_scalars: list[list[Any]] = []
            packed_arrays: list[Any] = []
            counter_ptrs: list[int | None] = []

            for rank in range(w):
                rank_args = list(kernel_args_per_rank[rank])
                counter_ptr: int | None = None

                if uses_grid_barrier:
                    if isinstance(declared_abi, list):
                        expected_public = len(declared_abi)
                        if len(rank_args) == expected_public + 1:
                            counter_ptr = int(rank_args[-1][1])
                        elif len(rank_args) == expected_public:
                            if workspace is not None:
                                counter_ptr = workspace.grid_counter_ptrs[rank]
                            else:
                                counter_ptr = self._ensure_internal_grid_counters()[rank]
                            rank_args.append(("pointer", counter_ptr))
                        else:
                            raise ValueError(
                                f"Rank {rank} cooperative kernel expects {expected_public} "
                                f"(or {expected_public + 1} with kgrid_counter) args, got {len(rank_args)}"
                            )
                    else:
                        if workspace is not None:
                            counter_ptr = workspace.grid_counter_ptrs[rank]
                        elif rank_args and rank_args[-1][0] == "pointer":
                            counter_ptr = int(rank_args[-1][1])
                elif isinstance(declared_abi, list) and len(rank_args) != len(declared_abi):
                    raise ValueError(
                        f"Rank {rank} kernel expects {len(declared_abi)} args, got {len(rank_args)}"
                    )

                c_vals = [_pack_kernel_arg(abi_type, val) for abi_type, val in rank_args]
                arr = (ctypes.c_void_p * len(c_vals))(*(ctypes.addressof(v) for v in c_vals))
                packed_scalars.append(c_vals)
                packed_arrays.append(arr)
                counter_ptrs.append(counter_ptr)

            def _enqueue_all() -> None:
                enqueued_ranks = 0
                for rank, dev in enumerate(self.device_ids):
                    try:
                        th.cuda.set_device(dev)
                        fn = loaded.function_for(dev)
                        stream_ptr = stream_ptrs[rank]
                        params = packed_arrays[rank]

                        if uses_grid_barrier:
                            cnt_ptr = counter_ptrs[rank]
                            if cnt_ptr is not None:
                                _check_cuda(
                                    self.cuda.cuMemsetD32Async(
                                        int(cnt_ptr), 0, 1, stream_ptr
                                    ),
                                    f"cuMemsetD32Async(kgrid_counter, rank={rank}, dev={dev})",
                                )

                        if needs_coresidency:
                            res = self.cuda.cuLaunchCooperativeKernel(
                                fn,
                                grid_dim[0],
                                grid_dim[1],
                                grid_dim[2],
                                block_dim[0],
                                block_dim[1],
                                block_dim[2],
                                dynamic_smem,
                                stream_ptr,
                                params,
                            )
                            if res == CUDA_ERROR_COOPERATIVE_LAUNCH_TOO_LARGE:
                                raise MultiGpuPlanRejected(
                                    f"multigpu_torch: rank {rank} (device {dev}) refused cooperative launch "
                                    f"(CUDA_ERROR_COOPERATIVE_LAUNCH_TOO_LARGE)"
                                )
                            _check_cuda(res, f"cuLaunchCooperativeKernel(rank={rank}, dev={dev})")
                        else:
                            res = self.cuda.cuLaunchKernel(
                                fn,
                                grid_dim[0],
                                grid_dim[1],
                                grid_dim[2],
                                block_dim[0],
                                block_dim[1],
                                block_dim[2],
                                dynamic_smem,
                                stream_ptr,
                                params,
                                None,
                            )
                            _check_cuda(res, f"cuLaunchKernel(rank={rank}, dev={dev})")
                        enqueued_ranks += 1
                    except Exception:
                        if enqueued_ranks > 0:
                            _LOGGER.error(
                                "Partial multi-GPU launch failure on rank %d (device %d): "
                                "ranks 0..%d were already enqueued on their streams; "
                                "marking SignalEpochManager dirty and advancing epoch to prevent stale epoch reuse.",
                                rank,
                                dev,
                                enqueued_ranks - 1,
                            )
                            if workspace is not None:
                                workspace.epoch_manager._dirty = True  # type: ignore[attr-defined]
                                try:
                                    workspace.commit_epoch()
                                except Exception:
                                    pass
                        raise

            if synchronize:
                with LaunchWatchdog(watchdog_label, seconds=watchdog_seconds):
                    _enqueue_all()
                    for rank, dev in enumerate(self.device_ids):
                        th.cuda.set_device(dev)
                        _check_cuda(
                            self.cuda.cuStreamSynchronize(stream_ptrs[rank]),
                            f"cuStreamSynchronize(rank={rank}, dev={dev})",
                        )
            else:
                _enqueue_all()
        finally:
            th.cuda.set_device(orig_dev)
            _restore_current_context(self.cuda, has_saved_ctx, saved_ctx)

    def prepare_launch(
        self,
        loaded: MultiGpuLoadedKernel,
        binding: dict[str, Any],
        kernel_args_per_rank: list[list[tuple[str, Any]]],
        *,
        streams: list[int] | None = None,
        workspace: MultiGpuWorkspace | None = None,
        epoch_arg_index: int | None = None,
    ) -> PreparedMultiGpuLaunch:
        """Validate co-residency and pre-pack a reusable ``PreparedMultiGpuLaunch``."""
        th = _require_torch()
        if loaded.unloaded:
            raise RuntimeError("Cannot launch unloaded MultiGpuLoadedKernel")
        if workspace is not None and getattr(workspace, "closed", False):
            raise RuntimeError("Cannot launch on closed MultiGpuWorkspace")
        w = len(self.device_ids)
        if len(kernel_args_per_rank) != w:
            raise ValueError(
                f"Expected kernel_args_per_rank of length {w}, got {len(kernel_args_per_rank)}"
            )
        if loaded.device_ids != self.device_ids:
            raise ValueError(
                f"Loaded kernel devices {loaded.device_ids} differ from context devices {self.device_ids}"
            )
        grid_dim = tuple(int(v) for v in binding["grid_dim"])
        block_dim = tuple(int(v) for v in binding["block_dim"])
        if len(grid_dim) != 3 or len(block_dim) != 3:
            raise ValueError("binding grid_dim and block_dim must each have 3 elements")
        dynamic_smem = int(binding.get("dynamic_smem_bytes", 0))
        uses_grid_barrier = bool(binding.get("cooperative", False))
        needs_coresidency = bool(binding.get("requires_coresidency", uses_grid_barrier))

        orig_dev = th.cuda.current_device()
        has_saved_ctx, saved_ctx = _save_current_context(self.cuda)
        try:
            if dynamic_smem > 0:
                loaded.ensure_dynamic_smem(dynamic_smem)
            stream_ptrs = self._resolve_streams(streams)

            if needs_coresidency:
                cap_key = (loaded.cubin_sha256, loaded.entry_point, grid_dim, block_dim, dynamic_smem)
                if cap_key not in self._coop_capacity_checked:
                    for dev in self.device_ids:
                        th.cuda.set_device(dev)
                        check_per_device_cooperative_capacity(
                            self.cuda,
                            dev,
                            loaded.function_for(dev),
                            binding,
                            context=self.primary_contexts[dev],
                        )
                    self._coop_capacity_checked.add(cap_key)
        finally:
            th.cuda.set_device(orig_dev)
            _restore_current_context(self.cuda, has_saved_ctx, saved_ctx)

        declared_abi = binding.get("argument_abi")
        packed_scalars: list[list[Any]] = []
        packed_arrays: list[Any] = []
        counter_ptrs: list[int | None] = []
        for rank in range(w):
            rank_args = list(kernel_args_per_rank[rank])
            counter_ptr: int | None = None
            if uses_grid_barrier:
                if isinstance(declared_abi, list):
                    expected_public = len(declared_abi)
                    if len(rank_args) == expected_public + 1:
                        counter_ptr = int(rank_args[-1][1])
                    elif len(rank_args) == expected_public:
                        counter_ptr = (
                            workspace.grid_counter_ptrs[rank]
                            if workspace is not None
                            else self._ensure_internal_grid_counters()[rank]
                        )
                        rank_args.append(("pointer", counter_ptr))
                    else:
                        raise ValueError(
                            f"Rank {rank} cooperative kernel expects {expected_public} "
                            f"(or {expected_public + 1} with kgrid_counter) args, got {len(rank_args)}"
                        )
                else:
                    if workspace is not None:
                        counter_ptr = workspace.grid_counter_ptrs[rank]
                    elif rank_args and rank_args[-1][0] == "pointer":
                        counter_ptr = int(rank_args[-1][1])
            elif isinstance(declared_abi, list) and len(rank_args) != len(declared_abi):
                raise ValueError(
                    f"Rank {rank} kernel expects {len(declared_abi)} args, got {len(rank_args)}"
                )
            c_vals = [_pack_kernel_arg(abi_type, val) for abi_type, val in rank_args]
            arr = (ctypes.c_void_p * len(c_vals))(*(ctypes.addressof(v) for v in c_vals))
            packed_scalars.append(c_vals)
            packed_arrays.append(arr)
            counter_ptrs.append(counter_ptr)

        return PreparedMultiGpuLaunch(
            context=self,
            loaded=loaded,
            binding=binding,
            packed_scalars=packed_scalars,
            packed_arrays=packed_arrays,
            stream_ptrs=stream_ptrs,
            counter_ptrs=counter_ptrs,
            workspace=workspace,
            epoch_arg_index=epoch_arg_index,
        )


class PreparedMultiGpuLaunch:
    """Pre-packed, co-residency-verified multi-GPU launch handle for low-overhead launches.

    Constructed via ``MultiGpuTorchContext.prepare_launch``. Pre-allocates the
    per-rank ctypes argument arrays and driver handles so repeated launches
    avoid Python/PyTorch per-iteration marshalling overhead while strictly
    preserving ``SignalEpochManager`` anti-ABA epoch advancement and cooperative
    grid-barrier counter zeroing.
    """

    def __init__(
        self,
        context: MultiGpuTorchContext,
        loaded: MultiGpuLoadedKernel,
        binding: dict[str, Any],
        packed_scalars: list[list[Any]],
        packed_arrays: list[Any],
        stream_ptrs: list[ctypes.c_void_p],
        counter_ptrs: list[int | None],
        *,
        workspace: MultiGpuWorkspace | None = None,
        epoch_arg_index: int | None = None,
    ) -> None:
        self._context = context
        self._loaded = loaded
        self._cuda = context.cuda
        self._device_ids = context.device_ids
        self._ctxs = [context.primary_contexts[d] for d in context.device_ids]
        self._fns = [loaded.function_for(d) for d in context.device_ids]
        self._packed_scalars = packed_scalars
        self._packed_arrays = packed_arrays
        self._stream_ptrs = stream_ptrs
        self._counter_ptrs = counter_ptrs
        self._workspace = workspace
        self._epoch_arg_index = epoch_arg_index
        self._uses_grid_barrier = bool(binding.get("cooperative", False))
        self._needs_coresidency = bool(
            binding.get("requires_coresidency", self._uses_grid_barrier)
        )
        self._is_coop = self._uses_grid_barrier
        self._grid_dim = tuple(int(v) for v in binding["grid_dim"])
        self._block_dim = tuple(int(v) for v in binding["block_dim"])
        self._dynamic_smem = int(binding.get("dynamic_smem_bytes", 0))
        self._epoch_scalars = (
            [scalars[epoch_arg_index] for scalars in packed_scalars]
            if epoch_arg_index is not None
            else None
        )

    def launch(self, epoch_base: int | None = None) -> int | None:
        """Enqueue the pre-packed launch across all ``W`` GPUs.

        If ``workspace`` and ``epoch_arg_index`` were supplied and ``epoch_base``
        is ``None``, automatically advances ``SignalEpochManager`` via
        ``prepare_epoch()`` / ``commit_epoch()``.
        """
        if self._loaded.unloaded:
            raise RuntimeError("Cannot launch unloaded MultiGpuLoadedKernel")
        if self._workspace is not None and getattr(self._workspace, "closed", False):
            raise RuntimeError("Cannot launch on closed MultiGpuWorkspace")

        managed_epoch = False
        if epoch_base is None and self._workspace is not None and self._epoch_scalars is not None:
            _, epoch_base = self._workspace.prepare_epoch()
            managed_epoch = True
        if epoch_base is not None and self._epoch_scalars is not None:
            ev = int(epoch_base)
            for scalar in self._epoch_scalars:
                scalar.value = ev

        cuda = self._cuda
        gx, gy, gz = self._grid_dim
        bx, by, bz = self._block_dim
        smem = self._dynamic_smem
        ctxs = self._ctxs
        fns = self._fns
        streams = self._stream_ptrs
        arrs = self._packed_arrays
        cnts = self._counter_ptrs

        has_saved_ctx, saved_ctx = _save_current_context(cuda)
        enqueued_ranks = 0
        try:
            for rank in range(len(ctxs)):
                try:
                    res = cuda.cuCtxSetCurrent(ctxs[rank])
                    if res != CUDA_SUCCESS:
                        _check_cuda(res, f"cuCtxSetCurrent(rank={rank})")
                    if self._uses_grid_barrier:
                        cnt = cnts[rank]
                        if cnt is not None:
                            res = cuda.cuMemsetD32Async(cnt, 0, 1, streams[rank])
                            if res != CUDA_SUCCESS:
                                _check_cuda(res, f"cuMemsetD32Async(rank={rank})")
                    if self._needs_coresidency:
                        res = cuda.cuLaunchCooperativeKernel(
                            fns[rank], gx, gy, gz, bx, by, bz, smem, streams[rank], arrs[rank]
                        )
                        if res != CUDA_SUCCESS:
                            if res == CUDA_ERROR_COOPERATIVE_LAUNCH_TOO_LARGE:
                                raise MultiGpuPlanRejected(
                                    f"multigpu_torch: rank {rank} refused cooperative launch "
                                    f"(CUDA_ERROR_COOPERATIVE_LAUNCH_TOO_LARGE)"
                                )
                            _check_cuda(res, f"cuLaunchCooperativeKernel(rank={rank})")
                    else:
                        res = cuda.cuLaunchKernel(
                            fns[rank], gx, gy, gz, bx, by, bz, smem, streams[rank], arrs[rank], None
                        )
                        if res != CUDA_SUCCESS:
                            _check_cuda(res, f"cuLaunchKernel(rank={rank})")
                    enqueued_ranks += 1
                except Exception:
                    if enqueued_ranks > 0:
                        _LOGGER.error(
                            "Partial PreparedMultiGpuLaunch failure on rank %d (device %d): "
                            "ranks 0..%d were already enqueued on their streams; "
                            "marking SignalEpochManager dirty and advancing epoch to prevent stale epoch reuse.",
                            rank,
                            self._device_ids[rank],
                            enqueued_ranks - 1,
                        )
                        if self._workspace is not None:
                            self._workspace.epoch_manager._dirty = True  # type: ignore[attr-defined]
                            try:
                                self._workspace.commit_epoch()
                            except Exception:
                                pass
                    raise
        finally:
            _restore_current_context(cuda, has_saved_ctx, saved_ctx)

        if managed_epoch and self._workspace is not None:
            self._workspace.commit_epoch()
        return epoch_base


__all__ = [
    "CUDA_ERROR_PEER_ACCESS_ALREADY_ENABLED",
    "ETA_F32",
    "FTZ_F32",
    "U_F32",
    "MultiGpuLoadedKernel",
    "MultiGpuTorchContext",
    "PreparedMultiGpuLaunch",
    "MultiGpuWorkspace",
    "atomic_f32_envelope",
    "gamma_f32",
    "gemm_collective_error_bound",
    "tree_f32_envelope",
]
