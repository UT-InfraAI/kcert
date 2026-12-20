"""Unified ctypes shim for the CUDA Driver API (``libcuda.so.1``).

Consolidates shared ``libcuda.so.1`` loading, idempotent ``argtypes``/``restype``
binding, CUDA error checking & string formatting, context save/restore guards,
IPC memory handle marshalling, and low-level memory/stream/argument helpers
across ``multigpu.py``, ``multigpu_ipc.py``, and ``multigpu_ibgda.py``.
"""
from __future__ import annotations

from contextlib import contextmanager
import ctypes
from typing import Any, Iterator

# CUDA Driver API constants (cuda.h)
CUDA_SUCCESS = 0
CU_IPC_HANDLE_SIZE = 64
CU_IPC_MEM_LAZY_ENABLE_PEER_ACCESS = 0x1
CU_DEVICE_P2P_ATTRIBUTE_PERFORMANCE_RANK = 1
CU_DEVICE_P2P_ATTRIBUTE_ACCESS_SUPPORTED = 2
CU_DEVICE_P2P_ATTRIBUTE_NATIVE_ATOMIC_SUPPORTED = 3
CU_DEVICE_ATTRIBUTE_MAX_SHARED_MEMORY_PER_BLOCK_OPTIN = 97
CU_DEVICE_ATTRIBUTE_MULTICAST_SUPPORTED = 134
CU_FUNC_ATTRIBUTE_SHARED_SIZE_BYTES = 1
CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES = 8


class CUipcMemHandle(ctypes.Structure):
    """Opaque 64-byte CUDA Driver IPC memory handle (``CUipcMemHandle_st``)."""

    _fields_ = [("reserved", ctypes.c_ubyte * CU_IPC_HANDLE_SIZE)]

    def to_bytes(self) -> bytes:
        """Return the raw 64-byte representation of this IPC handle."""
        return bytes(self.reserved)

    @classmethod
    def from_bytes(cls, raw: bytes | bytearray | memoryview) -> CUipcMemHandle:
        """Construct a ``CUipcMemHandle`` from exactly 64 raw bytes."""
        if not isinstance(raw, (bytes, bytearray, memoryview)):
            raise TypeError(
                f"CUipcMemHandle.from_bytes requires bytes-like input, got {type(raw).__name__}"
            )
        buf = bytes(raw)
        if len(buf) != CU_IPC_HANDLE_SIZE:
            raise ValueError(
                f"CUipcMemHandle requires exactly {CU_IPC_HANDLE_SIZE} bytes, got {len(buf)}"
            )
        return cls.from_buffer_copy(buf)


if ctypes.sizeof(CUipcMemHandle) != CU_IPC_HANDLE_SIZE:  # pragma: no cover - invariant
    raise RuntimeError(
        f"CUipcMemHandle size mismatch: expected {CU_IPC_HANDLE_SIZE}, "
        f"got {ctypes.sizeof(CUipcMemHandle)}"
    )


_c_int = ctypes.c_int
_c_uint = ctypes.c_uint
_c_uint8 = ctypes.c_uint8
_c_uint64 = ctypes.c_uint64
_c_size_t = ctypes.c_size_t
_c_void_p = ctypes.c_void_p
_c_char_p = ctypes.c_char_p
_P_int = ctypes.POINTER(_c_int)
_P_u64 = ctypes.POINTER(_c_uint64)
_P_vp = ctypes.POINTER(_c_void_p)
_P_cp = ctypes.POINTER(_c_char_p)

# Unified CUDA Driver API ctypes signatures.
# NOTE: Never includes deprecated multi-device cooperative launch APIs.
_CUDA_DRIVER_SIGNATURES: tuple[tuple[str, list[Any], Any], ...] = (
    ("cuInit", [_c_uint], _c_int),
    ("cuDeviceGet", [_P_int, _c_int], _c_int),
    ("cuDeviceGetCount", [_P_int], _c_int),
    ("cuDeviceGetAttribute", [_P_int, _c_int, _c_int], _c_int),
    ("cuDeviceCanAccessPeer", [_P_int, _c_int, _c_int], _c_int),
    ("cuDeviceGetP2PAttribute", [_P_int, _c_int, _c_int, _c_int], _c_int),
    ("cuCtxSetCurrent", [_c_void_p], _c_int),
    ("cuCtxGetCurrent", [_P_vp], _c_int),
    ("cuCtxGetDevice", [_P_int], _c_int),
    ("cuCtxPushCurrent_v2", [_c_void_p], _c_int),
    ("cuCtxPopCurrent_v2", [_P_vp], _c_int),
    ("cuCtxEnablePeerAccess", [_c_void_p, _c_uint], _c_int),
    ("cuCtxSynchronize", [], _c_int),
    ("cuOccupancyMaxActiveBlocksPerMultiprocessor", [_P_int, _c_void_p, _c_int, _c_size_t], _c_int),
    ("cuMemAlloc_v2", [_P_u64, _c_size_t], _c_int),
    ("cuMemFree_v2", [_c_uint64], _c_int),
    ("cuMemsetD8Async", [_c_uint64, _c_uint8, _c_size_t, _c_void_p], _c_int),
    ("cuMemsetD32Async", [_c_uint64, _c_uint, _c_size_t, _c_void_p], _c_int),
    ("cuMemcpyDtoDAsync_v2", [_c_uint64, _c_uint64, _c_size_t, _c_void_p], _c_int),
    ("cuMemcpyHtoDAsync_v2", [_c_uint64, _c_void_p, _c_size_t, _c_void_p], _c_int),
    ("cuIpcGetMemHandle", [ctypes.POINTER(CUipcMemHandle), _c_uint64], _c_int),
    ("cuIpcOpenMemHandle_v2", [_P_u64, CUipcMemHandle, _c_uint], _c_int),
    ("cuIpcOpenMemHandle", [_P_u64, CUipcMemHandle, _c_uint], _c_int),
    ("cuIpcCloseMemHandle", [_c_uint64], _c_int),
    ("cuModuleLoadData", [_P_vp, _c_void_p], _c_int),
    ("cuModuleGetFunction", [_P_vp, _c_void_p, _c_char_p], _c_int),
    ("cuModuleUnload", [_c_void_p], _c_int),
    ("cuFuncGetAttribute", [_P_int, _c_int, _c_void_p], _c_int),
    ("cuFuncSetAttribute", [_c_void_p, _c_int, _c_int], _c_int),
    (
        "cuLaunchKernel",
        [_c_void_p, _c_uint, _c_uint, _c_uint, _c_uint, _c_uint, _c_uint, _c_uint, _c_void_p, _P_vp, _P_vp],
        _c_int,
    ),
    (
        "cuLaunchCooperativeKernel",
        [_c_void_p, _c_uint, _c_uint, _c_uint, _c_uint, _c_uint, _c_uint, _c_uint, _c_void_p, _P_vp],
        _c_int,
    ),
    ("cuStreamSynchronize", [_c_void_p], _c_int),
    ("cuEventCreate", [_P_vp, _c_uint], _c_int),
    ("cuEventRecord", [_c_void_p, _c_void_p], _c_int),
    ("cuStreamWaitEvent", [_c_void_p, _c_void_p, _c_uint], _c_int),
    ("cuEventDestroy_v2", [_c_void_p], _c_int),
    ("cuGetErrorName", [_c_int, _P_cp], _c_int),
    ("cuGetErrorString", [_c_int, _P_cp], _c_int),
)


def bind_cuda_driver(cuda: Any) -> Any:
    """Bind all available CUDA Driver API entry points on ``cuda`` (idempotent; mock-safe)."""
    if getattr(cuda, "_kdsl_cuda_driver_bound", False):
        return cuda
    # Respect legacy mock markers so lightweight mock drivers are never mutated unexpectedly.
    if not isinstance(cuda, ctypes.CDLL) and (
        getattr(cuda, "_kdsl_multigpu_bound", False)
        and getattr(cuda, "_kdsl_multigpu_ipc_bound", False)
    ):
        return cuda

    for name, argtypes, restype in _CUDA_DRIVER_SIGNATURES:
        fn = getattr(cuda, name, None)
        if fn is None:
            continue
        try:
            fn.argtypes = argtypes
            fn.restype = restype
        except (AttributeError, TypeError):
            # Python bound methods on lightweight test mocks cannot store attributes.
            continue

    for marker in ("_kdsl_cuda_driver_bound", "_kdsl_multigpu_bound", "_kdsl_multigpu_ipc_bound"):
        try:
            setattr(cuda, marker, True)
        except (AttributeError, TypeError):
            pass
    return cuda


def format_cuda_error(result: int, cuda: Any = None) -> str:
    """Return a diagnostic suffix using ``cuGetErrorName`` / ``cuGetErrorString`` when available."""
    if cuda is None:
        return ""
    parts: list[str] = []
    for sym in ("cuGetErrorName", "cuGetErrorString"):
        fn = getattr(cuda, sym, None)
        if fn is None:
            continue
        out = ctypes.c_char_p()
        try:
            rc = fn(int(result), ctypes.byref(out))
            if rc == CUDA_SUCCESS and out.value:
                parts.append(out.value.decode("utf-8", errors="replace"))
        except Exception:
            continue
    if not parts:
        return ""
    return f" ({': '.join(parts)})"


def check_cuda(
    result: int,
    what: str,
    *,
    prefix: str = "cuda",
    cuda: Any = None,
) -> None:
    """Raise ``RuntimeError`` when a CUDA Driver API return code is non-zero."""
    if result != CUDA_SUCCESS:
        detail = format_cuda_error(result, cuda)
        raise RuntimeError(f"{prefix}: {what}: CUDA error code {result}{detail}")


def load_cuda_driver(library_name: str = "libcuda.so.1") -> ctypes.CDLL:
    """Load ``libcuda.so.1``, bind all CUDA Driver API signatures, and call ``cuInit(0)``."""
    cuda = ctypes.CDLL(library_name)
    bind_cuda_driver(cuda)
    check_cuda(cuda.cuInit(0), "cuInit", prefix="multigpu", cuda=cuda)
    return cuda


def save_current_context(cuda: Any) -> tuple[bool, ctypes.c_void_p | None]:
    """Capture the caller's active ``CUcontext`` if ``cuCtxGetCurrent`` is available."""
    if not hasattr(cuda, "cuCtxGetCurrent"):
        return False, None
    prev = ctypes.c_void_p()
    res = cuda.cuCtxGetCurrent(ctypes.byref(prev))
    if res != CUDA_SUCCESS:
        return False, None
    return True, prev


def restore_current_context(
    cuda: Any,
    has_saved: bool,
    saved_ctx: ctypes.c_void_p | None,
) -> None:
    """Restore a previously saved ``CUcontext`` (no-op if none was captured)."""
    if has_saved and saved_ctx is not None:
        cuda.cuCtxSetCurrent(saved_ctx)


def query_device_count(cuda: Any) -> int:
    """Return the number of CUDA devices via ``cuDeviceGetCount``."""
    bind_cuda_driver(cuda)
    count = ctypes.c_int()
    check_cuda(
        cuda.cuDeviceGetCount(ctypes.byref(count)),
        "cuDeviceGetCount",
        prefix="multigpu",
        cuda=cuda,
    )
    return int(count.value)


def query_device_attribute(cuda: Any, attrib: int, device: int) -> int:
    """Query a single ``CUdevice_attribute`` via ``cuDeviceGetAttribute``."""
    bind_cuda_driver(cuda)
    val = ctypes.c_int()
    check_cuda(
        cuda.cuDeviceGetAttribute(ctypes.byref(val), int(attrib), int(device)),
        f"cuDeviceGetAttribute(attrib={attrib}, device={device})",
        prefix="multigpu",
        cuda=cuda,
    )
    return int(val.value)


def query_p2p_attribute(cuda: Any, attrib: int, src_device: int, dst_device: int) -> int:
    """Query a single ``CUdevice_P2PAttribute`` via ``cuDeviceGetP2PAttribute``."""
    bind_cuda_driver(cuda)
    val = ctypes.c_int()
    check_cuda(
        cuda.cuDeviceGetP2PAttribute(
            ctypes.byref(val), int(attrib), int(src_device), int(dst_device)
        ),
        f"cuDeviceGetP2PAttribute(attrib={attrib}, src={src_device}, dst={dst_device})",
        prefix="multigpu",
        cuda=cuda,
    )
    return int(val.value)


def sync_local_gpu(
    cuda: Any,
    device_id: int,
    *,
    torch_mod: Any = None,
    prefix: str = "multigpu_ipc",
) -> None:
    """Synchronize all in-flight local GPU work before unmapping or freeing memory."""
    if torch_mod is not None and torch_mod.cuda.is_available() and torch_mod.cuda.is_initialized():
        torch_mod.cuda.synchronize(device_id)
    elif cuda is not None and hasattr(cuda, "cuStreamSynchronize"):
        check_cuda(
            cuda.cuStreamSynchronize(ctypes.c_void_p(0)),
            f"cuStreamSynchronize(0, dev={device_id})",
            prefix=prefix,
            cuda=cuda,
        )


def resolve_stream_ptr(
    stream: Any,
    device_id: int,
    *,
    torch_mod: Any = None,
) -> ctypes.c_void_p:
    """Convert a PyTorch stream, ``c_void_p``, integer handle, or ``None`` to ``c_void_p``."""
    if stream is None:
        if torch_mod is None or not torch_mod.cuda.is_available():
            raise RuntimeError("Resolving default CUDA stream requires PyTorch with CUDA support")
        return ctypes.c_void_p(int(torch_mod.cuda.current_stream(device_id).cuda_stream))
    if isinstance(stream, ctypes.c_void_p):
        return stream
    if hasattr(stream, "cuda_stream"):
        return ctypes.c_void_p(int(stream.cuda_stream))
    return ctypes.c_void_p(int(stream))


def pack_kernel_arg(abi_type: str, value: Any) -> Any:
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


def zero_device_memory(
    cuda: Any,
    ptr: int,
    nbytes: int,
    stream_ptr: ctypes.c_void_p,
    *,
    synchronize: bool = True,
    prefix: str = "multigpu_ipc",
) -> None:
    """Zero a device buffer asynchronously (using D32 when 4-byte aligned, else D8)."""
    if nbytes <= 0:
        return
    if nbytes % 4 == 0:
        check_cuda(
            cuda.cuMemsetD32Async(int(ptr), 0, nbytes // 4, stream_ptr),
            f"cuMemsetD32Async(ptr=0x{ptr:x}, words={nbytes // 4})",
            prefix=prefix,
            cuda=cuda,
        )
    else:
        check_cuda(
            cuda.cuMemsetD8Async(int(ptr), 0, nbytes, stream_ptr),
            f"cuMemsetD8Async(ptr=0x{ptr:x}, bytes={nbytes})",
            prefix=prefix,
            cuda=cuda,
        )
    if synchronize:
        check_cuda(
            cuda.cuStreamSynchronize(stream_ptr),
            "cuStreamSynchronize(post-zero)",
            prefix=prefix,
            cuda=cuda,
        )


def open_ipc_mem_handle(
    cuda: Any,
    handle: CUipcMemHandle,
    flags: int = CU_IPC_MEM_LAZY_ENABLE_PEER_ACCESS,
    *,
    prefix: str = "multigpu_ipc",
) -> int:
    """Call ``cuIpcOpenMemHandle_v2`` (preferred) or ``cuIpcOpenMemHandle``."""
    out_ptr = ctypes.c_uint64()
    open_fn = getattr(cuda, "cuIpcOpenMemHandle_v2", None)
    if open_fn is None:
        open_fn = cuda.cuIpcOpenMemHandle
    check_cuda(
        open_fn(ctypes.byref(out_ptr), handle, int(flags)),
        "cuIpcOpenMemHandle",
        prefix=prefix,
        cuda=cuda,
    )
    if out_ptr.value == 0:
        raise RuntimeError(f"{prefix}: cuIpcOpenMemHandle returned null device pointer")
    return int(out_ptr.value)


class CudaDriverShim:
    """Ergonomic wrapper around a bound CUDA Driver API library (or mock).

    Forwards attribute lookup directly to the underlying driver handle so it can
    also be passed anywhere a raw ``ctypes.CDLL`` is expected.
    """

    def __init__(
        self,
        cuda: Any = None,
        *,
        library_name: str = "libcuda.so.1",
        prefix: str = "cuda",
    ) -> None:
        self._cuda = load_cuda_driver(library_name) if cuda is None else bind_cuda_driver(cuda)
        self._prefix = prefix

    @property
    def lib(self) -> Any:
        return self._cuda

    @property
    def cuda(self) -> Any:
        return self._cuda

    def __getattr__(self, name: str) -> Any:
        return getattr(self._cuda, name)

    def check(self, result: int, what: str, *, prefix: str | None = None) -> None:
        check_cuda(result, what, prefix=self._prefix if prefix is None else prefix, cuda=self._cuda)

    def save_current_context(self) -> tuple[bool, ctypes.c_void_p | None]:
        return save_current_context(self._cuda)

    def restore_current_context(
        self,
        has_saved: bool,
        saved_ctx: ctypes.c_void_p | None,
    ) -> None:
        restore_current_context(self._cuda, has_saved, saved_ctx)

    @contextmanager
    def preserve_context(self) -> Iterator[None]:
        has_saved, saved_ctx = self.save_current_context()
        try:
            yield
        finally:
            self.restore_current_context(has_saved, saved_ctx)

    def query_device_count(self) -> int:
        return query_device_count(self._cuda)

    def query_device_attribute(self, attrib: int, device: int) -> int:
        return query_device_attribute(self._cuda, attrib, device)

    def query_p2p_attribute(self, attrib: int, src_device: int, dst_device: int) -> int:
        return query_p2p_attribute(self._cuda, attrib, src_device, dst_device)

    def zero_device_memory(
        self,
        ptr: int,
        nbytes: int,
        stream_ptr: ctypes.c_void_p,
        *,
        synchronize: bool = True,
    ) -> None:
        zero_device_memory(
            self._cuda,
            ptr,
            nbytes,
            stream_ptr,
            synchronize=synchronize,
            prefix=self._prefix,
        )

    def open_ipc_mem_handle(
        self,
        handle: CUipcMemHandle,
        flags: int = CU_IPC_MEM_LAZY_ENABLE_PEER_ACCESS,
    ) -> int:
        return open_ipc_mem_handle(self._cuda, handle, flags=flags, prefix=self._prefix)


__all__ = [
    "CUDA_SUCCESS",
    "CU_DEVICE_ATTRIBUTE_MAX_SHARED_MEMORY_PER_BLOCK_OPTIN",
    "CU_DEVICE_ATTRIBUTE_MULTICAST_SUPPORTED",
    "CU_DEVICE_P2P_ATTRIBUTE_ACCESS_SUPPORTED",
    "CU_DEVICE_P2P_ATTRIBUTE_NATIVE_ATOMIC_SUPPORTED",
    "CU_DEVICE_P2P_ATTRIBUTE_PERFORMANCE_RANK",
    "CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES",
    "CU_FUNC_ATTRIBUTE_SHARED_SIZE_BYTES",
    "CU_IPC_HANDLE_SIZE",
    "CU_IPC_MEM_LAZY_ENABLE_PEER_ACCESS",
    "CUipcMemHandle",
    "CudaDriverShim",
    "bind_cuda_driver",
    "check_cuda",
    "format_cuda_error",
    "load_cuda_driver",
    "open_ipc_mem_handle",
    "pack_kernel_arg",
    "query_device_attribute",
    "query_device_count",
    "query_p2p_attribute",
    "resolve_stream_ptr",
    "restore_current_context",
    "save_current_context",
    "sync_local_gpu",
    "zero_device_memory",
]
