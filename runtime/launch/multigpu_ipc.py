"""Multi-process (1-process-per-GPU) CUDA IPC symmetric-memory runtime for KCert.

Implements true ``torchrun`` / ``torch.multiprocessing.spawn`` CUDA IPC
symmetric-memory allocation, 64-byte ``CUipcMemHandle`` exchange via
``torch.distributed``, ``MultiGpuLaunchContract`` validation, lockstep
``SignalEpochManager`` anti-ABA epoch advancement, and certified KCert cubin
execution via ``cuLaunchCooperativeKernel`` / ``cuLaunchKernel``.

Every exported symmetric buffer is allocated directly with ``cuMemAlloc_v2``
(guaranteed >= 256-byte aligned and directly exportable via
``cuIpcGetMemHandle``), avoiding PyTorch caching-allocator sub-allocation
hazards while exposing zero-copy PyTorch tensor views via
``__cuda_array_interface__``.
"""
from __future__ import annotations

import ctypes
from dataclasses import dataclass
import hashlib
import math
from pathlib import Path
from typing import Any, Mapping, Sequence
import warnings
import weakref

try:
    import torch
    import torch.distributed as dist
except ImportError:  # pragma: no cover - torch is installed in runtime venv
    torch = None  # type: ignore[assignment]
    dist = None  # type: ignore[assignment]

from runtime.launch.cooperative import (
    COUNTER_ALIGNMENT,
    COUNTER_BYTES,
    CUDA_ERROR_COOPERATIVE_LAUNCH_TOO_LARGE,
    CU_DEVICE_ATTRIBUTE_COOPERATIVE_LAUNCH,
    DEFAULT_WATCHDOG_SECONDS,
    LaunchWatchdog,
)
from runtime.launch.multigpu import (
    SIGNAL_ALIGNMENT,
    MultiGpuLaunchContract,
    MultiGpuPlanRejected,
    SignalEpochManager,
    _bind as _bind_multigpu_driver,
    check_p2p_topology,
    check_per_device_cooperative_capacity,
    load_cuda_driver,
    query_device_attribute,
)

# CUDA Driver API constants
CUDA_SUCCESS = 0
CU_IPC_HANDLE_SIZE = 64
CU_IPC_MEM_LAZY_ENABLE_PEER_ACCESS = 0x1
CU_DEVICE_ATTRIBUTE_MAX_SHARED_MEMORY_PER_BLOCK_OPTIN = 97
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
        f"CUipcMemHandle size mismatch: expected {CU_IPC_HANDLE_SIZE}, got {ctypes.sizeof(CUipcMemHandle)}"
    )


def _check_cuda(result: int, what: str) -> None:
    if result != CUDA_SUCCESS:
        raise RuntimeError(f"multigpu_ipc: {what}: CUDA error code {result}")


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


def _sync_local_gpu(cuda: Any, device_id: int) -> None:
    """Synchronize all in-flight local GPU work before unmapping or freeing IPC memory."""
    if torch is not None and torch.cuda.is_available() and torch.cuda.is_initialized():
        torch.cuda.synchronize(device_id)
    elif hasattr(cuda, "cuStreamSynchronize"):
        _check_cuda(
            cuda.cuStreamSynchronize(ctypes.c_void_p(0)),
            f"cuStreamSynchronize(0, dev={device_id})",
        )


def _require_torch() -> Any:
    if torch is None:
        raise RuntimeError("multigpu_ipc requires PyTorch with CUDA support")
    if not torch.cuda.is_available():
        raise RuntimeError("multigpu_ipc requires CUDA-capable GPUs")
    return torch


def _require_dist() -> Any:
    if dist is None:
        raise RuntimeError("multigpu_ipc requires torch.distributed")
    if not dist.is_initialized():
        raise RuntimeError(
            "multigpu_ipc requires torch.distributed.init_process_group() before multi-rank IPC exchange"
        )
    return dist


def _bind_ipc_driver(cuda: Any) -> None:
    """Bind CUDA Driver IPC, memory, module, and launch entry points (idempotent)."""
    _bind_multigpu_driver(cuda)
    if getattr(cuda, "_kdsl_multigpu_ipc_bound", False):
        return

    cuda.cuCtxGetCurrent.argtypes = [ctypes.POINTER(ctypes.c_void_p)]
    cuda.cuCtxGetCurrent.restype = ctypes.c_int

    cuda.cuMemAlloc_v2.argtypes = [ctypes.POINTER(ctypes.c_uint64), ctypes.c_size_t]
    cuda.cuMemAlloc_v2.restype = ctypes.c_int

    cuda.cuMemFree_v2.argtypes = [ctypes.c_uint64]
    cuda.cuMemFree_v2.restype = ctypes.c_int

    cuda.cuMemsetD8Async.argtypes = [
        ctypes.c_uint64,
        ctypes.c_uint8,
        ctypes.c_size_t,
        ctypes.c_void_p,
    ]
    cuda.cuMemsetD8Async.restype = ctypes.c_int

    cuda.cuMemsetD32Async.argtypes = [
        ctypes.c_uint64,
        ctypes.c_uint,
        ctypes.c_size_t,
        ctypes.c_void_p,
    ]
    cuda.cuMemsetD32Async.restype = ctypes.c_int

    cuda.cuIpcGetMemHandle.argtypes = [ctypes.POINTER(CUipcMemHandle), ctypes.c_uint64]
    cuda.cuIpcGetMemHandle.restype = ctypes.c_int

    if hasattr(cuda, "cuIpcOpenMemHandle_v2"):
        cuda.cuIpcOpenMemHandle_v2.argtypes = [
            ctypes.POINTER(ctypes.c_uint64),
            CUipcMemHandle,
            ctypes.c_uint,
        ]
        cuda.cuIpcOpenMemHandle_v2.restype = ctypes.c_int

    if hasattr(cuda, "cuIpcOpenMemHandle"):
        cuda.cuIpcOpenMemHandle.argtypes = [
            ctypes.POINTER(ctypes.c_uint64),
            CUipcMemHandle,
            ctypes.c_uint,
        ]
        cuda.cuIpcOpenMemHandle.restype = ctypes.c_int

    cuda.cuIpcCloseMemHandle.argtypes = [ctypes.c_uint64]
    cuda.cuIpcCloseMemHandle.restype = ctypes.c_int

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

    cuda.cuFuncGetAttribute.argtypes = [ctypes.POINTER(ctypes.c_int), ctypes.c_int, ctypes.c_void_p]
    cuda.cuFuncGetAttribute.restype = ctypes.c_int

    cuda.cuFuncSetAttribute.argtypes = [ctypes.c_void_p, ctypes.c_int, ctypes.c_int]
    cuda.cuFuncSetAttribute.restype = ctypes.c_int

    cuda._kdsl_multigpu_ipc_bound = True


def load_ipc_cuda_driver(library_name: str = "libcuda.so.1") -> ctypes.CDLL:
    """Load the CUDA Driver shared library, initialize it, and bind IPC entry points."""
    cuda = load_cuda_driver(library_name)
    _bind_ipc_driver(cuda)
    return cuda


def _open_ipc_mem_handle(
    cuda: Any,
    handle: CUipcMemHandle,
    flags: int = CU_IPC_MEM_LAZY_ENABLE_PEER_ACCESS,
) -> int:
    """Call ``cuIpcOpenMemHandle_v2`` (preferred) or ``cuIpcOpenMemHandle``."""
    out_ptr = ctypes.c_uint64()
    open_fn = getattr(cuda, "cuIpcOpenMemHandle_v2", None)
    if open_fn is None:
        open_fn = cuda.cuIpcOpenMemHandle
    _check_cuda(
        open_fn(ctypes.byref(out_ptr), handle, int(flags)),
        "cuIpcOpenMemHandle",
    )
    if out_ptr.value == 0:
        raise RuntimeError("multigpu_ipc: cuIpcOpenMemHandle returned null device pointer")
    return int(out_ptr.value)


def _ptr_to_signed_i64(ptr: int) -> int:
    return ctypes.c_int64(int(ptr)).value


def _resolve_stream_ptr(stream: Any, device_id: int) -> ctypes.c_void_p:
    if stream is None:
        th = _require_torch()
        return ctypes.c_void_p(int(th.cuda.current_stream(device_id).cuda_stream))
    if isinstance(stream, ctypes.c_void_p):
        return stream
    if hasattr(stream, "cuda_stream"):
        return ctypes.c_void_p(int(stream.cuda_stream))
    return ctypes.c_void_p(int(stream))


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


def _dtype_to_cai_typestr(dtype: Any) -> tuple[str, bool]:
    """Map a PyTorch dtype to a ``__cuda_array_interface__`` typestr.

    Returns ``(typestr, reinterpret_bf16)`` where ``reinterpret_bf16`` is True
    when ``torch.bfloat16`` is viewed over a zero-copy ``<u2`` tensor.
    """
    th = _require_torch()
    if dtype == th.bfloat16:
        return "<u2", True
    mapping = {
        th.float32: "<f4",
        th.float64: "<f8",
        th.float16: "<f2",
        th.int32: "<i4",
        th.int64: "<i8",
        th.int16: "<i2",
        th.int8: "|i1",
        th.uint8: "|u1",
        th.bool: "|b1",
    }
    for attr, ts in (
        ("uint16", "<u2"),
        ("uint32", "<u4"),
        ("uint64", "<u8"),
    ):
        dt = getattr(th, attr, None)
        if dt is not None:
            mapping[dt] = ts
    if dtype not in mapping:
        raise ValueError(f"Unsupported dtype for zero-copy IPC tensor view: {dtype!r}")
    return mapping[dtype], False


class _CudaArrayInterfaceView:
    """Minimal ``__cuda_array_interface__`` v3 wrapper over a raw CUDA device pointer."""

    def __init__(
        self,
        ptr: int,
        shape: tuple[int, ...],
        typestr: str,
        owner: Any,
        *,
        read_only: bool = False,
    ) -> None:
        self._owner = owner
        self.__cuda_array_interface__ = {
            "shape": shape,
            "typestr": typestr,
            "data": (int(ptr), bool(read_only)),
            "version": 3,
        }


def _zero_device_memory(
    cuda: Any,
    ptr: int,
    nbytes: int,
    stream_ptr: ctypes.c_void_p,
    *,
    synchronize: bool = True,
) -> None:
    if nbytes <= 0:
        return
    if nbytes % 4 == 0:
        _check_cuda(
            cuda.cuMemsetD32Async(int(ptr), 0, nbytes // 4, stream_ptr),
            f"cuMemsetD32Async(ptr=0x{ptr:x}, words={nbytes // 4})",
        )
    else:
        _check_cuda(
            cuda.cuMemsetD8Async(int(ptr), 0, nbytes, stream_ptr),
            f"cuMemsetD8Async(ptr=0x{ptr:x}, bytes={nbytes})",
        )
    if synchronize:
        _check_cuda(cuda.cuStreamSynchronize(stream_ptr), "cuStreamSynchronize(post-zero)")


class IpcSymmetricAllocation:
    """Dedicated ``cuMemAlloc_v2`` symmetric buffer exported & opened over CUDA IPC.

    Each rank allocates its own local ``cuMemAlloc_v2`` buffer (guaranteed
    >= 256-byte aligned and directly exportable via ``cuIpcGetMemHandle``),
    exchanges the 64-byte ``CUipcMemHandle`` across all ``W`` processes via
    ``torch.distributed.all_gather_object``, and opens every remote rank's
    handle via ``cuIpcOpenMemHandle`` with ``CU_IPC_MEM_LAZY_ENABLE_PEER_ACCESS``.
    """

    def __init__(
        self,
        cuda: Any,
        *,
        nbytes: int,
        rank: int,
        world_size: int,
        device_id: int,
        group: Any = None,
        zero: bool = False,
        exchange: bool = True,
        stream: Any = None,
        min_alignment: int = SIGNAL_ALIGNMENT,
    ) -> None:
        th = _require_torch()
        _bind_ipc_driver(cuda)

        if nbytes <= 0:
            raise MultiGpuPlanRejected(f"multigpu_ipc: nbytes must be > 0, got {nbytes}")
        if world_size < 1:
            raise MultiGpuPlanRejected(f"multigpu_ipc: world_size must be >= 1, got {world_size}")
        if not (0 <= rank < world_size):
            raise MultiGpuPlanRejected(
                f"multigpu_ipc: rank {rank} out of range for world_size={world_size}"
            )
        if min_alignment <= 0 or (min_alignment & (min_alignment - 1)) != 0:
            raise MultiGpuPlanRejected(
                f"multigpu_ipc: min_alignment must be a power of 2, got {min_alignment}"
            )

        self._cuda = cuda
        self.nbytes = int(nbytes)
        self.rank = int(rank)
        self.world_size = int(world_size)
        self.device_id = int(device_id)
        self._group = group
        self.min_alignment = int(min_alignment)

        self._local_ptr: int = 0
        self._peer_ptrs: tuple[int, ...] = ()
        self._remote_ptrs: list[int] = []
        self._peer_ptrs_dev: Any = None
        self._exported_handle: bytes | None = None
        self._remote_closed: bool = False
        self._closed: bool = False
        self._live_views: list[weakref.ref[Any]] = []

        th.cuda.set_device(self.device_id)
        raw_ptr = ctypes.c_uint64()
        _check_cuda(
            self._cuda.cuMemAlloc_v2(ctypes.byref(raw_ptr), self.nbytes),
            f"cuMemAlloc_v2(nbytes={self.nbytes}, dev={self.device_id})",
        )
        self._local_ptr = int(raw_ptr.value)
        if self._local_ptr == 0:
            raise RuntimeError("multigpu_ipc: cuMemAlloc_v2 returned null pointer")
        if self._local_ptr % self.min_alignment != 0:
            self.close(barrier=False)
            raise MultiGpuPlanRejected(
                f"multigpu_ipc: local allocation 0x{self._local_ptr:x} is not "
                f"{self.min_alignment}-byte aligned"
            )

        try:
            if zero:
                self.zero_local(stream=stream, synchronize=True)

            if exchange:
                if self.world_size == 1:
                    self._peer_ptrs = (self._local_ptr,)
                    self._rebuild_peer_table()
                else:
                    self.exchange_handles(group=self._group)
            else:
                if self.world_size == 1:
                    self._peer_ptrs = (self._local_ptr,)
                    self._rebuild_peer_table()
        except Exception:
            self.close(barrier=False)
            raise

    @property
    def closed(self) -> bool:
        return self._closed

    @property
    def local_ptr(self) -> int:
        if self._closed:
            raise RuntimeError("multigpu_ipc: allocation has been closed")
        return self._local_ptr

    @property
    def peer_ptrs(self) -> tuple[int, ...]:
        if self._closed:
            raise RuntimeError("multigpu_ipc: allocation has been closed")
        if not self._peer_ptrs:
            raise RuntimeError(
                "multigpu_ipc: peer handles have not been exchanged yet; call exchange_handles()"
            )
        return self._peer_ptrs

    @property
    def peer_ptrs_dev(self) -> Any:
        if self._closed:
            raise RuntimeError("multigpu_ipc: allocation has been closed")
        if self._peer_ptrs_dev is None:
            raise RuntimeError(
                "multigpu_ipc: peer pointer table not initialized; call exchange_handles()"
            )
        return self._peer_ptrs_dev

    @property
    def peer_table_ptr(self) -> int:
        return int(self.peer_ptrs_dev.data_ptr())

    def zero_local(self, stream: Any = None, *, synchronize: bool = True) -> None:
        """Zero this rank's local device allocation."""
        if self.closed:
            raise RuntimeError("multigpu_ipc: cannot zero a closed allocation")
        th = _require_torch()
        th.cuda.set_device(self.device_id)
        stream_ptr = _resolve_stream_ptr(stream, self.device_id)
        _zero_device_memory(
            self._cuda, self._local_ptr, self.nbytes, stream_ptr, synchronize=synchronize
        )

    def export_handle(self) -> bytes:
        """Export this rank's local allocation as a 64-byte ``CUipcMemHandle``."""
        if self.closed:
            raise RuntimeError("multigpu_ipc: cannot export handle from a closed allocation")
        if self._exported_handle is None:
            th = _require_torch()
            th.cuda.set_device(self.device_id)
            handle = CUipcMemHandle()
            _check_cuda(
                self._cuda.cuIpcGetMemHandle(ctypes.byref(handle), self._local_ptr),
                f"cuIpcGetMemHandle(ptr=0x{self._local_ptr:x}, dev={self.device_id})",
            )
            self._exported_handle = handle.to_bytes()
        return self._exported_handle

    def open_peer_handles(self, all_handles: Sequence[bytes]) -> tuple[int, ...]:
        """Open all remote ranks' 64-byte IPC handles and build ``peer_ptrs_dev``."""
        if self.closed:
            raise RuntimeError("multigpu_ipc: cannot open peer handles on a closed allocation")
        if len(all_handles) != self.world_size:
            raise MultiGpuPlanRejected(
                f"multigpu_ipc: expected {self.world_size} IPC handles, got {len(all_handles)}"
            )
        if self._remote_ptrs:
            raise RuntimeError("multigpu_ipc: peer handles were already opened on this allocation")

        th = _require_torch()
        th.cuda.set_device(self.device_id)

        ptrs: list[int] = []
        opened_remote: list[int] = []
        try:
            for r, raw in enumerate(all_handles):
                if r == self.rank:
                    ptrs.append(self._local_ptr)
                else:
                    handle = CUipcMemHandle.from_bytes(raw)
                    remote_ptr = _open_ipc_mem_handle(
                        self._cuda, handle, CU_IPC_MEM_LAZY_ENABLE_PEER_ACCESS
                    )
                    opened_remote.append(remote_ptr)
                    if remote_ptr % self.min_alignment != 0:
                        raise MultiGpuPlanRejected(
                            f"multigpu_ipc: remote rank {r} IPC pointer 0x{remote_ptr:x} is not "
                            f"{self.min_alignment}-byte aligned"
                        )
                    ptrs.append(remote_ptr)
        except Exception:
            for rp in opened_remote:
                self._cuda.cuIpcCloseMemHandle(int(rp))
            raise

        self._remote_ptrs = opened_remote
        self._remote_closed = False
        self._peer_ptrs = tuple(ptrs)
        self._rebuild_peer_table()
        return self._peer_ptrs

    def exchange_handles(self, group: Any = None) -> tuple[int, ...]:
        """Exchange 64-byte IPC handles via ``torch.distributed.all_gather_object`` and open peers."""
        if self.world_size == 1:
            self._peer_ptrs = (self._local_ptr,)
            self._rebuild_peer_table()
            return self._peer_ptrs

        pg = self._group if group is None else group
        d = _require_dist()
        local_handle = self.export_handle()
        gathered: list[bytes | None] = [None for _ in range(self.world_size)]
        d.all_gather_object(gathered, local_handle, group=pg)
        handles = [bytes(h) for h in gathered]  # type: ignore[arg-type]
        return self.open_peer_handles(handles)

    def _rebuild_peer_table(self) -> None:
        th = _require_torch()
        th.cuda.set_device(self.device_id)
        ptrs_i64 = [_ptr_to_signed_i64(p) for p in self._peer_ptrs]
        self._peer_ptrs_dev = th.tensor(
            ptrs_i64, dtype=th.int64, device=f"cuda:{self.device_id}"
        )

    def local_tensor(self, dtype: Any, shape: int | Sequence[int]) -> Any:
        """Return a non-owning zero-copy PyTorch CUDA tensor view over ``self.local_ptr``.

        Warning:
            The returned tensor is a **non-owning** view whose underlying device
            memory is owned by this ``IpcSymmetricAllocation``. It is valid ONLY
            while this allocation remains open; accessing it after ``close()`` or
            ``free_local()`` is a device memory use-after-free.
        """
        if self._closed:
            raise RuntimeError("multigpu_ipc: cannot create tensor view on a closed allocation")
        th = _require_torch()
        if isinstance(shape, int):
            shape_tuple = (int(shape),)
        else:
            shape_tuple = tuple(int(dim) for dim in shape)
        if any(dim < 0 for dim in shape_tuple):
            raise ValueError(f"multigpu_ipc: tensor shape must be non-negative, got {shape_tuple}")

        typestr, is_bf16 = _dtype_to_cai_typestr(dtype)
        numel = math.prod(shape_tuple) if shape_tuple else 1
        elem_size = th.empty((), dtype=dtype).element_size()
        req_bytes = numel * elem_size
        if req_bytes > self.nbytes:
            raise ValueError(
                f"multigpu_ipc: view {shape_tuple} of {dtype} requires {req_bytes} bytes, "
                f"exceeding allocation size {self.nbytes}"
            )

        th.cuda.set_device(self.device_id)
        wrapper = _CudaArrayInterfaceView(
            self._local_ptr, shape_tuple, typestr, owner=self, read_only=False
        )
        tensor = th.as_tensor(wrapper, device=f"cuda:{self.device_id}")
        if is_bf16:
            tensor = tensor.view(th.bfloat16)
        if int(tensor.data_ptr()) != self._local_ptr:
            raise RuntimeError(
                f"multigpu_ipc: zero-copy invariant violated: tensor.data_ptr()=0x{tensor.data_ptr():x} "
                f"!= local_ptr=0x{self._local_ptr:x}"
            )
        try:
            self._live_views = [r for r in self._live_views if r() is not None]
            self._live_views.append(weakref.ref(tensor))
        except TypeError:
            pass
        return tensor

    def close_remote_handles(self) -> None:
        """Close all opened remote IPC handles (idempotent)."""
        if self._remote_closed:
            return
        th = _require_torch()
        th.cuda.set_device(self.device_id)
        errors: list[str] = []
        for rp in self._remote_ptrs:
            res = self._cuda.cuIpcCloseMemHandle(int(rp))
            if res != CUDA_SUCCESS:
                errors.append(f"ptr=0x{rp:x}: code {res}")
        self._remote_ptrs.clear()
        self._remote_closed = True
        if errors:
            raise RuntimeError("multigpu_ipc: cuIpcCloseMemHandle failed: " + ", ".join(errors))

    def free_local(self) -> None:
        """Free this rank's local ``cuMemAlloc_v2`` allocation (idempotent)."""
        if self._local_ptr == 0:
            self._closed = True
            return
        th = _require_torch()
        th.cuda.set_device(self.device_id)
        ptr = self._local_ptr
        self._local_ptr = 0
        self._peer_ptrs = ()
        self._peer_ptrs_dev = None
        self._closed = True
        res = self._cuda.cuMemFree_v2(int(ptr))
        if res != CUDA_SUCCESS:
            raise RuntimeError(f"multigpu_ipc: cuMemFree_v2(0x{ptr:x}) failed: code {res}")

    def close(self, *, barrier: bool = True) -> None:
        """Synchronize the local GPU, close remote IPC handles, and free local memory (idempotent).

        Synchronizes this rank's local GPU stream BEFORE closing any remote IPC
        mapping or freeing local memory so no in-flight NVLink kernel can touch
        unmapped or freed IPC addresses. When ``barrier=True`` and
        ``torch.distributed`` is initialized with ``world_size > 1``, executes
        ``dist.barrier`` between closing remote handles and freeing local memory
        so no peer frees an exported region while another rank still holds an
        open IPC mapping.
        """
        if self._closed and self._remote_closed:
            return
        sync_err: Exception | None = None
        try:
            _sync_local_gpu(self._cuda, self.device_id)
        except Exception as exc:
            sync_err = exc

        remote_err: Exception | None = None
        try:
            self.close_remote_handles()
        except Exception as exc:
            remote_err = exc

        if barrier and self.world_size > 1 and dist is not None and dist.is_initialized():
            dist.barrier(group=self._group)

        free_err: Exception | None = None
        try:
            self.free_local()
        except Exception as exc:
            free_err = exc

        if sync_err is not None:
            raise sync_err
        if remote_err is not None:
            raise remote_err
        if free_err is not None:
            raise free_err

    def __enter__(self) -> IpcSymmetricAllocation:
        return self

    def __exit__(self, exc_type: Any, exc_val: Any, exc_tb: Any) -> bool:
        if exc_type is not None:
            warnings.warn(
                f"IpcSymmetricAllocation.__exit__ skipped dist.barrier() due to active exception "
                f"({exc_type.__name__}); local GPU stream was synchronized before teardown, "
                f"but peer ranks may still hold IPC mappings—ensure collective error handling "
                f"or process-group teardown rather than continuing after a rank exception.",
                RuntimeWarning,
                stacklevel=2,
            )
        self.close(barrier=(exc_type is None))
        return False


def build_combined_peer_table(
    allocs: Sequence[IpcSymmetricAllocation],
    *,
    device_id: int | None = None,
) -> Any:
    """Concatenate ``peer_ptrs`` from multiple IPC allocations into one ``int64`` GPU table.

    Example for 2-sync Push Two-Shot AllReduce (``W`` ranks):
      ``build_combined_peer_table([ws.payload_alloc, out_alloc])``
      produces ``[stg_0, ..., stg_{W-1}, out_0, ..., out_{W-1}]`` on the local GPU.
    """
    th = _require_torch()
    if not allocs:
        raise ValueError("multigpu_ipc: build_combined_peer_table requires at least one allocation")
    first = allocs[0]
    dev = first.device_id if device_id is None else int(device_id)
    w = first.world_size
    combined: list[int] = []
    for alloc in allocs:
        if alloc.device_id != dev:
            raise ValueError(
                f"multigpu_ipc: allocation device {alloc.device_id} does not match expected device {dev}"
            )
        if alloc.world_size != w:
            raise ValueError(
                f"multigpu_ipc: allocation world_size {alloc.world_size} does not match expected {w}"
            )
        for p in alloc.peer_ptrs:
            combined.append(_ptr_to_signed_i64(p))
    th.cuda.set_device(dev)
    return th.tensor(combined, dtype=th.int64, device=f"cuda:{dev}")


class IpcLoadedKernel:
    """Single-process per-GPU ``(CUmodule, CUfunction)`` handle for a certified cubin."""

    def __init__(
        self,
        cuda: Any,
        device_id: int,
        cubin_path: Path,
        entry_point: str,
        cubin_sha256: str,
        module: ctypes.c_void_p,
        function: ctypes.c_void_p,
        configured_dynamic_smem: int = 0,
    ) -> None:
        self._cuda = cuda
        self.device_id = int(device_id)
        self.cubin_path = cubin_path
        self.entry_point = entry_point
        self.cubin_sha256 = cubin_sha256
        self.module = module
        self.function = function
        self._configured_dynamic_smem = int(configured_dynamic_smem)
        self.unloaded = False

    def get_function(self) -> ctypes.c_void_p:
        if self.unloaded:
            raise RuntimeError(f"Kernel {self.entry_point!r} has already been unloaded")
        return self.function

    def ensure_dynamic_smem(self, requested_bytes: int) -> None:
        if requested_bytes <= self._configured_dynamic_smem:
            return
        th = _require_torch()
        th.cuda.set_device(self.device_id)
        fn = self.get_function()
        maximum = ctypes.c_int()
        static = ctypes.c_int()
        _check_cuda(
            self._cuda.cuDeviceGetAttribute(
                ctypes.byref(maximum),
                CU_DEVICE_ATTRIBUTE_MAX_SHARED_MEMORY_PER_BLOCK_OPTIN,
                self.device_id,
            ),
            f"cuDeviceGetAttribute(MAX_SHARED_MEMORY_PER_BLOCK_OPTIN, dev={self.device_id})",
        )
        _check_cuda(
            self._cuda.cuFuncGetAttribute(
                ctypes.byref(static),
                CU_FUNC_ATTRIBUTE_SHARED_SIZE_BYTES,
                fn,
            ),
            f"cuFuncGetAttribute(SHARED_SIZE_BYTES, dev={self.device_id})",
        )
        if requested_bytes > maximum.value - static.value:
            raise MultiGpuPlanRejected(
                f"multigpu_ipc: device {self.device_id} dynamic_smem_bytes={requested_bytes} "
                f"exceeds opt-in limit {maximum.value - static.value}"
            )
        _check_cuda(
            self._cuda.cuFuncSetAttribute(
                fn,
                CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES,
                int(requested_bytes),
            ),
            f"cuFuncSetAttribute(MAX_DYNAMIC_SHARED_SIZE_BYTES, dev={self.device_id})",
        )
        self._configured_dynamic_smem = int(requested_bytes)

    def unload(self) -> None:
        """Unload this rank's ``CUmodule`` cleanly (idempotent)."""
        if self.unloaded:
            return
        th = _require_torch()
        th.cuda.set_device(self.device_id)
        mod = self.module
        self.module = ctypes.c_void_p(0)
        self.unloaded = True
        if mod and mod.value:
            _check_cuda(self._cuda.cuModuleUnload(mod), f"cuModuleUnload(dev={self.device_id})")


@dataclass
class IpcWorkspace:
    """Multi-process IPC symmetric workspace validated under ``MultiGpuLaunchContract``."""

    rank: int
    world_size: int
    device_id: int
    peer_device_ids: tuple[int, ...]
    buf_bytes: int
    num_signal_channels: int
    max_ep_per_launch: int
    signal_stride_bytes: int
    signal_bytes: int
    cooperative: bool
    payload_alloc: IpcSymmetricAllocation
    signal_alloc: IpcSymmetricAllocation
    extra_allocs: dict[str, IpcSymmetricAllocation]
    grid_counter_alloc: IpcSymmetricAllocation
    contract: MultiGpuLaunchContract
    epoch_manager: SignalEpochManager
    validation_report: dict[str, Any]
    _group: Any = None
    _closed: bool = False

    @property
    def closed(self) -> bool:
        return self._closed

    @property
    def staging_alloc(self) -> IpcSymmetricAllocation:
        """Alias for ``payload_alloc``."""
        return self.payload_alloc

    @property
    def extra_alloc_list(self) -> tuple[IpcSymmetricAllocation, ...]:
        return tuple(self.extra_allocs.values())

    @property
    def payload_ptr(self) -> int:
        return self.payload_alloc.local_ptr

    @property
    def payload_ptrs(self) -> tuple[int, ...]:
        return self.payload_alloc.peer_ptrs

    @property
    def signal_ptr(self) -> int:
        return self.signal_alloc.local_ptr

    @property
    def signal_ptrs(self) -> tuple[int, ...]:
        return self.signal_alloc.peer_ptrs

    @property
    def grid_counter_ptr(self) -> int:
        return self.grid_counter_alloc.local_ptr

    @property
    def grid_counter(self) -> Any:
        th = _require_torch()
        return self.grid_counter_alloc.local_tensor(th.int32, (COUNTER_BYTES // 4,))

    @property
    def peer_buf_ptrs_dev(self) -> Any:
        return self.payload_alloc.peer_ptrs_dev

    @property
    def peer_buf_table_ptr(self) -> int:
        return self.payload_alloc.peer_table_ptr

    @property
    def sig_buf_ptrs_dev(self) -> Any:
        return self.signal_alloc.peer_ptrs_dev

    @property
    def sig_buf_table_ptr(self) -> int:
        return self.signal_alloc.peer_table_ptr

    def signal_tensor(self) -> Any:
        th = _require_torch()
        return self.signal_alloc.local_tensor(th.int32, (self.signal_bytes // 4,))

    def prepare_epoch(self) -> tuple[int, int]:
        """Validate anti-ABA bounds and return ``(launch_gen, epoch_base)``."""
        return self.epoch_manager.prepare_launch()

    def commit_epoch(self) -> int:
        """Advance ``launch_gen`` in lockstep across ranks (zero host sync)."""
        return self.epoch_manager.commit_launch()

    def reset_epochs(
        self,
        context: MultiGpuIpcProcessContext,
        stream: Any = None,
        *,
        watchdog_seconds: float = DEFAULT_WATCHDOG_SECONDS,
    ) -> None:
        """All-rank host sync + barrier + local signal zero + barrier + epoch reset."""
        context.synchronize(
            stream=stream,
            watchdog_seconds=watchdog_seconds,
            watchdog_label="multigpu-ipc-reset-pre-sync",
        )
        context.barrier()
        self.signal_alloc.zero_local(stream=stream, synchronize=True)
        context.barrier()
        self.epoch_manager.launch_gen = 0
        for g in range(self.epoch_manager.world_size):
            for ch in range(self.epoch_manager.num_channels):
                self.epoch_manager.signal_init_bounds[g][ch] = 0

    def close(self, *, barrier: bool = True) -> None:
        """Synchronize the local GPU, close remote IPC handles, optionally barrier, and free local buffers."""
        if self._closed:
            return
        self._closed = True

        ipc_allocs = [self.payload_alloc, self.signal_alloc, *self.extra_allocs.values()]
        errors: list[Exception] = []

        # Phase 0: synchronize local GPU stream so NO in-flight NVLink kernel touches unmapped/freed memory.
        try:
            _sync_local_gpu(self.payload_alloc._cuda, self.device_id)
        except Exception as exc:
            errors.append(exc)

        # Phase 1: close every remote IPC mapping on this rank before any rank frees memory.
        for alloc in ipc_allocs:
            try:
                alloc.close_remote_handles()
            except Exception as exc:
                errors.append(exc)

        # Phase 2: barrier so all peers have closed their remote handles before cuMemFree_v2.
        if barrier and self.world_size > 1 and dist is not None and dist.is_initialized():
            dist.barrier(group=self._group)

        # Phase 3: free all local allocations (IPC + private cooperative grid counter).
        for alloc in (*ipc_allocs, self.grid_counter_alloc):
            try:
                alloc.free_local()
            except Exception as exc:
                errors.append(exc)

        if errors:
            raise errors[0]

    def __enter__(self) -> IpcWorkspace:
        return self

    def __exit__(self, exc_type: Any, exc_val: Any, exc_tb: Any) -> bool:
        if exc_type is not None:
            warnings.warn(
                f"IpcWorkspace.__exit__ skipped dist.barrier() due to active exception "
                f"({exc_type.__name__}); local GPU stream was synchronized before teardown, "
                f"but peer ranks may still hold IPC mappings—ensure collective error handling "
                f"or process-group teardown rather than continuing after a rank exception.",
                RuntimeWarning,
                stacklevel=2,
            )
        self.close(barrier=(exc_type is None))
        return False


class PreparedIpcLaunch:
    """Pre-packed, co-residency-verified single-rank IPC launch handle.

    Constructed via ``MultiGpuIpcProcessContext.prepare_launch``. Pre-allocates
    the ctypes argument array so repeated launches avoid per-iteration Python
    marshalling overhead while preserving ``SignalEpochManager`` anti-ABA epoch
    advancement and cooperative ``kgrid_counter`` zeroing.
    """

    def __init__(
        self,
        context: MultiGpuIpcProcessContext,
        loaded: IpcLoadedKernel,
        binding: dict[str, Any],
        packed_scalars: list[Any],
        packed_array: Any,
        stream_ptr: ctypes.c_void_p,
        counter_ptr: int | None,
        *,
        workspace: IpcWorkspace | None = None,
        epoch_arg_index: int | None = None,
    ) -> None:
        self._context = context
        self._loaded = loaded
        self._cuda = context.cuda
        self._device_id = context.device_id
        self._ctx = context.primary_context
        self._fn = loaded.get_function()
        self._packed_scalars = packed_scalars
        self._packed_array = packed_array
        self._stream_ptr = stream_ptr
        self._counter_ptr = counter_ptr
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
        self._epoch_scalar = (
            packed_scalars[epoch_arg_index] if epoch_arg_index is not None else None
        )

    def launch(
        self,
        epoch_base: int | None = None,
        *,
        synchronize: bool = False,
        watchdog_seconds: float = DEFAULT_WATCHDOG_SECONDS,
        watchdog_label: str = "multigpu-ipc-launch",
    ) -> int | None:
        """Enqueue the pre-packed launch on this rank's stream.

        If ``workspace`` and ``epoch_arg_index`` were supplied and ``epoch_base``
        is ``None``, automatically advances ``SignalEpochManager`` via
        ``prepare_epoch()`` / ``commit_epoch()``.
        """
        if self._loaded.unloaded:
            raise RuntimeError("Cannot launch unloaded IpcLoadedKernel")
        if self._workspace is not None and self._workspace.closed:
            raise RuntimeError("Cannot launch on closed IpcWorkspace")

        managed_epoch = False
        if epoch_base is None and self._workspace is not None and self._epoch_scalar is not None:
            _, epoch_base = self._workspace.prepare_epoch()
            managed_epoch = True
        if epoch_base is not None and self._epoch_scalar is not None:
            self._epoch_scalar.value = int(epoch_base)

        cuda = self._cuda
        gx, gy, gz = self._grid_dim
        bx, by, bz = self._block_dim
        smem = self._dynamic_smem
        stream = self._stream_ptr

        def _enqueue() -> None:
            res = cuda.cuCtxSetCurrent(self._ctx)
            if res != CUDA_SUCCESS:
                _check_cuda(res, f"cuCtxSetCurrent(dev={self._device_id})")
            if self._uses_grid_barrier and self._counter_ptr is not None:
                res = cuda.cuMemsetD32Async(self._counter_ptr, 0, 1, stream)
                if res != CUDA_SUCCESS:
                    _check_cuda(res, f"cuMemsetD32Async(kgrid_counter, dev={self._device_id})")
            if self._needs_coresidency:
                res = cuda.cuLaunchCooperativeKernel(
                    self._fn, gx, gy, gz, bx, by, bz, smem, stream, self._packed_array
                )
                if res != CUDA_SUCCESS:
                    if res == CUDA_ERROR_COOPERATIVE_LAUNCH_TOO_LARGE:
                        raise MultiGpuPlanRejected(
                            f"multigpu_ipc: rank {self._context.rank} (device {self._device_id}) "
                            f"refused cooperative launch (CUDA_ERROR_COOPERATIVE_LAUNCH_TOO_LARGE)"
                        )
                    _check_cuda(
                        res,
                        f"cuLaunchCooperativeKernel(rank={self._context.rank}, dev={self._device_id})",
                    )
            else:
                res = cuda.cuLaunchKernel(
                    self._fn, gx, gy, gz, bx, by, bz, smem, stream, self._packed_array, None
                )
                if res != CUDA_SUCCESS:
                    _check_cuda(
                        res, f"cuLaunchKernel(rank={self._context.rank}, dev={self._device_id})"
                    )

        has_saved_ctx, saved_ctx = _save_current_context(cuda)
        try:
            if synchronize:
                with LaunchWatchdog(watchdog_label, seconds=watchdog_seconds):
                    _enqueue()
                    _check_cuda(
                        cuda.cuStreamSynchronize(stream),
                        f"cuStreamSynchronize(rank={self._context.rank}, dev={self._device_id})",
                    )
            else:
                _enqueue()
        finally:
            _restore_current_context(cuda, has_saved_ctx, saved_ctx)

        if managed_epoch and self._workspace is not None:
            self._workspace.commit_epoch()
        return epoch_base


class MultiGpuIpcProcessContext:
    """Single-rank multi-process (1-process-per-GPU) CUDA IPC runtime context."""

    def __init__(
        self,
        rank: int,
        world_size: int,
        device_id: int | None = None,
        group: Any = None,
        *,
        require_native_atomics: bool = True,
        require_multicast: bool = False,
        cuda: Any = None,
    ) -> None:
        th = _require_torch()
        if world_size < 1:
            raise MultiGpuPlanRejected(f"multigpu_ipc: world_size must be >= 1, got {world_size}")
        if not (0 <= rank < world_size):
            raise MultiGpuPlanRejected(
                f"multigpu_ipc: rank {rank} out of range for world_size={world_size}"
            )

        dev = int(rank) if device_id is None else int(device_id)
        available = th.cuda.device_count()
        if dev < 0 or dev >= available:
            raise MultiGpuPlanRejected(
                f"multigpu_ipc: device_id {dev} out of range for {available} visible GPUs"
            )

        self.rank = int(rank)
        self.world_size = int(world_size)
        self.device_id = dev
        self.group = group
        self.require_native_atomics = bool(require_native_atomics)
        self.require_multicast = bool(require_multicast)

        if cuda is None:
            self.cuda = load_ipc_cuda_driver()
        else:
            _bind_ipc_driver(cuda)
            self.cuda = cuda

        # Initialize this process's primary CUDA context on device_id.
        th.cuda.set_device(self.device_id)
        _ = th.empty(1, device=f"cuda:{self.device_id}")
        ctx = ctypes.c_void_p()
        _check_cuda(
            self.cuda.cuCtxGetCurrent(ctypes.byref(ctx)),
            f"cuCtxGetCurrent(dev={self.device_id})",
        )
        if not ctx.value:
            raise RuntimeError(
                f"multigpu_ipc: PyTorch primary context on GPU {self.device_id} is null"
            )
        self.primary_context = ctx
        _ = int(th.cuda.current_stream(self.device_id).cuda_stream)

        self.cooperative_supported = (
            query_device_attribute(self.cuda, CU_DEVICE_ATTRIBUTE_COOPERATIVE_LAUNCH, self.device_id)
            == 1
        )

        # Exchange device IDs across ranks via torch.distributed.all_gather_object.
        if self.world_size == 1:
            self.peer_device_ids: tuple[int, ...] = (self.device_id,)
        else:
            d = _require_dist()
            gathered_devs: list[int | None] = [None for _ in range(self.world_size)]
            d.all_gather_object(gathered_devs, self.device_id, group=self.group)
            self.peer_device_ids = tuple(int(v) for v in gathered_devs)  # type: ignore[arg-type]

        # Validate P2P topology across all participating ranks (P2P is enabled lazily via IPC open).
        self.topology = check_p2p_topology(
            self.cuda,
            self.peer_device_ids,
            require_native_atomics=self.require_native_atomics,
            require_multicast=self.require_multicast,
        )

        self._kernel_cache: dict[tuple[Path, str, int, int], IpcLoadedKernel] = {}
        self._coop_capacity_checked: set[
            tuple[str, str, tuple[int, int, int], tuple[int, int, int], int]
        ] = set()
        self._internal_grid_counter: IpcSymmetricAllocation | None = None

    def __enter__(self) -> MultiGpuIpcProcessContext:
        return self

    def __exit__(self, *exc: Any) -> bool:
        self.close()
        return False

    def close(self) -> None:
        """Unload cached cubins and release internal private buffers."""
        for kernel in list(self._kernel_cache.values()):
            if not kernel.unloaded:
                kernel.unload()
        self._kernel_cache.clear()
        if self._internal_grid_counter is not None:
            self._internal_grid_counter.close(barrier=False)
            self._internal_grid_counter = None

    def barrier(self) -> None:
        """Execute a distributed barrier across all ranks when ``world_size > 1``."""
        if self.world_size > 1 and dist is not None and dist.is_initialized():
            dist.barrier(group=self.group)

    def _ensure_internal_grid_counter(self) -> int:
        if self._internal_grid_counter is None or self._internal_grid_counter.closed:
            self._internal_grid_counter = IpcSymmetricAllocation(
                self.cuda,
                nbytes=COUNTER_BYTES,
                rank=0,
                world_size=1,
                device_id=self.device_id,
                zero=True,
                exchange=False,
                min_alignment=COUNTER_ALIGNMENT,
            )
        return self._internal_grid_counter.local_ptr

    def allocate_symmetric(
        self,
        nbytes: int,
        *,
        zero: bool = False,
        min_alignment: int = SIGNAL_ALIGNMENT,
        barrier: bool = True,
        stream: Any = None,
    ) -> IpcSymmetricAllocation:
        """Allocate and exchange a standalone CUDA IPC symmetric buffer across all ranks."""
        alloc = IpcSymmetricAllocation(
            self.cuda,
            nbytes=nbytes,
            rank=self.rank,
            world_size=self.world_size,
            device_id=self.device_id,
            group=self.group,
            zero=zero,
            exchange=True,
            stream=stream,
            min_alignment=min_alignment,
        )
        if barrier:
            self.barrier()
        return alloc

    def build_combined_peer_table(
        self, allocs: Sequence[IpcSymmetricAllocation]
    ) -> Any:
        """Build a combined ``int64`` peer pointer table on this rank's GPU."""
        return build_combined_peer_table(allocs, device_id=self.device_id)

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
        extra_peer_allocs: Mapping[str, int] | Sequence[int] | None = None,
    ) -> IpcWorkspace:
        """Allocate & exchange symmetric IPC staging, signal, and optional extra peer buffers.

        Validates ``MultiGpuLaunchContract`` and executes a distributed barrier
        after IPC open & signal zeroing so no rank can launch before every peer's
        IPC handles and zeroed signal buffers are live.
        """
        if buf_bytes <= 0:
            raise MultiGpuPlanRejected(f"multigpu_ipc: buf_bytes must be > 0, got {buf_bytes}")
        if num_signal_channels < 1:
            raise MultiGpuPlanRejected(
                f"multigpu_ipc: num_signal_channels must be >= 1, got {num_signal_channels}"
            )
        if max_ep_per_launch < 1:
            raise MultiGpuPlanRejected(
                f"multigpu_ipc: max_ep_per_launch must be >= 1, got {max_ep_per_launch}"
            )
        if signal_stride_bytes < SIGNAL_ALIGNMENT or signal_stride_bytes % SIGNAL_ALIGNMENT != 0:
            raise MultiGpuPlanRejected(
                f"multigpu_ipc: signal_stride_bytes={signal_stride_bytes} must be a positive "
                f"multiple of {SIGNAL_ALIGNMENT}"
            )
        if cooperative and not self.cooperative_supported:
            raise MultiGpuPlanRejected(
                f"multigpu_ipc: device {self.device_id} does not support cooperative launch"
            )

        signal_bytes = num_signal_channels * signal_stride_bytes

        created: list[IpcSymmetricAllocation] = []
        extra_map: dict[str, IpcSymmetricAllocation] = {}
        try:
            payload_alloc = IpcSymmetricAllocation(
                self.cuda,
                nbytes=buf_bytes,
                rank=self.rank,
                world_size=self.world_size,
                device_id=self.device_id,
                group=self.group,
                zero=False,
                exchange=True,
                min_alignment=SIGNAL_ALIGNMENT,
            )
            created.append(payload_alloc)

            signal_alloc = IpcSymmetricAllocation(
                self.cuda,
                nbytes=signal_bytes,
                rank=self.rank,
                world_size=self.world_size,
                device_id=self.device_id,
                group=self.group,
                zero=True,
                exchange=True,
                min_alignment=SIGNAL_ALIGNMENT,
            )
            created.append(signal_alloc)

            if extra_peer_allocs is not None:
                if isinstance(extra_peer_allocs, Mapping):
                    items = [(str(k), int(v)) for k, v in extra_peer_allocs.items()]
                else:
                    items = [(f"extra_{idx}", int(v)) for idx, v in enumerate(extra_peer_allocs)]
                for name, nbytes_extra in items:
                    ex_alloc = IpcSymmetricAllocation(
                        self.cuda,
                        nbytes=nbytes_extra,
                        rank=self.rank,
                        world_size=self.world_size,
                        device_id=self.device_id,
                        group=self.group,
                        zero=False,
                        exchange=True,
                        min_alignment=SIGNAL_ALIGNMENT,
                    )
                    extra_map[name] = ex_alloc
                    created.append(ex_alloc)

            grid_counter_alloc = IpcSymmetricAllocation(
                self.cuda,
                nbytes=COUNTER_BYTES,
                rank=0,
                world_size=1,
                device_id=self.device_id,
                zero=True,
                exchange=False,
                min_alignment=COUNTER_ALIGNMENT,
            )
            created.append(grid_counter_alloc)

            eff_atomics = (
                self.require_native_atomics
                if require_native_atomics is None
                else bool(require_native_atomics)
            )
            eff_multicast = (
                self.require_multicast
                if require_multicast is None
                else bool(require_multicast)
            )

            contract = MultiGpuLaunchContract(
                world_size=self.world_size,
                buf_slots=buf_slots if buf_slots is not None else max(1, buf_bytes // 4),
                num_channels=num_signal_channels,
                signal_bases=signal_alloc.peer_ptrs,
                payload_bases=payload_alloc.peer_ptrs,
                payload_bytes=buf_bytes,
                device_ids=self.peer_device_ids,
                payload_extents=tuple(buf_bytes for _ in range(self.world_size)),
                signal_stride_bytes=signal_stride_bytes,
                signal_bytes=signal_bytes,
                launch_gen=0,
                max_ep_per_launch=max_ep_per_launch,
                require_native_atomics=eff_atomics,
                require_multicast=eff_multicast,
            )
            validation_report = contract.validate(cuda=self.cuda)

            # Validate extra symmetric allocations against the signal buffer too.
            for name, ex_alloc in extra_map.items():
                ex_contract = MultiGpuLaunchContract(
                    world_size=self.world_size,
                    buf_slots=max(1, ex_alloc.nbytes // 4),
                    num_channels=num_signal_channels,
                    signal_bases=signal_alloc.peer_ptrs,
                    payload_bases=ex_alloc.peer_ptrs,
                    payload_bytes=ex_alloc.nbytes,
                    device_ids=self.peer_device_ids,
                    payload_extents=tuple(ex_alloc.nbytes for _ in range(self.world_size)),
                    signal_stride_bytes=signal_stride_bytes,
                    signal_bytes=signal_bytes,
                    launch_gen=0,
                    max_ep_per_launch=max_ep_per_launch,
                    require_native_atomics=eff_atomics,
                    require_multicast=eff_multicast,
                )
                ex_contract.validate(cuda=None)

            epoch_manager = SignalEpochManager(
                world_size=self.world_size,
                num_channels=num_signal_channels,
                max_ep_per_launch=max_ep_per_launch,
            )

            # Barrier after all IPC opens, signal zeroing, and contract validation so NO
            # rank can launch before every peer's IPC handles and zeroed signals are live.
            self.barrier()

            return IpcWorkspace(
                rank=self.rank,
                world_size=self.world_size,
                device_id=self.device_id,
                peer_device_ids=self.peer_device_ids,
                buf_bytes=buf_bytes,
                num_signal_channels=num_signal_channels,
                max_ep_per_launch=max_ep_per_launch,
                signal_stride_bytes=signal_stride_bytes,
                signal_bytes=signal_bytes,
                cooperative=bool(cooperative),
                payload_alloc=payload_alloc,
                signal_alloc=signal_alloc,
                extra_allocs=extra_map,
                grid_counter_alloc=grid_counter_alloc,
                contract=contract,
                epoch_manager=epoch_manager,
                validation_report=validation_report,
                _group=self.group,
            )
        except Exception:
            for alloc in created:
                try:
                    alloc.close(barrier=False)
                except Exception:
                    pass
            raise

    def load_cubin(
        self,
        cubin_path: Path | str,
        entry_point: str,
        *,
        expected_sha256: str | None = None,
        dynamic_smem_bytes: int = 0,
    ) -> IpcLoadedKernel:
        """Load a certified KCert cubin into this rank process's CUDA context."""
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

        th.cuda.set_device(self.device_id)
        mod = ctypes.c_void_p()
        _check_cuda(
            self.cuda.cuModuleLoadData(ctypes.byref(mod), raw_ptr),
            f"cuModuleLoadData(dev={self.device_id}, path={resolved})",
        )
        fn = ctypes.c_void_p()
        try:
            _check_cuda(
                self.cuda.cuModuleGetFunction(ctypes.byref(fn), mod, entry_bytes),
                f"cuModuleGetFunction(dev={self.device_id}, entry={entry_point})",
            )
        except Exception:
            if mod.value:
                self.cuda.cuModuleUnload(mod)
            raise

        loaded = IpcLoadedKernel(
            cuda=self.cuda,
            device_id=self.device_id,
            cubin_path=resolved,
            entry_point=entry_point,
            cubin_sha256=digest,
            module=mod,
            function=fn,
        )
        if dynamic_smem_bytes > 0:
            loaded.ensure_dynamic_smem(dynamic_smem_bytes)
        self._kernel_cache[cache_key] = loaded
        return loaded

    def _validate_and_pack_launch(
        self,
        loaded: IpcLoadedKernel,
        binding: dict[str, Any],
        kernel_args: Sequence[tuple[str, Any]],
        *,
        stream: Any = None,
        workspace: IpcWorkspace | None = None,
    ) -> tuple[list[Any], Any, ctypes.c_void_p, int | None]:
        th = _require_torch()
        if loaded.unloaded:
            raise RuntimeError("Cannot launch unloaded IpcLoadedKernel")
        if workspace is not None and workspace.closed:
            raise RuntimeError("Cannot launch on closed IpcWorkspace")
        if loaded.device_id != self.device_id:
            raise ValueError(
                f"Loaded kernel device {loaded.device_id} differs from context device {self.device_id}"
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

            stream_ptr = _resolve_stream_ptr(stream, self.device_id)

            if needs_coresidency:
                cap_key = (loaded.cubin_sha256, loaded.entry_point, grid_dim, block_dim, dynamic_smem)
                if cap_key not in self._coop_capacity_checked:
                    th.cuda.set_device(self.device_id)
                    check_per_device_cooperative_capacity(
                        self.cuda,
                        self.device_id,
                        loaded.get_function(),
                        binding,
                        context=self.primary_context,
                    )
                    self._coop_capacity_checked.add(cap_key)
        finally:
            th.cuda.set_device(orig_dev)
            _restore_current_context(self.cuda, has_saved_ctx, saved_ctx)

        declared_abi = binding.get("argument_abi")
        rank_args = list(kernel_args)
        counter_ptr: int | None = None

        if uses_grid_barrier:
            if isinstance(declared_abi, list):
                expected_public = len(declared_abi)
                if len(rank_args) == expected_public + 1:
                    counter_ptr = int(rank_args[-1][1])
                elif len(rank_args) == expected_public:
                    counter_ptr = (
                        workspace.grid_counter_ptr
                        if workspace is not None
                        else self._ensure_internal_grid_counter()
                    )
                    rank_args.append(("pointer", counter_ptr))
                else:
                    raise ValueError(
                        f"Rank {self.rank} cooperative kernel expects {expected_public} "
                        f"(or {expected_public + 1} with kgrid_counter) args, got {len(rank_args)}"
                    )
            else:
                if workspace is not None:
                    counter_ptr = workspace.grid_counter_ptr
                elif rank_args and rank_args[-1][0] == "pointer":
                    counter_ptr = int(rank_args[-1][1])
        elif isinstance(declared_abi, list) and len(rank_args) != len(declared_abi):
            raise ValueError(
                f"Rank {self.rank} kernel expects {len(declared_abi)} args, got {len(rank_args)}"
            )

        c_vals = [_pack_kernel_arg(abi_type, val) for abi_type, val in rank_args]
        arr = (ctypes.c_void_p * len(c_vals))(*(ctypes.addressof(v) for v in c_vals))
        return c_vals, arr, stream_ptr, counter_ptr

    def prepare_launch(
        self,
        loaded: IpcLoadedKernel,
        binding: dict[str, Any],
        kernel_args: Sequence[tuple[str, Any]],
        *,
        stream: Any = None,
        workspace: IpcWorkspace | None = None,
        epoch_arg_index: int | None = None,
    ) -> PreparedIpcLaunch:
        """Validate co-residency and pre-pack a reusable ``PreparedIpcLaunch``."""
        c_vals, arr, stream_ptr, counter_ptr = self._validate_and_pack_launch(
            loaded, binding, kernel_args, stream=stream, workspace=workspace
        )
        return PreparedIpcLaunch(
            context=self,
            loaded=loaded,
            binding=binding,
            packed_scalars=c_vals,
            packed_array=arr,
            stream_ptr=stream_ptr,
            counter_ptr=counter_ptr,
            workspace=workspace,
            epoch_arg_index=epoch_arg_index,
        )

    def launch(
        self,
        loaded: IpcLoadedKernel,
        binding: dict[str, Any],
        kernel_args: Sequence[tuple[str, Any]],
        *,
        stream: Any = None,
        workspace: IpcWorkspace | None = None,
        synchronize: bool = False,
        watchdog_seconds: float = DEFAULT_WATCHDOG_SECONDS,
        watchdog_label: str = "multigpu-ipc-launch",
    ) -> None:
        """Validate co-residency (when cooperative) and launch on this rank's stream."""
        prepared = self.prepare_launch(
            loaded, binding, kernel_args, stream=stream, workspace=workspace
        )
        prepared.launch(
            synchronize=synchronize,
            watchdog_seconds=watchdog_seconds,
            watchdog_label=watchdog_label,
        )

    launch_kernel = launch

    def synchronize(
        self,
        stream: Any = None,
        *,
        watchdog_seconds: float = DEFAULT_WATCHDOG_SECONDS,
        watchdog_label: str = "multigpu-ipc-sync",
    ) -> None:
        """Synchronize this rank's CUDA stream under ``LaunchWatchdog`` protection."""
        th = _require_torch()
        th.cuda.set_device(self.device_id)
        stream_ptr = _resolve_stream_ptr(stream, self.device_id)
        with LaunchWatchdog(watchdog_label, seconds=watchdog_seconds):
            _check_cuda(
                self.cuda.cuStreamSynchronize(stream_ptr),
                f"cuStreamSynchronize(rank={self.rank}, dev={self.device_id})",
            )


__all__ = [
    "CUDA_SUCCESS",
    "CU_IPC_HANDLE_SIZE",
    "CU_IPC_MEM_LAZY_ENABLE_PEER_ACCESS",
    "CUipcMemHandle",
    "IpcLoadedKernel",
    "IpcSymmetricAllocation",
    "IpcWorkspace",
    "MultiGpuIpcProcessContext",
    "PreparedIpcLaunch",
    "build_combined_peer_table",
    "load_ipc_cuda_driver",
]
