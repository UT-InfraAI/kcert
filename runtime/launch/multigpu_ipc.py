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
from pathlib import Path
from typing import Any, Mapping, Sequence
import warnings

try:
    import torch
    import torch.distributed as dist
except ImportError:  # pragma: no cover - torch is installed in runtime venv
    torch = None  # type: ignore[assignment]
    dist = None  # type: ignore[assignment]

from runtime.launch._cuda_driver import (
    CUDA_SUCCESS,
    CU_DEVICE_ATTRIBUTE_MAX_SHARED_MEMORY_PER_BLOCK_OPTIN,
    CU_DEVICE_ATTRIBUTE_MULTICAST_SUPPORTED,
    CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES,
    CU_FUNC_ATTRIBUTE_SHARED_SIZE_BYTES,
    CU_IPC_HANDLE_SIZE,
    CU_IPC_MEM_LAZY_ENABLE_PEER_ACCESS,
    CUipcMemHandle,
    bind_cuda_driver as _bind_ipc_driver,
    check_cuda as _driver_check_cuda,
    load_cuda_driver as load_ipc_cuda_driver,
    open_ipc_mem_handle as _open_ipc_mem_handle,
    pack_kernel_arg as _pack_kernel_arg,
    resolve_stream_ptr as _driver_resolve_stream_ptr,
    restore_current_context as _restore_current_context,
    save_current_context as _save_current_context,
    sync_local_gpu as _driver_sync_local_gpu,
    zero_device_memory as _driver_zero_device_memory,
)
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
from runtime.launch.symmetric_transport import (
    BaseLoadedKernel,
    BaseSymmetricAllocation,
    _CudaArrayInterfaceView,
    _dtype_to_cai_typestr,
)


def _check_cuda(result: int, what: str) -> None:
    _driver_check_cuda(result, what, prefix="multigpu_ipc")


def _sync_local_gpu(cuda: Any, device_id: int) -> None:
    """Synchronize all in-flight local GPU work before unmapping or freeing IPC memory."""
    _driver_sync_local_gpu(cuda, device_id, torch_mod=torch, prefix="multigpu_ipc")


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


def _ptr_to_signed_i64(ptr: int) -> int:
    return ctypes.c_int64(int(ptr)).value


def _resolve_stream_ptr(stream: Any, device_id: int) -> ctypes.c_void_p:
    return _driver_resolve_stream_ptr(stream, device_id, torch_mod=torch)


def _zero_device_memory(
    cuda: Any,
    ptr: int,
    nbytes: int,
    stream_ptr: ctypes.c_void_p,
    *,
    synchronize: bool = True,
) -> None:
    _driver_zero_device_memory(
        cuda, ptr, nbytes, stream_ptr, synchronize=synchronize, prefix="multigpu_ipc"
    )


def supports_multicast(device_id: int = 0, *, cuda: Any = None) -> bool:
    """Return True iff ``device_id`` supports NVSwitch hardware multicast (``multimem``)."""
    try:
        drv = cuda if cuda is not None else load_ipc_cuda_driver()
        return (
            query_device_attribute(
                drv, CU_DEVICE_ATTRIBUTE_MULTICAST_SUPPORTED, int(device_id)
            )
            == 1
        )
    except Exception:
        return False


class IpcSymmetricAllocation(BaseSymmetricAllocation):
    """Dedicated ``cuMemAlloc_v2`` symmetric buffer exported & opened over CUDA IPC.

    Each rank allocates its own local ``cuMemAlloc_v2`` buffer (guaranteed
    >= 256-byte aligned and directly exportable via ``cuIpcGetMemHandle``),
    exchanges the 64-byte ``CUipcMemHandle`` across all ``W`` processes via
    ``torch.distributed.all_gather_object``, and opens every remote rank's
    handle via ``cuIpcOpenMemHandle`` with ``CU_IPC_MEM_LAZY_ENABLE_PEER_ACCESS``.
    """

    _LOG_PREFIX = "multigpu_ipc"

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
        super().__init__(
            cuda,
            nbytes=nbytes,
            rank=rank,
            world_size=world_size,
            device_id=device_id,
            group=group,
            min_alignment=min_alignment,
        )

        self._peer_ptrs: tuple[int, ...] = ()
        self._remote_ptrs: list[int] = []
        self._peer_ptrs_dev: Any = None
        self._exported_handle: bytes | None = None
        self._remote_closed: bool = False

        th.cuda.set_device(self.device_id)
        raw_ptr = ctypes.c_uint64()
        _check_cuda(
            self._cuda.cuMemAlloc_v2(ctypes.byref(raw_ptr), self.nbytes),
            f"cuMemAlloc_v2(nbytes={self.nbytes}, dev={self.device_id})",
        )
        self._register_local_ptr(
            int(raw_ptr.value),
            alloc_kind="local allocation",
            null_source="cuMemAlloc_v2",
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

    def rebind_group(self, group: Any) -> None:
        """Rebind the ``torch.distributed.ProcessGroup`` used for teardown barriers."""
        self._group = group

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


class IpcLoadedKernel(BaseLoadedKernel):
    """Single-process per-GPU ``(CUmodule, CUfunction)`` handle for a certified cubin."""

    _LOG_PREFIX = "multigpu_ipc"
    _KERNEL_LABEL = "Kernel"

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
        super().__init__(
            cuda=cuda,
            device_id=device_id,
            entry_point=entry_point,
            cubin_sha256=cubin_sha256,
            module=module,
            function=function,
            cubin_path=cubin_path,
            configured_dynamic_smem=configured_dynamic_smem,
        )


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

    def rebind_group(self, group: Any) -> None:
        """Rebind the ``torch.distributed.ProcessGroup`` across this workspace and its IPC allocations."""
        self._group = group
        self.payload_alloc.rebind_group(group)
        self.signal_alloc.rebind_group(group)
        for alloc in self.extra_allocs.values():
            alloc.rebind_group(group)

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

    def rebind_group(self, group: Any) -> None:
        """Rebind ``self.group`` when a cached IPC pool is reused for a freshly created ProcessGroup."""
        self.group = group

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
    "supports_multicast",
]
