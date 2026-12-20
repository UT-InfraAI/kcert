"""Shared symmetric-memory transport primitives for KCert multi-GPU runtimes.

Provides transport-agnostic base classes and guards shared by CUDA IPC
(``runtime/launch/multigpu_ipc.py``) and NVSHMEM IBGDA
(``runtime/launch/multigpu_ibgda.py``):

- ``BaseSymmetricAllocation``: alignment validation, zero-copy PyTorch tensor
  views via ``__cuda_array_interface__``, weakref tracking, ``zero_local``,
  and ``local_ptr`` / ``device_ptr`` / ``nbytes`` lifecycle properties.
- ``BaseLoadedKernel``: ``(CUmodule, CUfunction)`` management, dynamic shared
  memory opt-in validation (``ensure_dynamic_smem``), and idempotent ``unload``
  with subclass pre-unload hooks (e.g., ``nvshmemx_cumodule_finalize``).
- ``HostStreamBankReuseGuard``: ``HostStreamBankReuse`` stream-switch
  ``cudaEvent`` bridge with a single-integer steady-state fast path when
  staying on the same stream while preserving both pool-wide and per-bank
  cross-stream ``wait_event`` safety.
- ``BankPair``: generic 2-bank ping-pong symmetric staging pool.
"""
from __future__ import annotations

import ctypes
from dataclasses import dataclass, field
import math
from pathlib import Path
from typing import Any, Callable, Sequence
import weakref

try:
    import torch
except ImportError:  # pragma: no cover - torch is installed in runtime venv
    torch = None  # type: ignore[assignment]

from runtime.launch._cuda_driver import (
    CU_DEVICE_ATTRIBUTE_MAX_SHARED_MEMORY_PER_BLOCK_OPTIN,
    CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES,
    CU_FUNC_ATTRIBUTE_SHARED_SIZE_BYTES,
    check_cuda,
    resolve_stream_ptr,
    zero_device_memory,
)
from runtime.launch.multigpu import SIGNAL_ALIGNMENT, MultiGpuPlanRejected


def _require_torch(prefix: str = "symmetric_transport") -> Any:
    if torch is None:
        raise RuntimeError(f"{prefix} requires PyTorch with CUDA support")
    if not torch.cuda.is_available():
        raise RuntimeError(f"{prefix} requires CUDA-capable GPUs")
    return torch


def _dtype_to_cai_typestr(dtype: Any) -> tuple[str, bool]:
    """Map a PyTorch dtype to a ``__cuda_array_interface__`` typestr.

    Returns ``(typestr, reinterpret_bf16)`` where ``reinterpret_bf16`` is True
    when ``torch.bfloat16`` is viewed over a zero-copy ``<u2`` tensor.
    """
    th = _require_torch("symmetric_transport")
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


class BaseSymmetricAllocation:
    """Shared base class for symmetric device allocations (IPC & NVSHMEM IBGDA)."""

    _LOG_PREFIX: str = "symmetric_transport"

    def __init__(
        self,
        cuda: Any,
        *,
        nbytes: int,
        rank: int,
        world_size: int,
        device_id: int,
        group: Any = None,
        min_alignment: int = SIGNAL_ALIGNMENT,
    ) -> None:
        prefix = self._LOG_PREFIX
        if nbytes <= 0:
            raise MultiGpuPlanRejected(f"{prefix}: nbytes must be > 0, got {nbytes}")
        if world_size < 1:
            raise MultiGpuPlanRejected(f"{prefix}: world_size must be >= 1, got {world_size}")
        if not (0 <= rank < world_size):
            raise MultiGpuPlanRejected(
                f"{prefix}: rank {rank} out of range for world_size={world_size}"
            )
        if min_alignment <= 0 or (min_alignment & (min_alignment - 1)) != 0:
            raise MultiGpuPlanRejected(
                f"{prefix}: min_alignment must be a power of 2, got {min_alignment}"
            )

        self._cuda = cuda
        self.nbytes = int(nbytes)
        self.rank = int(rank)
        self.world_size = int(world_size)
        self.device_id = int(device_id)
        self._group = group
        self.min_alignment = int(min_alignment)
        self._local_ptr: int = 0
        self._closed: bool = False
        self._live_views: list[weakref.ref[Any]] = []

    def _register_local_ptr(
        self,
        ptr: int,
        *,
        alloc_kind: str = "local allocation",
        null_source: str = "allocator",
    ) -> int:
        """Validate non-null pointer and power-of-2 alignment; fail closed on mismatch."""
        ptr_i = int(ptr)
        if ptr_i == 0:
            raise RuntimeError(f"{self._LOG_PREFIX}: {null_source} returned null pointer")
        self._local_ptr = ptr_i
        if self._local_ptr % self.min_alignment != 0:
            self.close(barrier=False)
            raise MultiGpuPlanRejected(
                f"{self._LOG_PREFIX}: {alloc_kind} 0x{self._local_ptr:x} is not "
                f"{self.min_alignment}-byte aligned"
            )
        return self._local_ptr

    @property
    def closed(self) -> bool:
        return self._closed

    @property
    def local_ptr(self) -> int:
        if self._closed:
            raise RuntimeError(f"{self._LOG_PREFIX}: allocation has been closed")
        return self._local_ptr

    @property
    def device_ptr(self) -> int:
        """Alias for ``local_ptr``."""
        return self.local_ptr

    def zero_local(self, stream: Any = None, *, synchronize: bool = True) -> None:
        """Zero this rank's local device allocation."""
        if self._closed:
            raise RuntimeError(f"{self._LOG_PREFIX}: cannot zero a closed allocation")
        if torch is not None and torch.cuda.is_available():
            torch.cuda.set_device(self.device_id)
        stream_ptr = resolve_stream_ptr(stream, self.device_id, torch_mod=torch)
        zero_device_memory(
            self._cuda,
            self._local_ptr,
            self.nbytes,
            stream_ptr,
            synchronize=synchronize,
            prefix=self._LOG_PREFIX,
        )

    def local_tensor(self, dtype: Any, shape: int | Sequence[int]) -> Any:
        """Return a non-owning zero-copy PyTorch CUDA tensor view over ``self.local_ptr``.

        Warning:
            The returned tensor is a **non-owning** view whose underlying device
            memory is owned by this allocation. It is valid ONLY while this
            allocation remains open; accessing it after ``close()`` is a device
            memory use-after-free.
        """
        prefix = self._LOG_PREFIX
        if self._closed:
            raise RuntimeError(f"{prefix}: cannot create tensor view on a closed allocation")
        th = _require_torch(prefix)
        if isinstance(shape, int):
            shape_tuple = (int(shape),)
        else:
            shape_tuple = tuple(int(dim) for dim in shape)
        if any(dim < 0 for dim in shape_tuple):
            raise ValueError(f"{prefix}: tensor shape must be non-negative, got {shape_tuple}")

        typestr, is_bf16 = _dtype_to_cai_typestr(dtype)
        numel = math.prod(shape_tuple) if shape_tuple else 1
        elem_size = th.empty((), dtype=dtype).element_size()
        req_bytes = numel * elem_size
        if req_bytes > self.nbytes:
            raise ValueError(
                f"{prefix}: view {shape_tuple} of {dtype} requires {req_bytes} bytes, "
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
                f"{prefix}: zero-copy invariant violated: tensor.data_ptr()=0x{tensor.data_ptr():x} "
                f"!= local_ptr=0x{self._local_ptr:x}"
            )
        try:
            self._live_views = [r for r in self._live_views if r() is not None]
            self._live_views.append(weakref.ref(tensor))
        except TypeError:
            pass
        return tensor

    def close(self, *, barrier: bool = True) -> None:  # pragma: no cover - overridden by subclasses
        self._closed = True
        self._local_ptr = 0

    def __enter__(self) -> Any:
        return self

    def __exit__(self, exc_type: Any, exc_val: Any, exc_tb: Any) -> bool:
        self.close(barrier=(exc_type is None))
        return False


class BaseLoadedKernel:
    """Shared base class for per-rank ``(CUmodule, CUfunction)`` handles."""

    _LOG_PREFIX: str = "symmetric_transport"
    _KERNEL_LABEL: str = "Kernel"

    def __init__(
        self,
        cuda: Any,
        device_id: int,
        entry_point: str,
        cubin_sha256: str,
        module: ctypes.c_void_p,
        function: ctypes.c_void_p,
        *,
        cubin_path: Path | None = None,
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
            raise RuntimeError(f"{self._KERNEL_LABEL} {self.entry_point!r} has already been unloaded")
        return self.function

    def ensure_dynamic_smem(self, requested_bytes: int) -> None:
        """Validate and opt-in dynamic shared memory size for this function."""
        if requested_bytes <= self._configured_dynamic_smem:
            return
        if torch is not None and torch.cuda.is_available():
            torch.cuda.set_device(self.device_id)
        fn = self.get_function()
        maximum = ctypes.c_int()
        static = ctypes.c_int()
        check_cuda(
            self._cuda.cuDeviceGetAttribute(
                ctypes.byref(maximum),
                CU_DEVICE_ATTRIBUTE_MAX_SHARED_MEMORY_PER_BLOCK_OPTIN,
                self.device_id,
            ),
            f"cuDeviceGetAttribute(MAX_SHARED_MEMORY_PER_BLOCK_OPTIN, dev={self.device_id})",
            prefix=self._LOG_PREFIX,
            cuda=self._cuda,
        )
        check_cuda(
            self._cuda.cuFuncGetAttribute(
                ctypes.byref(static),
                CU_FUNC_ATTRIBUTE_SHARED_SIZE_BYTES,
                fn,
            ),
            f"cuFuncGetAttribute(SHARED_SIZE_BYTES, dev={self.device_id})",
            prefix=self._LOG_PREFIX,
            cuda=self._cuda,
        )
        if requested_bytes > maximum.value - static.value:
            raise MultiGpuPlanRejected(
                f"{self._LOG_PREFIX}: device {self.device_id} dynamic_smem_bytes={requested_bytes} "
                f"exceeds opt-in limit {maximum.value - static.value}"
            )
        check_cuda(
            self._cuda.cuFuncSetAttribute(
                fn,
                CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES,
                int(requested_bytes),
            ),
            f"cuFuncSetAttribute(MAX_DYNAMIC_SHARED_SIZE_BYTES, dev={self.device_id})",
            prefix=self._LOG_PREFIX,
            cuda=self._cuda,
        )
        self._configured_dynamic_smem = int(requested_bytes)

    def _pre_unload_module(self, mod: ctypes.c_void_p) -> Exception | None:
        """Optional subclass hook invoked BEFORE ``cuModuleUnload(mod)``."""
        return None

    def unload(self) -> None:
        """Unload this rank's ``CUmodule`` cleanly (idempotent)."""
        if self.unloaded:
            return
        self.unloaded = True
        if torch is not None and torch.cuda.is_available():
            torch.cuda.set_device(self.device_id)
        mod = self.module
        self.module = ctypes.c_void_p(0)
        if mod and mod.value:
            pre_err = self._pre_unload_module(mod)
            check_cuda(
                self._cuda.cuModuleUnload(mod),
                f"cuModuleUnload(dev={self.device_id}, entry={self.entry_point})",
                prefix=self._LOG_PREFIX,
                cuda=self._cuda,
            )
            if pre_err is not None:
                raise pre_err


def _stream_identity(stream: Any) -> int:
    """Return a canonical integer stream handle for cross-stream switch detection."""
    if stream is None:
        if torch is not None and torch.cuda.is_available():
            return int(torch.cuda.current_stream().cuda_stream)
        return 0
    if hasattr(stream, "cuda_stream"):
        return int(stream.cuda_stream)
    if isinstance(stream, ctypes.c_void_p):
        return int(stream.value or 0)
    return int(stream)


def _default_event_factory() -> Any:
    if torch is None or not torch.cuda.is_available():
        raise RuntimeError(
            "symmetric_transport: HostStreamBankReuseGuard requires PyTorch CUDA or an explicit event_factory"
        )
    return torch.cuda.Event(enable_timing=False)


class HostStreamBankReuseGuard:
    """Enforces the ``HostStreamBankReuse`` stream-switch ``cudaEvent`` bridge contract.

    In a multi-bank ping-pong symmetric staging pool, back-to-back launches on
    the **same** CUDA stream take a single-integer fast path (``cur_sid ==
    self._uniform_stream_id``, zero event waits). Whenever the active launch
    switches to a **different** CUDA stream (either pool-wide
    ``stream_id != last_stream_id`` or on the target bank
    ``stream_id != bank_stream[bank_idx]``), this guard inserts non-blocking
    GPU-side ``stream.wait_event(prev_event)`` bridge(s) BEFORE the new stream
    touches the symmetric bank or signal channel, preventing cross-stream
    WAR/RAW hazards without any CPU host synchronization.
    """

    def __init__(
        self,
        *,
        num_banks: int = 2,
        event_factory: Callable[[], Any] | None = None,
    ) -> None:
        if num_banks < 2:
            raise ValueError(f"HostStreamBankReuseGuard requires num_banks >= 2, got {num_banks}")
        self.num_banks = int(num_banks)
        self._event_factory = event_factory or _default_event_factory
        self._bank_seq: int = 0
        self._last_stream_id: int | None = None
        self._last_event: Any = None
        self._bank_last_stream_id: list[int | None] = [None] * self.num_banks
        self._bank_last_event: list[Any] = [None] * self.num_banks
        # Steady-state fast-path cache: >= 0 iff _last_stream_id and every touched
        # bank's last stream id equal _uniform_stream_id; -1 otherwise.
        self._uniform_stream_id: int = -1
        self.launches: int = 0
        self.stream_switches: int = 0
        self.bridge_waits: int = 0

    @property
    def bank_seq(self) -> int:
        return self._bank_seq

    @property
    def last_stream_id(self) -> int | None:
        return self._last_stream_id

    def next_bank_index(self) -> int:
        """Return the next ping-pong bank index (``0, 1, 0, 1, ...``)."""
        idx = self._bank_seq % self.num_banks
        self._bank_seq += 1
        return idx

    def _wait_event_on_stream(self, stream: Any, event: Any) -> None:
        if hasattr(stream, "wait_event"):
            stream.wait_event(event)
            return
        if torch is not None and torch.cuda.is_available():
            torch.cuda.current_stream().wait_event(event)
            return
        raise TypeError(
            f"Stream object {type(stream).__name__} does not support wait_event()"
        )

    def _record_event_on_stream(self, stream: Any, event: Any) -> None:
        if hasattr(event, "record"):
            event.record(stream)
            return
        if hasattr(stream, "record_event"):
            stream.record_event(event)
            return
        raise TypeError(
            f"Event object {type(event).__name__} does not support record()"
        )

    def before_launch(
        self,
        stream: Any,
        bank_idx: int,
        *,
        stream_id: int | None = None,
    ) -> bool:
        """Bridge cross-stream transitions onto ``stream`` before touching ``bank_idx``.

        Returns ``True`` iff at least one ``wait_event`` bridge was inserted.
        """
        if not (0 <= bank_idx < self.num_banks):
            raise IndexError(f"bank_idx {bank_idx} out of range for {self.num_banks} banks")
        cur_sid = stream_id if stream_id is not None else _stream_identity(stream)

        # Single-integer steady-state fast path: when every touched bank and the
        # pool itself were last used on cur_sid, CUDA stream FIFO guarantees ordering.
        if cur_sid == self._uniform_stream_id:
            return False

        events_to_wait: list[Any] = []
        switched = False

        # 1. Pool-wide stream switch (orders cross-bank epoch / signal handoff)
        if (
            self._last_stream_id is not None
            and cur_sid != self._last_stream_id
            and self._last_event is not None
        ):
            switched = True
            events_to_wait.append(self._last_event)

        # 2. Target-bank stream switch (orders prior copy-out on this exact bank)
        bank_sid = self._bank_last_stream_id[bank_idx]
        bank_ev = self._bank_last_event[bank_idx]
        if bank_sid is not None and cur_sid != bank_sid and bank_ev is not None:
            switched = True
            if bank_ev not in events_to_wait:
                events_to_wait.append(bank_ev)

        if switched:
            self.stream_switches += 1
            for ev in events_to_wait:
                self._wait_event_on_stream(stream, ev)
                self.bridge_waits += 1

        return switched

    def after_launch(
        self,
        stream: Any,
        bank_idx: int,
        *,
        stream_id: int | None = None,
    ) -> Any:
        """Record completion event on ``stream`` for ``bank_idx`` and pool state."""
        if not (0 <= bank_idx < self.num_banks):
            raise IndexError(f"bank_idx {bank_idx} out of range for {self.num_banks} banks")
        cur_sid = stream_id if stream_id is not None else _stream_identity(stream)
        ev = self._event_factory()
        self._record_event_on_stream(stream, ev)
        self._last_stream_id = cur_sid
        self._last_event = ev
        self._bank_last_stream_id[bank_idx] = cur_sid
        self._bank_last_event[bank_idx] = ev
        if cur_sid >= 0 and all(
            sid is None or sid == cur_sid for sid in self._bank_last_stream_id
        ):
            self._uniform_stream_id = cur_sid
        else:
            self._uniform_stream_id = -1
        self.launches += 1
        return ev

    def reset(self) -> None:
        """Reset recorded stream/event tracking (e.g., after an all-rank host sync)."""
        self._last_stream_id = None
        self._last_event = None
        self._bank_last_stream_id = [None] * self.num_banks
        self._bank_last_event = [None] * self.num_banks
        self._uniform_stream_id = -1

    def stats(self) -> dict[str, Any]:
        return {
            "num_banks": self.num_banks,
            "bank_seq": self._bank_seq,
            "launches": self.launches,
            "stream_switches": self.stream_switches,
            "bridge_waits": self.bridge_waits,
            "last_stream_id": self._last_stream_id,
        }


@dataclass
class BankPair:
    """Two-bank ping-pong symmetric staging pool with ``HostStreamBankReuseGuard``."""

    bucket_bytes: int
    stg_allocs: tuple[Any, Any]
    out_allocs: tuple[Any, Any] | None = None
    guard: HostStreamBankReuseGuard = field(default_factory=HostStreamBankReuseGuard)

    @property
    def bank_seq(self) -> int:
        return self.guard.bank_seq

    def next_bank_index(self) -> int:
        return self.guard.next_bank_index()

    def acquire_bank(self, stream: Any) -> tuple[int, Any, Any | None, bool]:
        """Advance ping-pong bank index and apply ``HostStreamBankReuse`` stream-switch bridge."""
        bidx = self.guard.next_bank_index()
        bridged = self.guard.before_launch(stream, bidx)
        stg = self.stg_allocs[bidx]
        out = self.out_allocs[bidx] if self.out_allocs is not None else None
        return bidx, stg, out, bridged

    def record_bank(self, stream: Any, bank_idx: int) -> Any:
        """Record completion event for ``bank_idx`` on ``stream`` after kernel enqueue."""
        return self.guard.after_launch(stream, bank_idx)

    def close(self, *, barrier: bool = True) -> None:
        allocs: list[Any] = list(self.stg_allocs)
        if self.out_allocs is not None:
            allocs.extend(self.out_allocs)
        for alloc in allocs:
            alloc.close(barrier=barrier)
        self.guard.reset()


__all__ = [
    "BankPair",
    "BaseLoadedKernel",
    "BaseSymmetricAllocation",
    "HostStreamBankReuseGuard",
    "_CudaArrayInterfaceView",
    "_default_event_factory",
    "_dtype_to_cai_typestr",
    "_stream_identity",
]
