"""Persistent 2-bank symmetric IPC and NVSHMEM IBGDA staging pools for ``kcert.dist``.

Consolidates ``_SymmetricStagingPool`` (NVLink CUDA IPC) and ``_IbgdaPool``
(multi-node NVSHMEM IBGDA) over Wave 1's shared ``HostStreamBankReuseGuard`` and
``BankPair`` primitives from ``runtime.launch.symmetric_transport``.
"""
from __future__ import annotations

from contextlib import contextmanager
from dataclasses import dataclass
import socket
import threading
from pathlib import Path
from typing import Any, Iterator, Sequence

try:
    import torch
    import torch.distributed as dist
    import torch.distributed.nn.functional as dist_nn_functional
except ImportError:  # pragma: no cover - torch is installed in runtime venv
    torch = None  # type: ignore[assignment]
    dist = None  # type: ignore[assignment]
    dist_nn_functional = None  # type: ignore[assignment]

from runtime.launch.multigpu import (
    SIGNAL_ALIGNMENT,
    U32_MAX,
    MultiGpuLaunchContract,
    SignalEpochManager,
)
from runtime.launch.multigpu_ibgda import (
    IbgdaSymmetricAllocation,
    MultiGpuIbgdaProcessContext,
)
from runtime.launch.multigpu_ipc import (
    IpcSymmetricAllocation,
    MultiGpuIpcProcessContext,
    build_combined_peer_table,
)
from runtime.launch.symmetric_transport import (
    BankPair,
    HostStreamBankReuseGuard,
    _stream_identity,
)

# ---------------------------------------------------------------------------
# Shared utilities, thread-local guard & saved torch.distributed references
# ---------------------------------------------------------------------------

_TLS = threading.local()


@contextmanager
def _internal_dist_guard() -> Iterator[None]:
    """Suppress patched ``torch.distributed`` interception for internal control-plane calls."""
    prev = getattr(_TLS, "in_internal", False)
    _TLS.in_internal = True
    try:
        yield
    finally:
        _TLS.in_internal = prev


def _in_internal_dist() -> bool:
    return bool(getattr(_TLS, "in_internal", False))


# Saved original torch.distributed functions captured once at import time
# before any monkey-patching occurs.
_ORIG_DIST_FUNCS: dict[str, Any] = {}
_ORIG_DIST_NN_FUNCS: dict[str, Any] = {}

_PATCHED_DIST_NAMES: tuple[str, ...] = (
    "all_reduce",
    "all_gather_into_tensor",
    "all_gather",
    "reduce_scatter_tensor",
    "reduce_scatter",
    "all_to_all_single",
    "all_to_all",
    "broadcast",
    "reduce",
    "scatter",
    "gather",
    "batch_isend_irecv",
    "isend",
    "irecv",
    "send",
    "recv",
    "all_gather_object",
    "broadcast_object_list",
)

_PATCHED_DIST_NN_NAMES: tuple[str, ...] = (
    "all_reduce",
    "all_gather",
    "all_to_all",
    "all_to_all_single",
    "reduce_scatter",
)


def _snapshot_original_dist() -> None:
    if dist is not None and not _ORIG_DIST_FUNCS:
        for name in _PATCHED_DIST_NAMES:
            if hasattr(dist, name):
                _ORIG_DIST_FUNCS[name] = getattr(dist, name)
    if dist_nn_functional is not None and not _ORIG_DIST_NN_FUNCS:
        for name in _PATCHED_DIST_NN_NAMES:
            if hasattr(dist_nn_functional, name):
                _ORIG_DIST_NN_FUNCS[name] = getattr(dist_nn_functional, name)


_snapshot_original_dist()


def _align_up(value: int, alignment: int) -> int:
    if value <= 0:
        return 0
    return ((value + alignment - 1) // alignment) * alignment


def _next_bucket_bytes(required_bytes: int, min_bucket: int = 65536) -> int:
    """Round ``required_bytes`` up to power-of-2 (<= 8 MiB) or 1 MiB multiples (> 8 MiB)."""
    n = max(int(required_bytes), int(min_bucket))
    if n > 8 * 1024 * 1024:
        return _align_up(n, 1024 * 1024)
    p = 1
    while p < n:
        p <<= 1
    return p


def _choose_grid(total_bytes: int, world_size: int) -> tuple[int, int]:
    """Choose cooperative (blocks, threads) staying safely within SM co-residency."""
    if total_bytes <= 16384:
        return 4, 128
    if total_bytes <= 262144:
        return 16, 256
    if total_bytes <= 1048576:
        return 32, 256
    return 64, 256


def _reduce_op_name(op: Any) -> str | None:
    """Normalize a ``torch.distributed.ReduceOp`` to ``'sum'|'max'|'min'|None``."""
    if dist is None:
        return None
    if op is None or op == dist.ReduceOp.SUM:
        return "sum"
    if op == dist.ReduceOp.MAX:
        return "max"
    if op == dist.ReduceOp.MIN:
        return "min"
    name = str(op).upper()
    if name.endswith("SUM") and "PREMUL" not in name:
        return "sum"
    if name.endswith("MAX"):
        return "max"
    if name.endswith("MIN"):
        return "min"
    return None


def _typed_dtype_name(dtype: Any, *, allow_f64: bool = False) -> str | None:
    """Map PyTorch dtype to ``multigpu_core`` typed collective dtype token."""
    if torch is None:
        return None
    if allow_f64 and dtype == torch.float64:
        return "f64"
    return {
        torch.float32: "f32",
        torch.bfloat16: "bf16",
        torch.float16: "f16",
        torch.int32: "i32",
        torch.int64: "i64",
    }.get(dtype)


def _ensure_aligned16_u8(
    pool: Any,
    u8_tensor: Any,
    *,
    comm_bank: int | None = None,
) -> Any:
    """Ensure a CUDA ``uint8`` tensor base pointer is 16-byte aligned for vec4 loads."""
    if not u8_tensor.is_contiguous():
        u8_tensor = u8_tensor.contiguous()
        if comm_bank is not None and getattr(pool, "_comm_stream", None) is not None:
            u8_tensor.record_stream(pool._comm_stream)
    n = int(u8_tensor.numel())
    if n > 0 and (int(u8_tensor.data_ptr()) % 16) != 0:
        if comm_bank is not None and hasattr(pool, "get_comm_scratch_u8"):
            scratch = pool.get_comm_scratch_u8(n, comm_bank)
        else:
            scratch = pool.get_local_scratch_u8(n)
        aligned = scratch[:n]
        aligned.copy_(u8_tensor, non_blocking=True)
        return aligned
    return u8_tensor


def _local_node_identity() -> str:
    """Return a stable per-host identity string to detect multi-node process groups."""
    host = socket.gethostname()
    try:
        boot_id = Path("/proc/sys/kernel/random/boot_id").read_text(encoding="ascii").strip()
        if boot_id:
            return f"{host}:{boot_id}"
    except OSError:
        pass
    return host


# ---------------------------------------------------------------------------
# Lightweight async Work handle for async_op=True
# ---------------------------------------------------------------------------


class _KCertWork:
    """Minimal ``torch.distributed.Work``-compatible handle for KCert async ops."""

    def __init__(
        self,
        *,
        event: Any = None,
        on_wait: Any = None,
        device_id: int | None = None,
    ) -> None:
        self._event = event
        self._on_wait = on_wait
        self._device_id = device_id
        self._completed = False

    def wait(self, timeout: Any = None) -> bool:
        if not self._completed:
            if self._event is not None and torch is not None and torch.cuda.is_available():
                dev = self._device_id if self._device_id is not None else torch.cuda.current_device()
                torch.cuda.current_stream(dev).wait_event(self._event)
            if self._on_wait is not None:
                cb = self._on_wait
                self._on_wait = None
                cb()
            self._completed = True
        return True

    def is_completed(self) -> bool:
        if self._completed:
            return True
        if self._event is not None:
            return bool(self._event.query())
        return True

    def synchronize(self) -> None:
        self.wait()
        if self._event is not None:
            self._event.synchronize()


# ---------------------------------------------------------------------------
# Bank pair types backed by runtime.launch.symmetric_transport.BankPair
# ---------------------------------------------------------------------------

_StgOnlyBankPair = BankPair


@dataclass
class _SymmetricBankPair(BankPair):
    """Two disjoint symmetric IPC staging+output banks with combined peer tables."""

    combined_tables: tuple[Any, Any] = (None, None)


@dataclass
class _GraphCollectiveSlot:
    """Graph-exclusive 2-bank symmetric staging, signal, and device-epoch slot for CUDA Graphs.

    Strictly isolated from eager ``SignalEpochManager`` and eager staging banks so
    captured multi-GPU CUDA Graphs can advance per-CTA device epochs with zero
    host scalar updates and zero ABA interference with eager collectives.
    """

    slot_id: int
    bucket_bytes: int
    blocks: int
    stg_b0: IpcSymmetricAllocation
    stg_b1: IpcSymmetricAllocation
    sig_alloc: IpcSymmetricAllocation
    dev_epochs: Any
    out_b0: IpcSymmetricAllocation | None = None
    out_b1: IpcSymmetricAllocation | None = None
    combined_tbl_b0: Any = None
    combined_tbl_b1: Any = None

    def all_allocs(self) -> tuple[IpcSymmetricAllocation, ...]:
        allocs: list[IpcSymmetricAllocation] = [self.stg_b0, self.stg_b1, self.sig_alloc]
        if self.out_b0 is not None:
            allocs.append(self.out_b0)
        if self.out_b1 is not None:
            allocs.append(self.out_b1)
        return tuple(allocs)

    def rebind_group(self, group: Any) -> None:
        for alloc in self.all_allocs():
            if hasattr(alloc, "rebind_group"):
                alloc.rebind_group(group)
            elif hasattr(alloc, "_group"):
                alloc._group = group

    def reset_local(self) -> None:
        if self.dev_epochs is not None:
            self.dev_epochs.zero_()
        self.sig_alloc.zero_local(synchronize=True)

    def close(self, *, barrier: bool = True) -> None:
        for alloc in self.all_allocs():
            alloc.close(barrier=barrier)


# ---------------------------------------------------------------------------
# Unified base staging pool + NVLink IPC & NVSHMEM IBGDA pools
# ---------------------------------------------------------------------------


class _BaseStagingPool:
    """Shared lifecycle, ``HostStreamBankReuseGuard``, and local scratch state."""

    def __init__(
        self,
        *,
        group: Any,
        rank: int,
        world_size: int,
        device_id: int,
        event_factory: Any = None,
        ranks_key: tuple[int, ...] = (),
    ) -> None:
        self.group = group
        self.rank = int(rank)
        self.world_size = int(world_size)
        self.device_id = int(device_id)
        self.ranks_key: tuple[int, ...] = tuple(int(r) for r in ranks_key)
        self._stream_guard = HostStreamBankReuseGuard(
            num_banks=2,
            event_factory=event_factory,
        )
        self._local_scratch: dict[int, Any] = {}
        self._comm_local_scratch: tuple[dict[int, Any], dict[int, Any]] = ({}, {})
        self._comm_stream: Any = None
        self._comm_scratch_seq: int = 0
        self._closed = False

    def rebind_group(self, group: Any) -> None:
        """Rebind ``self.group`` and ``self.ctx.group`` when a cached pool is reused."""
        self.group = group
        ctx = getattr(self, "ctx", None)
        if ctx is not None:
            if hasattr(ctx, "rebind_group"):
                ctx.rebind_group(group)
            else:
                ctx.group = group

    def _is_group_alive(self, pg: Any) -> bool:
        """Return False if a user subgroup has already been destroyed in ``torch.distributed``."""
        if dist is None or not dist.is_initialized():
            return False
        if pg is None or pg is dist.group.WORLD:
            return True
        c10d = getattr(dist, "distributed_c10d", None)
        pg_map = getattr(c10d, "_pg_map", None) if c10d is not None else None
        if isinstance(pg_map, dict) and pg not in pg_map:
            return False
        return True

    def _resolve_safe_close_group(self) -> tuple[Any, bool]:
        """Return ``(group_for_barrier, should_barrier)`` safe for ``close(barrier=True)``."""
        if self.world_size <= 1 or dist is None or not dist.is_initialized():
            return None, False
        try:
            global_ws = int(dist.get_world_size())
        except Exception:
            return None, False
        if (
            self.group is None
            or self.group is dist.group.WORLD
            or (self.ranks_key and self.ranks_key == tuple(range(global_ws)))
        ):
            return dist.group.WORLD, True
        if not self._is_group_alive(self.group):
            return None, False
        return self.group, True

    def _safe_close_barrier(self) -> None:
        """Execute a guarded teardown barrier that never hangs on destroyed user subgroups."""
        close_pg, do_barrier = self._resolve_safe_close_group()
        if not do_barrier:
            return
        try:
            dist.barrier(group=close_pg)
        except Exception:
            pass

    @property
    def stream_bridge_count(self) -> int:
        return self._stream_guard.stream_switches

    @property
    def comm_stream(self) -> Any:
        """Lazily allocate high-priority background CUDA comm stream (priority=-1)."""
        if self._comm_stream is None and torch is not None and torch.cuda.is_available():
            self._comm_stream = torch.cuda.Stream(device=self.device_id, priority=-1)
        return self._comm_stream

    @property
    def comm_stream_ptr(self) -> int:
        """Return integer ``cudaStream_t`` handle of ``comm_stream`` (or 0 if uncreated)."""
        cs = self._comm_stream
        return int(cs.cuda_stream) if cs is not None else 0

    def next_comm_scratch_bank(self) -> int:
        """Advance and return ping-pong index (0 or 1) for ``comm_stream`` local scratch."""
        bidx = self._comm_scratch_seq & 1
        self._comm_scratch_seq += 1
        return bidx

    def _alloc_local_scratch_u8(self, required_bytes: int) -> Any:
        bucket = _next_bucket_bytes(required_bytes, min_bucket=4096)
        buf = self._local_scratch.get(bucket)
        if buf is None:
            buf = torch.empty((bucket,), dtype=torch.uint8, device=f"cuda:{self.device_id}")
            self._local_scratch[bucket] = buf
        return buf

    def get_comm_scratch_u8(self, required_bytes: int, bank_idx: int = 0) -> Any:
        """Return 2-banked local scratch exclusively for ``comm_stream`` (never bridges caller_stream)."""
        bucket = _next_bucket_bytes(required_bytes, min_bucket=4096)
        bank = self._comm_local_scratch[bank_idx & 1]
        buf = bank.get(bucket)
        if buf is None:
            buf = torch.empty((bucket,), dtype=torch.uint8, device=f"cuda:{self.device_id}")
            bank[bucket] = buf
        return buf


class _SymmetricStagingPool(_BaseStagingPool):
    """Per-ProcessGroup persistent symmetric IPC staging + signal pool."""

    def __init__(
        self,
        *,
        group: Any,
        rank: int,
        world_size: int,
        device_id: int,
        num_signal_channels: int | None = None,
        max_ep_per_launch: int | None = None,
        event_factory: Any = None,
    ) -> None:
        super().__init__(
            group=group,
            rank=rank,
            world_size=world_size,
            device_id=device_id,
            event_factory=event_factory,
        )
        self.num_signal_channels = (
            int(num_signal_channels) if num_signal_channels is not None else max(8, 2 * self.world_size)
        )
        self.max_ep_per_launch = (
            int(max_ep_per_launch) if max_ep_per_launch is not None else max(4, self.world_size + 2)
        )

        with _internal_dist_guard():
            self.ctx = MultiGpuIpcProcessContext(
                rank=self.rank,
                world_size=self.world_size,
                device_id=self.device_id,
                group=self.group,
                require_native_atomics=True,
            )
            self._signal_allocs: dict[int, tuple[IpcSymmetricAllocation, SignalEpochManager]] = {}
            self._default_sig_alloc, self._default_ep_mgr = self._ensure_signal_pool(
                self.num_signal_channels
            )
            local_cap = 8 * 1024 * 1024
            if torch is not None and torch.cuda.is_available():
                try:
                    free_b, _total_b = torch.cuda.mem_get_info(self.device_id)
                    local_cap = max(
                        8 * 1024 * 1024,
                        min(96 * 1024 * 1024, (int(free_b) // 16) & ~(1024 * 1024 - 1)),
                    )
                except Exception:
                    local_cap = 8 * 1024 * 1024
            if self.world_size > 1 and dist is not None and dist.is_initialized() and torch is not None:
                cap_t = torch.tensor([local_cap], dtype=torch.int64, device=f"cuda:{self.device_id}")
                orig_ar = _ORIG_DIST_FUNCS.get("all_reduce", dist.all_reduce)
                orig_ar(cap_t, op=dist.ReduceOp.MIN, group=self.group)
                self.a2a_cap_bytes: int = int(cap_t.item())
            else:
                self.a2a_cap_bytes = int(local_cap)

        self._banks: dict[int, _SymmetricBankPair] = {}
        self._stg_banks: dict[int, BankPair] = {}
        self._varlen_meta_banks: BankPair | None = None
        self._varlen_stg_banks: BankPair | None = None
        self._varlen_send_counts_dev: tuple[Any, Any] | None = None
        self._varlen_fit_t: Any = None
        self._comm_grid_counter: Any = None
        self._varlen_bank_seq: int = 0
        self._eq_a2a_meta_cache: dict[int, tuple[Any, Any, Any]] = {}
        self._graph_slots: list[_GraphCollectiveSlot] = []
        # Streams that have enqueued work since their last recorded guard event.
        # Kept off the steady-state same-stream path (single int compare on
        # ``_stream_guard._uniform_stream_id``) and flushed lazily only on switch.
        self._dirty_streams: dict[int, Any] = {}

    def rebind_group(self, group: Any) -> None:
        """Rebind ``self.group``, ``self.ctx.group``, and all cached IPC allocations."""
        super().rebind_group(group)

        def _rebind_alloc(alloc: Any) -> None:
            if alloc is None:
                return
            if hasattr(alloc, "rebind_group"):
                alloc.rebind_group(group)
            elif hasattr(alloc, "_group"):
                alloc._group = group

        for pair in self._banks.values():
            for a in (*pair.stg_allocs, *pair.out_allocs):
                _rebind_alloc(a)
        for spair in self._stg_banks.values():
            for a in spair.stg_allocs:
                _rebind_alloc(a)
        for sig_alloc, _ in self._signal_allocs.values():
            _rebind_alloc(sig_alloc)
        if self._varlen_stg_banks is not None:
            for a in self._varlen_stg_banks.stg_allocs:
                _rebind_alloc(a)
        if self._varlen_meta_banks is not None:
            for a in self._varlen_meta_banks.stg_allocs:
                _rebind_alloc(a)
        for slot in self._graph_slots:
            slot.rebind_group(group)

    def allocate_graph_slot(
        self,
        required_bytes: int,
        blocks: int,
        *,
        need_out_banks: bool = False,
    ) -> _GraphCollectiveSlot:
        """Allocate a graph-exclusive 2-bank symmetric staging, signal, and device-epoch slot."""
        bucket = _next_bucket_bytes(max(int(required_bytes), 16))
        blk = max(1, int(blocks))
        sig_channels = 2 * blk
        sig_bytes = sig_channels * SIGNAL_ALIGNMENT
        with _internal_dist_guard():
            stg0 = self.ctx.allocate_symmetric(bucket, zero=False, barrier=False)
            stg1 = self.ctx.allocate_symmetric(bucket, zero=False, barrier=False)
            out0 = None
            out1 = None
            tbl0 = None
            tbl1 = None
            if need_out_banks:
                out0 = self.ctx.allocate_symmetric(bucket, zero=False, barrier=False)
                out1 = self.ctx.allocate_symmetric(bucket, zero=False, barrier=False)
                tbl0 = build_combined_peer_table([stg0, out0], device_id=self.device_id)
                tbl1 = build_combined_peer_table([stg1, out1], device_id=self.device_id)
            sig_alloc = self.ctx.allocate_symmetric(
                sig_bytes,
                zero=True,
                min_alignment=SIGNAL_ALIGNMENT,
                barrier=True,
            )
            check_list: list[tuple[IpcSymmetricAllocation, int]] = [(stg0, bucket), (stg1, bucket)]
            if out0 is not None and out1 is not None:
                check_list.extend([(out0, bucket), (out1, bucket)])
            for alloc, bbytes in check_list:
                contract = MultiGpuLaunchContract(
                    world_size=self.world_size,
                    buf_slots=max(1, bbytes // 4),
                    num_channels=sig_channels,
                    signal_bases=sig_alloc.peer_ptrs,
                    payload_bases=alloc.peer_ptrs,
                    payload_bytes=bbytes,
                    device_ids=self.ctx.peer_device_ids,
                    payload_extents=tuple(bbytes for _ in range(self.world_size)),
                    signal_stride_bytes=SIGNAL_ALIGNMENT,
                    signal_bytes=sig_alloc.nbytes,
                    launch_gen=0,
                    max_ep_per_launch=2,
                    require_native_atomics=True,
                )
                contract.validate(cuda=None)
        dev_epochs = torch.zeros((blk,), dtype=torch.int32, device=f"cuda:{self.device_id}")
        slot = _GraphCollectiveSlot(
            slot_id=len(self._graph_slots),
            bucket_bytes=bucket,
            blocks=blk,
            stg_b0=stg0,
            stg_b1=stg1,
            sig_alloc=sig_alloc,
            dev_epochs=dev_epochs,
            out_b0=out0,
            out_b1=out1,
            combined_tbl_b0=tbl0,
            combined_tbl_b1=tbl1,
        )
        self._graph_slots.append(slot)
        return slot

    def _flush_dirty_streams(self, exclude_sid: int) -> None:
        """Record tail events on previously active streams before switching away."""
        guard = self._stream_guard
        to_flush = [sid for sid in self._dirty_streams if sid != exclude_sid]
        for prev_sid in to_flush:
            prev_stream = self._dirty_streams.pop(prev_sid)
            ev = guard._event_factory()
            guard._record_event_on_stream(prev_stream, ev)
            if guard._last_stream_id == prev_sid:
                guard._last_event = ev
            if guard._uniform_stream_id == prev_sid:
                for i in range(guard.num_banks):
                    guard._bank_last_stream_id[i] = prev_sid
                    guard._bank_last_event[i] = ev
            else:
                for i, bsid in enumerate(guard._bank_last_stream_id):
                    if bsid == prev_sid:
                        guard._bank_last_event[i] = ev

    def bridge_stream(self, cur_stream: Any, stream_ptr: int, bank_idx: int = 0) -> None:
        """Enforce ``HostStreamBankReuse`` via ``HostStreamBankReuseGuard`` on stream switch.

        Steady-state same-stream callers check
        ``stream_ptr != pool._stream_guard._uniform_stream_id`` inline (single
        integer compare, zero event allocation or recording).
        """
        guard = self._stream_guard
        if stream_ptr == guard._uniform_stream_id:
            return
        bidx = bank_idx & 1
        if self._dirty_streams:
            self._flush_dirty_streams(exclude_sid=stream_ptr)
        guard.before_launch(cur_stream, bidx, stream_id=stream_ptr)
        # Update stream ownership without allocating/recording a throwaway pre-launch
        # cudaEvent: _flush_dirty_streams lazily records the post-launch tail event
        # upon switching away to another stream.
        guard._last_stream_id = stream_ptr
        guard._last_event = None
        guard._bank_last_stream_id[bidx] = stream_ptr
        guard._bank_last_event[bidx] = None
        if stream_ptr >= 0 and all(
            sid is None or sid == stream_ptr for sid in guard._bank_last_stream_id
        ):
            guard._uniform_stream_id = stream_ptr
        else:
            guard._uniform_stream_id = -1
        guard.launches += 1
        self._dirty_streams[stream_ptr] = cur_stream

    def _bridge_stream_switch(self, cur_stream: Any, stream_ptr: int) -> None:
        self.bridge_stream(cur_stream, stream_ptr, 0)

    def _validate_bank_contract(
        self,
        allocs_and_bytes: Sequence[tuple[IpcSymmetricAllocation, int]],
        sig_alloc: IpcSymmetricAllocation,
    ) -> None:
        """Validate ``MultiGpuLaunchContract`` across newly allocated symmetric banks."""
        for alloc, bbytes in allocs_and_bytes:
            contract = MultiGpuLaunchContract(
                world_size=self.world_size,
                buf_slots=max(1, bbytes // 4),
                num_channels=self.num_signal_channels,
                signal_bases=sig_alloc.peer_ptrs,
                payload_bases=alloc.peer_ptrs,
                payload_bytes=bbytes,
                device_ids=self.ctx.peer_device_ids,
                payload_extents=tuple(bbytes for _ in range(self.world_size)),
                signal_stride_bytes=SIGNAL_ALIGNMENT,
                signal_bytes=sig_alloc.nbytes,
                launch_gen=0,
                max_ep_per_launch=self.max_ep_per_launch,
                require_native_atomics=True,
            )
            contract.validate(cuda=None)

    def _ensure_signal_pool(
        self, num_channels: int
    ) -> tuple[IpcSymmetricAllocation, SignalEpochManager]:
        ch = max(int(num_channels), self.num_signal_channels)
        bucket_ch = 8
        while bucket_ch < ch:
            bucket_ch <<= 1
        existing = self._signal_allocs.get(bucket_ch)
        if existing is not None:
            return existing
        sig_bytes = bucket_ch * SIGNAL_ALIGNMENT
        with _internal_dist_guard():
            sig_alloc = self.ctx.allocate_symmetric(
                sig_bytes,
                zero=True,
                min_alignment=SIGNAL_ALIGNMENT,
                barrier=True,
            )
        ep_mgr = SignalEpochManager(
            world_size=self.world_size,
            num_channels=bucket_ch,
            max_ep_per_launch=self.max_ep_per_launch,
        )
        self._signal_allocs[bucket_ch] = (sig_alloc, ep_mgr)
        return sig_alloc, ep_mgr

    def acquire_signal_epoch(
        self,
        *,
        num_channels: int = 1,
        required_max_ep: int = 2,
    ) -> tuple[IpcSymmetricAllocation, SignalEpochManager, int]:
        """Return ``(signal_alloc, epoch_mgr, epoch_base)``, auto-resetting before u32 wrap."""
        if num_channels <= self.num_signal_channels:
            sig_alloc = self._default_sig_alloc
            ep_mgr = self._default_ep_mgr
        else:
            sig_alloc, ep_mgr = self._ensure_signal_pool(num_channels)
        if required_max_ep > ep_mgr.max_ep_per_launch:
            raise RuntimeError(
                f"kcert.distributed: kernel requires max_ep={required_max_ep} "
                f"> pool max_ep_per_launch={ep_mgr.max_ep_per_launch}"
            )
        if (ep_mgr.launch_gen + 2) * ep_mgr.max_ep_per_launch > U32_MAX:
            with _internal_dist_guard():
                self.ctx.synchronize(watchdog_label="kcert-dist-epoch-reset-pre")
                self.ctx.barrier()
                sig_alloc.zero_local(synchronize=True)
                self.ctx.barrier()
                ep_mgr.launch_gen = 0
                for g in range(ep_mgr.world_size):
                    for c in range(ep_mgr.num_channels):
                        ep_mgr.signal_init_bounds[g][c] = 0
                self._stream_guard.reset()
                self._dirty_streams.clear()
        _, epoch_base = ep_mgr.prepare_launch()
        return sig_alloc, ep_mgr, epoch_base

    def get_stg_bank_pair(self, required_bytes: int) -> tuple[BankPair, int]:
        """Return staging-only ``(bank_pair, bank_index)`` (2x lower VRAM for byte-copy ops)."""
        bucket = _next_bucket_bytes(required_bytes)
        pair = self._stg_banks.get(bucket)
        if pair is None:
            if bucket >= 4 * 1024 * 1024 and torch is not None and torch.cuda.is_available():
                torch.cuda.empty_cache()
            with _internal_dist_guard():
                stg0 = self.ctx.allocate_symmetric(bucket, zero=False, barrier=False)
                stg1 = self.ctx.allocate_symmetric(bucket, zero=False, barrier=True)
                sig_alloc, _ = self._ensure_signal_pool(self.num_signal_channels)
                self._validate_bank_contract(((stg0, bucket), (stg1, bucket)), sig_alloc)
            pair = BankPair(bucket_bytes=bucket, stg_allocs=(stg0, stg1))
            self._stg_banks[bucket] = pair
        return pair, pair.next_bank_index()

    def get_bank_pair(self, required_bytes: int) -> tuple[_SymmetricBankPair, int]:
        """Return ``(bank_pair, bank_index)`` with 2-bank ping-pong index ``0`` or ``1``."""
        bucket = _next_bucket_bytes(required_bytes)
        pair = self._banks.get(bucket)
        if pair is None:
            if bucket >= 4 * 1024 * 1024 and torch is not None and torch.cuda.is_available():
                torch.cuda.empty_cache()
            with _internal_dist_guard():
                stg0 = self.ctx.allocate_symmetric(bucket, zero=False, barrier=False)
                stg1 = self.ctx.allocate_symmetric(bucket, zero=False, barrier=False)
                out0 = self.ctx.allocate_symmetric(bucket, zero=False, barrier=False)
                out1 = self.ctx.allocate_symmetric(bucket, zero=False, barrier=True)
                sig_alloc, _ = self._ensure_signal_pool(self.num_signal_channels)
                self._validate_bank_contract(
                    ((stg0, bucket), (stg1, bucket), (out0, bucket), (out1, bucket)),
                    sig_alloc,
                )
                tbl0 = build_combined_peer_table([stg0, out0], device_id=self.device_id)
                tbl1 = build_combined_peer_table([stg1, out1], device_id=self.device_id)
            pair = _SymmetricBankPair(
                bucket_bytes=bucket,
                stg_allocs=(stg0, stg1),
                out_allocs=(out0, out1),
                combined_tables=(tbl0, tbl1),
            )
            self._banks[bucket] = pair
        return pair, pair.next_bank_index()

    def get_varlen_banks(
        self,
    ) -> tuple[IpcSymmetricAllocation, IpcSymmetricAllocation, Any]:
        """Lazily allocate & return ping-ponged ``(stg_alloc, meta_alloc, send_counts_dev)``."""
        if self._varlen_stg_banks is None or self._varlen_meta_banks is None:
            meta_bytes = max(256, 4 * self.world_size * self.world_size)
            stg_bytes = self.a2a_cap_bytes
            if stg_bytes >= 4 * 1024 * 1024 and torch is not None and torch.cuda.is_available():
                torch.cuda.empty_cache()
            with _internal_dist_guard():
                meta0 = self.ctx.allocate_symmetric(meta_bytes, zero=True, barrier=False)
                meta1 = self.ctx.allocate_symmetric(meta_bytes, zero=True, barrier=False)
                stg0 = self.ctx.allocate_symmetric(stg_bytes, zero=False, barrier=False)
                stg1 = self.ctx.allocate_symmetric(stg_bytes, zero=False, barrier=True)
                self._validate_bank_contract(
                    (
                        (meta0, meta_bytes),
                        (meta1, meta_bytes),
                        (stg0, stg_bytes),
                        (stg1, stg_bytes),
                    ),
                    self._default_sig_alloc,
                )
            self._varlen_meta_banks = BankPair(bucket_bytes=meta_bytes, stg_allocs=(meta0, meta1))
            self._varlen_stg_banks = BankPair(bucket_bytes=stg_bytes, stg_allocs=(stg0, stg1))
            self._varlen_send_counts_dev = (
                torch.zeros((self.world_size,), dtype=torch.int32, device=f"cuda:{self.device_id}"),
                torch.zeros((self.world_size,), dtype=torch.int32, device=f"cuda:{self.device_id}"),
            )
        bidx = self._varlen_bank_seq & 1
        self._varlen_bank_seq += 1
        return (
            self._varlen_stg_banks.stg_allocs[bidx],
            self._varlen_meta_banks.stg_allocs[bidx],
            self._varlen_send_counts_dev[bidx],
        )

    def get_comm_grid_counter_ptr(self) -> int:
        """Lazily allocate a separate 4-byte grid-barrier counter dedicated to ``comm_stream``."""
        if self._comm_grid_counter is None and torch is not None and torch.cuda.is_available():
            self._comm_grid_counter = torch.zeros(
                (1,), dtype=torch.int32, device=f"cuda:{self.device_id}"
            )
        return int(self._comm_grid_counter.data_ptr()) if self._comm_grid_counter is not None else 0

    def get_local_scratch_u8(self, required_bytes: int) -> Any:
        """Return a reusable local PyTorch CUDA ``uint8`` scratch buffer."""
        if torch is not None and torch.cuda.is_available():
            cur_stream = torch.cuda.current_stream(self.device_id)
            cur_ptr = int(cur_stream.cuda_stream)
            if self._comm_stream is not None and cur_ptr == int(self._comm_stream.cuda_stream):
                return self.get_comm_scratch_u8(required_bytes, self.next_comm_scratch_bank())
            if self._stream_guard.last_stream_id is not None:
                if cur_ptr != self._stream_guard._uniform_stream_id:
                    self.bridge_stream(cur_stream, cur_ptr, 0)
        return self._alloc_local_scratch_u8(required_bytes)

    def close(self, *, barrier: bool = True) -> None:
        if self._closed:
            return
        self._closed = True
        self._stream_guard.reset()
        self._dirty_streams.clear()
        with _internal_dist_guard():
            # Collect every real IPC allocation so we can sync once, close all remote
            # handles, run at most ONE guarded barrier (using WORLD when full-world
            # and skipping already-destroyed user subgroups), and free all local buffers.
            all_ipc_allocs: list[IpcSymmetricAllocation] = []
            if self._varlen_stg_banks is not None:
                all_ipc_allocs.extend(
                    a for a in self._varlen_stg_banks.stg_allocs if isinstance(a, IpcSymmetricAllocation)
                )
            if self._varlen_meta_banks is not None:
                all_ipc_allocs.extend(
                    a for a in self._varlen_meta_banks.stg_allocs if isinstance(a, IpcSymmetricAllocation)
                )
            for pair in self._banks.values():
                all_ipc_allocs.extend(
                    a for a in (*pair.stg_allocs, *pair.out_allocs) if isinstance(a, IpcSymmetricAllocation)
                )
            for spair in self._stg_banks.values():
                all_ipc_allocs.extend(
                    a for a in spair.stg_allocs if isinstance(a, IpcSymmetricAllocation)
                )
            for sig_alloc, _ in self._signal_allocs.values():
                if isinstance(sig_alloc, IpcSymmetricAllocation):
                    all_ipc_allocs.append(sig_alloc)
            for gslot in self._graph_slots:
                all_ipc_allocs.extend(
                    a for a in gslot.all_allocs() if isinstance(a, IpcSymmetricAllocation)
                )

            if all_ipc_allocs and torch is not None and torch.cuda.is_available():
                try:
                    torch.cuda.synchronize(self.device_id)
                except Exception:
                    pass
            for alloc in all_ipc_allocs:
                try:
                    alloc.close_remote_handles()
                except Exception:
                    pass
            if barrier:
                self._safe_close_barrier()

            if self._varlen_stg_banks is not None:
                self._varlen_stg_banks.close(barrier=False)
                self._varlen_stg_banks = None
            if self._varlen_meta_banks is not None:
                self._varlen_meta_banks.close(barrier=False)
                self._varlen_meta_banks = None
            self._varlen_send_counts_dev = None
            self._varlen_fit_t = None
            self._comm_grid_counter = None
            for pair in self._banks.values():
                pair.close(barrier=False)
            self._banks.clear()
            for spair in self._stg_banks.values():
                spair.close(barrier=False)
            self._stg_banks.clear()
            for sig_alloc, _ in self._signal_allocs.values():
                sig_alloc.close(barrier=False)
            self._signal_allocs.clear()
            for gslot in self._graph_slots:
                gslot.close(barrier=False)
            self._graph_slots.clear()
            self._local_scratch.clear()
            self._comm_local_scratch[0].clear()
            self._comm_local_scratch[1].clear()
            self._comm_stream = None
            self._eq_a2a_meta_cache.clear()
            self.ctx.close()


class _IbgdaPool(_BaseStagingPool):
    """Per-ProcessGroup persistent NVSHMEM IBGDA 2-bank symmetric staging + signal pool."""

    def __init__(
        self,
        *,
        group: Any,
        rank: int,
        world_size: int,
        device_id: int,
        cache_dir: Path | str | None = None,
        sm: str | None = None,
        ctx: MultiGpuIbgdaProcessContext | None = None,
        max_stg_bytes: int = 32 * 1024 * 1024,
        event_factory: Any = None,
    ) -> None:
        super().__init__(
            group=group,
            rank=rank,
            world_size=world_size,
            device_id=device_id,
            event_factory=event_factory,
        )
        self.max_stg_bytes = max(int(max_stg_bytes), 65536)
        self.cap_bytes = max(4096, (self.max_stg_bytes // max(1, self.world_size)) & ~15)

        with _internal_dist_guard():
            if ctx is not None:
                self.ctx = ctx
            else:
                self.ctx = MultiGpuIbgdaProcessContext(
                    rank=self.rank,
                    world_size=self.world_size,
                    device_id=self.device_id,
                    group=self.group,
                    sm=sm,
                    cache_dir=cache_dir,
                    event_factory=event_factory,
                )
            sig_bytes = max(SIGNAL_ALIGNMENT, self.world_size * 8)
            self.sym_sig: IbgdaSymmetricAllocation = self.ctx.allocate_symmetric(
                sig_bytes,
                zero=True,
                min_alignment=SIGNAL_ALIGNMENT,
                barrier=True,
            )

        self.sm: str = self.ctx.sm
        self._epoch: int = 0
        self._stg_banks: dict[int, BankPair] = {}
        self._src_banks: dict[int, BankPair] = {}

    @property
    def epoch(self) -> int:
        return self._epoch

    def next_epoch(self) -> int:
        """Advance and return monotonic ``i64`` epoch counter starting at ``1``."""
        self._epoch += 1
        return self._epoch

    def _ensure_bank_pair(self, cache: dict[int, BankPair], req_bytes: int) -> BankPair:
        bucket = _next_bucket_bytes(max(req_bytes, 16))
        pair = cache.get(bucket)
        if pair is None:
            with _internal_dist_guard():
                b0 = self.ctx.allocate_symmetric(bucket, zero=False, barrier=False)
                b1 = self.ctx.allocate_symmetric(bucket, zero=False, barrier=True)
            pair = BankPair(bucket_bytes=bucket, stg_allocs=(b0, b1))
            cache[bucket] = pair
        return pair

    def acquire_banks(
        self,
        stg_bytes: int,
        src_bytes: int,
        stream: Any,
    ) -> tuple[int, IbgdaSymmetricAllocation, IbgdaSymmetricAllocation]:
        """Select next ping-pong bank, apply ``HostStreamBankReuse`` bridge, and return buffers."""
        stg_pair = self._ensure_bank_pair(self._stg_banks, stg_bytes)
        src_pair = self._ensure_bank_pair(self._src_banks, src_bytes)
        bidx = self._stream_guard.next_bank_index()
        stream_ptr = _stream_identity(stream)
        self._stream_guard.before_launch(stream, bidx, stream_id=stream_ptr)
        return bidx, stg_pair.stg_allocs[bidx], src_pair.stg_allocs[bidx]

    def record_bank(self, stream: Any, bank_idx: int) -> Any:
        """Record completion event for ``bank_idx`` on ``stream`` after launch."""
        stream_ptr = _stream_identity(stream)
        return self._stream_guard.after_launch(stream, bank_idx, stream_id=stream_ptr)

    def get_local_scratch_u8(self, required_bytes: int, stream: Any = None) -> Any:
        """Return a reusable local PyTorch CUDA ``uint8`` scratch buffer with stream-switch guard."""
        if stream is None and torch is not None and torch.cuda.is_available():
            stream = torch.cuda.current_stream(self.device_id)
        if stream is not None and self._comm_stream is not None:
            if _stream_identity(stream) == int(self._comm_stream.cuda_stream):
                return self.get_comm_scratch_u8(required_bytes, self.next_comm_scratch_bank())
        guard = self._stream_guard
        if guard.last_stream_id is not None and stream is not None:
            cur_ptr = _stream_identity(stream)
            if cur_ptr != guard._uniform_stream_id:
                guard.before_launch(stream, 0, stream_id=cur_ptr)
        return self._alloc_local_scratch_u8(required_bytes)

    def close(self, *, barrier: bool = True) -> None:
        if self._closed:
            return
        self._closed = True
        with _internal_dist_guard():
            close_pg, can_barrier = self._resolve_safe_close_group()
            eff_barrier = bool(barrier and can_barrier)
            if close_pg is not None and hasattr(self.ctx, "group"):
                self.ctx.group = close_pg
            self._stg_banks.clear()
            self._src_banks.clear()
            self._local_scratch.clear()
            self._comm_local_scratch[0].clear()
            self._comm_local_scratch[1].clear()
            self._comm_stream = None
            self._stream_guard.reset()
            self.ctx.close(barrier=eff_barrier)


__all__ = [
    "BankPair",
    "HostStreamBankReuseGuard",
    "_BaseStagingPool",
    "_GraphCollectiveSlot",
    "_IbgdaPool",
    "_KCertWork",
    "_ORIG_DIST_FUNCS",
    "_ORIG_DIST_NN_FUNCS",
    "_PATCHED_DIST_NAMES",
    "_PATCHED_DIST_NN_NAMES",
    "_StgOnlyBankPair",
    "_SymmetricBankPair",
    "_SymmetricStagingPool",
    "_align_up",
    "_choose_grid",
    "_ensure_aligned16_u8",
    "_in_internal_dist",
    "_internal_dist_guard",
    "_local_node_identity",
    "_next_bucket_bytes",
    "_reduce_op_name",
    "_snapshot_original_dist",
    "_typed_dtype_name",
    "dist",
    "dist_nn_functional",
    "torch",
]
