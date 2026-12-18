"""Drop-in certified ``torch.distributed`` collective backend for KCert (Path B).

Dynamically intercepts ``torch.distributed.*`` and
``torch.distributed.nn.functional.*`` inside arbitrary PyTorch distributed
programs (including dynamic loops, rank branches, autograd, non-WORLD subgroups,
``async_op=True``, variable ``split_sizes``, ``N = 0`` empty tensors, ``N = 1``
scalars, and all PyTorch dtypes) and dispatches supported collectives to KCert's
compiled & sync-verified ``multigpu_core`` NVLink P2P kernels over persistent
cached ``MultiGpuIpcProcessContext`` 2-bank symmetric IPC pools.

Key runtime invariants:
1. **Zero per-call IPC allocation**: Symmetric staging/output/signal IPC buffers
   are allocated once per ``(ProcessGroup, bucket_bytes)`` (2-bank ping-ponged)
   during warmup and reused with zero host syncs and zero IPC handle exchanges.
2. **WAR-free back-to-back reuse**: 2-bank ping-ponging across consecutive calls
   on the active PyTorch CUDA stream guarantees peer P2P writes in Call ``k+1``
   target a disjoint bank while Call ``k``'s stream copy-out completes, and the
   all-peer ``.sys`` barrier in Call ``k+1`` orders Call ``k``'s copy-out before
   Call ``k+2`` reuses Bank ``k % 2``.
3. **Anti-ABA ``SignalEpochManager``**: Monotonic ``launch_gen`` epoch shifting
   with automatic all-rank host-synced reset before ``u32`` wrap-around.
4. **Honest provenance accounting**: ``backend.stats()`` separately tracks
   ``kcert_certified_calls``, ``kcert_fused_calls``, ``local_noop_calls``, and
   ``nccl_fallback_calls`` with explicit per-reason counts — never silently
   claiming certification when a call falls back to ``torch.distributed``.
"""
from __future__ import annotations

from contextlib import contextmanager
from dataclasses import dataclass, field
try:
    import fcntl
except ImportError:  # pragma: no cover - POSIX-only
    fcntl = None  # type: ignore[assignment]
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import threading
from typing import Any, Iterator, Mapping, Sequence

try:
    import torch
    import torch.distributed as dist
    import torch.distributed.nn.functional as dist_nn_functional
except ImportError:  # pragma: no cover - torch is installed in runtime venv
    torch = None  # type: ignore[assignment]
    dist = None  # type: ignore[assignment]
    dist_nn_functional = None  # type: ignore[assignment]

from runtime.backend.multigpu_build import (
    DEFAULT_PROFILE,
    compile_certified_multigpu_kernel,
    verify_multigpu_receipt,
)
from runtime.launch.multigpu import (
    SIGNAL_ALIGNMENT,
    U32_MAX,
    MultiGpuLaunchContract,
    SignalEpochManager,
)
from runtime.launch.multigpu_ipc import (
    IpcLoadedKernel,
    IpcSymmetricAllocation,
    MultiGpuIpcProcessContext,
    build_combined_peer_table,
)
from runtime.toolchain import ROOT


# Optional lazy import of runtime/backend/verify_emitted_sync.py (created in parallel).
def _load_sync_verifier() -> tuple[Any, Any]:
    try:
        from runtime.backend import verify_emitted_sync as _mod

        return (
            getattr(_mod, "verify_emitted_sync", None),
            getattr(_mod, "assert_emitted_sync_valid", None),
        )
    except ImportError:
        return None, None


def default_multigpu_core_path() -> Path:
    """Resolve the ``multigpu_core`` compiler binary path."""
    env = os.environ.get("KCERT_MULTIGPU_CORE")
    if env:
        return Path(env).expanduser().resolve()
    bundled = Path(__file__).resolve().parent / "_bin" / "multigpu_core"
    if bundled.is_file():
        return bundled
    return (ROOT / "outputs" / "public" / "multigpu_core").resolve()


def _default_cache_dir() -> Path:
    env = os.environ.get("KCERT_MULTIGPU_CACHE_DIR")
    if env:
        return Path(env).expanduser().resolve()
    uid = os.getuid() if hasattr(os, "getuid") else 0
    return Path(tempfile.gettempdir()) / f"kcert_multigpu_cache_{uid}"


def _next_bucket_bytes(required_bytes: int, min_bucket: int = 65536) -> int:
    """Round ``required_bytes`` up to power-of-2 (<= 8 MiB) or 1 MiB multiples (> 8 MiB)."""
    n = max(int(required_bytes), int(min_bucket))
    if n > 8 * 1024 * 1024:
        return _align_up(n, 1024 * 1024)
    p = 1
    while p < n:
        p <<= 1
    return p


def _align_up(value: int, alignment: int) -> int:
    if value <= 0:
        return 0
    return ((value + alignment - 1) // alignment) * alignment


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


def _typed_dtype_name(dtype: Any) -> str | None:
    """Map PyTorch dtype to ``multigpu_core`` typed collective dtype token."""
    if torch is None:
        return None
    mapping = {
        torch.float32: "f32",
        torch.bfloat16: "bf16",
        torch.float16: "f16",
        torch.int32: "i32",
        torch.int64: "i64",
    }
    return mapping.get(dtype)


def _ensure_aligned16_u8(pool: Any, u8_tensor: Any) -> Any:
    """Ensure a CUDA ``uint8`` tensor base pointer is 16-byte aligned for vec4 loads."""
    if not u8_tensor.is_contiguous():
        u8_tensor = u8_tensor.contiguous()
    n = int(u8_tensor.numel())
    if n > 0 and (int(u8_tensor.data_ptr()) % 16) != 0:
        scratch = pool.get_local_scratch_u8(n)
        aligned = scratch[:n]
        aligned.copy_(u8_tensor, non_blocking=True)
        return aligned
    return u8_tensor


def _is_f16_sum_reduction_args(args_tuple: tuple[str, ...]) -> bool:
    """Return True if ``args_tuple`` compiles an FP16 sum reduction with bounded-sum precondition."""
    if len(args_tuple) < 2 or args_tuple[0] != "compile":
        return False
    sub = args_tuple[1]
    if sub == "twoshot_allreduce_f16":
        return True
    if sub in ("allreduce_typed", "reducescatter_typed") and len(args_tuple) >= 8:
        return args_tuple[6] == "f16" and args_tuple[7] == "sum"
    if sub == "reduce_typed" and len(args_tuple) >= 9:
        return args_tuple[7] == "f16" and args_tuple[8] == "sum"
    return False


# Thread-local reentrancy guard so internal IPC / control-plane dist calls
# never re-enter patched wrappers or pollute user provenance stats.
_TLS = threading.local()


@contextmanager
def _internal_dist_guard() -> Iterator[None]:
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


# ---------------------------------------------------------------------------
# Lightweight async Work handle for async_op=True
# ---------------------------------------------------------------------------


class _KCertWork:
    """Minimal ``torch.distributed.Work``-compatible handle for KCert async ops.

    All KCert GPU operations are enqueued asynchronously on the caller's active
    CUDA stream. ``wait()`` records completion / runs any deferred copy-out
    hook (if attached) on the current stream so subsequent stream ops observe
    the completed collective result without blocking the CPU host thread.
    """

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
# Compiled kernel cache & multigpu_core capability probe
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class _CompiledCollectiveArtifact:
    key: str
    kernel_args: tuple[str, ...]
    cubin_path: Path
    cubin_sha256: str
    binding: dict[str, Any]
    compiler_provenance: dict[str, Any]
    sync_verified: bool | None
    sass_has_sys_ops: bool | None


_CORE_CAPABILITY_CACHE: dict[Path, frozenset[str]] = {}


def probe_multigpu_core_subcommands(core_path: Path | None = None) -> frozenset[str]:
    """Inspect ``multigpu_core --help`` and return the set of supported subcommands."""
    exe = (core_path or default_multigpu_core_path()).expanduser().resolve()
    cached = _CORE_CAPABILITY_CACHE.get(exe)
    if cached is not None:
        return cached
    if not exe.is_file():
        _CORE_CAPABILITY_CACHE[exe] = frozenset()
        return frozenset()
    proc = subprocess.run([str(exe), "--help"], capture_output=True, text=True)
    text = (proc.stdout or "") + "\n" + (proc.stderr or "")
    subcmds: set[str] = set()
    for line in text.splitlines():
        parts = line.strip().split()
        if len(parts) >= 3 and parts[0] == "multigpu_core" and parts[1] == "compile":
            subcmds.add(parts[2])
        elif len(parts) >= 2 and parts[0] == "multigpu_core":
            subcmds.add(parts[1])
    result = frozenset(subcmds)
    _CORE_CAPABILITY_CACHE[exe] = result
    return result


# ---------------------------------------------------------------------------
# Persistent 2-bank symmetric IPC staging pool per ProcessGroup
# ---------------------------------------------------------------------------


@dataclass
class _StgOnlyBankPair:
    """Two disjoint symmetric IPC staging banks (no unused ``out`` allocation)."""

    bucket_bytes: int
    stg_allocs: tuple[IpcSymmetricAllocation, IpcSymmetricAllocation]
    bank_seq: int = 0

    def next_bank_index(self) -> int:
        idx = self.bank_seq & 1
        self.bank_seq += 1
        return idx

    def close(self, *, barrier: bool = True) -> None:
        for alloc in self.stg_allocs:
            alloc.close(barrier=barrier)


@dataclass
class _SymmetricBankPair:
    """Two disjoint symmetric IPC banks for WAR-free zero-host-sync ping-pong."""

    bucket_bytes: int
    stg_allocs: tuple[IpcSymmetricAllocation, IpcSymmetricAllocation]
    out_allocs: tuple[IpcSymmetricAllocation, IpcSymmetricAllocation]
    combined_tables: tuple[Any, Any]
    bank_seq: int = 0

    def next_bank_index(self) -> int:
        idx = self.bank_seq & 1
        self.bank_seq += 1
        return idx

    def close(self, *, barrier: bool = True) -> None:
        for alloc in (*self.stg_allocs, *self.out_allocs):
            alloc.close(barrier=barrier)


class _SymmetricStagingPool:
    """Per-ProcessGroup persistent symmetric IPC staging + signal pool.

    Allocated lazily on first collective call for a group, then reused across
    hundreds of warmup + timed iterations with zero host syncs and zero IPC
    handle exchanges.
    """

    def __init__(
        self,
        *,
        group: Any,
        rank: int,
        world_size: int,
        device_id: int,
        num_signal_channels: int | None = None,
        max_ep_per_launch: int | None = None,
    ) -> None:
        self.group = group
        self.rank = int(rank)
        self.world_size = int(world_size)
        self.device_id = int(device_id)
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
            self._ensure_signal_pool(self.num_signal_channels)

        self._banks: dict[int, _SymmetricBankPair] = {}
        self._stg_banks: dict[int, _StgOnlyBankPair] = {}
        self._local_scratch: dict[int, Any] = {}
        self._eq_a2a_meta_cache: dict[int, tuple[Any, Any, Any]] = {}
        self._bank_seq: int = 0
        self._closed = False

    def _ensure_signal_pool(
        self, num_channels: int
    ) -> tuple[IpcSymmetricAllocation, SignalEpochManager]:
        ch = max(int(num_channels), self.num_signal_channels)
        # Bucket channel count to power-of-2 so we rarely allocate new signal pools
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
        sig_alloc, ep_mgr = self._ensure_signal_pool(num_channels)
        if required_max_ep > ep_mgr.max_ep_per_launch:
            raise RuntimeError(
                f"kcert.distributed: kernel requires max_ep={required_max_ep} "
                f"> pool max_ep_per_launch={ep_mgr.max_ep_per_launch}"
            )
        # Auto-reset cleanly via host-synced all-rank reset if approaching u32 wrap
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
        _, epoch_base = ep_mgr.prepare_launch()
        return sig_alloc, ep_mgr, epoch_base

    def get_stg_bank_pair(self, required_bytes: int) -> tuple[_StgOnlyBankPair, int]:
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
                for alloc in (stg0, stg1):
                    contract = MultiGpuLaunchContract(
                        world_size=self.world_size,
                        buf_slots=max(1, bucket // 4),
                        num_channels=self.num_signal_channels,
                        signal_bases=sig_alloc.peer_ptrs,
                        payload_bases=alloc.peer_ptrs,
                        payload_bytes=bucket,
                        device_ids=self.ctx.peer_device_ids,
                        payload_extents=tuple(bucket for _ in range(self.world_size)),
                        signal_stride_bytes=SIGNAL_ALIGNMENT,
                        signal_bytes=sig_alloc.nbytes,
                        launch_gen=0,
                        max_ep_per_launch=self.max_ep_per_launch,
                        require_native_atomics=True,
                    )
                    contract.validate(cuda=None)
            pair = _StgOnlyBankPair(
                bucket_bytes=bucket,
                stg_allocs=(stg0, stg1),
            )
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
                # Validate MultiGpuLaunchContract against default signal pool
                sig_alloc, _ = self._ensure_signal_pool(self.num_signal_channels)
                for alloc in (stg0, stg1, out0, out1):
                    contract = MultiGpuLaunchContract(
                        world_size=self.world_size,
                        buf_slots=max(1, bucket // 4),
                        num_channels=self.num_signal_channels,
                        signal_bases=sig_alloc.peer_ptrs,
                        payload_bases=alloc.peer_ptrs,
                        payload_bytes=bucket,
                        device_ids=self.ctx.peer_device_ids,
                        payload_extents=tuple(bucket for _ in range(self.world_size)),
                        signal_stride_bytes=SIGNAL_ALIGNMENT,
                        signal_bytes=sig_alloc.nbytes,
                        launch_gen=0,
                        max_ep_per_launch=self.max_ep_per_launch,
                        require_native_atomics=True,
                    )
                    contract.validate(cuda=None)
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

    def get_local_scratch_u8(self, required_bytes: int) -> Any:
        """Return a reusable local PyTorch CUDA ``uint8`` scratch buffer."""
        bucket = _next_bucket_bytes(required_bytes, min_bucket=4096)
        buf = self._local_scratch.get(bucket)
        if buf is None:
            buf = torch.empty((bucket,), dtype=torch.uint8, device=f"cuda:{self.device_id}")
            self._local_scratch[bucket] = buf
        return buf

    def close(self, *, barrier: bool = True) -> None:
        if self._closed:
            return
        self._closed = True
        with _internal_dist_guard():
            for pair in self._banks.values():
                pair.close(barrier=barrier)
            self._banks.clear()
            for spair in self._stg_banks.values():
                spair.close(barrier=barrier)
            self._stg_banks.clear()
            for sig_alloc, _ in self._signal_allocs.values():
                sig_alloc.close(barrier=barrier)
            self._signal_allocs.clear()
            self._local_scratch.clear()
            self.ctx.close()


# ---------------------------------------------------------------------------
# Provenance statistics ledger
# ---------------------------------------------------------------------------


@dataclass
class ProvenanceStats:
    """Honest accounting of every intercepted distributed call."""

    kcert_certified_calls: int = 0
    kcert_fused_calls: int = 0
    local_noop_calls: int = 0
    nccl_fallback_calls: int = 0
    fallback_reasons: dict[str, int] = field(default_factory=dict)
    ops_by_kind: dict[str, int] = field(default_factory=dict)
    compiled_kernels: list[dict[str, Any]] = field(default_factory=list)

    def record_certified(self, op_name: str, *, fused: bool = False) -> None:
        if fused:
            self.kcert_fused_calls += 1
        else:
            self.kcert_certified_calls += 1
        self.ops_by_kind[op_name] = self.ops_by_kind.get(op_name, 0) + 1

    def record_noop(self, op_name: str) -> None:
        self.local_noop_calls += 1
        key = f"noop:{op_name}"
        self.ops_by_kind[key] = self.ops_by_kind.get(key, 0) + 1

    def record_fallback(self, op_name: str, reason: str) -> None:
        self.nccl_fallback_calls += 1
        key = f"{op_name}:{reason}"
        self.fallback_reasons[key] = self.fallback_reasons.get(key, 0) + 1

    def to_dict(self) -> dict[str, Any]:
        return {
            "kcert_certified_calls": self.kcert_certified_calls,
            "kcert_fused_calls": self.kcert_fused_calls,
            "local_noop_calls": self.local_noop_calls,
            "nccl_fallback_calls": self.nccl_fallback_calls,
            "fallback_reasons": dict(self.fallback_reasons),
            "ops_by_kind": dict(self.ops_by_kind),
            "compiled_kernels": list(self.compiled_kernels),
        }


# ---------------------------------------------------------------------------
# Main KCertDistributedBackend
# ---------------------------------------------------------------------------


class KCertDistributedBackend:
    """Drop-in certified collective backend over ``MultiGpuIpcProcessContext``."""

    def __init__(
        self,
        *,
        core_path: Path | str | None = None,
        profile: str = DEFAULT_PROFILE,
        cache_dir: Path | str | None = None,
        disassemble: bool = False,
        fp16_max_abs_sum: int = 32768,
    ) -> None:
        self.core_path = (
            Path(core_path).expanduser().resolve()
            if core_path is not None
            else default_multigpu_core_path()
        )
        self.profile = str(profile)
        self.cache_dir = (
            Path(cache_dir).expanduser().resolve()
            if cache_dir is not None
            else _default_cache_dir()
        )
        self.disassemble = bool(disassemble)
        self.fp16_max_abs_sum = int(fp16_max_abs_sum)
        self._capabilities: frozenset[str] = probe_multigpu_core_subcommands(self.core_path)
        self._pools: dict[tuple[int, ...], _SymmetricStagingPool] = {}
        self._compiled: dict[tuple[str, ...], _CompiledCollectiveArtifact] = {}
        self._loaded: dict[tuple[int, str], IpcLoadedKernel] = {}
        self._prepared_launches: dict[tuple[int, str], Any] = {}
        self._alloc_u8_cache: dict[int, Any] = {}
        self._group_cache: dict[int, tuple[Any, int, int, tuple[int, ...]]] = {}
        self._stats = ProvenanceStats()
        self._active_patches: int = 0
        self._patch_lock = threading.RLock()

    @property
    def capabilities(self) -> frozenset[str]:
        return self._capabilities

    def stats(self) -> dict[str, Any]:
        """Return a snapshot dict of exact certified/fused/noop/fallback counts."""
        return self._stats.to_dict()

    def reset_stats(self) -> None:
        self._stats = ProvenanceStats()

    def close(self, *, barrier: bool = True) -> None:
        """Cleanly release all cached IPC pools and loaded cubins."""
        self._prepared_launches.clear()
        self._alloc_u8_cache.clear()
        self._group_cache.clear()
        self._loaded.clear()
        for pool in list(self._pools.values()):
            pool.close(barrier=barrier)
        self._pools.clear()

    def _alloc_u8_view(self, alloc: IpcSymmetricAllocation) -> Any:
        key = id(alloc)
        buf = self._alloc_u8_cache.get(key)
        if buf is None:
            buf = alloc.local_tensor(torch.uint8, (alloc.nbytes,))
            self._alloc_u8_cache[key] = buf
        return buf

    # ------------------------------------------------------------------
    # Group & pool resolution
    # ------------------------------------------------------------------

    def _resolve_group(self, group: Any) -> tuple[Any, int, int, tuple[int, ...]]:
        """Return ``(pg, group_rank, world_size, canonical_ranks_key)``.

        Keying persistent IPC pools by the canonical global rank tuple (rather than
        ``id(pg)``) lets programs that create transient ``dist.new_group(ranks)``
        handles inside loops (e.g., PKB #48 ``48_fsdp_and_tp``) reuse the same
        symmetric IPC pool across all iterations with zero IPC handle leaks.
        """
        if group is None:
            cached = self._group_cache.get(0)
            if cached is not None:
                return cached
        else:
            cached = self._group_cache.get(id(group))
            if cached is not None and cached[0] is group:
                return cached
        if dist is None or not dist.is_initialized():
            return group, 0, 1, (0,)
        pg = group if group is not None else dist.group.WORLD
        ws = int(dist.get_world_size(group=pg))
        rk = int(dist.get_rank(group=pg))
        if pg is dist.group.WORLD:
            rkey = tuple(range(ws))
        else:
            rkey = tuple(int(r) for r in dist.get_process_group_ranks(pg))
        res = (pg, rk, ws, rkey)
        if group is None:
            self._group_cache[0] = res
        elif len(self._group_cache) < 64:
            self._group_cache[id(group)] = res
        return res

    def _to_group_rank(self, group: Any, global_rank: int) -> int:
        if dist is None or not dist.is_initialized():
            return int(global_rank)
        if group is None or group is dist.group.WORLD:
            return int(global_rank)
        if hasattr(dist, "get_group_rank"):
            return int(dist.get_group_rank(group, int(global_rank)))
        ranks = dist.get_process_group_ranks(group)
        return int(ranks.index(int(global_rank)))

    def _group_rank0_global(self, group: Any) -> int:
        if dist is None or not dist.is_initialized():
            return 0
        if group is None or group is dist.group.WORLD:
            return 0
        if hasattr(dist, "get_global_rank"):
            return int(dist.get_global_rank(group, 0))
        return int(dist.get_process_group_ranks(group)[0])

    def _get_pool(self, group: Any, device_id: int) -> _SymmetricStagingPool:
        pg, rk, ws, key = self._resolve_group(group)
        pool = self._pools.get(key)
        if pool is None:
            pool = _SymmetricStagingPool(
                group=pg,
                rank=rk,
                world_size=ws,
                device_id=device_id,
            )
            self._pools[key] = pool
        return pool

    # ------------------------------------------------------------------
    # Multi-rank race-free compilation + sync verification + caching
    # ------------------------------------------------------------------

    def _get_or_compile(
        self,
        kernel_args: Sequence[str],
        *,
        group: Any,
        pool: _SymmetricStagingPool,
    ) -> tuple[_CompiledCollectiveArtifact, IpcLoadedKernel]:
        args_tuple = tuple(str(a) for a in kernel_args)
        art = self._compiled.get(args_tuple)
        if art is None:
            art = self._compile_coordinated(args_tuple, group=group, pool=pool)
            self._compiled[args_tuple] = art
            rec_entry: dict[str, Any] = {
                "kernel_args": list(art.kernel_args),
                "entry_point": art.binding.get("entry_point"),
                "cubin_sha256": art.cubin_sha256,
                "sync_verified": art.sync_verified,
                "sass_has_sys_ops": art.sass_has_sys_ops,
            }
            if _is_f16_sum_reduction_args(art.kernel_args):
                rec_entry["fp16_sum_precondition_max_abs"] = self.fp16_max_abs_sum
            self._stats.compiled_kernels.append(rec_entry)

        load_key = (pool.device_id, art.key)
        loaded = self._loaded.get(load_key)
        if loaded is None or loaded.unloaded:
            loaded = pool.ctx.load_cubin(
                art.cubin_path,
                art.binding["entry_point"],
                expected_sha256=art.cubin_sha256,
                dynamic_smem_bytes=int(art.binding.get("dynamic_smem_bytes", 0)),
            )
            self._loaded[load_key] = loaded
        return art, loaded

    def _compile_coordinated(
        self,
        args_tuple: tuple[str, ...],
        *,
        group: Any,
        pool: _SymmetricStagingPool,
    ) -> _CompiledCollectiveArtifact:
        core_stat = self.core_path.stat()
        key_payload = json.dumps(
            {
                "core": str(self.core_path),
                "mtime_ns": core_stat.st_mtime_ns,
                "size": core_stat.st_size,
                "profile": self.profile,
                "disassemble": self.disassemble,
                "args": list(args_tuple),
            },
            sort_keys=True,
        ).encode("utf-8")
        key = hashlib.sha256(key_payload).hexdigest()[:24]
        dest_dir = self.cache_dir / key

        def _load_existing_receipt(d: Path) -> _CompiledCollectiveArtifact | None:
            bp = d / "build.json"
            mp = d / "cache_meta.json"
            if not bp.is_file() or not mp.is_file():
                return None
            try:
                cache_meta = json.loads(mp.read_text(encoding="utf-8"))
                if cache_meta.get("sync_verified") is not True:
                    return None
                rec = verify_multigpu_receipt(bp)
                cubin_info = rec["files"]["cubin"]
                cubin_path = Path(cubin_info["path"])
                if not cubin_path.is_file():
                    return None
                sass_has_sys = cache_meta.get("sass_has_sys_ops")
                if sass_has_sys is None and isinstance(rec.get("sass_audit"), dict):
                    sass_has_sys = rec["sass_audit"].get("has_sys_scope_ops")
                return _CompiledCollectiveArtifact(
                    key=key,
                    kernel_args=args_tuple,
                    cubin_path=cubin_path,
                    cubin_sha256=str(cubin_info["sha256"]),
                    binding=dict(rec["binding"]),
                    compiler_provenance=dict(rec.get("compiler_provenance", {})),
                    sync_verified=True,
                    sass_has_sys_ops=sass_has_sys,
                )
            except Exception:
                return None

        # Rank 0 checks the on-disk cache (and compiles on miss), then broadcasts
        # metadata to all ranks so no rank can ever skip the broadcast_object_list
        # collective due to a concurrent disk-cache race.
        meta_box: list[Any] = [None]
        if pool.rank == 0:
            try:
                existing = _load_existing_receipt(dest_dir)
                if existing is not None:
                    meta_box[0] = {
                        "cubin_path": str(existing.cubin_path),
                        "cubin_sha256": existing.cubin_sha256,
                        "binding": dict(existing.binding),
                        "compiler_provenance": dict(existing.compiler_provenance),
                        "sync_verified": existing.sync_verified,
                        "sass_has_sys_ops": existing.sass_has_sys_ops,
                    }
                else:
                    self.cache_dir.mkdir(parents=True, exist_ok=True)
                    lock_path = self.cache_dir / f".lock_{key}"
                    lock_fp = open(lock_path, "a+", encoding="utf-8")
                    try:
                        if fcntl is not None:
                            try:
                                fcntl.flock(lock_fp.fileno(), fcntl.LOCK_EX)
                            except OSError:
                                pass
                        # Re-check cache after acquiring lock in case a sibling process finished
                        existing = _load_existing_receipt(dest_dir)
                        if existing is not None:
                            meta_box[0] = {
                                "cubin_path": str(existing.cubin_path),
                                "cubin_sha256": existing.cubin_sha256,
                                "binding": dict(existing.binding),
                                "compiler_provenance": dict(existing.compiler_provenance),
                                "sync_verified": existing.sync_verified,
                                "sass_has_sys_ops": existing.sass_has_sys_ops,
                            }
                        else:
                            if dest_dir.exists():
                                shutil.rmtree(dest_dir, ignore_errors=True)
                            try:
                                # Compile directly into dest_dir so signed build.json is NEVER mutated!
                                receipt = compile_certified_multigpu_kernel(
                                    self.core_path,
                                    list(args_tuple),
                                    dest_dir,
                                    profile=self.profile,
                                    disassemble=self.disassemble,
                                )
                                # Fail-closed PTX/SASS sync validation
                                verify_fn, assert_fn = _load_sync_verifier()
                                if assert_fn is None and verify_fn is None:
                                    raise RuntimeError(
                                        "kcert.distributed: verify_emitted_sync validator is unavailable (fail-closed)"
                                    )
                                core_out = receipt.get("core_output") or {}
                                manifest = core_out.get("sync_manifest")
                                if manifest is None:
                                    manifest = receipt.get("sync_manifest")
                                if not isinstance(manifest, list) or len(manifest) == 0:
                                    raise RuntimeError(
                                        f"kcert.distributed: missing or empty sync_manifest for {args_tuple} (fail-closed)"
                                    )
                                ptx_path = Path(receipt["files"]["ptx"]["path"])
                                ptx_text = ptx_path.read_text(encoding="utf-8", errors="replace")
                                sass_text = None
                                if "sass" in receipt["files"]:
                                    sass_text = Path(receipt["files"]["sass"]["path"]).read_text(
                                        encoding="utf-8", errors="replace"
                                    )
                                if assert_fn is not None:
                                    assert_fn(
                                        manifest,
                                        ptx_text,
                                        sass_text=sass_text,
                                        resources=receipt.get("resources"),
                                    )
                                else:
                                    vres = verify_fn(
                                        manifest,
                                        ptx_text,
                                        sass_text=sass_text,
                                        resources=receipt.get("resources"),
                                    )
                                    ok = (
                                        vres.ok
                                        if hasattr(vres, "ok")
                                        else (vres.get("valid", False) if isinstance(vres, dict) else bool(vres))
                                    )
                                    if not ok:
                                        raise RuntimeError(f"kcert.distributed: verify_emitted_sync failed: {vres}")

                                sync_verified = True
                                sass_has_sys = (
                                    receipt["sass_audit"].get("has_sys_scope_ops")
                                    if isinstance(receipt.get("sass_audit"), dict)
                                    else None
                                )
                                # Verify signed build.json integrity before committing cache_meta.json
                                verify_multigpu_receipt(dest_dir / "build.json")
                                cache_meta = {
                                    "sync_verified": sync_verified,
                                    "sass_has_sys_ops": sass_has_sys,
                                }
                                meta_tmp = dest_dir / f".cache_meta_{os.getpid()}.tmp"
                                meta_tmp.write_text(json.dumps(cache_meta, indent=2) + "\n", encoding="utf-8")
                                os.replace(meta_tmp, dest_dir / "cache_meta.json")

                                cubin_path = Path(receipt["files"]["cubin"]["path"])
                                meta_box[0] = {
                                    "cubin_path": str(cubin_path),
                                    "cubin_sha256": str(receipt["files"]["cubin"]["sha256"]),
                                    "binding": dict(receipt["binding"]),
                                    "compiler_provenance": dict(receipt.get("compiler_provenance", {})),
                                    "sync_verified": sync_verified,
                                    "sass_has_sys_ops": sass_has_sys,
                                }
                            except Exception:
                                shutil.rmtree(dest_dir, ignore_errors=True)
                                raise
                    finally:
                        if fcntl is not None:
                            try:
                                fcntl.flock(lock_fp.fileno(), fcntl.LOCK_UN)
                            except OSError:
                                pass
                        lock_fp.close()
            except Exception as exc:
                meta_box[0] = {"error": f"{type(exc).__name__}: {exc}"}

        if pool.world_size > 1 and dist is not None and dist.is_initialized():
            with _internal_dist_guard():
                bcast_obj = _ORIG_DIST_FUNCS.get("broadcast_object_list", dist.broadcast_object_list)
                bcast_obj(meta_box, src=self._group_rank0_global(group), group=group)

        meta = meta_box[0]
        if not isinstance(meta, dict):
            raise RuntimeError(f"kcert.distributed: failed to compile kernel {args_tuple}")
        if "error" in meta:
            raise RuntimeError(f"kcert.distributed: rank 0 compile failed for {args_tuple}: {meta['error']}")

        return _CompiledCollectiveArtifact(
            key=key,
            kernel_args=args_tuple,
            cubin_path=Path(meta["cubin_path"]),
            cubin_sha256=str(meta["cubin_sha256"]),
            binding=dict(meta["binding"]),
            compiler_provenance=dict(meta["compiler_provenance"]),
            sync_verified=meta["sync_verified"],
            sass_has_sys_ops=meta["sass_has_sys_ops"],
        )

    # ------------------------------------------------------------------
    # Low-level certified kernel launch helpers
    # ------------------------------------------------------------------

    def _launch_on_current_stream(
        self,
        pool: _SymmetricStagingPool,
        art: _CompiledCollectiveArtifact,
        loaded: IpcLoadedKernel,
        kernel_args: Sequence[tuple[str, Any]],
        ep_mgr: SignalEpochManager,
    ) -> None:
        dev = pool.device_id
        stream = torch.cuda.current_stream(dev)
        stream_ptr = int(stream.cuda_stream)
        pkey = (dev, art.key)
        prepared = self._prepared_launches.get(pkey)
        if prepared is None or prepared._loaded is not loaded or loaded.unloaded:
            prepared = pool.ctx.prepare_launch(
                loaded,
                art.binding,
                kernel_args,
                stream=stream,
            )
            self._prepared_launches[pkey] = prepared
        else:
            c_vals = prepared._packed_scalars
            for idx, (_abi, val) in enumerate(kernel_args):
                c_vals[idx].value = int(val)
            prepared._stream_ptr = stream_ptr

        cuda = prepared._cuda
        if prepared._uses_grid_barrier and prepared._counter_ptr is not None:
            res = cuda.cuMemsetD32Async(prepared._counter_ptr, 0, 1, stream_ptr)
            if res != 0:
                raise RuntimeError(f"kcert.distributed: cuMemsetD32Async failed (code={res})")
        gx, gy, gz = prepared._grid_dim
        bx, by, bz = prepared._block_dim
        if prepared._needs_coresidency:
            res = cuda.cuLaunchCooperativeKernel(
                prepared._fn, gx, gy, gz, bx, by, bz, prepared._dynamic_smem, stream_ptr, prepared._packed_array
            )
            if res != 0:
                raise RuntimeError(f"kcert.distributed: cuLaunchCooperativeKernel failed (code={res})")
        else:
            res = cuda.cuLaunchKernel(
                prepared._fn, gx, gy, gz, bx, by, bz, prepared._dynamic_smem, stream_ptr, prepared._packed_array, None
            )
            if res != 0:
                raise RuntimeError(f"kcert.distributed: cuLaunchKernel failed (code={res})")
        ep_mgr.commit_launch()

    def _wrap_async(self, async_op: bool, device_id: int, on_wait: Any = None) -> Any:
        if not async_op:
            if on_wait is not None:
                on_wait()
            return None
        ev = torch.cuda.Event()
        ev.record(torch.cuda.current_stream(device_id))
        return _KCertWork(event=ev, on_wait=on_wait, device_id=device_id)

    def _fallback(self, op_name: str, reason: str, *args: Any, **kwargs: Any) -> Any:
        self._stats.record_fallback(op_name, reason)
        orig = _ORIG_DIST_FUNCS.get(op_name)
        if orig is None:
            raise RuntimeError(f"kcert.distributed: original torch.distributed.{op_name} unavailable")
        with _internal_dist_guard():
            return orig(*args, **kwargs)

    # ------------------------------------------------------------------
    # Internal certified byte-exchange primitives
    # ------------------------------------------------------------------

    def _exec_allgather_bytes(
        self,
        pool: _SymmetricStagingPool,
        group: Any,
        src_u8: Any,
        dst_u8: Any,
        shard_bytes: int,
    ) -> None:
        """Certified all-gather of ``shard_bytes`` raw bytes per rank into ``dst_u8``."""
        w = pool.world_size
        max_total = 8 * 1024 * 1024
        if w * shard_bytes > max_total and shard_bytes > 0:
            chunk_shard = max(16, (max_total // w) & ~15)
            dst_2d = dst_u8[: w * shard_bytes].view(w, shard_bytes)
            tmp_chunk = torch.empty((w * chunk_shard,), dtype=torch.uint8, device=src_u8.device)
            off = 0
            while off < shard_bytes:
                sz = min(chunk_shard, shard_bytes - off)
                self._exec_allgather_bytes(
                    pool,
                    group,
                    src_u8[off : off + sz].contiguous(),
                    tmp_chunk[: w * sz],
                    sz,
                )
                dst_2d[:, off : off + sz].copy_(tmp_chunk[: w * sz].view(w, sz), non_blocking=True)
                off += sz
            return
        total_bytes = w * shard_bytes
        blocks, threads = _choose_grid(total_bytes, w)

        if "allgather_bytes" in self._capabilities:
            src_aligned = _ensure_aligned16_u8(pool, src_u8)
            art, loaded = self._get_or_compile(
                ["compile", "allgather_bytes", str(w), str(total_bytes), str(blocks), str(threads)],
                group=group,
                pool=pool,
            )
            pair, bidx = pool.get_stg_bank_pair(total_bytes)
            stg = pair.stg_allocs[bidx]
            sig_alloc, ep_mgr, ep_base = pool.acquire_signal_epoch(
                num_channels=int(art.binding.get("num_channels", 1)),
                required_max_ep=int(art.binding.get("max_ep_per_launch", max(2, w))),
            )
            self._launch_on_current_stream(
                pool,
                art,
                loaded,
                [
                    ("pointer", int(src_aligned.data_ptr())),
                    ("pointer", stg.peer_table_ptr),
                    ("pointer", sig_alloc.peer_table_ptr),
                    ("i32", pool.rank),
                    ("i32", ep_base),
                ],
                ep_mgr,
            )
            out_view = self._alloc_u8_view(stg)[:total_bytes]
            dst_u8[:total_bytes].copy_(out_view, non_blocking=True)
            return

        # Existing certified kernel: ring_allgather (pure 16-byte vec4 load/store)
        shard_pad_bytes = _align_up(shard_bytes, 16)
        total_pad_bytes = w * shard_pad_bytes
        n_f32 = total_pad_bytes // 4

        art, loaded = self._get_or_compile(
            ["compile", "ring_allgather", str(w), str(n_f32), str(blocks), str(threads)],
            group=group,
            pool=pool,
        )
        pair, bidx = pool.get_stg_bank_pair(total_pad_bytes)
        stg = pair.stg_allocs[bidx]
        sig_alloc, ep_mgr, ep_base = pool.acquire_signal_epoch(
            num_channels=1,
            required_max_ep=1 if w == 2 else w,
        )

        if shard_bytes == shard_pad_bytes and (int(src_u8.data_ptr()) % 16 == 0):
            in_ptr = int(src_u8.data_ptr())
        else:
            scratch = pool.get_local_scratch_u8(shard_pad_bytes)
            scratch[:shard_bytes].copy_(src_u8[:shard_bytes], non_blocking=True)
            in_ptr = int(scratch.data_ptr())

        self._launch_on_current_stream(
            pool,
            art,
            loaded,
            [
                ("pointer", in_ptr),
                ("pointer", stg.peer_table_ptr),
                ("pointer", sig_alloc.peer_table_ptr),
                ("i32", pool.rank),
                ("i32", ep_base),
            ],
            ep_mgr,
        )

        out_view = stg.local_tensor(torch.uint8, (total_pad_bytes,))
        if shard_bytes == shard_pad_bytes:
            dst_u8[:total_bytes].copy_(out_view, non_blocking=True)
        else:
            out_2d = out_view.view(w, shard_pad_bytes)[:, :shard_bytes]
            dst_u8[:total_bytes].view(w, shard_bytes).copy_(out_2d, non_blocking=True)

    def _exec_alltoall_vec4_or_bytes(
        self,
        pool: _SymmetricStagingPool,
        group: Any,
        src_u8: Any,
        dst_u8: Any,
        src_off_bytes: Any,  # int32[W] CUDA
        dst_off_bytes: Any,  # int32[W] CUDA
        cnt_bytes: Any,  # int32[W] CUDA
        max_bytes: int,
    ) -> None:
        """Certified all-to-all byte exchange via ``alltoall_bytes`` or ``moe_alltoall_f32``."""
        w = pool.world_size
        src_u8 = _ensure_aligned16_u8(pool, src_u8)
        blocks, threads = _choose_grid(max(max_bytes, 4096), w)

        if "alltoall_bytes" in self._capabilities:
            max_win = 8 * 1024 * 1024
            if max_bytes > max_win:
                # Windowed certified alltoall_bytes: caps symmetric IPC staging at 2*8 MiB
                # for arbitrarily large payloads (e.g. 48-83 MiB FFT/spherical conv tensors).
                src_off_h = src_off_bytes.to("cpu").tolist()
                dst_off_h = dst_off_bytes.to("cpu").tolist()
                cnt_h = cnt_bytes.to("cpu").tolist()
                dst_total = int(dst_u8.numel())
                dev_str = f"cuda:{pool.device_id}"
                win_start = 0
                while win_start < max_bytes:
                    win_end = min(win_start + max_win, max_bytes)
                    win_len = win_end - win_start
                    w_src: list[int] = []
                    w_dst: list[int] = []
                    w_cnt: list[int] = []
                    for p in range(w):
                        d0 = int(dst_off_h[p])
                        c0 = int(cnt_h[p])
                        s0 = int(src_off_h[p])
                        lo = max(d0, win_start)
                        hi = min(d0 + c0, win_end)
                        cl = max(0, hi - lo)
                        w_cnt.append(cl)
                        w_src.append(s0 + (lo - d0) if cl > 0 else 0)
                        w_dst.append(lo - win_start if cl > 0 else 0)
                    w_src_t = torch.tensor(w_src, dtype=torch.int32, device=dev_str)
                    w_dst_t = torch.tensor(w_dst, dtype=torch.int32, device=dev_str)
                    w_cnt_t = torch.tensor(w_cnt, dtype=torch.int32, device=dev_str)
                    dst_slice = (
                        dst_u8[win_start : min(win_end, dst_total)]
                        if win_start < dst_total
                        else dst_u8[:0]
                    )
                    self._exec_alltoall_vec4_or_bytes(
                        pool, group, src_u8, dst_slice, w_src_t, w_dst_t, w_cnt_t, win_len
                    )
                    win_start = win_end
                return
            bucket = _next_bucket_bytes(max(max_bytes, 16), min_bucket=4096)
            # Dynamic byte_counts governs exact transfer length; pass small static
            # memref extent (16) so Rocq unary nat compilation is O(1) and cached once.
            art, loaded = self._get_or_compile(
                ["compile", "alltoall_bytes", str(w), "16", str(blocks), str(threads)],
                group=group,
                pool=pool,
            )
            pair, bidx = pool.get_stg_bank_pair(bucket)
            stg = pair.stg_allocs[bidx]
            sig_alloc, ep_mgr, ep_base = pool.acquire_signal_epoch(
                num_channels=int(art.binding.get("num_channels", 1)),
                required_max_ep=int(art.binding.get("max_ep_per_launch", 2)),
            )
            self._launch_on_current_stream(
                pool,
                art,
                loaded,
                [
                    ("pointer", int(src_u8.data_ptr())),
                    ("pointer", stg.peer_table_ptr),
                    ("pointer", int(src_off_bytes.data_ptr())),
                    ("pointer", int(dst_off_bytes.data_ptr())),
                    ("pointer", int(cnt_bytes.data_ptr())),
                    ("pointer", sig_alloc.peer_table_ptr),
                    ("i32", pool.rank),
                    ("i32", ep_base),
                ],
                ep_mgr,
            )
            if max_bytes > 0 and dst_u8.numel() > 0:
                recv_n = min(int(dst_u8.numel()), bucket)
                out_view = self._alloc_u8_view(stg)[:recv_n]
                dst_u8[:recv_n].copy_(out_view, non_blocking=True)
            return

        # Existing certified kernel: moe_alltoall_f32 with hidden_dim=4 (1 token = 16 bytes)
        # Note: all offsets and counts passed here MUST be multiples of 16 bytes!
        art, loaded = self._get_or_compile(
            ["compile", "moe_alltoall_f32", str(w), "1024", "4", str(blocks), str(threads)],
            group=group,
            pool=pool,
        )
        bucket = max(max_bytes, 16)
        pair, bidx = pool.get_stg_bank_pair(bucket)
        stg = pair.stg_allocs[bidx]
        sig_alloc, ep_mgr, ep_base = pool.acquire_signal_epoch(
            num_channels=1,
            required_max_ep=1,
        )
        send_off_v4 = (src_off_bytes // 16).to(torch.int32).contiguous()
        send_cnt_v4 = (cnt_bytes // 16).to(torch.int32).contiguous()
        dst_off_v4 = (dst_off_bytes // 16).to(torch.int32).contiguous()

        self._launch_on_current_stream(
            pool,
            art,
            loaded,
            [
                ("pointer", int(src_u8.data_ptr())),
                ("pointer", stg.peer_table_ptr),
                ("pointer", int(send_off_v4.data_ptr())),
                ("pointer", int(send_cnt_v4.data_ptr())),
                ("pointer", int(dst_off_v4.data_ptr())),
                ("pointer", sig_alloc.peer_table_ptr),
                ("i32", pool.rank),
                ("i32", ep_base),
            ],
            ep_mgr,
        )
        if dst_u8.numel() > 0:
            recv_n = int(dst_u8.numel())
            out_view = stg.local_tensor(torch.uint8, (recv_n,))
            dst_u8.copy_(out_view, non_blocking=True)

    # ------------------------------------------------------------------
    # Internal certified reduction helper (allreduce / reducescatter / reduce)
    # ------------------------------------------------------------------

    def _exec_twoshot_allreduce_legacy(
        self,
        pool: _SymmetricStagingPool,
        group: Any,
        flat_in: Any,
        n_elems: int,
        dtype: Any,
    ) -> Any:
        """Execute existing certified ``twoshot_allreduce*`` (SUM on f32/bf16/f16) and return out view."""
        w = pool.world_size
        elem_size = int(flat_in.element_size())
        if dtype == torch.float32:
            vec_elems = 4
            subcmd = "twoshot_allreduce"
        elif dtype == torch.bfloat16:
            vec_elems = 8
            subcmd = "twoshot_allreduce_bf16"
        elif dtype == torch.float16:
            vec_elems = 8
            subcmd = "twoshot_allreduce_f16"
        else:
            raise ValueError(f"Unsupported legacy twoshot_allreduce dtype: {dtype}")

        align_elems = w * vec_elems
        n_pad = _align_up(n_elems, align_elems)
        pad_bytes = n_pad * elem_size
        blocks, threads = _choose_grid(pad_bytes, w)

        if subcmd == "twoshot_allreduce_f16":
            kargs = ["compile", subcmd, str(w), str(n_pad), str(blocks), str(threads), str(self.fp16_max_abs_sum)]
        else:
            kargs = ["compile", subcmd, str(w), str(n_pad), str(blocks), str(threads)]

        art, loaded = self._get_or_compile(kargs, group=group, pool=pool)
        pair, bidx = pool.get_bank_pair(pad_bytes)
        out_alloc = pair.out_allocs[bidx]
        combined_tbl = pair.combined_tables[bidx]
        sig_alloc, ep_mgr, ep_base = pool.acquire_signal_epoch(
            num_channels=1,
            required_max_ep=2,
        )

        if n_elems == n_pad and flat_in.is_contiguous() and (int(flat_in.data_ptr()) % 16 == 0):
            in_ptr = int(flat_in.data_ptr())
        else:
            scratch_u8 = pool.get_local_scratch_u8(pad_bytes)
            scratch_t = scratch_u8[:pad_bytes].view(dtype)
            scratch_t[:n_elems].copy_(flat_in, non_blocking=True)
            if n_pad > n_elems:
                scratch_t[n_elems:n_pad].zero_()
            in_ptr = int(scratch_t.data_ptr())

        self._launch_on_current_stream(
            pool,
            art,
            loaded,
            [
                ("pointer", in_ptr),
                ("pointer", out_alloc.local_ptr),
                ("pointer", int(combined_tbl.data_ptr())),
                ("pointer", sig_alloc.peer_table_ptr),
                ("i32", pool.rank),
                ("i32", ep_base),
            ],
            ep_mgr,
        )
        return self._alloc_u8_view(out_alloc)[:pad_bytes].view(dtype)

    # ------------------------------------------------------------------
    # Public torch.distributed collective implementations
    # ------------------------------------------------------------------

    def all_reduce(
        self,
        tensor: Any,
        op: Any = None,
        group: Any = None,
        async_op: bool = False,
    ) -> Any:
        pg, _rk, ws, _key = self._resolve_group(group)
        if ws == 1 or int(tensor.numel()) == 0:
            self._stats.record_noop("all_reduce")
            return self._wrap_async(async_op, tensor.device.index if tensor.is_cuda else 0)
        if ws > 8:
            return self._fallback("all_reduce", "world_size_gt_8", tensor, op=op, group=group, async_op=async_op)

        if not tensor.is_cuda:
            return self._fallback("all_reduce", "cpu_tensor", tensor, op=op, group=group, async_op=async_op)

        op_str = _reduce_op_name(op)
        dt_str = _typed_dtype_name(tensor.dtype)
        if op_str is None:
            return self._fallback("all_reduce", f"unsupported_reduce_op:{op}", tensor, op=op, group=group, async_op=async_op)
        if dt_str is None:
            return self._fallback("all_reduce", f"unsupported_dtype:{tensor.dtype}", tensor, op=op, group=group, async_op=async_op)

        n_elems = int(tensor.numel())
        dev = int(tensor.device.index)
        pool = self._get_pool(pg, dev)

        # Fast vectorized 128-bit path: already-certified twoshot_allreduce* for aligned SUM
        if op_str == "sum" and tensor.dtype in (torch.float32, torch.bfloat16, torch.float16):
            vec_elems = 4 if tensor.dtype == torch.float32 else 8
            subcmd = (
                "twoshot_allreduce"
                if tensor.dtype == torch.float32
                else ("twoshot_allreduce_bf16" if tensor.dtype == torch.bfloat16 else "twoshot_allreduce_f16")
            )
            if (
                subcmd in self._capabilities
                and n_elems >= 4096
                and n_elems <= 4 * 1024 * 1024
                and n_elems % (ws * vec_elems) == 0
            ):
                flat_in = tensor.contiguous().view(-1)
                out_pad = self._exec_twoshot_allreduce_legacy(pool, pg, flat_in, n_elems, tensor.dtype)
                tensor.copy_(out_pad[:n_elems].view(tensor.shape), non_blocking=True)
                self._stats.record_certified("all_reduce")
                return self._wrap_async(async_op, dev)

        # Prefer new unified allreduce_typed subcommand when available
        if "allreduce_typed" in self._capabilities:
            max_chunk_elems = 4 * 1024 * 1024
            if n_elems > max_chunk_elems:
                flat = tensor.contiguous().view(-1)
                off = 0
                while off < n_elems:
                    sz = min(max_chunk_elems, n_elems - off)
                    sub = flat[off : off + sz]
                    self.all_reduce(sub, op=op, group=pg, async_op=False)
                    off += sz
                if not tensor.is_contiguous():
                    tensor.copy_(flat.view(tensor.shape), non_blocking=True)
                return self._wrap_async(async_op, dev)
            total_bytes = n_elems * int(tensor.element_size())
            blocks, threads = _choose_grid(total_bytes, ws)
            kargs = [
                "compile",
                "allreduce_typed",
                str(ws),
                str(n_elems),
                str(blocks),
                str(threads),
                dt_str,
                op_str,
                str(self.fp16_max_abs_sum),
            ]
            art, loaded = self._get_or_compile(kargs, group=pg, pool=pool)
            elem_size = int(tensor.element_size())
            pair, bidx = pool.get_bank_pair(max((n_elems + ws) * elem_size, 16))
            stg = pair.stg_allocs[bidx]
            out_alloc = pair.out_allocs[bidx]
            combined_tbl = pair.combined_tables[bidx]
            sig_alloc, ep_mgr, ep_base = pool.acquire_signal_epoch(
                num_channels=int(art.binding.get("num_channels", 1)),
                required_max_ep=int(art.binding.get("max_ep_per_launch", 2)),
            )
            flat_in = tensor.contiguous().view(-1)
            # Some typed kernels take 2W combined table; 1W kernels only read first W entries
            peer_tbl_ptr = int(combined_tbl.data_ptr())
            self._launch_on_current_stream(
                pool,
                art,
                loaded,
                [
                    ("pointer", int(flat_in.data_ptr())),
                    ("pointer", out_alloc.local_ptr),
                    ("pointer", peer_tbl_ptr),
                    ("pointer", sig_alloc.peer_table_ptr),
                    ("i32", pool.rank),
                    ("i32", ep_base),
                ],
                ep_mgr,
            )
            out_view = self._alloc_u8_view(out_alloc)[: n_elems * elem_size].view(tensor.dtype).view(tensor.shape)
            tensor.copy_(out_view, non_blocking=True)
            self._stats.record_certified("all_reduce")
            return self._wrap_async(async_op, dev)

        # Existing Phase 5/6 certified kernels: SUM on f32/bf16/f16
        if op_str == "sum" and tensor.dtype in (torch.float32, torch.bfloat16, torch.float16):
            flat_in = tensor.contiguous().view(-1)
            out_pad = self._exec_twoshot_allreduce_legacy(pool, pg, flat_in, n_elems, tensor.dtype)
            tensor.copy_(out_pad[:n_elems].view(tensor.shape), non_blocking=True)
            self._stats.record_certified("all_reduce")
            return self._wrap_async(async_op, dev)

        return self._fallback(
            "all_reduce",
            f"subcommand_unavailable:allreduce_typed({dt_str},{op_str})",
            tensor,
            op=op,
            group=group,
            async_op=async_op,
        )

    def all_gather_into_tensor(
        self,
        output_tensor: Any,
        input_tensor: Any,
        group: Any = None,
        async_op: bool = False,
    ) -> Any:
        pg, _rk, ws, _key = self._resolve_group(group)
        shard_bytes = int(input_tensor.numel()) * int(input_tensor.element_size())
        if ws == 1:
            if int(input_tensor.numel()) > 0:
                output_tensor.copy_(input_tensor.reshape(output_tensor.shape), non_blocking=True)
            self._stats.record_noop("all_gather_into_tensor")
            return self._wrap_async(async_op, output_tensor.device.index if output_tensor.is_cuda else 0)
        if shard_bytes == 0:
            self._stats.record_noop("all_gather_into_tensor")
            return self._wrap_async(async_op, output_tensor.device.index if output_tensor.is_cuda else 0)
        if ws > 8:
            return self._fallback(
                "all_gather_into_tensor",
                "world_size_gt_8",
                output_tensor,
                input_tensor,
                group=group,
                async_op=async_op,
            )

        if not (output_tensor.is_cuda and input_tensor.is_cuda):
            return self._fallback(
                "all_gather_into_tensor",
                "cpu_tensor",
                output_tensor,
                input_tensor,
                group=group,
                async_op=async_op,
            )

        dev = int(output_tensor.device.index)
        pool = self._get_pool(pg, dev)
        src_c = input_tensor.contiguous()
        src_u8 = src_c.reshape(-1).view(torch.uint8)
        out_contig = output_tensor.is_contiguous()
        if out_contig:
            dst_u8 = output_tensor.reshape(-1).view(torch.uint8)
        else:
            dst_u8 = torch.empty((ws * shard_bytes,), dtype=torch.uint8, device=f"cuda:{dev}")

        self._exec_allgather_bytes(pool, pg, src_u8, dst_u8, shard_bytes)
        if not out_contig:
            output_tensor.copy_(dst_u8.view(output_tensor.dtype).view(output_tensor.shape), non_blocking=True)

        self._stats.record_certified("all_gather_into_tensor")
        return self._wrap_async(async_op, dev)

    def all_gather(
        self,
        tensor_list: Sequence[Any],
        tensor: Any,
        group: Any = None,
        async_op: bool = False,
    ) -> Any:
        pg, _rk, ws, _key = self._resolve_group(group)
        shard_bytes = int(tensor.numel()) * int(tensor.element_size())
        out_sizes = [int(t.numel()) * int(t.element_size()) for t in tensor_list]
        if ws == 1:
            if len(tensor_list) > 0 and shard_bytes > 0:
                tensor_list[0].copy_(tensor.reshape(tensor_list[0].shape), non_blocking=True)
            self._stats.record_noop("all_gather")
            return self._wrap_async(async_op, tensor.device.index if tensor.is_cuda else 0)
        if sum(out_sizes) == 0 and shard_bytes == 0:
            self._stats.record_noop("all_gather")
            return self._wrap_async(async_op, tensor.device.index if tensor.is_cuda else 0)
        if ws > 8:
            return self._fallback("all_gather", "world_size_gt_8", tensor_list, tensor, group=group, async_op=async_op)
        if not tensor.is_cuda or any(not t.is_cuda for t in tensor_list):
            return self._fallback("all_gather", "cpu_tensor", tensor_list, tensor, group=group, async_op=async_op)

        dev = int(tensor.device.index)
        # Variable-sized all_gather (e.g., SAM3 #81 where tensor_list[r] differs per rank):
        # route through certified variable-length all_to_all_single (zero fallback!).
        if len(out_sizes) == ws and (len(set(out_sizes)) > 1 or out_sizes[0] != shard_bytes):
            src_u8 = (
                tensor.contiguous().reshape(-1).view(torch.uint8)
                if shard_bytes > 0
                else torch.empty((0,), dtype=torch.uint8, device=f"cuda:{dev}")
            )
            flat_in = (
                src_u8.repeat(ws)
                if shard_bytes > 0
                else torch.empty((0,), dtype=torch.uint8, device=f"cuda:{dev}")
            )
            flat_out = torch.empty((sum(out_sizes),), dtype=torch.uint8, device=f"cuda:{dev}")
            self.all_to_all_single(
                flat_out,
                flat_in,
                output_split_sizes=out_sizes,
                input_split_sizes=[shard_bytes] * ws,
                group=pg,
                async_op=False,
                _record_stats=False,
            )
            off = 0
            for out_t, nb in zip(tensor_list, out_sizes):
                if nb > 0:
                    out_t.copy_(flat_out[off : off + nb].view(out_t.dtype).view(out_t.shape), non_blocking=True)
                off += nb
            self._stats.record_certified("all_gather")
            return self._wrap_async(async_op, dev)

        pool = self._get_pool(pg, dev)
        src_u8 = tensor.contiguous().reshape(-1).view(torch.uint8)
        gathered_u8 = torch.empty((ws * shard_bytes,), dtype=torch.uint8, device=f"cuda:{dev}")
        self._exec_allgather_bytes(pool, pg, src_u8, gathered_u8, shard_bytes)
        for r, out_t in enumerate(tensor_list):
            chunk = gathered_u8[r * shard_bytes : (r + 1) * shard_bytes].view(out_t.dtype).view(out_t.shape)
            out_t.copy_(chunk, non_blocking=True)

        self._stats.record_certified("all_gather")
        return self._wrap_async(async_op, dev)

    def reduce_scatter_tensor(
        self,
        output: Any,
        input: Any,
        op: Any = None,
        group: Any = None,
        async_op: bool = False,
    ) -> Any:
        pg, rk, ws, _key = self._resolve_group(group)
        out_elems = int(output.numel())
        if ws == 1:
            if out_elems > 0:
                output.copy_(input.reshape(output.shape), non_blocking=True)
            self._stats.record_noop("reduce_scatter_tensor")
            return self._wrap_async(async_op, output.device.index if output.is_cuda else 0)
        if out_elems == 0 or int(input.numel()) == 0:
            self._stats.record_noop("reduce_scatter_tensor")
            return self._wrap_async(async_op, output.device.index if output.is_cuda else 0)
        if ws > 8:
            return self._fallback(
                "reduce_scatter_tensor", "world_size_gt_8", output, input, op=op, group=group, async_op=async_op
            )
        if not (output.is_cuda and input.is_cuda):
            return self._fallback(
                "reduce_scatter_tensor", "cpu_tensor", output, input, op=op, group=group, async_op=async_op
            )

        total_elems = int(input.numel())
        if total_elems % ws != 0 or out_elems != total_elems // ws:
            return self._fallback(
                "reduce_scatter_tensor",
                "uneven_reducescatter_numel",
                output,
                input,
                op=op,
                group=group,
                async_op=async_op,
            )

        op_str = _reduce_op_name(op)
        dt_str = _typed_dtype_name(input.dtype)
        if op_str is None:
            return self._fallback(
                "reduce_scatter_tensor",
                f"unsupported_reduce_op:{op}",
                output,
                input,
                op=op,
                group=group,
                async_op=async_op,
            )
        if dt_str is None or output.dtype != input.dtype:
            return self._fallback(
                "reduce_scatter_tensor",
                f"unsupported_dtype:{input.dtype}",
                output,
                input,
                op=op,
                group=group,
                async_op=async_op,
            )

        dev = int(output.device.index)
        max_chunk_total = (4 * 1024 * 1024 // ws) * ws
        if total_elems > max_chunk_total:
            chunk_per_rank = max_chunk_total // ws
            in_2d = input.contiguous().view(ws, out_elems)
            out_contig = output.is_contiguous()
            out_flat = (
                output.reshape(-1)
                if out_contig
                else torch.empty((out_elems,), dtype=output.dtype, device=f"cuda:{dev}")
            )
            off = 0
            while off < out_elems:
                sz = min(chunk_per_rank, out_elems - off)
                sub_in = in_2d[:, off : off + sz].contiguous()
                sub_out = out_flat[off : off + sz]
                self.reduce_scatter_tensor(sub_out, sub_in, op=op, group=pg, async_op=False)
                off += sz
            if not out_contig:
                output.copy_(out_flat.view(output.shape), non_blocking=True)
            return self._wrap_async(async_op, dev)

        pool = self._get_pool(pg, dev)
        flat_in = input.contiguous().view(-1)

        if "reducescatter_typed" in self._capabilities:
            total_bytes = total_elems * int(input.element_size())
            blocks, threads = _choose_grid(total_bytes, ws)
            kargs = [
                "compile",
                "reducescatter_typed",
                str(ws),
                str(total_elems),
                str(blocks),
                str(threads),
                dt_str,
                op_str,
                str(self.fp16_max_abs_sum),
            ]
            art, loaded = self._get_or_compile(kargs, group=pg, pool=pool)
            elem_size = int(input.element_size())
            pair, bidx = pool.get_bank_pair(max((total_elems + ws) * elem_size, 16))
            out_alloc = pair.out_allocs[bidx]
            combined_tbl = pair.combined_tables[bidx]
            sig_alloc, ep_mgr, ep_base = pool.acquire_signal_epoch(
                num_channels=int(art.binding.get("num_channels", 1)),
                required_max_ep=int(art.binding.get("max_ep_per_launch", 2)),
            )
            self._launch_on_current_stream(
                pool,
                art,
                loaded,
                [
                    ("pointer", int(flat_in.data_ptr())),
                    ("pointer", out_alloc.local_ptr),
                    ("pointer", int(combined_tbl.data_ptr())),
                    ("pointer", sig_alloc.peer_table_ptr),
                    ("i32", pool.rank),
                    ("i32", ep_base),
                ],
                ep_mgr,
            )
            out_view = self._alloc_u8_view(out_alloc)[: out_elems * elem_size].view(output.dtype).view(output.shape)
            output.copy_(out_view, non_blocking=True)
            self._stats.record_certified("reduce_scatter_tensor")
            return self._wrap_async(async_op, dev)

        # Existing certified twoshot_allreduce* path (SUM on f32/bf16/f16):
        # AllReduce the full buffer and extract rank rk's exact shard!
        if op_str == "sum" and input.dtype in (torch.float32, torch.bfloat16, torch.float16):
            out_pad = self._exec_twoshot_allreduce_legacy(pool, pg, flat_in, total_elems, input.dtype)
            shard = out_pad[rk * out_elems : (rk + 1) * out_elems].view(output.shape)
            output.copy_(shard, non_blocking=True)
            self._stats.record_certified("reduce_scatter_tensor")
            return self._wrap_async(async_op, dev)

        return self._fallback(
            "reduce_scatter_tensor",
            f"subcommand_unavailable:reducescatter_typed({dt_str},{op_str})",
            output,
            input,
            op=op,
            group=group,
            async_op=async_op,
        )

    def reduce_scatter(
        self,
        output: Any,
        input_list: Sequence[Any],
        op: Any = None,
        group: Any = None,
        async_op: bool = False,
    ) -> Any:
        pg, _rk, ws, _key = self._resolve_group(group)
        if ws == 1:
            if len(input_list) > 0 and int(output.numel()) > 0:
                output.copy_(input_list[0].reshape(output.shape), non_blocking=True)
            self._stats.record_noop("reduce_scatter")
            return self._wrap_async(async_op, output.device.index if output.is_cuda else 0)
        if int(output.numel()) == 0:
            self._stats.record_noop("reduce_scatter")
            return self._wrap_async(async_op, output.device.index if output.is_cuda else 0)
        if ws > 8:
            return self._fallback(
                "reduce_scatter", "world_size_gt_8", output, input_list, op=op, group=group, async_op=async_op
            )
        stacked = torch.cat([t.contiguous().reshape(-1) for t in input_list], dim=0)
        return self.reduce_scatter_tensor(output, stacked, op=op, group=group, async_op=async_op)

    def all_to_all_single(
        self,
        output: Any,
        input: Any,
        output_split_sizes: Sequence[int] | None = None,
        input_split_sizes: Sequence[int] | None = None,
        group: Any = None,
        async_op: bool = False,
        *,
        _record_stats: bool = True,
    ) -> Any:
        pg, rk, ws, _key = self._resolve_group(group)
        if ws == 1:
            if int(output.numel()) > 0 and int(input.numel()) > 0:
                output.copy_(input.reshape(output.shape), non_blocking=True)
            if _record_stats:
                self._stats.record_noop("all_to_all_single")
            return self._wrap_async(async_op, output.device.index if output.is_cuda else 0)
        if ws > 8:
            return self._fallback(
                "all_to_all_single",
                "world_size_gt_8",
                output,
                input,
                output_split_sizes=output_split_sizes,
                input_split_sizes=input_split_sizes,
                group=group,
                async_op=async_op,
            )

        if not (output.is_cuda and input.is_cuda):
            return self._fallback(
                "all_to_all_single",
                "cpu_tensor",
                output,
                input,
                output_split_sizes=output_split_sizes,
                input_split_sizes=input_split_sizes,
                group=group,
                async_op=async_op,
            )

        dev = int(output.device.index)
        elem_size = int(input.element_size())
        row_elems = int(input.numel() // input.shape[0]) if input.dim() > 0 and input.shape[0] > 0 else 1
        if input.dim() > 1 and input.shape[0] == 0:
            row_elems = 1
            for d in input.shape[1:]:
                row_elems *= int(d)
        row_bytes = row_elems * elem_size

        if input_split_sizes is None:
            in_rows = int(input.shape[0]) if input.dim() > 0 else 0
            in_splits = [in_rows // ws] * ws
        else:
            in_splits = [int(x) for x in input_split_sizes]

        if output_split_sizes is None:
            out_rows = int(output.shape[0]) if output.dim() > 0 else 0
            out_splits = [out_rows // ws] * ws
        else:
            out_splits = [int(x) for x in output_split_sizes]

        in_bytes_list = [s * row_bytes for s in in_splits]
        out_bytes_list = [s * row_bytes for s in out_splits]
        total_in_bytes = sum(in_bytes_list)
        total_out_bytes = sum(out_bytes_list)

        # Note: in variable all_to_all_single, THIS rank might have 0 bytes while peers
        # have >0 bytes! Only short-circuit as noop when equal-split and total is 0.
        if input_split_sizes is None and output_split_sizes is None and total_in_bytes == 0 and total_out_bytes == 0:
            self._stats.record_noop("all_to_all_single")
            return self._wrap_async(async_op, dev)

        pool = self._get_pool(pg, dev)

        # Exchange W-element int32 send_bytes table across all ranks via our own certified allgather!
        # That computes dst_offsets[p] = sum_{q < rk} send_bytes[q][p] with ZERO fallback!
        has_alltoall_bytes = "alltoall_bytes" in self._capabilities
        use_direct = has_alltoall_bytes
        if not use_direct:
            # Coordinate 16-byte split alignment across all ranks so no rank diverges
            # between direct and 16B-packed legacy moe_alltoall_f32 paths.
            local_unaligned = 0 if all(b % 16 == 0 for b in in_bytes_list + out_bytes_list) else 1
            ua_t = torch.tensor([local_unaligned], dtype=torch.int64, device=f"cuda:{dev}")
            with _internal_dist_guard():
                _ORIG_DIST_FUNCS["all_reduce"](ua_t, op=dist.ReduceOp.MAX, group=pg)
            use_direct = int(ua_t.item()) == 0

        if use_direct:
            # Direct zero-padding path!
            if input_split_sizes is None and output_split_sizes is None:
                chunk_b = in_bytes_list[0]
                cached_meta = pool._eq_a2a_meta_cache.get(chunk_b)
                if cached_meta is None:
                    in_cnt_t = torch.tensor(in_bytes_list, dtype=torch.int32, device=f"cuda:{dev}")
                    in_off_t = torch.tensor([p * chunk_b for p in range(ws)], dtype=torch.int32, device=f"cuda:{dev}")
                    dst_off_t = torch.full((ws,), rk * chunk_b, dtype=torch.int32, device=f"cuda:{dev}")
                    cached_meta = (in_cnt_t, in_off_t, dst_off_t)
                    pool._eq_a2a_meta_cache[chunk_b] = cached_meta
                else:
                    in_cnt_t, in_off_t, dst_off_t = cached_meta
                max_bytes = max(total_in_bytes, total_out_bytes, 16)
            else:
                in_cnt_t = torch.tensor(in_bytes_list, dtype=torch.int32, device=f"cuda:{dev}")
                in_off_list: list[int] = []
                acc = 0
                for b in in_bytes_list:
                    in_off_list.append(acc)
                    acc += b
                in_off_t = torch.tensor(in_off_list, dtype=torch.int32, device=f"cuda:{dev}")
                mat_u8 = torch.empty((ws * ws * 4,), dtype=torch.uint8, device=f"cuda:{dev}")
                self._exec_allgather_bytes(
                    pool, pg, in_cnt_t.view(torch.uint8), mat_u8, ws * 4
                )
                mat = mat_u8.view(torch.int32).view(ws, ws)
                if rk == 0:
                    dst_off_t = torch.zeros((ws,), dtype=torch.int32, device=f"cuda:{dev}")
                else:
                    dst_off_t = mat[:rk, :].sum(dim=0, dtype=torch.int32).contiguous()
                # Ensure all ranks pick a symmetric bucket large enough for EVERY rank's recv!
                max_recv_all = int(mat.sum(dim=0).max().item())
                max_bytes = max(max_recv_all, total_out_bytes, 16)

            src_c = input.contiguous()
            src_u8 = (
                src_c.reshape(-1).view(torch.uint8)
                if src_c.numel() > 0
                else pool.get_local_scratch_u8(16)
            )
            out_contig = output.is_contiguous()
            if out_contig and output.numel() > 0:
                dst_u8 = output.reshape(-1).view(torch.uint8)
            elif total_out_bytes > 0:
                dst_u8 = torch.empty((total_out_bytes,), dtype=torch.uint8, device=f"cuda:{dev}")
            else:
                dst_u8 = torch.empty((0,), dtype=torch.uint8, device=f"cuda:{dev}")

            self._exec_alltoall_vec4_or_bytes(
                pool, pg, src_u8, dst_u8, in_off_t, dst_off_t, in_cnt_t, max_bytes
            )
            if not out_contig and total_out_bytes > 0:
                output.copy_(dst_u8.view(output.dtype).view(output.shape), non_blocking=True)
            if _record_stats:
                self._stats.record_certified("all_to_all_single")
            return self._wrap_async(async_op, dev)

        # Unaligned split sizes (<16B remainder) before alltoall_bytes is wired:
        # Pack each peer's slice to a 16-byte multiple, run certified moe_alltoall_f32, unpack!
        pad_in_bytes = [_align_up(b, 16) for b in in_bytes_list]
        pad_out_bytes = [_align_up(b, 16) for b in out_bytes_list]
        total_pad_in = max(sum(pad_in_bytes), 16)
        total_pad_out = sum(pad_out_bytes)

        # Exchange padded send byte counts FIRST before populating scratch buffer
        in_cnt_t = torch.tensor(pad_in_bytes, dtype=torch.int32, device=f"cuda:{dev}")
        mat_u8 = torch.empty((ws * ws * 4,), dtype=torch.uint8, device=f"cuda:{dev}")
        self._exec_allgather_bytes(pool, pg, in_cnt_t.view(torch.uint8), mat_u8, ws * 4)
        mat = mat_u8.view(torch.int32).view(ws, ws)
        if rk == 0:
            dst_off_t = torch.zeros((ws,), dtype=torch.int32, device=f"cuda:{dev}")
        else:
            dst_off_t = mat[:rk, :].sum(dim=0, dtype=torch.int32).contiguous()
        max_recv_pad = max(int(mat.sum(dim=0).max().item()), total_pad_out, 16)

        src_u8_raw = input.contiguous().reshape(-1).view(torch.uint8)
        packed_send = pool.get_local_scratch_u8(total_pad_in)
        s_off = 0
        p_off = 0
        in_off_list = []
        for raw_b, pad_b in zip(in_bytes_list, pad_in_bytes):
            in_off_list.append(p_off)
            if raw_b > 0:
                packed_send[p_off : p_off + raw_b].copy_(src_u8_raw[s_off : s_off + raw_b], non_blocking=True)
            s_off += raw_b
            p_off += pad_b
        in_off_t = torch.tensor(in_off_list, dtype=torch.int32, device=f"cuda:{dev}")

        packed_recv = torch.empty((total_pad_out,), dtype=torch.uint8, device=f"cuda:{dev}")
        self._exec_alltoall_vec4_or_bytes(
            pool, pg, packed_send, packed_recv, in_off_t, dst_off_t, in_cnt_t, max_recv_pad
        )
        if total_out_bytes > 0:
            out_flat = output.reshape(-1).view(torch.uint8) if output.is_contiguous() else torch.empty((total_out_bytes,), dtype=torch.uint8, device=f"cuda:{dev}")
            r_off = 0
            u_off = 0
            for raw_b, pad_b in zip(out_bytes_list, pad_out_bytes):
                if raw_b > 0:
                    out_flat[u_off : u_off + raw_b].copy_(packed_recv[r_off : r_off + raw_b], non_blocking=True)
                u_off += raw_b
                r_off += pad_b
            if not output.is_contiguous():
                output.copy_(out_flat.view(output.dtype).view(output.shape), non_blocking=True)

        if _record_stats:
            self._stats.record_certified("all_to_all_single")
        return self._wrap_async(async_op, dev)

    def all_to_all(
        self,
        output_tensor_list: Sequence[Any],
        input_tensor_list: Sequence[Any],
        group: Any = None,
        async_op: bool = False,
    ) -> Any:
        pg, _rk, ws, _key = self._resolve_group(group)
        if ws == 1:
            if len(output_tensor_list) > 0 and len(input_tensor_list) > 0:
                output_tensor_list[0].copy_(input_tensor_list[0].reshape(output_tensor_list[0].shape), non_blocking=True)
            self._stats.record_noop("all_to_all")
            return self._wrap_async(async_op, output_tensor_list[0].device.index if output_tensor_list and output_tensor_list[0].is_cuda else 0)
        if ws > 8:
            return self._fallback("all_to_all", "world_size_gt_8", output_tensor_list, input_tensor_list, group=group, async_op=async_op)
        if any(not t.is_cuda for t in (*output_tensor_list, *input_tensor_list)):
            return self._fallback("all_to_all", "cpu_tensor", output_tensor_list, input_tensor_list, group=group, async_op=async_op)

        dev = int(output_tensor_list[0].device.index)
        in_u8_list = [t.contiguous().reshape(-1).view(torch.uint8) for t in input_tensor_list]
        in_splits = [int(t.numel()) for t in in_u8_list]
        out_splits = [int(t.numel()) * int(t.element_size()) for t in output_tensor_list]
        flat_in = torch.cat(in_u8_list, dim=0) if sum(in_splits) > 0 else torch.empty((0,), dtype=torch.uint8, device=f"cuda:{dev}")
        flat_out = torch.empty((sum(out_splits),), dtype=torch.uint8, device=f"cuda:{dev}")
        work = self.all_to_all_single(
            flat_out,
            flat_in,
            output_split_sizes=out_splits,
            input_split_sizes=in_splits,
            group=group,
            async_op=False,
            _record_stats=False,
        )
        _ = work
        off = 0
        for out_t, nbytes in zip(output_tensor_list, out_splits):
            if nbytes > 0:
                out_t.copy_(flat_out[off : off + nbytes].view(out_t.dtype).view(out_t.shape), non_blocking=True)
            off += nbytes
        self._stats.record_certified("all_to_all")
        return self._wrap_async(async_op, dev)

    def broadcast(
        self,
        tensor: Any,
        src: int = 0,
        group: Any = None,
        async_op: bool = False,
        group_src: int | None = None,
    ) -> Any:
        pg, rk, ws, _key = self._resolve_group(group)
        total_bytes = int(tensor.numel()) * int(tensor.element_size())
        if ws == 1 or total_bytes == 0:
            self._stats.record_noop("broadcast")
            return self._wrap_async(async_op, tensor.device.index if tensor.is_cuda else 0)
        if ws > 8:
            extra = {"group_src": group_src} if group_src is not None else {}
            return self._fallback("broadcast", "world_size_gt_8", tensor, src=src, group=group, async_op=async_op, **extra)
        if not tensor.is_cuda:
            return self._fallback("broadcast", "cpu_tensor", tensor, src=src, group=group, async_op=async_op)

        root = int(group_src) if group_src is not None else self._to_group_rank(pg, src)
        dev = int(tensor.device.index)
        pool = self._get_pool(pg, dev)

        if "broadcast_bytes" in self._capabilities:
            max_chunk_bytes = 8 * 1024 * 1024
            if total_bytes > max_chunk_bytes:
                flat_u8 = tensor.contiguous().reshape(-1).view(torch.uint8)
                off = 0
                while off < total_bytes:
                    sz = min(max_chunk_bytes, total_bytes - off)
                    sub = flat_u8[off : off + sz]
                    self.broadcast(sub, src=src, group=pg, async_op=False, group_src=group_src)
                    off += sz
                if rk != root and not tensor.is_contiguous():
                    tensor.copy_(flat_u8.view(tensor.dtype).view(tensor.shape), non_blocking=True)
                return self._wrap_async(async_op, dev)
            blocks, threads = _choose_grid(total_bytes, ws)
            art, loaded = self._get_or_compile(
                ["compile", "broadcast_bytes", str(ws), str(total_bytes), str(root), str(blocks), str(threads)],
                group=pg,
                pool=pool,
            )
            pair, bidx = pool.get_stg_bank_pair(max(total_bytes, 16))
            stg = pair.stg_allocs[bidx]
            sig_alloc, ep_mgr, ep_base = pool.acquire_signal_epoch(
                num_channels=int(art.binding.get("num_channels", 1)),
                required_max_ep=int(art.binding.get("max_ep_per_launch", 2)),
            )
            src_u8 = _ensure_aligned16_u8(pool, tensor.contiguous().reshape(-1).view(torch.uint8))
            self._launch_on_current_stream(
                pool,
                art,
                loaded,
                [
                    ("pointer", int(src_u8.data_ptr())),
                    ("pointer", stg.peer_table_ptr),
                    ("pointer", sig_alloc.peer_table_ptr),
                    ("i32", pool.rank),
                    ("i32", ep_base),
                ],
                ep_mgr,
            )
            if rk != root:
                out_view = self._alloc_u8_view(stg)[:total_bytes].view(tensor.dtype).view(tensor.shape)
                tensor.copy_(out_view, non_blocking=True)
            self._stats.record_certified("broadcast")
            return self._wrap_async(async_op, dev)

        # Existing certified kernel path via moe_alltoall_f32 (root pushes to all peers)
        pad_bytes = _align_up(total_bytes, 16)
        src_u8_raw = tensor.contiguous().reshape(-1).view(torch.uint8)
        if rk == root:
            if total_bytes == pad_bytes and (int(src_u8_raw.data_ptr()) % 16 == 0):
                send_u8 = src_u8_raw
            else:
                send_u8 = pool.get_local_scratch_u8(pad_bytes)
                send_u8[:total_bytes].copy_(src_u8_raw, non_blocking=True)
            cnt_t = torch.full((ws,), pad_bytes, dtype=torch.int32, device=f"cuda:{dev}")
        else:
            send_u8 = pool.get_local_scratch_u8(16)
            cnt_t = torch.zeros((ws,), dtype=torch.int32, device=f"cuda:{dev}")
        zero_off = torch.zeros((ws,), dtype=torch.int32, device=f"cuda:{dev}")
        recv_u8 = torch.empty((pad_bytes,), dtype=torch.uint8, device=f"cuda:{dev}")
        self._exec_alltoall_vec4_or_bytes(
            pool, pg, send_u8, recv_u8, zero_off, zero_off, cnt_t, pad_bytes
        )
        if rk != root:
            tensor.copy_(recv_u8[:total_bytes].view(tensor.dtype).view(tensor.shape), non_blocking=True)
        self._stats.record_certified("broadcast")
        return self._wrap_async(async_op, dev)

    def reduce(
        self,
        tensor: Any,
        dst: int = 0,
        op: Any = None,
        group: Any = None,
        async_op: bool = False,
        group_dst: int | None = None,
    ) -> Any:
        pg, rk, ws, _key = self._resolve_group(group)
        n_elems = int(tensor.numel())
        if ws == 1 or n_elems == 0:
            self._stats.record_noop("reduce")
            return self._wrap_async(async_op, tensor.device.index if tensor.is_cuda else 0)
        if ws > 8:
            extra = {"group_dst": group_dst} if group_dst is not None else {}
            return self._fallback("reduce", "world_size_gt_8", tensor, dst=dst, op=op, group=group, async_op=async_op, **extra)
        if not tensor.is_cuda:
            return self._fallback("reduce", "cpu_tensor", tensor, dst=dst, op=op, group=group, async_op=async_op)

        op_str = _reduce_op_name(op)
        dt_str = _typed_dtype_name(tensor.dtype)
        if op_str is None:
            return self._fallback("reduce", f"unsupported_reduce_op:{op}", tensor, dst=dst, op=op, group=group, async_op=async_op)
        if dt_str is None:
            return self._fallback("reduce", f"unsupported_dtype:{tensor.dtype}", tensor, dst=dst, op=op, group=group, async_op=async_op)

        root = int(group_dst) if group_dst is not None else self._to_group_rank(pg, dst)
        dev = int(tensor.device.index)

        max_chunk_elems = 4 * 1024 * 1024
        if n_elems > max_chunk_elems:
            flat = tensor.contiguous().view(-1)
            off = 0
            while off < n_elems:
                sz = min(max_chunk_elems, n_elems - off)
                sub = flat[off : off + sz]
                self.reduce(sub, dst=dst, op=op, group=pg, async_op=False, group_dst=group_dst)
                off += sz
            if rk == root and not tensor.is_contiguous():
                tensor.copy_(flat.view(tensor.shape), non_blocking=True)
            return self._wrap_async(async_op, dev)

        pool = self._get_pool(pg, dev)

        if "reduce_typed" in self._capabilities:
            total_bytes = n_elems * int(tensor.element_size())
            blocks, threads = _choose_grid(total_bytes, ws)
            kargs = [
                "compile",
                "reduce_typed",
                str(ws),
                str(n_elems),
                str(root),
                str(blocks),
                str(threads),
                dt_str,
                op_str,
                str(self.fp16_max_abs_sum),
            ]
            art, loaded = self._get_or_compile(kargs, group=pg, pool=pool)
            pair, bidx = pool.get_stg_bank_pair(max(ws * total_bytes, 16))
            stg = pair.stg_allocs[bidx]
            local_out = torch.empty((n_elems,), dtype=tensor.dtype, device=f"cuda:{dev}")
            sig_alloc, ep_mgr, ep_base = pool.acquire_signal_epoch(
                num_channels=int(art.binding.get("num_channels", 1)),
                required_max_ep=int(art.binding.get("max_ep_per_launch", 2)),
            )
            flat_in = tensor.contiguous().view(-1)
            self._launch_on_current_stream(
                pool,
                art,
                loaded,
                [
                    ("pointer", int(flat_in.data_ptr())),
                    ("pointer", int(local_out.data_ptr())),
                    ("pointer", stg.peer_table_ptr),
                    ("pointer", sig_alloc.peer_table_ptr),
                    ("i32", pool.rank),
                    ("i32", ep_base),
                ],
                ep_mgr,
            )
            if rk == root:
                tensor.copy_(local_out.view(tensor.shape), non_blocking=True)
            self._stats.record_certified("reduce")
            return self._wrap_async(async_op, dev)

        if op_str == "sum" and tensor.dtype in (torch.float32, torch.bfloat16, torch.float16):
            flat_in = tensor.contiguous().view(-1)
            out_pad = self._exec_twoshot_allreduce_legacy(pool, pg, flat_in, n_elems, tensor.dtype)
            if rk == root:
                tensor.copy_(out_pad[:n_elems].view(tensor.shape), non_blocking=True)
            self._stats.record_certified("reduce")
            return self._wrap_async(async_op, dev)

        return self._fallback(
            "reduce",
            f"subcommand_unavailable:reduce_typed({dt_str},{op_str})",
            tensor,
            dst=dst,
            op=op,
            group=group,
            async_op=async_op,
        )

    def scatter(
        self,
        tensor: Any,
        scatter_list: Sequence[Any] | None = None,
        src: int = 0,
        group: Any = None,
        async_op: bool = False,
        group_src: int | None = None,
    ) -> Any:
        pg, rk, ws, _key = self._resolve_group(group)
        shard_bytes = int(tensor.numel()) * int(tensor.element_size())
        if ws == 1:
            if scatter_list is not None and len(scatter_list) > 0 and shard_bytes > 0:
                tensor.copy_(scatter_list[0].reshape(tensor.shape), non_blocking=True)
            self._stats.record_noop("scatter")
            return self._wrap_async(async_op, tensor.device.index if tensor.is_cuda else 0)
        if shard_bytes == 0:
            self._stats.record_noop("scatter")
            return self._wrap_async(async_op, tensor.device.index if tensor.is_cuda else 0)
        if ws > 8:
            extra = {"group_src": group_src} if group_src is not None else {}
            return self._fallback("scatter", "world_size_gt_8", tensor, scatter_list=scatter_list, src=src, group=group, async_op=async_op, **extra)
        if not tensor.is_cuda:
            return self._fallback("scatter", "cpu_tensor", tensor, scatter_list=scatter_list, src=src, group=group, async_op=async_op)

        root = int(group_src) if group_src is not None else self._to_group_rank(pg, src)
        dev = int(tensor.device.index)

        max_chunk_shard = max(16, ((8 * 1024 * 1024) // ws) & ~15)
        if shard_bytes > max_chunk_shard:
            out_contig = tensor.is_contiguous()
            out_u8 = (
                tensor.reshape(-1).view(torch.uint8)
                if out_contig
                else torch.empty((shard_bytes,), dtype=torch.uint8, device=f"cuda:{dev}")
            )
            src_u8_list = (
                [t.contiguous().reshape(-1).view(torch.uint8) for t in scatter_list]
                if rk == root and scatter_list is not None
                else None
            )
            off = 0
            while off < shard_bytes:
                sz = min(max_chunk_shard, shard_bytes - off)
                sub_out = out_u8[off : off + sz]
                sub_list = [s[off : off + sz] for s in src_u8_list] if src_u8_list is not None else None
                self.scatter(sub_out, scatter_list=sub_list, src=src, group=pg, async_op=False, group_src=group_src)
                off += sz
            if not out_contig:
                tensor.copy_(out_u8.view(tensor.dtype).view(tensor.shape), non_blocking=True)
            return self._wrap_async(async_op, dev)

        pool = self._get_pool(pg, dev)

        if "scatter_bytes" in self._capabilities:
            blocks, threads = _choose_grid(ws * shard_bytes, ws)
            art, loaded = self._get_or_compile(
                ["compile", "scatter_bytes", str(ws), str(shard_bytes), str(root), str(blocks), str(threads)],
                group=pg,
                pool=pool,
            )
            pair, bidx = pool.get_stg_bank_pair(max(shard_bytes, 16))
            stg = pair.stg_allocs[bidx]
            sig_alloc, ep_mgr, ep_base = pool.acquire_signal_epoch(
                num_channels=int(art.binding.get("num_channels", 1)),
                required_max_ep=int(art.binding.get("max_ep_per_launch", 2)),
            )
            if rk == root and scatter_list is not None:
                packed_src = _ensure_aligned16_u8(
                    pool,
                    torch.cat([t.contiguous().reshape(-1).view(torch.uint8) for t in scatter_list], dim=0),
                )
            else:
                packed_src = pool.get_local_scratch_u8(16)
            self._launch_on_current_stream(
                pool,
                art,
                loaded,
                [
                    ("pointer", int(packed_src.data_ptr())),
                    ("pointer", stg.peer_table_ptr),
                    ("pointer", sig_alloc.peer_table_ptr),
                    ("i32", pool.rank),
                    ("i32", ep_base),
                ],
                ep_mgr,
            )
            out_view = stg.local_tensor(torch.uint8, (shard_bytes,)).view(tensor.dtype).view(tensor.shape)
            tensor.copy_(out_view, non_blocking=True)
            self._stats.record_certified("scatter")
            return self._wrap_async(async_op, dev)

        # Existing certified kernel path via moe_alltoall_f32
        pad_shard = _align_up(shard_bytes, 16)
        if rk == root and scatter_list is not None:
            packed_send = pool.get_local_scratch_u8(ws * pad_shard)
            for p, chunk in enumerate(scatter_list):
                c_u8 = chunk.contiguous().reshape(-1).view(torch.uint8)
                packed_send[p * pad_shard : p * pad_shard + shard_bytes].copy_(c_u8, non_blocking=True)
            send_off = torch.tensor([p * pad_shard for p in range(ws)], dtype=torch.int32, device=f"cuda:{dev}")
            send_cnt = torch.full((ws,), pad_shard, dtype=torch.int32, device=f"cuda:{dev}")
        else:
            packed_send = pool.get_local_scratch_u8(16)
            send_off = torch.zeros((ws,), dtype=torch.int32, device=f"cuda:{dev}")
            send_cnt = torch.zeros((ws,), dtype=torch.int32, device=f"cuda:{dev}")
        dst_off = torch.zeros((ws,), dtype=torch.int32, device=f"cuda:{dev}")
        recv_u8 = torch.empty((pad_shard,), dtype=torch.uint8, device=f"cuda:{dev}")
        self._exec_alltoall_vec4_or_bytes(
            pool, pg, packed_send, recv_u8, send_off, dst_off, send_cnt, pad_shard
        )
        tensor.copy_(recv_u8[:shard_bytes].view(tensor.dtype).view(tensor.shape), non_blocking=True)
        self._stats.record_certified("scatter")
        return self._wrap_async(async_op, dev)

    def gather(
        self,
        tensor: Any,
        gather_list: Sequence[Any] | None = None,
        dst: int = 0,
        group: Any = None,
        async_op: bool = False,
        group_dst: int | None = None,
    ) -> Any:
        pg, rk, ws, _key = self._resolve_group(group)
        shard_bytes = int(tensor.numel()) * int(tensor.element_size())
        if ws == 1:
            if gather_list is not None and len(gather_list) > 0 and shard_bytes > 0:
                gather_list[0].copy_(tensor.reshape(gather_list[0].shape), non_blocking=True)
            self._stats.record_noop("gather")
            return self._wrap_async(async_op, tensor.device.index if tensor.is_cuda else 0)
        if shard_bytes == 0:
            self._stats.record_noop("gather")
            return self._wrap_async(async_op, tensor.device.index if tensor.is_cuda else 0)
        if ws > 8:
            extra = {"group_dst": group_dst} if group_dst is not None else {}
            return self._fallback("gather", "world_size_gt_8", tensor, gather_list=gather_list, dst=dst, group=group, async_op=async_op, **extra)
        if not tensor.is_cuda:
            return self._fallback("gather", "cpu_tensor", tensor, gather_list=gather_list, dst=dst, group=group, async_op=async_op)

        root = int(group_dst) if group_dst is not None else self._to_group_rank(pg, dst)
        dev = int(tensor.device.index)

        max_chunk_shard = max(16, ((8 * 1024 * 1024) // ws) & ~15)
        if shard_bytes > max_chunk_shard:
            src_u8_full = tensor.contiguous().reshape(-1).view(torch.uint8)
            dst_entries: list[tuple[Any, bool, Any]] | None = None
            if rk == root and gather_list is not None:
                dst_entries = []
                for out_t in gather_list:
                    is_c = out_t.is_contiguous()
                    dst_u8 = (
                        out_t.reshape(-1).view(torch.uint8)
                        if is_c
                        else torch.empty((shard_bytes,), dtype=torch.uint8, device=f"cuda:{dev}")
                    )
                    dst_entries.append((out_t, is_c, dst_u8))
            off = 0
            while off < shard_bytes:
                sz = min(max_chunk_shard, shard_bytes - off)
                sub_in = src_u8_full[off : off + sz]
                sub_list = (
                    [dst_u8[off : off + sz] for _, _, dst_u8 in dst_entries]
                    if dst_entries is not None
                    else None
                )
                self.gather(sub_in, gather_list=sub_list, dst=dst, group=pg, async_op=False, group_dst=group_dst)
                off += sz
            if dst_entries is not None:
                for out_t, is_c, dst_u8 in dst_entries:
                    if not is_c:
                        out_t.copy_(dst_u8.view(out_t.dtype).view(out_t.shape), non_blocking=True)
            return self._wrap_async(async_op, dev)

        pool = self._get_pool(pg, dev)

        if "gather_bytes" in self._capabilities:
            blocks, threads = _choose_grid(ws * shard_bytes, ws)
            art, loaded = self._get_or_compile(
                ["compile", "gather_bytes", str(ws), str(shard_bytes), str(root), str(blocks), str(threads)],
                group=pg,
                pool=pool,
            )
            pair, bidx = pool.get_stg_bank_pair(max(ws * shard_bytes, 16))
            stg = pair.stg_allocs[bidx]
            sig_alloc, ep_mgr, ep_base = pool.acquire_signal_epoch(
                num_channels=int(art.binding.get("num_channels", 1)),
                required_max_ep=int(art.binding.get("max_ep_per_launch", 2)),
            )
            src_u8 = _ensure_aligned16_u8(pool, tensor.contiguous().reshape(-1).view(torch.uint8))
            self._launch_on_current_stream(
                pool,
                art,
                loaded,
                [
                    ("pointer", int(src_u8.data_ptr())),
                    ("pointer", stg.peer_table_ptr),
                    ("pointer", sig_alloc.peer_table_ptr),
                    ("i32", pool.rank),
                    ("i32", ep_base),
                ],
                ep_mgr,
            )
            if rk == root and gather_list is not None:
                out_view = stg.local_tensor(torch.uint8, (ws * shard_bytes,))
                for p, out_t in enumerate(gather_list):
                    chunk = out_view[p * shard_bytes : (p + 1) * shard_bytes].view(out_t.dtype).view(out_t.shape)
                    out_t.copy_(chunk, non_blocking=True)
            self._stats.record_certified("gather")
            return self._wrap_async(async_op, dev)

        # Existing certified kernel path via moe_alltoall_f32
        pad_shard = _align_up(shard_bytes, 16)
        src_u8_raw = tensor.contiguous().reshape(-1).view(torch.uint8)
        if shard_bytes == pad_shard and (int(src_u8_raw.data_ptr()) % 16 == 0):
            send_u8 = src_u8_raw
        else:
            send_u8 = pool.get_local_scratch_u8(pad_shard)
            send_u8[:shard_bytes].copy_(src_u8_raw, non_blocking=True)
        send_off = torch.zeros((ws,), dtype=torch.int32, device=f"cuda:{dev}")
        send_cnt_list = [pad_shard if p == root else 0 for p in range(ws)]
        dst_off_list = [rk * pad_shard if p == root else 0 for p in range(ws)]
        send_cnt = torch.tensor(send_cnt_list, dtype=torch.int32, device=f"cuda:{dev}")
        dst_off = torch.tensor(dst_off_list, dtype=torch.int32, device=f"cuda:{dev}")
        recv_n = ws * pad_shard if rk == root else 0
        recv_u8 = torch.empty((recv_n,), dtype=torch.uint8, device=f"cuda:{dev}")
        self._exec_alltoall_vec4_or_bytes(
            pool, pg, send_u8, recv_u8, send_off, dst_off, send_cnt, ws * pad_shard
        )
        if rk == root and gather_list is not None:
            for p, out_t in enumerate(gather_list):
                chunk = recv_u8[p * pad_shard : p * pad_shard + shard_bytes].view(out_t.dtype).view(out_t.shape)
                out_t.copy_(chunk, non_blocking=True)
        self._stats.record_certified("gather")
        return self._wrap_async(async_op, dev)

    def batch_isend_irecv(self, p2p_op_list: Sequence[Any]) -> list[Any]:
        if not p2p_op_list:
            self._stats.record_noop("batch_isend_irecv")
            return []

        if "p2p_exchange_bytes" not in self._capabilities:
            return self._fallback("batch_isend_irecv", "subcommand_unavailable:p2p_exchange_bytes", p2p_op_list)

        # Verify all P2POps belong to one group and use CUDA tensors
        groups = {getattr(op, "group", None) for op in p2p_op_list}
        if len(groups) != 1:
            return self._fallback("batch_isend_irecv", "multi_group_p2p", p2p_op_list)
        pg_raw = next(iter(groups))
        pg, rk, ws, _key = self._resolve_group(pg_raw)
        if ws == 1:
            self._stats.record_noop("batch_isend_irecv")
            return [_KCertWork()]
        if ws > 8:
            return self._fallback("batch_isend_irecv", "world_size_gt_8", p2p_op_list)
        if any(not op.tensor.is_cuda for op in p2p_op_list):
            return self._fallback("batch_isend_irecv", "cpu_tensor", p2p_op_list)

        dev = int(p2p_op_list[0].tensor.device.index)
        pool = self._get_pool(pg, dev)

        isend_fns = {dist.isend, _ORIG_DIST_FUNCS.get("isend")}
        irecv_fns = {dist.irecv, _ORIG_DIST_FUNCS.get("irecv")}

        send_entries: dict[int, list[tuple[Any, int]]] = {}
        recv_entries: dict[int, list[tuple[Any, int]]] = {}
        for op in p2p_op_list:
            peer_global = getattr(op, "peer", None)
            group_peer = getattr(op, "group_peer", None)
            peer = int(group_peer) if group_peer is not None else self._to_group_rank(pg, int(peer_global))
            nbytes = int(op.tensor.numel()) * int(op.tensor.element_size())
            if op.op in isend_fns:
                send_entries.setdefault(peer, []).append((op.tensor, nbytes))
            elif op.op in irecv_fns:
                recv_entries.setdefault(peer, []).append((op.tensor, nbytes))
            else:
                return self._fallback("batch_isend_irecv", f"unknown_p2p_op:{op.op}", p2p_op_list)

        total_send = sum(nb for ops in send_entries.values() for _, nb in ops)
        total_recv = sum(nb for ops in recv_entries.values() for _, nb in ops)
        max_bytes = _next_bucket_bytes(max(total_send, total_recv, 16), min_bucket=4096)

        # Pack send payload per peer in list order (preserves multi-op per-peer ordering)
        packed_send = pool.get_local_scratch_u8(max_bytes)
        meta_rows = [[0, 0, 0, 0] for _ in range(ws)]
        s_off = 0
        for p, ops in sorted(send_entries.items()):
            p_start = s_off
            p_bytes = 0
            for t, nb in ops:
                if nb > 0:
                    packed_send[s_off : s_off + nb].copy_(t.contiguous().reshape(-1).view(torch.uint8), non_blocking=True)
                s_off += nb
                p_bytes += nb
            meta_rows[p][0] = p_start
            meta_rows[p][1] = p_bytes

        r_off = 0
        recv_unpack: list[tuple[Any, int, int]] = []
        for p, ops in sorted(recv_entries.items()):
            p_start = r_off
            p_bytes = 0
            for t, nb in ops:
                recv_unpack.append((t, r_off, nb))
                r_off += nb
                p_bytes += nb
            meta_rows[p][2] = p_start
            meta_rows[p][3] = p_bytes

        # Coordinate (max_bytes, need_alltoall) across ALL ranks (INCLUDING ws == 2!)
        # so every rank agrees 100% on branch choice, grid size, and symmetric IPC bucket size.
        local_need_a2a = 0 if (ws == 2 and len(send_entries) <= 1 and len(recv_entries) <= 1) else 1
        coord_t = torch.tensor([max_bytes, local_need_a2a], dtype=torch.int64, device=f"cuda:{dev}")
        with _internal_dist_guard():
            _ORIG_DIST_FUNCS["all_reduce"](coord_t, op=dist.ReduceOp.MAX, group=pg)
        max_bytes = int(coord_t[0].item())
        need_alltoall = int(coord_t[1].item()) != 0
        if packed_send.numel() < max_bytes:
            new_send = pool.get_local_scratch_u8(max_bytes)
            if total_send > 0:
                new_send[:total_send].copy_(packed_send[:total_send], non_blocking=True)
            packed_send = new_send
        packed_send = _ensure_aligned16_u8(pool, packed_send)

        # 2-GPU pairwise exchange (when all ranks agree need_alltoall == False)
        # uses p2p_exchange_bytes directly; multi-peer / self+peer / W > 2 uses alltoall_bytes.
        if not need_alltoall:
            send_peer = next(iter(send_entries.keys())) if send_entries else pool.rank
            send_bytes = meta_rows[send_peer][1] if send_entries else 0
            recv_peer = next(iter(recv_entries.keys())) if recv_entries else pool.rank
            blocks, threads = _choose_grid(max(max_bytes, 16), ws)
            # Dynamic send_bytes governs exact transfer length; pass small static
            # memref extent (16) so Rocq unary nat compilation is O(1) and cached once.
            art, loaded = self._get_or_compile(
                ["compile", "p2p_exchange_bytes", str(ws), "16", str(blocks), str(threads)],
                group=pg,
                pool=pool,
            )
            pair, bidx = pool.get_stg_bank_pair(max(max_bytes, 16))
            stg = pair.stg_allocs[bidx]
            sig_alloc, ep_mgr, ep_base = pool.acquire_signal_epoch(
                num_channels=int(art.binding.get("num_channels", 1)),
                required_max_ep=int(art.binding.get("max_ep_per_launch", 2)),
            )
            self._launch_on_current_stream(
                pool,
                art,
                loaded,
                [
                    ("pointer", int(packed_send.data_ptr())),
                    ("pointer", stg.peer_table_ptr),
                    ("pointer", sig_alloc.peer_table_ptr),
                    ("i32", pool.rank),
                    ("i32", int(send_peer)),
                    ("i32", int(recv_peer)),
                    ("i32", int(send_bytes)),
                    ("i32", ep_base),
                ],
                ep_mgr,
            )
            if total_recv > 0:
                out_view = stg.local_tensor(torch.uint8, (total_recv,))
                for t, off, nb in recv_unpack:
                    if nb > 0:
                        t.copy_(out_view[off : off + nb].view(t.dtype).view(t.shape), non_blocking=True)
        else:
            src_off_list = [meta_rows[p][0] for p in range(ws)]
            cnt_list = [meta_rows[p][1] for p in range(ws)]
            # Exchange destination byte offsets using small int32 allgather
            my_recv_offs = [meta_rows[p][2] for p in range(ws)]
            my_recv_t = torch.tensor(my_recv_offs, dtype=torch.int32, device=f"cuda:{dev}")
            all_recv_u8 = torch.empty((ws * ws * 4,), dtype=torch.uint8, device=f"cuda:{dev}")
            self._exec_allgather_bytes(pool, pg, my_recv_t.view(torch.uint8), all_recv_u8, ws * 4)
            all_recv_mat = all_recv_u8.view(torch.int32).view(ws, ws)
            dst_off_t = all_recv_mat[:, pool.rank].contiguous()
            src_off_t = torch.tensor(src_off_list, dtype=torch.int32, device=f"cuda:{dev}")
            cnt_t = torch.tensor(cnt_list, dtype=torch.int32, device=f"cuda:{dev}")
            dst_packed = torch.empty((total_recv,), dtype=torch.uint8, device=f"cuda:{dev}")
            self._exec_alltoall_vec4_or_bytes(
                pool, pg, packed_send, dst_packed, src_off_t, dst_off_t, cnt_t, max(max_bytes, 16)
            )
            if total_recv > 0:
                for t, off, nb in recv_unpack:
                    if nb > 0:
                        t.copy_(dst_packed[off : off + nb].view(t.dtype).view(t.shape), non_blocking=True)

        self._stats.record_certified("batch_isend_irecv")
        ev = torch.cuda.Event()
        ev.record(torch.cuda.current_stream(dev))
        return [_KCertWork(event=ev, device_id=dev)]

    # Point-to-point & host-object wrappers (honest fallback accounting)
    def isend(self, *args: Any, **kwargs: Any) -> Any:
        return self._fallback("isend", "p2p_single_op", *args, **kwargs)

    def irecv(self, *args: Any, **kwargs: Any) -> Any:
        return self._fallback("irecv", "p2p_single_op", *args, **kwargs)

    def send(self, *args: Any, **kwargs: Any) -> Any:
        return self._fallback("send", "p2p_single_op", *args, **kwargs)

    def recv(self, *args: Any, **kwargs: Any) -> Any:
        return self._fallback("recv", "p2p_single_op", *args, **kwargs)

    def all_gather_object(self, *args: Any, **kwargs: Any) -> Any:
        return self._fallback("all_gather_object", "host_python_object", *args, **kwargs)

    def broadcast_object_list(self, *args: Any, **kwargs: Any) -> Any:
        return self._fallback("broadcast_object_list", "host_python_object", *args, **kwargs)

    # ------------------------------------------------------------------
    # Fused Path A Certified Execution Helpers (e.g., #16 GEMM+RS)
    # ------------------------------------------------------------------

    def gemm_reduce_scatter_tf32(
        self,
        a_local: Any,
        b_local: Any,
        *,
        group: Any = None,
        bm: int = 64,
        bn: int = 64,
        blocks: int = 16,
    ) -> Any:
        """Execute certified fused ``tp_gemm_rs_tf32_bk32`` (PKB #16) over the IPC pool."""
        pg, rk, ws, _key = self._resolve_group(group)
        if a_local.dtype != torch.float32 or b_local.dtype != torch.float32:
            raise ValueError("gemm_reduce_scatter_tf32 requires float32 inputs")
        if a_local.dim() != 2 or b_local.dim() != 2:
            raise ValueError("gemm_reduce_scatter_tf32 requires 2D tensors")

        m, k = int(a_local.shape[0]), int(a_local.shape[1])
        k_b, n = int(b_local.shape[0]), int(b_local.shape[1])
        if k != k_b:
            raise ValueError(f"Inner dimension mismatch: A has K={k}, B has K={k_b}")
        if ws == 1:
            self._stats.record_noop("gemm_reduce_scatter_tf32")
            return torch.matmul(a_local, b_local)
        if ws > 8:
            raise ValueError(f"gemm_reduce_scatter_tf32 supports world_size <= 8, got {ws}")

        dev = int(a_local.device.index)
        pool = self._get_pool(pg, dev)
        tiles_total = (m // bm) * (n // bn)

        art, loaded = self._get_or_compile(
            ["compile", "tp_gemm_rs_tf32_bk32", str(ws), str(m), str(n), str(k), str(bm), str(bn), str(blocks)],
            group=pg,
            pool=pool,
        )
        shard_m = m // ws
        buf_bytes = max(1, ws - 1) * shard_m * n * 4
        pair, bidx = pool.get_stg_bank_pair(buf_bytes)
        stg = pair.stg_allocs[bidx]
        sig_alloc, ep_mgr, ep_base = pool.acquire_signal_epoch(
            num_channels=max(2, ws * tiles_total),
            required_max_ep=2,
        )

        a_c = a_local.contiguous()
        b_c = b_local.contiguous()
        out_shard = torch.empty((shard_m, n), dtype=torch.float32, device=f"cuda:{dev}")

        self._launch_on_current_stream(
            pool,
            art,
            loaded,
            [
                ("pointer", int(a_c.data_ptr())),
                ("pointer", int(b_c.data_ptr())),
                ("pointer", int(out_shard.data_ptr())),
                ("pointer", stg.peer_table_ptr),
                ("pointer", sig_alloc.peer_table_ptr),
                ("i32", rk),
                ("i32", ep_base),
            ],
            ep_mgr,
        )
        self._stats.record_certified("tp_gemm_rs_tf32_bk32", fused=True)
        return out_shard

    # ------------------------------------------------------------------
    # Monkey-patching context manager for torch.distributed & dist.nn.functional
    # ------------------------------------------------------------------

    @contextmanager
    def patch_torch_distributed(self) -> Iterator[KCertDistributedBackend]:
        """Context manager patching ``torch.distributed.*`` and ``distributed.nn.functional.*``."""
        if dist is None:
            yield self
            return

        _snapshot_original_dist()
        backend = self

        def _make_wrapper(name: str, orig_fn: Any) -> Any:
            method = getattr(backend, name)

            def _wrapped(*args: Any, **kwargs: Any) -> Any:
                if _in_internal_dist():
                    return orig_fn(*args, **kwargs)
                return method(*args, **kwargs)

            _wrapped.__name__ = name
            _wrapped.__qualname__ = f"kcert.distributed.{name}"
            return _wrapped

        # Build autograd-preserving wrappers for torch.distributed.nn.functional
        nn_wrappers: dict[str, Any] = {}
        if dist_nn_functional is not None and torch is not None:
            class _KCertNNAllReduce(torch.autograd.Function):
                @staticmethod
                def forward(ctx: Any, tensor: Any, op: Any, group: Any) -> Any:
                    ctx.op = op
                    ctx.group = group
                    out = tensor.clone(memory_format=torch.contiguous_format)
                    backend.all_reduce(out, op=op, group=group)
                    return out

                @staticmethod
                def backward(ctx: Any, grad_output: Any) -> tuple[Any, None, None]:
                    return _KCertNNAllReduce.apply(grad_output, ctx.op, ctx.group), None, None

            class _KCertNNAllGather(torch.autograd.Function):
                @staticmethod
                def forward(ctx: Any, tensor: Any, group: Any) -> tuple[Any, ...]:
                    ctx.group = group
                    ctx.in_shape = tensor.shape
                    ctx.in_dtype = tensor.dtype
                    ctx.in_device = tensor.device
                    pg, _rk, ws, _k = backend._resolve_group(group)
                    t_c = tensor.contiguous()
                    out_list = [torch.empty_like(t_c) for _ in range(ws)]
                    backend.all_gather(out_list, t_c, group=pg)
                    return tuple(out_list)

                @staticmethod
                def backward(ctx: Any, *grad_outputs: Any) -> tuple[Any, None]:
                    grads = [
                        torch.zeros(ctx.in_shape, dtype=ctx.in_dtype, device=ctx.in_device)
                        if g is None
                        else g.contiguous()
                        for g in grad_outputs
                    ]
                    gx = torch.empty(ctx.in_shape, dtype=ctx.in_dtype, device=ctx.in_device)
                    backend.reduce_scatter(gx, grads, op=dist.ReduceOp.SUM, group=ctx.group)
                    return gx, None

            class _KCertNNAllToAll(torch.autograd.Function):
                @staticmethod
                def forward(ctx: Any, group: Any, output_tensor_list: Any, *input_tensors: Any) -> tuple[Any, ...]:
                    ctx.group = group
                    ctx.in_shapes = [t.shape for t in input_tensors]
                    ctx.out_shapes = [t.shape for t in output_tensor_list]
                    ctx.in_dtype = input_tensors[0].dtype
                    ctx.in_device = input_tensors[0].device
                    outs = [t.contiguous() for t in output_tensor_list]
                    backend.all_to_all(outs, [t.contiguous() for t in input_tensors], group=group)
                    return tuple(outs)

                @staticmethod
                def backward(ctx: Any, *grad_outputs: Any) -> tuple[Any, ...]:
                    grads_in = [
                        torch.empty(sh, dtype=ctx.in_dtype, device=ctx.in_device)
                        for sh in ctx.in_shapes
                    ]
                    grads_out = [
                        torch.zeros(sh, dtype=ctx.in_dtype, device=ctx.in_device)
                        if g is None
                        else g.contiguous()
                        for g, sh in zip(grad_outputs, ctx.out_shapes)
                    ]
                    backend.all_to_all(grads_in, grads_out, group=ctx.group)
                    return (None, None, *grads_in)

            class _KCertNNAllToAllSingle(torch.autograd.Function):
                @staticmethod
                def forward(
                    ctx: Any,
                    output: Any,
                    input_t: Any,
                    output_split_sizes: Any,
                    input_split_sizes: Any,
                    group: Any,
                ) -> Any:
                    ctx.group = group
                    ctx.in_shape = input_t.shape
                    ctx.output_split_sizes = input_split_sizes
                    ctx.input_split_sizes = output_split_sizes
                    out = output.contiguous()
                    backend.all_to_all_single(
                        out,
                        input_t.contiguous(),
                        output_split_sizes=output_split_sizes,
                        input_split_sizes=input_split_sizes,
                        group=group,
                    )
                    return out

                @staticmethod
                def backward(ctx: Any, grad_output: Any) -> tuple[Any, Any, None, None, None]:
                    grad_in = torch.empty(ctx.in_shape, dtype=grad_output.dtype, device=grad_output.device)
                    backend.all_to_all_single(
                        grad_in,
                        grad_output.contiguous(),
                        output_split_sizes=ctx.output_split_sizes,
                        input_split_sizes=ctx.input_split_sizes,
                        group=ctx.group,
                    )
                    return None, grad_in, None, None, None

            class _KCertNNReduceScatter(torch.autograd.Function):
                @staticmethod
                def forward(ctx: Any, output: Any, op: Any, group: Any, *input_list: Any) -> Any:
                    ctx.group = group
                    out = output.contiguous()
                    backend.reduce_scatter(out, [t.contiguous() for t in input_list], op=op, group=group)
                    return out

                @staticmethod
                def backward(ctx: Any, grad_output: Any) -> tuple[Any, ...]:
                    grads = _KCertNNAllGather.apply(grad_output, ctx.group)
                    return (None, None, None, *grads)

            def _nn_all_reduce(tensor: Any, op: Any = dist.ReduceOp.SUM, group: Any = None) -> Any:
                if _reduce_op_name(op) != "sum":
                    backend._stats.record_fallback("nn.all_reduce", f"non_sum_autograd_op:{op}")
                    orig = _ORIG_DIST_NN_FUNCS.get("all_reduce")
                    if orig is not None:
                        with _internal_dist_guard():
                            return orig(tensor, op=op, group=group)
                return _KCertNNAllReduce.apply(tensor, op, group)

            def _nn_all_gather(tensor: Any, group: Any = None) -> list[Any]:
                return list(_KCertNNAllGather.apply(tensor, group))

            def _nn_all_to_all(output_tensor_list: Any, input_tensor_list: Any, group: Any = None) -> list[Any]:
                return list(_KCertNNAllToAll.apply(group, output_tensor_list, *input_tensor_list))

            def _nn_all_to_all_single(
                output: Any,
                input: Any,
                output_split_sizes: Any = None,
                input_split_sizes: Any = None,
                group: Any = None,
            ) -> Any:
                return _KCertNNAllToAllSingle.apply(output, input, output_split_sizes, input_split_sizes, group)

            def _nn_reduce_scatter(output: Any, input_list: Any, op: Any = dist.ReduceOp.SUM, group: Any = None) -> Any:
                if _reduce_op_name(op) != "sum":
                    backend._stats.record_fallback("nn.reduce_scatter", f"non_sum_autograd_op:{op}")
                    orig = _ORIG_DIST_NN_FUNCS.get("reduce_scatter")
                    if orig is not None:
                        with _internal_dist_guard():
                            return orig(output, input_list, op=op, group=group)
                return _KCertNNReduceScatter.apply(output, op, group, *input_list)

            nn_wrappers = {
                "all_reduce": _nn_all_reduce,
                "all_gather": _nn_all_gather,
                "all_to_all": _nn_all_to_all,
                "all_to_all_single": _nn_all_to_all_single,
                "reduce_scatter": _nn_reduce_scatter,
            }

        saved_dist: dict[str, Any] = {}
        saved_nn: dict[str, Any] = {}
        saved_p2p_cls: Any = None
        with self._patch_lock:
            self._active_patches += 1
            wrapped_map: dict[str, Any] = {}
            for name, orig_fn in _ORIG_DIST_FUNCS.items():
                saved_dist[name] = getattr(dist, name)
                wfn = _make_wrapper(name, orig_fn)
                wrapped_map[name] = wfn
                setattr(dist, name, wfn)
            # Wrap dist.P2POp so dist.P2POp(dist.isend, ...) passes PyTorch's
            # strict _check_op(op in (orig_isend, orig_irecv)) check cleanly!
            if hasattr(dist, "P2POp"):
                orig_p2p_cls = dist.P2POp
                saved_p2p_cls = orig_p2p_cls
                orig_isend = _ORIG_DIST_FUNCS.get("isend")
                orig_irecv = _ORIG_DIST_FUNCS.get("irecv")
                w_isend = wrapped_map.get("isend")
                w_irecv = wrapped_map.get("irecv")

                def _kcert_p2p_op(op: Any, *args: Any, **kwargs: Any) -> Any:
                    if op is w_isend and orig_isend is not None:
                        op = orig_isend
                    elif op is w_irecv and orig_irecv is not None:
                        op = orig_irecv
                    return orig_p2p_cls(op, *args, **kwargs)

                setattr(dist, "P2POp", _kcert_p2p_op)
            if dist_nn_functional is not None:
                for name, fn in nn_wrappers.items():
                    if hasattr(dist_nn_functional, name):
                        saved_nn[name] = getattr(dist_nn_functional, name)
                        setattr(dist_nn_functional, name, fn)
        try:
            yield self
        finally:
            with self._patch_lock:
                if saved_p2p_cls is not None:
                    setattr(dist, "P2POp", saved_p2p_cls)
                for name, prev_fn in saved_dist.items():
                    setattr(dist, name, prev_fn)
                if dist_nn_functional is not None:
                    for name, prev_fn in saved_nn.items():
                        setattr(dist_nn_functional, name, prev_fn)
                self._active_patches = max(0, self._active_patches - 1)


# Module-level default backend helpers
_DEFAULT_BACKEND: KCertDistributedBackend | None = None


def get_default_backend(**kwargs: Any) -> KCertDistributedBackend:
    """Return (or lazily initialize) the process-wide ``KCertDistributedBackend``."""
    global _DEFAULT_BACKEND
    if _DEFAULT_BACKEND is None:
        _DEFAULT_BACKEND = KCertDistributedBackend(**kwargs)
    return _DEFAULT_BACKEND


@contextmanager
def kcert_distributed_backend(**kwargs: Any) -> Iterator[KCertDistributedBackend]:
    """Context manager creating, patching, and cleanly closing a ``KCertDistributedBackend``."""
    backend = KCertDistributedBackend(**kwargs)
    try:
        with backend.patch_torch_distributed():
            yield backend
    finally:
        backend.close(barrier=True)


@contextmanager
def patch_torch_distributed(
    backend: KCertDistributedBackend | None = None,
    **kwargs: Any,
) -> Iterator[KCertDistributedBackend]:
    """Patch ``torch.distributed`` using an existing backend or a fresh scoped one."""
    if backend is not None:
        with backend.patch_torch_distributed():
            yield backend
        return
    with kcert_distributed_backend(**kwargs) as scoped:
        yield scoped


__all__ = [
    "KCertDistributedBackend",
    "ProvenanceStats",
    "default_multigpu_core_path",
    "get_default_backend",
    "kcert_distributed_backend",
    "patch_torch_distributed",
    "probe_multigpu_core_subcommands",
]
