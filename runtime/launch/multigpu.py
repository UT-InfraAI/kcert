"""Multi-GPU NVLink cooperative launch & signal-buffer runtime contract (P_M2).

Implements the host-side runtime contract mirroring ``PtxMultiGpuPremises.v``
(``multigpu_launch_info``, ``multigpu_signal_contract``, ``shifted_epoch``):

- **No deprecated multi-device cooperative API**: launches use per-device
  ``cuLaunchCooperativeKernel`` calls on synchronized per-device streams,
  paired with per-device ``cuOccupancyMaxActiveBlocksPerMultiprocessor``
  co-residency checks and ``LaunchWatchdog`` hang protection.
- **Explicit P2P & multicast topology queries**: verifies
  ``CU_DEVICE_P2P_ATTRIBUTE_ACCESS_SUPPORTED``, optionally
  ``CU_DEVICE_P2P_ATTRIBUTE_NATIVE_ATOMIC_SUPPORTED``, and optionally
  ``CU_DEVICE_ATTRIBUTE_MULTICAST_SUPPORTED`` across all participating ranks.
- **Signal-buffer alignment, symmetric extents, and disjointness**: enforces
  128-byte signal alignment, identical symmetric payload extents across ranks,
  and strict disjointness between signal buffers and payload buffers.
- **Cross-launch anti-ABA signal-buffer lifetime management**
  (``SignalEpochManager``): supports both monotonic ``launch_gen`` epoch
  shifting (refusing ``u32`` wrap-around before launch) and host-synchronized
  all-rank ``cuStreamSynchronize`` + zero-init reset.

Untrusted for semantic correctness: a wrong refusal costs a plan rejection, and
co-residency / timeout enforcement prevents hangs from holding GPU locks.
"""
from __future__ import annotations

import ctypes
from dataclasses import dataclass, replace
from typing import Any, Sequence

from runtime.launch.cooperative import (
    CUDA_ERROR_COOPERATIVE_LAUNCH_TOO_LARGE,
    CU_DEVICE_ATTRIBUTE_COOPERATIVE_LAUNCH,
    CU_DEVICE_ATTRIBUTE_MULTIPROCESSOR_COUNT,
    DEFAULT_WATCHDOG_SECONDS,
    GRID_BLOCK_LIMIT,
    CooperativePlanRejected,
    LaunchWatchdog,
    grid_blocks,
)

# CUDA Driver API P2P & device attributes (cuda.h)
CU_DEVICE_P2P_ATTRIBUTE_PERFORMANCE_RANK = 1
CU_DEVICE_P2P_ATTRIBUTE_ACCESS_SUPPORTED = 2
CU_DEVICE_P2P_ATTRIBUTE_NATIVE_ATOMIC_SUPPORTED = 3
CU_DEVICE_ATTRIBUTE_MULTICAST_SUPPORTED = 134

SIGNAL_ALIGNMENT = 128
U32_MAX = (1 << 32) - 1


class MultiGpuPlanRejected(ValueError):
    """The multi-GPU collective launch violates P_M2 or co-residency and is rejected."""


def _check(result: int, what: str) -> None:
    if result != 0:
        raise RuntimeError(f"multigpu: {what}: CUDA error code {result}")


def _bind(cuda: Any) -> None:
    """Bind required CUDA Driver API entry points (idempotent; skipped on mocks)."""
    if getattr(cuda, "_kdsl_multigpu_bound", False):
        return
    cuda.cuInit.argtypes = [ctypes.c_uint]
    cuda.cuInit.restype = ctypes.c_int
    cuda.cuDeviceGetCount.argtypes = [ctypes.POINTER(ctypes.c_int)]
    cuda.cuDeviceGetCount.restype = ctypes.c_int
    cuda.cuDeviceGetAttribute.argtypes = [ctypes.POINTER(ctypes.c_int), ctypes.c_int, ctypes.c_int]
    cuda.cuDeviceGetAttribute.restype = ctypes.c_int
    cuda.cuDeviceGetP2PAttribute.argtypes = [
        ctypes.POINTER(ctypes.c_int),
        ctypes.c_int,
        ctypes.c_int,
        ctypes.c_int,
    ]
    cuda.cuDeviceGetP2PAttribute.restype = ctypes.c_int
    cuda.cuCtxSetCurrent.argtypes = [ctypes.c_void_p]
    cuda.cuCtxSetCurrent.restype = ctypes.c_int
    if hasattr(cuda, "cuCtxGetCurrent"):
        cuda.cuCtxGetCurrent.argtypes = [ctypes.POINTER(ctypes.c_void_p)]
        cuda.cuCtxGetCurrent.restype = ctypes.c_int
    cuda.cuCtxGetDevice.argtypes = [ctypes.POINTER(ctypes.c_int)]
    cuda.cuCtxGetDevice.restype = ctypes.c_int
    cuda.cuOccupancyMaxActiveBlocksPerMultiprocessor.argtypes = [
        ctypes.POINTER(ctypes.c_int),
        ctypes.c_void_p,
        ctypes.c_int,
        ctypes.c_size_t,
    ]
    cuda.cuOccupancyMaxActiveBlocksPerMultiprocessor.restype = ctypes.c_int
    cuda.cuLaunchCooperativeKernel.argtypes = [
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
    ]
    cuda.cuLaunchCooperativeKernel.restype = ctypes.c_int
    cuda.cuStreamSynchronize.argtypes = [ctypes.c_void_p]
    cuda.cuStreamSynchronize.restype = ctypes.c_int
    cuda.cuMemsetD32Async.argtypes = [
        ctypes.c_uint64,
        ctypes.c_uint,
        ctypes.c_size_t,
        ctypes.c_void_p,
    ]
    cuda.cuMemsetD32Async.restype = ctypes.c_int
    cuda._kdsl_multigpu_bound = True


def _save_current_context(cuda: Any) -> tuple[bool, ctypes.c_void_p | None]:
    """Capture the caller's active CUcontext if ``cuCtxGetCurrent`` is available."""
    if not hasattr(cuda, "cuCtxGetCurrent"):
        return False, None
    prev = ctypes.c_void_p()
    res = cuda.cuCtxGetCurrent(ctypes.byref(prev))
    if res != 0:
        return False, None
    return True, prev


def _restore_current_context(
    cuda: Any, has_saved: bool, saved_ctx: ctypes.c_void_p | None
) -> None:
    """Restore a previously saved CUcontext (no-op if none was captured)."""
    if has_saved and saved_ctx is not None:
        cuda.cuCtxSetCurrent(saved_ctx)


def load_cuda_driver(library_name: str = "libcuda.so.1") -> ctypes.CDLL:
    """Load the CUDA Driver shared library, initialize it, and bind entry points."""
    cuda = ctypes.CDLL(library_name)
    _bind(cuda)
    _check(cuda.cuInit(0), "cuInit")
    return cuda


def query_device_count(cuda: Any) -> int:
    _bind(cuda)
    count = ctypes.c_int()
    _check(cuda.cuDeviceGetCount(ctypes.byref(count)), "cuDeviceGetCount")
    return int(count.value)


def query_device_attribute(cuda: Any, attrib: int, device: int) -> int:
    _bind(cuda)
    val = ctypes.c_int()
    _check(
        cuda.cuDeviceGetAttribute(ctypes.byref(val), int(attrib), int(device)),
        f"cuDeviceGetAttribute(attrib={attrib}, device={device})",
    )
    return int(val.value)


def query_p2p_attribute(cuda: Any, attrib: int, src_device: int, dst_device: int) -> int:
    _bind(cuda)
    val = ctypes.c_int()
    _check(
        cuda.cuDeviceGetP2PAttribute(
            ctypes.byref(val), int(attrib), int(src_device), int(dst_device)
        ),
        f"cuDeviceGetP2PAttribute(attrib={attrib}, src={src_device}, dst={dst_device})",
    )
    return int(val.value)


def check_p2p_topology(
    cuda: Any,
    device_ids: Sequence[int],
    *,
    require_native_atomics: bool = False,
    require_multicast: bool = False,
) -> dict[str, Any]:
    """Query and validate P2P access, native atomics, and multicast across ``device_ids``."""
    _bind(cuda)
    ids = tuple(int(d) for d in device_ids)
    if not ids:
        raise MultiGpuPlanRejected("multigpu: device_ids must be non-empty")
    if len(set(ids)) != len(ids):
        raise MultiGpuPlanRejected(f"multigpu: duplicate device IDs in {ids}")
    if any(d < 0 for d in ids):
        raise MultiGpuPlanRejected(f"multigpu: negative device ID in {ids}")

    p2p_access: dict[tuple[int, int], int] = {}
    native_atomics: dict[tuple[int, int], int] = {}
    multicast_supported: dict[int, int] = {}

    for dev in ids:
        mc = query_device_attribute(cuda, CU_DEVICE_ATTRIBUTE_MULTICAST_SUPPORTED, dev)
        multicast_supported[dev] = mc
        if require_multicast and mc != 1:
            raise MultiGpuPlanRejected(
                f"multigpu: device {dev} does not support CUDA multicast "
                f"(CU_DEVICE_ATTRIBUTE_MULTICAST_SUPPORTED={mc})"
            )

    for src in ids:
        for dst in ids:
            if src == dst:
                continue
            acc = query_p2p_attribute(cuda, CU_DEVICE_P2P_ATTRIBUTE_ACCESS_SUPPORTED, src, dst)
            p2p_access[(src, dst)] = acc
            if acc != 1:
                raise MultiGpuPlanRejected(
                    f"multigpu: P2P access unsupported between GPU {src} and GPU {dst} "
                    f"(CU_DEVICE_P2P_ATTRIBUTE_ACCESS_SUPPORTED={acc})"
                )
            atom = query_p2p_attribute(
                cuda, CU_DEVICE_P2P_ATTRIBUTE_NATIVE_ATOMIC_SUPPORTED, src, dst
            )
            native_atomics[(src, dst)] = atom
            if require_native_atomics and atom != 1:
                raise MultiGpuPlanRejected(
                    f"multigpu: P2P native atomics unsupported between GPU {src} and GPU {dst} "
                    f"(CU_DEVICE_P2P_ATTRIBUTE_NATIVE_ATOMIC_SUPPORTED={atom})"
                )

    return {
        "device_ids": ids,
        "p2p_access": p2p_access,
        "native_atomics": native_atomics,
        "multicast_supported": multicast_supported,
    }


def shifted_epoch(launch_gen: int, max_ep_per_launch: int, ep: int) -> int:
    """Compute ``launch_gen * max_ep_per_launch + ep`` matching ``PtxMultiGpuPremises.shifted_epoch``.

    Raises ``MultiGpuPlanRejected`` before any ``u32`` wrap-around so cross-launch
    ABA on 32-bit signal words is impossible.
    """
    if launch_gen < 0:
        raise MultiGpuPlanRejected(f"multigpu: launch_gen must be >= 0, got {launch_gen}")
    if max_ep_per_launch < 1:
        raise MultiGpuPlanRejected(
            f"multigpu: max_ep_per_launch must be >= 1, got {max_ep_per_launch}"
        )
    if not (1 <= ep <= max_ep_per_launch):
        raise MultiGpuPlanRejected(
            f"multigpu: epoch {ep} outside [1, {max_ep_per_launch}]"
        )
    value = launch_gen * max_ep_per_launch + ep
    if value > U32_MAX:
        raise MultiGpuPlanRejected(
            f"multigpu: shifted epoch {value} overflows u32 (launch_gen={launch_gen}, "
            f"max_ep_per_launch={max_ep_per_launch}, ep={ep}); perform all-rank sync reset"
        )
    return value


def _ranges_overlap(base_a: int, size_a: int, base_b: int, size_b: int) -> bool:
    return not (base_a + size_a <= base_b or base_b + size_b <= base_a)


@dataclass(frozen=True)
class MultiGpuLaunchContract:
    """Runtime validation record mirroring ``PtxMultiGpuPremises.multigpu_launch_info``."""

    world_size: int
    buf_slots: int
    num_channels: int
    signal_bases: tuple[int, ...]
    payload_bases: tuple[int, ...]
    payload_bytes: int
    device_ids: tuple[int, ...] | None = None
    payload_extents: tuple[int, ...] | None = None
    signal_stride_bytes: int = SIGNAL_ALIGNMENT
    signal_bytes: int | None = None
    launch_gen: int = 0
    max_ep_per_launch: int = 1
    require_native_atomics: bool = False
    require_multicast: bool = False

    def resolved_device_ids(self) -> tuple[int, ...]:
        if self.device_ids is None:
            return tuple(range(self.world_size))
        return tuple(int(d) for d in self.device_ids)

    def resolved_signal_bytes(self) -> int:
        if self.signal_bytes is not None:
            return int(self.signal_bytes)
        return self.num_channels * self.signal_stride_bytes

    def validate(
        self,
        cuda: Any = None,
        *,
        signal_init_bounds: Sequence[Sequence[int]] | None = None,
    ) -> dict[str, Any]:
        """Validate all ``P_M2`` (``multigpu_signal_contract``) obligations."""
        if self.world_size < 1:
            raise MultiGpuPlanRejected(f"multigpu: world_size must be >= 1, got {self.world_size}")
        if self.buf_slots < 1:
            raise MultiGpuPlanRejected(f"multigpu: buf_slots must be >= 1, got {self.buf_slots}")
        if self.num_channels < 1:
            raise MultiGpuPlanRejected(
                f"multigpu: num_channels must be >= 1, got {self.num_channels}"
            )
        if self.launch_gen < 0:
            raise MultiGpuPlanRejected(f"multigpu: launch_gen must be >= 0, got {self.launch_gen}")
        if self.max_ep_per_launch < 1:
            raise MultiGpuPlanRejected(
                f"multigpu: max_ep_per_launch must be >= 1, got {self.max_ep_per_launch}"
            )
        max_shifted = (self.launch_gen + 1) * self.max_ep_per_launch
        if max_shifted > U32_MAX:
            raise MultiGpuPlanRejected(
                f"multigpu: launch generation {self.launch_gen} with max_ep={self.max_ep_per_launch} "
                f"exceeds u32 range ({max_shifted} > {U32_MAX})"
            )

        devices = self.resolved_device_ids()
        if len(devices) != self.world_size or len(set(devices)) != self.world_size:
            raise MultiGpuPlanRejected(
                f"multigpu: device_ids {devices} must have {self.world_size} distinct entries"
            )
        if any(d < 0 for d in devices):
            raise MultiGpuPlanRejected(f"multigpu: negative device ID in {devices}")

        if len(self.signal_bases) != self.world_size:
            raise MultiGpuPlanRejected(
                f"multigpu: expected {self.world_size} signal_bases, got {len(self.signal_bases)}"
            )
        if len(self.payload_bases) != self.world_size:
            raise MultiGpuPlanRejected(
                f"multigpu: expected {self.world_size} payload_bases, got {len(self.payload_bases)}"
            )

        if self.payload_bytes <= 0:
            raise MultiGpuPlanRejected(
                f"multigpu: payload_bytes must be > 0, got {self.payload_bytes}"
            )
        if self.payload_extents is not None:
            if len(self.payload_extents) != self.world_size:
                raise MultiGpuPlanRejected(
                    f"multigpu: expected {self.world_size} payload_extents, "
                    f"got {len(self.payload_extents)}"
                )
            for rank, ext in enumerate(self.payload_extents):
                if ext != self.payload_bytes or ext <= 0:
                    raise MultiGpuPlanRejected(
                        f"multigpu: asymmetric payload extent on rank {rank}: "
                        f"{ext} != {self.payload_bytes}"
                    )

        if self.signal_stride_bytes < SIGNAL_ALIGNMENT or (
            self.signal_stride_bytes % SIGNAL_ALIGNMENT != 0
        ):
            raise MultiGpuPlanRejected(
                f"multigpu: signal_stride_bytes={self.signal_stride_bytes} must be a positive "
                f"multiple of {SIGNAL_ALIGNMENT}"
            )

        sig_bytes = self.resolved_signal_bytes()
        min_sig_bytes = self.num_channels * self.signal_stride_bytes
        if sig_bytes < min_sig_bytes or sig_bytes % 4 != 0:
            raise MultiGpuPlanRejected(
                f"multigpu: signal_bytes={sig_bytes} must be >= {min_sig_bytes} and 4-byte aligned"
            )

        for rank in range(self.world_size):
            sig_base = int(self.signal_bases[rank])
            pay_base = int(self.payload_bases[rank])
            if sig_base <= 0:
                raise MultiGpuPlanRejected(
                    f"multigpu: rank {rank} signal_base must be non-null positive, got {sig_base}"
                )
            if sig_base % SIGNAL_ALIGNMENT != 0:
                raise MultiGpuPlanRejected(
                    f"multigpu: rank {rank} signal_base 0x{sig_base:x} is not "
                    f"{SIGNAL_ALIGNMENT}-byte aligned"
                )
            if pay_base <= 0:
                raise MultiGpuPlanRejected(
                    f"multigpu: rank {rank} payload_base must be non-null positive, got {pay_base}"
                )
            if _ranges_overlap(sig_base, sig_bytes, pay_base, self.payload_bytes):
                raise MultiGpuPlanRejected(
                    f"multigpu: rank {rank} signal buffer [0x{sig_base:x}, 0x{sig_base + sig_bytes:x}) "
                    f"overlaps payload buffer [0x{pay_base:x}, 0x{pay_base + self.payload_bytes:x})"
                )

        if signal_init_bounds is not None:
            if len(signal_init_bounds) != self.world_size:
                raise MultiGpuPlanRejected(
                    f"multigpu: signal_init_bounds rank count {len(signal_init_bounds)} != "
                    f"world_size {self.world_size}"
                )
            limit = self.launch_gen * self.max_ep_per_launch
            for rank, ch_bounds in enumerate(signal_init_bounds):
                if len(ch_bounds) != self.num_channels:
                    raise MultiGpuPlanRejected(
                        f"multigpu: rank {rank} signal_init_bounds channel count "
                        f"{len(ch_bounds)} != num_channels {self.num_channels}"
                    )
                for ch, val in enumerate(ch_bounds):
                    if val > limit:
                        raise MultiGpuPlanRejected(
                            f"multigpu: rank {rank} ch {ch} initial signal bound {val} exceeds "
                            f"launch_gen * max_ep_per_launch = {limit}"
                        )

        topology = None
        if cuda is not None:
            topology = check_p2p_topology(
                cuda,
                devices,
                require_native_atomics=self.require_native_atomics,
                require_multicast=self.require_multicast,
            )

        return {
            "world_size": self.world_size,
            "device_ids": devices,
            "signal_bytes": sig_bytes,
            "payload_bytes": self.payload_bytes,
            "launch_gen": self.launch_gen,
            "max_ep_per_launch": self.max_ep_per_launch,
            "topology": topology,
        }


class SignalEpochManager:
    """Cross-launch signal-buffer lifetime manager implementing both modes of ``P_M2``.

    Mode 1 (zero host sync between launches):
      Monotonic ``launch_gen`` epoch shifting via ``shifted_epoch(launch_gen, E, ep)``.
      Refuses ``u32`` wrap-around by raising ``MultiGpuPlanRejected`` before launch.

    Mode 2 (explicit epoch space reclamation):
      ``reset_after_all_rank_sync`` synchronizes all rank streams via
      ``cuStreamSynchronize``, zeroes every rank's signal buffer, synchronizes
      again so all ranks observe 0 before any next launch, and resets
      ``launch_gen`` and ``signal_init_bounds`` to 0.
    """

    def __init__(
        self,
        world_size: int,
        num_channels: int,
        max_ep_per_launch: int,
        *,
        initial_gen: int = 0,
    ) -> None:
        if world_size < 1:
            raise MultiGpuPlanRejected(f"multigpu: world_size must be >= 1, got {world_size}")
        if num_channels < 1:
            raise MultiGpuPlanRejected(f"multigpu: num_channels must be >= 1, got {num_channels}")
        if max_ep_per_launch < 1:
            raise MultiGpuPlanRejected(
                f"multigpu: max_ep_per_launch must be >= 1, got {max_ep_per_launch}"
            )
        if initial_gen < 0:
            raise MultiGpuPlanRejected(f"multigpu: initial_gen must be >= 0, got {initial_gen}")
        self.world_size = int(world_size)
        self.num_channels = int(num_channels)
        self.max_ep_per_launch = int(max_ep_per_launch)
        self.launch_gen = int(initial_gen)
        init_bound = self.launch_gen * self.max_ep_per_launch
        self.signal_init_bounds: list[list[int]] = [
            [init_bound for _ in range(self.num_channels)] for _ in range(self.world_size)
        ]

    @property
    def current_base(self) -> int:
        return self.launch_gen * self.max_ep_per_launch

    def check_launch_fits_u32(self) -> None:
        upper = (self.launch_gen + 1) * self.max_ep_per_launch
        if upper > U32_MAX:
            raise MultiGpuPlanRejected(
                f"multigpu: u32 epoch overflow for launch_gen={self.launch_gen}, "
                f"max_ep_per_launch={self.max_ep_per_launch} (upper={upper} > {U32_MAX}); "
                f"call reset_after_all_rank_sync first"
            )

    def epoch_for(self, ep: int) -> int:
        """Return the shifted u32 epoch for protocol epoch ``1 <= ep <= max_ep_per_launch``."""
        self.check_launch_fits_u32()
        return shifted_epoch(self.launch_gen, self.max_ep_per_launch, ep)

    def prepare_launch(self) -> tuple[int, int]:
        """Validate anti-ABA invariants and return ``(launch_gen, epoch_base)``."""
        self.check_launch_fits_u32()
        limit = self.current_base
        for g in range(self.world_size):
            for ch in range(self.num_channels):
                if self.signal_init_bounds[g][ch] > limit:
                    raise MultiGpuPlanRejected(
                        f"multigpu: rank {g} ch {ch} signal bound {self.signal_init_bounds[g][ch]} "
                        f"exceeds launch base {limit}"
                    )
        return self.launch_gen, limit

    def commit_launch(self) -> int:
        """Advance ``launch_gen`` after a launch is submitted and update upper bounds."""
        self.check_launch_fits_u32()
        self.launch_gen += 1
        new_bound = self.launch_gen * self.max_ep_per_launch
        for g in range(self.world_size):
            for ch in range(self.num_channels):
                self.signal_init_bounds[g][ch] = new_bound
        return self.launch_gen

    def reset_after_all_rank_sync(
        self,
        cuda: Any,
        streams: Sequence[Any],
        signal_bases: Sequence[int],
        signal_bytes: int,
        *,
        contexts: Sequence[Any] | None = None,
    ) -> None:
        """Host-synchronize all ranks, zero all signal buffers, re-sync, and reset ``launch_gen``."""
        _bind(cuda)
        if len(streams) != self.world_size or len(signal_bases) != self.world_size:
            raise MultiGpuPlanRejected(
                "multigpu: reset_after_all_rank_sync requires one stream and signal base per rank"
            )
        if contexts is not None and len(contexts) != self.world_size:
            raise MultiGpuPlanRejected(
                "multigpu: reset_after_all_rank_sync contexts length must match world_size"
            )
        if signal_bytes <= 0 or signal_bytes % 4 != 0:
            raise MultiGpuPlanRejected(
                f"multigpu: signal_bytes must be a positive multiple of 4, got {signal_bytes}"
            )
        for rank, sig_base in enumerate(signal_bases):
            if sig_base <= 0 or sig_base % SIGNAL_ALIGNMENT != 0:
                raise MultiGpuPlanRejected(
                    f"multigpu: rank {rank} signal_base 0x{sig_base:x} is not "
                    f"{SIGNAL_ALIGNMENT}-byte aligned"
                )

        has_saved, saved_ctx = (
            _save_current_context(cuda) if contexts is not None else (False, None)
        )
        try:
            # Phase 1: wait for all in-flight kernels across every rank to finish.
            for rank in range(self.world_size):
                if contexts is not None:
                    _check(cuda.cuCtxSetCurrent(contexts[rank]), f"cuCtxSetCurrent(rank={rank})")
                _check(cuda.cuStreamSynchronize(streams[rank]), f"cuStreamSynchronize(rank={rank})")

            # Phase 2: zero every rank's signal buffer asynchronously on its stream.
            words = signal_bytes // 4
            for rank in range(self.world_size):
                if contexts is not None:
                    _check(cuda.cuCtxSetCurrent(contexts[rank]), f"cuCtxSetCurrent(rank={rank})")
                _check(
                    cuda.cuMemsetD32Async(int(signal_bases[rank]), 0, words, streams[rank]),
                    f"cuMemsetD32Async(rank={rank})",
                )

            # Phase 3: ensure all memsets complete before any rank begins launch 0.
            for rank in range(self.world_size):
                if contexts is not None:
                    _check(cuda.cuCtxSetCurrent(contexts[rank]), f"cuCtxSetCurrent(rank={rank})")
                _check(
                    cuda.cuStreamSynchronize(streams[rank]),
                    f"cuStreamSynchronize post-zero(rank={rank})",
                )
        finally:
            _restore_current_context(cuda, has_saved, saved_ctx)

        self.launch_gen = 0
        for g in range(self.world_size):
            for ch in range(self.num_channels):
                self.signal_init_bounds[g][ch] = 0


def check_per_device_cooperative_capacity(
    cuda: Any,
    device_id: int,
    function: Any,
    binding: dict[str, Any],
    *,
    context: Any = None,
) -> dict[str, int]:
    """Verify cooperative-launch support and SM co-residency on a single device."""
    _bind(cuda)
    try:
        blocks = grid_blocks(binding)
    except CooperativePlanRejected as exc:
        raise MultiGpuPlanRejected(str(exc)) from exc

    has_saved, saved_ctx = _save_current_context(cuda) if context is not None else (False, None)
    try:
        if context is not None:
            _check(cuda.cuCtxSetCurrent(context), f"cuCtxSetCurrent(device={device_id})")

        coop_supported = query_device_attribute(cuda, CU_DEVICE_ATTRIBUTE_COOPERATIVE_LAUNCH, device_id)
        if coop_supported != 1:
            raise MultiGpuPlanRejected(
                f"multigpu: device {device_id} does not support cooperative launch"
            )

        sm_count = query_device_attribute(cuda, CU_DEVICE_ATTRIBUTE_MULTIPROCESSOR_COUNT, device_id)
        if sm_count <= 0:
            raise MultiGpuPlanRejected(
                f"multigpu: device {device_id} reported invalid SM count {sm_count}"
            )

        block_dim = binding["block_dim"]
        threads = int(block_dim[0]) * int(block_dim[1]) * int(block_dim[2])
        dynamic_smem = int(binding.get("dynamic_smem_bytes", 0))

        per_sm = ctypes.c_int()
        _check(
            cuda.cuOccupancyMaxActiveBlocksPerMultiprocessor(
                ctypes.byref(per_sm), function, threads, dynamic_smem
            ),
            f"cuOccupancyMaxActiveBlocksPerMultiprocessor(device={device_id})",
        )
        capacity = int(per_sm.value) * sm_count
        if blocks > capacity:
            raise MultiGpuPlanRejected(
                f"multigpu: device {device_id} cooperative grid {blocks} exceeds "
                f"{per_sm.value} blocks/SM x {sm_count} SMs = {capacity}"
            )
        return {
            "device_id": int(device_id),
            "grid_blocks": blocks,
            "blocks_per_sm": int(per_sm.value),
            "multiprocessors": sm_count,
            "co_resident_capacity": capacity,
        }
    finally:
        _restore_current_context(cuda, has_saved, saved_ctx)


def launch_multigpu_cooperative(
    cuda: Any,
    contract: MultiGpuLaunchContract,
    functions: Sequence[Any],
    bindings: Sequence[dict[str, Any]],
    parameters_per_rank: Sequence[Any],
    streams: Sequence[Any],
    *,
    contexts: Sequence[Any] | None = None,
    epoch_manager: SignalEpochManager | None = None,
    synchronize: bool = False,
    watchdog_label: str = "multigpu-collective",
    watchdog_seconds: float = DEFAULT_WATCHDOG_SECONDS,
) -> dict[str, Any]:
    """Validate ``P_M2`` and launch per-device cooperative kernels on each rank's stream.

    Uses ``cuLaunchCooperativeKernel`` per device (never the deprecated multi-device
    cooperative launch API). All capacity and topology checks complete before any
    rank is enqueued, so a rejected plan never partially launches.
    """
    _bind(cuda)
    w = contract.world_size
    if (
        len(functions) != w
        or len(bindings) != w
        or len(parameters_per_rank) != w
        or len(streams) != w
    ):
        raise MultiGpuPlanRejected(
            f"multigpu: functions, bindings, parameters_per_rank, and streams must each "
            f"have length world_size={w}"
        )
    if contexts is not None and len(contexts) != w:
        raise MultiGpuPlanRejected(f"multigpu: contexts length must equal world_size={w}")

    effective_contract = contract
    if epoch_manager is not None:
        if (
            epoch_manager.world_size != contract.world_size
            or epoch_manager.num_channels != contract.num_channels
            or epoch_manager.max_ep_per_launch != contract.max_ep_per_launch
        ):
            raise MultiGpuPlanRejected(
                "multigpu: epoch_manager dimensions do not match MultiGpuLaunchContract"
            )
        effective_contract = replace(contract, launch_gen=epoch_manager.launch_gen)

    init_bounds = epoch_manager.signal_init_bounds if epoch_manager is not None else None
    report = effective_contract.validate(cuda=cuda, signal_init_bounds=init_bounds)

    launch_gen = effective_contract.launch_gen
    epoch_base = effective_contract.launch_gen * effective_contract.max_ep_per_launch
    if epoch_manager is not None:
        launch_gen, epoch_base = epoch_manager.prepare_launch()

    devices = contract.resolved_device_ids()
    occupancy_reports: list[dict[str, int]] = []
    for rank, dev in enumerate(devices):
        ctx = contexts[rank] if contexts is not None else None
        occ = check_per_device_cooperative_capacity(
            cuda, dev, functions[rank], bindings[rank], context=ctx
        )
        occupancy_reports.append(occ)

    def _enqueue_and_optionally_sync() -> None:
        has_saved, saved_ctx = (
            _save_current_context(cuda) if contexts is not None else (False, None)
        )
        try:
            for rank in range(w):
                if contexts is not None:
                    _check(cuda.cuCtxSetCurrent(contexts[rank]), f"cuCtxSetCurrent(rank={rank})")
                b = bindings[rank]
                res = cuda.cuLaunchCooperativeKernel(
                    functions[rank],
                    int(b["grid_dim"][0]),
                    int(b["grid_dim"][1]),
                    int(b["grid_dim"][2]),
                    int(b["block_dim"][0]),
                    int(b["block_dim"][1]),
                    int(b["block_dim"][2]),
                    int(b.get("dynamic_smem_bytes", 0)),
                    streams[rank],
                    parameters_per_rank[rank],
                )
                if res == CUDA_ERROR_COOPERATIVE_LAUNCH_TOO_LARGE:
                    raise MultiGpuPlanRejected(
                        f"multigpu: rank {rank} (device {devices[rank]}) refused cooperative launch "
                        f"(CUDA_ERROR_COOPERATIVE_LAUNCH_TOO_LARGE)"
                    )
                _check(res, f"cuLaunchCooperativeKernel(rank={rank})")

            if synchronize:
                for rank in range(w):
                    if contexts is not None:
                        _check(cuda.cuCtxSetCurrent(contexts[rank]), f"cuCtxSetCurrent(rank={rank})")
                    _check(
                        cuda.cuStreamSynchronize(streams[rank]),
                        f"cuStreamSynchronize(rank={rank})",
                    )
        finally:
            _restore_current_context(cuda, has_saved, saved_ctx)

    if synchronize:
        with LaunchWatchdog(watchdog_label, seconds=watchdog_seconds):
            _enqueue_and_optionally_sync()
    else:
        _enqueue_and_optionally_sync()

    next_gen = epoch_manager.commit_launch() if epoch_manager is not None else launch_gen + 1

    return {
        **report,
        "launch_gen": launch_gen,
        "epoch_base": epoch_base,
        "next_launch_gen": next_gen,
        "occupancy": occupancy_reports,
    }


__all__ = [
    "CU_DEVICE_ATTRIBUTE_COOPERATIVE_LAUNCH",
    "CU_DEVICE_ATTRIBUTE_MULTICAST_SUPPORTED",
    "CU_DEVICE_ATTRIBUTE_MULTIPROCESSOR_COUNT",
    "CU_DEVICE_P2P_ATTRIBUTE_ACCESS_SUPPORTED",
    "CU_DEVICE_P2P_ATTRIBUTE_NATIVE_ATOMIC_SUPPORTED",
    "CU_DEVICE_P2P_ATTRIBUTE_PERFORMANCE_RANK",
    "GRID_BLOCK_LIMIT",
    "LaunchWatchdog",
    "MultiGpuLaunchContract",
    "MultiGpuPlanRejected",
    "SIGNAL_ALIGNMENT",
    "SignalEpochManager",
    "U32_MAX",
    "check_p2p_topology",
    "check_per_device_cooperative_capacity",
    "launch_multigpu_cooperative",
    "load_cuda_driver",
    "query_device_attribute",
    "query_device_count",
    "query_p2p_attribute",
    "shifted_epoch",
]
