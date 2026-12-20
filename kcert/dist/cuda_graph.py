"""Certified multi-GPU CUDA Graph capture & zero-host-overhead replay runner for ``kcert.dist``.

Provides:
- ``cuda_graph_capture_mode`` context manager enabling per-CTA device-epoch graph
  collective dispatch (``graph_allreduce_typed``, ``graph_allgather_bytes``,
  ``graph_p2p_exchange_bytes``) over graph-exclusive ``_GraphCollectiveSlot`` banks.
- ``CUDAGraphCollectiveRunner`` managing warmup, epoch/signal reset,
  ``torch.cuda.CUDAGraph`` capture, zero-scalar-update ``.replay()``, and
  automatic ``u32`` wrap protection via ``max_replays_before_reset``.
"""
from __future__ import annotations

from contextlib import contextmanager
import threading
from typing import Any, Callable, Iterator, Mapping, Sequence

from kcert.dist.pools import (
    _GraphCollectiveSlot,
    _SymmetricStagingPool,
    _internal_dist_guard,
    dist,
    torch,
)

_GRAPH_CAPTURE_TLS = threading.local()
_ACTIVE_GRAPH_DEPTH: int = 0
_ACTIVE_GRAPH_DEPTH_LOCK = threading.Lock()
MAX_SAFE_REPLAYS_BEFORE_RESET: int = 2_000_000_000


class _GraphCaptureState:
    """Thread-local state active inside ``with backend.cuda_graph_capture_mode():``."""

    def __init__(
        self,
        *,
        runner: CUDAGraphCollectiveRunner | None = None,
        capturing: bool = False,
        slots: list[tuple[_SymmetricStagingPool, _GraphCollectiveSlot]] | None = None,
    ) -> None:
        self.runner = runner
        self.capturing = bool(capturing)
        self.slot_cursor: int = 0
        self.slots: list[tuple[_SymmetricStagingPool, _GraphCollectiveSlot]] = (
            slots if slots is not None else []
        )
        self.p2p_agreed_bytes: dict[int, int] = (
            runner._p2p_agreed_bytes if runner is not None else {}
        )

    def acquire_slot(
        self,
        pool: _SymmetricStagingPool,
        required_bytes: int,
        blocks: int,
        *,
        need_out_banks: bool = False,
    ) -> _GraphCollectiveSlot:
        """Return this call site's dedicated ``_GraphCollectiveSlot`` (allocating on warmup 0)."""
        idx = self.slot_cursor
        self.slot_cursor += 1
        if idx < len(self.slots):
            existing_pool, slot = self.slots[idx]
            if existing_pool is not pool:
                raise RuntimeError(
                    "kcert.dist.cuda_graph: collective pool changed between warmup and capture"
                )
            if slot.bucket_bytes < required_bytes or slot.blocks != blocks:
                raise RuntimeError(
                    f"kcert.dist.cuda_graph: collective slot {idx} shape/grid changed between "
                    f"warmup (bucket={slot.bucket_bytes}, blocks={slot.blocks}) and capture "
                    f"(required={required_bytes}, blocks={blocks})"
                )
            if need_out_banks and (slot.out_b0 is None or slot.out_b1 is None):
                raise RuntimeError(
                    f"kcert.dist.cuda_graph: slot {idx} was allocated without output banks"
                )
            return slot
        if self.capturing:
            raise RuntimeError(
                "kcert.dist.cuda_graph: cannot allocate a new _GraphCollectiveSlot during active "
                "CUDA Graph capture; ensure warmup >= 1 executes the same collectives"
            )
        slot = pool.allocate_graph_slot(
            required_bytes,
            blocks,
            need_out_banks=need_out_banks,
        )
        self.slots.append((pool, slot))
        return slot


def get_active_cuda_graph_state() -> _GraphCaptureState | None:
    """Return the active thread-local ``_GraphCaptureState``, or ``None`` if outside capture mode."""
    if _ACTIVE_GRAPH_DEPTH == 0:
        return None
    return getattr(_GRAPH_CAPTURE_TLS, "state", None)


@contextmanager
def cuda_graph_capture_mode(
    runner: CUDAGraphCollectiveRunner | None = None,
    *,
    capturing: bool = False,
) -> Iterator[_GraphCaptureState]:
    """Context manager enabling certified graph-slot collective dispatch on this thread."""
    global _ACTIVE_GRAPH_DEPTH
    prev = getattr(_GRAPH_CAPTURE_TLS, "state", None)
    slots = runner._slots if runner is not None else []
    state = _GraphCaptureState(runner=runner, capturing=capturing, slots=slots)
    with _ACTIVE_GRAPH_DEPTH_LOCK:
        _ACTIVE_GRAPH_DEPTH += 1
    _GRAPH_CAPTURE_TLS.state = state
    try:
        yield state
    finally:
        _GRAPH_CAPTURE_TLS.state = prev
        with _ACTIVE_GRAPH_DEPTH_LOCK:
            _ACTIVE_GRAPH_DEPTH -= 1


def _clone_static(obj: Any) -> Any:
    if torch is not None and isinstance(obj, torch.Tensor):
        return obj.detach().clone()
    if isinstance(obj, list):
        return [_clone_static(x) for x in obj]
    if isinstance(obj, tuple):
        if hasattr(obj, "_fields"):
            return type(obj)(*(_clone_static(x) for x in obj))
        return tuple(_clone_static(x) for x in obj)
    if isinstance(obj, dict):
        return {k: _clone_static(v) for k, v in obj.items()}
    return obj


def _copy_into_static(dst: Any, src: Any) -> None:
    if torch is not None and isinstance(dst, torch.Tensor):
        if not isinstance(src, torch.Tensor):
            raise TypeError(f"Expected Tensor input for CUDA Graph replay, got {type(src).__name__}")
        if tuple(dst.shape) != tuple(src.shape) or dst.dtype != src.dtype:
            raise ValueError(
                f"CUDA Graph replay input mismatch: expected shape={tuple(dst.shape)} dtype={dst.dtype}, "
                f"got shape={tuple(src.shape)} dtype={src.dtype}"
            )
        dst.copy_(src, non_blocking=True)
        return
    if isinstance(dst, list) and isinstance(src, (list, tuple)):
        if len(dst) != len(src):
            raise ValueError(f"CUDA Graph replay list length mismatch: {len(dst)} vs {len(src)}")
        for d, s in zip(dst, src):
            _copy_into_static(d, s)
        return
    if isinstance(dst, tuple) and isinstance(src, (list, tuple)):
        if len(dst) != len(src):
            raise ValueError(f"CUDA Graph replay tuple length mismatch: {len(dst)} vs {len(src)}")
        for d, s in zip(dst, src):
            _copy_into_static(d, s)
        return
    if isinstance(dst, dict) and isinstance(src, Mapping):
        for k, d in dst.items():
            if k in src:
                _copy_into_static(d, src[k])


def _find_cuda_device_id(args: Sequence[Any], kwargs: Mapping[str, Any]) -> int:
    if torch is None:
        return 0
    stack: list[Any] = list(args) + list(kwargs.values())
    while stack:
        item = stack.pop()
        if isinstance(item, torch.Tensor) and item.is_cuda:
            return int(item.device.index)
        if isinstance(item, (list, tuple)):
            stack.extend(item)
        elif isinstance(item, dict):
            stack.extend(item.values())
    return int(torch.cuda.current_device()) if torch.cuda.is_available() else 0


class CUDAGraphCollectiveRunner:
    """Captured multi-GPU CUDA Graph runner with per-CTA device-epoch collectives.

    Replays captured compute + certified KCert collectives with ZERO host scalar
    updates and ZERO CPU launch overhead per collective, automatically resetting
    device epochs and symmetric signals safely before ``u32`` wrap.
    """

    def __init__(
        self,
        backend: Any,
        fn: Callable[..., Any],
        *sample_args: Any,
        warmup: int = 3,
        max_replays_before_reset: int = 1_000_000_000,
        **sample_kwargs: Any,
    ) -> None:
        if torch is None or not torch.cuda.is_available():
            raise RuntimeError("CUDAGraphCollectiveRunner requires PyTorch with CUDA")
        max_rep = int(max_replays_before_reset)
        if max_rep < 1 or max_rep > MAX_SAFE_REPLAYS_BEFORE_RESET:
            raise ValueError(
                f"max_replays_before_reset must be in [1, {MAX_SAFE_REPLAYS_BEFORE_RESET}] "
                f"to prevent u32 device-epoch wrap (stride=2, 2*max_replays < 2^32), got {max_replays_before_reset}"
            )
        self.backend = backend
        self.fn = fn
        self.warmup = max(1, int(warmup))
        self.max_replays_before_reset = max_rep
        self.device_id: int = _find_cuda_device_id(sample_args, sample_kwargs)
        self.static_args: tuple[Any, ...] = tuple(_clone_static(a) for a in sample_args)
        self.static_kwargs: dict[str, Any] = {k: _clone_static(v) for k, v in sample_kwargs.items()}
        self.static_output: Any = None
        self.capture_stream: Any = torch.cuda.Stream(device=self.device_id)
        self.graph: Any = None
        self._slots: list[tuple[_SymmetricStagingPool, _GraphCollectiveSlot]] = []
        self._p2p_agreed_bytes: dict[int, int] = {}
        self.replay_count: int = 0
        self.reset_count: int = 0
        self._captured: bool = False
        self._closed: bool = False

    @property
    def slots(self) -> tuple[_GraphCollectiveSlot, ...]:
        return tuple(slot for _, slot in self._slots)

    def _unique_pools(self) -> list[_SymmetricStagingPool]:
        seen: set[int] = set()
        pools: list[_SymmetricStagingPool] = []
        for pool, _ in self._slots:
            pid = id(pool)
            if pid not in seen:
                seen.add(pid)
                pools.append(pool)
        return pools

    def reset_epochs(self) -> None:
        """Synchronize local GPU, barrier all peers, zero ``dev_epochs`` & ``sig_alloc``, and barrier."""
        torch.cuda.synchronize(self.device_id)
        pools = self._unique_pools()
        with _internal_dist_guard():
            for pool in pools:
                if pool.world_size > 1 and dist is not None and dist.is_initialized():
                    pool.ctx.barrier()
            for _, slot in self._slots:
                slot.reset_local()
            torch.cuda.synchronize(self.device_id)
            for pool in pools:
                if pool.world_size > 1 and dist is not None and dist.is_initialized():
                    pool.ctx.barrier()
        self.replay_count = 0
        self.reset_count += 1

    def capture(self) -> CUDAGraphCollectiveRunner:
        """Warm up graph slots, reset epochs cleanly, and capture ``torch.cuda.CUDAGraph``."""
        if self._closed:
            raise RuntimeError("Cannot capture a closed CUDAGraphCollectiveRunner")
        torch.cuda.set_device(self.device_id)
        torch.cuda.synchronize(self.device_id)

        # Warmup on dedicated non-default capture stream so all graph-exclusive
        # _GraphCollectiveSlots, cubins, and PyTorch caching-allocator blocks are live.
        with torch.cuda.stream(self.capture_stream):
            for _ in range(self.warmup):
                with cuda_graph_capture_mode(self, capturing=False):
                    _ = self.fn(*self.static_args, **self.static_kwargs)
        self.capture_stream.synchronize()

        # Reset device epochs + symmetric signal buffers cleanly across all ranks before capture.
        self.reset_epochs()

        g = torch.cuda.CUDAGraph()
        with torch.cuda.stream(self.capture_stream):
            with torch.cuda.graph(g, stream=self.capture_stream):
                with cuda_graph_capture_mode(self, capturing=True):
                    self.static_output = self.fn(*self.static_args, **self.static_kwargs)
        self.capture_stream.synchronize()

        # Ensure clean epoch=0 state before the first replay.
        self.reset_epochs()
        self.graph = g
        self._captured = True
        self.replay_count = 0
        return self

    def replay(self, *new_inputs: Any, **new_kwargs: Any) -> Any:
        """Copy optional new inputs into static buffers and replay with zero host scalar updates."""
        if self._closed:
            raise RuntimeError("Cannot replay a closed CUDAGraphCollectiveRunner")
        if not self._captured or self.graph is None:
            raise RuntimeError("CUDAGraphCollectiveRunner must be captured before replay()")
        if self.replay_count >= self.max_replays_before_reset:
            self.reset_epochs()
        if new_inputs:
            if len(new_inputs) != len(self.static_args):
                raise ValueError(
                    f"CUDA Graph replay expected {len(self.static_args)} positional args, got {len(new_inputs)}"
                )
            for dst, src in zip(self.static_args, new_inputs):
                _copy_into_static(dst, src)
        if new_kwargs:
            for k, val in new_kwargs.items():
                if k in self.static_kwargs:
                    _copy_into_static(self.static_kwargs[k], val)
        self.graph.replay()
        self.replay_count += 1
        return self.static_output

    def __call__(self, *new_inputs: Any, **new_kwargs: Any) -> Any:
        return self.replay(*new_inputs, **new_kwargs)

    def close(self) -> None:
        """Release the captured ``torch.cuda.CUDAGraph`` handle."""
        if self._closed:
            return
        self._closed = True
        self.graph = None
        self.static_output = None
        self._captured = False


__all__ = [
    "CUDAGraphCollectiveRunner",
    "_GraphCaptureState",
    "cuda_graph_capture_mode",
    "get_active_cuda_graph_state",
]
