"""``KCertDistributedBackend`` lifecycle, group resolution, and ``torch.distributed`` patching."""
from __future__ import annotations

from contextlib import contextmanager
import os
from pathlib import Path
import threading
from typing import Any, Iterator

from kcert.dist.collectives import (
    CollectivesMixin,
    ProvenanceStats,
    _resolve_facade_attr,
)
from kcert.dist.compiler import (
    CompilerMixin,
    _CompiledCollectiveArtifact,
    _default_cache_dir,
    default_multigpu_core_path,
    probe_multigpu_core_subcommands,
)
from kcert.dist.launch import LaunchMixin, _FastLaunchSpec, _fastlaunch
from kcert.dist.pools import (
    _IbgdaPool,
    _KCertWork,
    _ORIG_DIST_FUNCS,
    _ORIG_DIST_NN_FUNCS,
    _SymmetricStagingPool,
    _in_internal_dist,
    _internal_dist_guard,
    _local_node_identity,
    _reduce_op_name,
    _snapshot_original_dist,
    dist,
    dist_nn_functional,
    torch,
)
from runtime.backend.multigpu_build import DEFAULT_PROFILE
from runtime.launch.multigpu import MultiGpuPlanRejected
from runtime.launch.multigpu_ibgda import IbgdaLoadedKernel, is_ibgda_available
from runtime.launch.multigpu_ipc import IpcLoadedKernel, IpcSymmetricAllocation


class KCertDistributedBackend(CollectivesMixin, LaunchMixin, CompilerMixin):
    """Drop-in certified collective backend over ``MultiGpuIpcProcessContext`` / NVSHMEM IBGDA."""

    def __init__(
        self,
        *,
        core_path: Path | str | None = None,
        profile: str = DEFAULT_PROFILE,
        cache_dir: Path | str | None = None,
        disassemble: bool = False,
        fp16_max_abs_sum: int = 32768,
        transport: str | None = None,
    ) -> None:
        resolved_transport = (
            transport
            if transport is not None
            else os.environ.get("KCERT_MULTIGPU_TRANSPORT", "auto")
        ).strip().lower()
        if resolved_transport not in ("auto", "nvlink", "ibgda"):
            raise ValueError(
                f"kcert.distributed: invalid transport {resolved_transport!r} "
                "(expected 'auto', 'nvlink', or 'ibgda')"
            )
        self.transport: str = resolved_transport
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
        self._pools: dict[tuple[int, ...], _SymmetricStagingPool | _IbgdaPool] = {}
        self._compiled: dict[tuple[str, ...], _CompiledCollectiveArtifact] = {}
        self._loaded: dict[tuple[int, str], IpcLoadedKernel] = {}
        self._ibgda_loaded: dict[tuple[int, str], tuple[IbgdaLoadedKernel, dict[str, Any]]] = {}
        self._hot_kernel_cache: dict[
            tuple[Any, ...], tuple[_CompiledCollectiveArtifact, IpcLoadedKernel, int, int]
        ] = {}
        self._prepared_launches: dict[tuple[int, str], Any] = {}
        self._fast_specs: dict[tuple[int, str], _FastLaunchSpec | None] = {}
        self._use_fastlaunch: bool = bool(_fastlaunch is not None and _fastlaunch.is_available())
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
        """Cleanly release all cached IPC/IBGDA pools and loaded cubins."""
        self._fast_specs.clear()
        self._hot_kernel_cache.clear()
        self._prepared_launches.clear()
        self._alloc_u8_cache.clear()
        self._group_cache.clear()
        self._loaded.clear()
        self._ibgda_loaded.clear()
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
        """Return ``(pg, group_rank, world_size, canonical_ranks_key)``."""
        if group is None or (dist is not None and group is dist.group.WORLD):
            cached = self._group_cache.get(0)
            if cached is not None and dist is not None and cached[0] is dist.group.WORLD:
                return cached
        if dist is None or not dist.is_initialized():
            return group, 0, 1, (0,)
        pg = group if group is not None else dist.group.WORLD
        ws = int(dist.get_world_size(group=pg))
        rk = int(dist.get_rank(group=pg))
        if pg is dist.group.WORLD:
            rkey = tuple(range(ws))
            res = (pg, rk, ws, rkey)
            self._group_cache[0] = res
            return res
        rkey = tuple(int(r) for r in dist.get_process_group_ranks(pg))
        return (pg, rk, ws, rkey)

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

    def _ws_supported(self, ws: int, key: tuple[int, ...]) -> bool:
        if ws <= 8:
            return True
        if self.transport == "ibgda":
            return True
        if self.transport == "auto":
            existing = self._pools.get(key)
            if isinstance(existing, _IbgdaPool):
                return True
            check_ibgda = _resolve_facade_attr("is_ibgda_available", is_ibgda_available)
            if check_ibgda():
                return True
        return False

    def _all_ranks_same_node(self, pg: Any, ws: int) -> bool:
        if ws <= 1 or dist is None or not dist.is_initialized():
            return True
        gathered: list[str | None] = [None for _ in range(ws)]
        with _internal_dist_guard():
            ago = _ORIG_DIST_FUNCS.get("all_gather_object", dist.all_gather_object)
            ago(gathered, _local_node_identity(), group=pg)
        return len(set(gathered)) == 1

    def _create_ibgda_pool(
        self, pg: Any, rk: int, ws: int, device_id: int
    ) -> _IbgdaPool:
        return _IbgdaPool(
            group=pg,
            rank=rk,
            world_size=ws,
            device_id=device_id,
            cache_dir=self.cache_dir / "ibgda",
        )

    def _get_pool_resolved(
        self, pg: Any, rk: int, ws: int, key: tuple[int, ...], device_id: int
    ) -> _SymmetricStagingPool | _IbgdaPool:
        pool = self._pools.get(key)
        if pool is not None:
            return pool

        nvlink_pool_cls = _resolve_facade_attr("_SymmetricStagingPool", _SymmetricStagingPool)
        check_ibgda = _resolve_facade_attr("is_ibgda_available", is_ibgda_available)

        if self.transport == "nvlink":
            pool = nvlink_pool_cls(
                group=pg,
                rank=rk,
                world_size=ws,
                device_id=device_id,
            )
            self._pools[key] = pool
            return pool

        if self.transport == "ibgda":
            pool = self._create_ibgda_pool(pg, rk, ws, device_id)
            self._pools[key] = pool
            return pool

        if ws > 8 or not self._all_ranks_same_node(pg, ws):
            if check_ibgda():
                pool = self._create_ibgda_pool(pg, rk, ws, device_id)
                self._pools[key] = pool
                return pool
            raise MultiGpuPlanRejected(
                "kcert.distributed: multi-node / world_size>8 group requires NVSHMEM IBGDA "
                "transport, which is unavailable on this host"
            )

        try:
            pool = nvlink_pool_cls(
                group=pg,
                rank=rk,
                world_size=ws,
                device_id=device_id,
            )
        except (MultiGpuPlanRejected, RuntimeError):
            if check_ibgda():
                pool = self._create_ibgda_pool(pg, rk, ws, device_id)
            else:
                raise
        self._pools[key] = pool
        return pool

    def _get_pool(self, group: Any, device_id: int) -> _SymmetricStagingPool | _IbgdaPool:
        pg, rk, ws, key = self._resolve_group(group)
        return self._get_pool_resolved(pg, rk, ws, key, device_id)

    # ------------------------------------------------------------------
    # Async handle & honest fallback dispatch
    # ------------------------------------------------------------------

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
    "DEFAULT_PROFILE",
    "KCertDistributedBackend",
    "ProvenanceStats",
    "default_multigpu_core_path",
    "get_default_backend",
    "kcert_distributed_backend",
    "patch_torch_distributed",
    "probe_multigpu_core_subcommands",
]
