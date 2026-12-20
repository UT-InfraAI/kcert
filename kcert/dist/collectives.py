"""Certified ``torch.distributed`` collective implementations and IBGDA dispatch for ``kcert.dist``.

Includes:
- ``ProvenanceStats`` honest provenance accounting ledger.
- ``CollectivesMixin`` implementing all 11 ``torch.distributed`` collectives
  (``all_reduce``, ``all_gather_into_tensor``, ``all_gather``,
  ``reduce_scatter_tensor``, ``reduce_scatter``, ``all_to_all_single``,
  ``all_to_all``, ``broadcast``, ``reduce``, ``scatter``, ``gather``,
  ``batch_isend_irecv``), honest P2P/host-object fallbacks, NVSHMEM IBGDA
  dispatch, and fused Path A ``gemm_reduce_scatter_tf32``.
"""
from __future__ import annotations

from dataclasses import dataclass, field
import hashlib
import math
import sys
from typing import Any, Sequence

from kcert.dist.cuda_graph import get_active_cuda_graph_state
from kcert.dist.launch import _CudaMemcpyHelper
from kcert.dist.pools import (
    _GraphCollectiveSlot,
    _IbgdaPool,
    _KCertWork,
    _ORIG_DIST_FUNCS,
    _SymmetricStagingPool,
    _choose_grid,
    _ensure_aligned16_u8,
    _internal_dist_guard,
    _next_bucket_bytes,
    _reduce_op_name,
    _typed_dtype_name,
    dist,
    torch,
)
from runtime.launch.multigpu_ibgda import (
    IbgdaLoadedKernel,
    load_or_compile_ibgda_cubin,
)
from runtime.launch.multigpu_ipc import (
    IpcSymmetricAllocation,
    supports_multicast as _ipc_supports_multicast,
)


def _resolve_facade_attr(name: str, default: Any) -> Any:
    """Allow tests that ``monkeypatch.setattr(kcert.distributed, name, ...)`` to take effect."""
    mod = sys.modules.get("kcert.distributed")
    return getattr(mod, name, default) if mod is not None else default


def _ranges_disjoint(ptr_a: int, len_a: int, ptr_b: int, len_b: int) -> bool:
    """Return True iff byte ranges ``[ptr_a, ptr_a + len_a)`` and ``[ptr_b, ptr_b + len_b)`` do not overlap."""
    if len_a <= 0 or len_b <= 0:
        return True
    return (ptr_a + len_a <= ptr_b) or (ptr_b + len_b <= ptr_a)


def _tensors_disjoint(t_a: Any, bytes_a: int, t_b: Any, bytes_b: int) -> bool:
    """Conservatively check that two CUDA tensors do not overlap in device memory."""
    if bytes_a <= 0 or bytes_b <= 0:
        return True
    if t_a.is_contiguous() and t_b.is_contiguous():
        return _ranges_disjoint(int(t_a.data_ptr()), bytes_a, int(t_b.data_ptr()), bytes_b)
    return int(t_a.untyped_storage().data_ptr()) != int(t_b.untyped_storage().data_ptr())


def _forbid_cuda_graph_capture(op_name: str) -> None:
    """Fail closed when an unsupported collective or transport is invoked inside CUDA Graph capture mode."""
    if get_active_cuda_graph_state() is not None:
        raise RuntimeError(
            f"kcert.dist.cuda_graph: '{op_name}' does not support CUDA Graph capture; "
            "only NVLink IPC equal-size all_reduce, all_gather_into_tensor/all_gather, "
            "and single-peer batch_isend_irecv use certified per-CTA device-epoch kernels"
        )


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

    def record_fused(self, op_name: str) -> None:
        self.record_certified(op_name, fused=True)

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
# Collective dispatch mixin
# ---------------------------------------------------------------------------


class CollectivesMixin:
    """All ``torch.distributed`` collectives, IBGDA dispatch, and fused Path A ops."""

    # ------------------------------------------------------------------
    # Shared guard helpers
    # ------------------------------------------------------------------

    def _checked_fallback(self, op_name: str, reason: str, *args: Any, **kwargs: Any) -> Any:
        _forbid_cuda_graph_capture(f"{op_name}[fallback:{reason}]")
        return self._fallback(op_name, reason, *args, **kwargs)

    def _is_ibgda_group(self, key: tuple[int, ...], device_id: int | None = None) -> bool:
        if self.transport == "ibgda":
            return True
        if not getattr(self, "_has_ibgda_pools", True):
            return False
        pool = (
            dict.get(self._pools, (int(device_id), key))
            if (device_id is not None and isinstance(self._pools, dict))
            else self._pools.get(key)
        )
        return isinstance(pool, _IbgdaPool)

    def _typed_dtype_name_for_backend(self, dtype: Any) -> str | None:
        dmap = getattr(self, "_dtype_tag_map", None)
        if dmap is not None:
            return dmap.get(dtype)
        allow_f64 = "f64" in getattr(self, "_supported_dtypes", frozenset())
        return _typed_dtype_name(dtype, allow_f64=allow_f64)

    def supports_multicast(self, device_id: int = 0) -> bool:
        """Return True iff ``device_id`` supports NVSwitch hardware multicast (``multimem``)."""
        return bool(_ipc_supports_multicast(int(device_id)))

    def _current_cuda_stream(self, device_id: int) -> tuple[Any, int]:
        if torch is not None and torch.cuda.is_available():
            stream = torch.cuda.current_stream(device_id)
            return stream, int(stream.cuda_stream)
        return None, 0

    def _record_tensors_on_stream(self, stream: Any, *items: Any) -> None:
        """Mark user & temporary CUDA tensors as used on ``stream`` for allocator lifetime safety."""
        if stream is None or torch is None:
            return
        for item in items:
            if item is None:
                continue
            if isinstance(item, torch.Tensor):
                if item.is_cuda:
                    item.record_stream(stream)
            elif isinstance(item, (list, tuple)):
                for sub in item:
                    if isinstance(sub, torch.Tensor) and sub.is_cuda:
                        sub.record_stream(stream)

    def _launch_async_on_comm_stream(
        self,
        pool: _SymmetricStagingPool | _IbgdaPool,
        dev: int,
        user_tensors: Sequence[Any],
        fn: Any,
    ) -> _KCertWork:
        """Execute an async collective on high-priority ``pool.comm_stream`` with strict event ordering.

        Enforces the ``DualStreamOverlap`` contract:
        1. Record ``ready_ev`` on ``caller_stream``.
        2. On ``pool.comm_stream``: wait ``ready_ev`` FIRST, call ``record_stream(comm_stream)``
           on all user tensors, execute all packing/kernel/unpacking on ``comm_stream``, and
           record ``done_ev`` on ``comm_stream``.
        3. Return ``_KCertWork(event=done_ev, device_id=dev)`` whose ``.wait()`` issues a
           pure GPU-side ``caller_stream.wait_event(done_ev)`` with zero CPU sync.
        """
        if torch is None or not torch.cuda.is_available():
            fn(None)
            return _KCertWork(device_id=dev)
        caller_stream = torch.cuda.current_stream(dev)
        comm_stream = getattr(pool, "comm_stream", None)
        if comm_stream is None or int(comm_stream.cuda_stream) == int(caller_stream.cuda_stream):
            fn(caller_stream)
            ev = torch.cuda.Event()
            ev.record(caller_stream)
            return _KCertWork(event=ev, device_id=dev)
        ready_ev = torch.cuda.Event()
        ready_ev.record(caller_stream)
        with torch.cuda.stream(comm_stream):
            comm_stream.wait_event(ready_ev)
            self._record_tensors_on_stream(comm_stream, *user_tensors)
            fn(comm_stream)
            done_ev = torch.cuda.Event()
            done_ev.record(comm_stream)
        return _KCertWork(event=done_ev, device_id=dev)

    def _select_comm_kernel_grid(
        self,
        default_subcmd: str,
        async_subcmd: str | None,
        total_bytes: int,
        world_size: int,
        *,
        on_comm_stream: bool = False,
        default_blocks: int | None = None,
        default_threads: int | None = None,
    ) -> tuple[str, int, int]:
        """Select subcommand and ``(blocks, threads)``, preferring non-cooperative launches on ``comm_stream``."""
        if on_comm_stream:
            if async_subcmd and async_subcmd in self._capabilities:
                ablocks = min(8, max(1, (int(total_bytes) + 65535) // 65536))
                return async_subcmd, ablocks, 256
            return default_subcmd, 1, 256
        if default_blocks is not None and default_threads is not None:
            return default_subcmd, default_blocks, default_threads
        blocks, threads = _choose_grid(total_bytes, world_size)
        return default_subcmd, blocks, threads

    def _aligned16_src_ptr(
        self,
        pool: _SymmetricStagingPool,
        tensor: Any,
        *,
        comm_bank: int | None = None,
    ) -> tuple[int, Any]:
        if tensor.is_contiguous() and (int(tensor.data_ptr()) % 16 == 0):
            return int(tensor.data_ptr()), tensor
        contig = tensor.contiguous()
        if comm_bank is not None and getattr(pool, "_comm_stream", None) is not None:
            contig.record_stream(pool._comm_stream)
        src_u8 = _ensure_aligned16_u8(pool, contig.reshape(-1).view(torch.uint8), comm_bank=comm_bank)
        return int(src_u8.data_ptr()), src_u8

    def _exec_scalar_allreduce_i32_min(
        self,
        pool: _SymmetricStagingPool,
        pg: Any,
        scalar_t: Any,
    ) -> None:
        """Ultra-low-latency 1-CTA non-cooperative 4-byte ``i32 MIN`` consensus via KCert IPC."""
        ws = pool.world_size
        dev = pool.device_id
        art, loaded, num_ch, req_ep = self._get_hot_kernel(
            (dev, "allreduce_typed", ws, 1, 1, 128, "i32", "min", self.fp16_max_abs_sum),
            lambda: [
                "compile", "allreduce_typed", str(ws), "1",
                "1", "128", "i32", "min", str(self.fp16_max_abs_sum),
            ],
            group=pg,
            pool=pool,
            default_max_ep=2,
        )
        pair, bidx = pool.get_bank_pair(max((1 + ws) * 4, 16))
        out_alloc = pair.out_allocs[bidx]
        combined_tbl = pair.combined_tables[bidx]
        sig_alloc, ep_mgr, ep_base = pool.acquire_signal_epoch(
            num_channels=num_ch,
            required_max_ep=req_ep,
        )
        ptr = int(scalar_t.data_ptr())
        self._fast_launch_6(
            pool,
            art,
            loaded,
            ptr,
            out_alloc.local_ptr,
            int(combined_tbl.data_ptr()),
            sig_alloc.peer_table_ptr,
            pool.rank,
            ep_base,
            ep_mgr,
            copy_dst=ptr,
            copy_src=out_alloc.local_ptr,
            copy_bytes=4,
            bank_idx=bidx,
        )

    def _all_ranks_i32_min(
        self,
        pool: _SymmetricStagingPool,
        pg: Any,
        local_val: int,
    ) -> int:
        """All-rank 4-byte ``i32 MIN`` consensus via KCert IPC (zero NCCL fallback)."""
        if pool.world_size <= 1 or dist is None or not dist.is_initialized():
            return int(local_val)
        fit_t = getattr(pool, "_varlen_fit_t", None)
        if fit_t is None:
            fit_t = torch.empty((1,), dtype=torch.int32, device=f"cuda:{pool.device_id}")
            pool._varlen_fit_t = fit_t
        fit_t.fill_(int(local_val))
        if (
            "allreduce_typed" in self._capabilities
            and isinstance(pool, _SymmetricStagingPool)
            and pool.world_size <= 8
        ):
            self._exec_scalar_allreduce_i32_min(pool, pg, fit_t)
            return int(fit_t.item())
        with _internal_dist_guard():
            orig_ar = _ORIG_DIST_FUNCS.get("all_reduce", dist.all_reduce)
            orig_ar(fit_t, op=dist.ReduceOp.MIN, group=pg)
        return int(fit_t.item())

    def _all_ranks_fit_varlen_cap(
        self,
        pool: _SymmetricStagingPool,
        pg: Any,
        fits_local: bool,
    ) -> bool:
        """All-rank consensus so every rank chooses the exact same varlen kernel protocol."""
        return self._all_ranks_i32_min(pool, pg, 1 if fits_local else 0) >= 1

    # ------------------------------------------------------------------
    # Certified NVSHMEM IBGDA kernel cache & execution primitives
    # ------------------------------------------------------------------

    def _get_or_compile_ibgda_kernel(
        self,
        pool: _IbgdaPool,
        *,
        kernel_key: str,
        entry_point: str,
        cli_args: Sequence[str],
        is_f16_sum: bool = False,
    ) -> IbgdaLoadedKernel:
        load_key = (pool.device_id, kernel_key)
        cached = self._ibgda_loaded.get(load_key)
        if cached is not None and not cached[0].unloaded:
            return cached[0]

        compile_fn = _resolve_facade_attr("load_or_compile_ibgda_cubin", load_or_compile_ibgda_cubin)
        cubin_bytes, report = compile_fn(
            kernel_key=kernel_key,
            entry_point=entry_point,
            cli_args=list(cli_args),
            sm=pool.sm,
            cache_dir=self.cache_dir / "ibgda",
            multigpu_core=self.core_path,
            verify=True,
        )
        cubin_sha = hashlib.sha256(cubin_bytes).hexdigest()
        loaded = pool.ctx.load_cubin(
            cubin_bytes,
            entry_point,
            expected_sha256=cubin_sha,
        )
        rec_entry: dict[str, Any] = {
            "kernel_args": list(cli_args),
            "entry_point": entry_point,
            "cubin_sha256": cubin_sha,
            "sync_verified": bool(report.get("ok", False)),
            "sass_has_sys_ops": None,
            "transport": "ibgda",
            "sm": pool.sm,
        }
        if is_f16_sum:
            rec_entry["fp16_sum_precondition_max_abs"] = self.fp16_max_abs_sum
        self._stats.compiled_kernels.append(rec_entry)
        self._ibgda_loaded[load_key] = (loaded, report)
        return loaded

    def _launch_ibgda_collective(
        self,
        pool: _IbgdaPool,
        loaded: IbgdaLoadedKernel,
        *,
        stg_bytes: int,
        src_bytes: int,
        src_ptr: int,
        dst_ptr: int,
        count: int,
        blocks: int,
        threads: int,
        post_launch_copy: Any = None,
    ) -> None:
        stream, stream_ptr = self._current_cuda_stream(pool.device_id)
        bidx, stg_alloc, src_alloc = pool.acquire_banks(stg_bytes, src_bytes, stream)
        self._fallback_d2d_copy(pool, src_alloc.local_ptr, src_ptr, src_bytes, stream_ptr)
        epoch = pool.next_epoch()
        pool.ctx.launch_ibgda(
            loaded,
            sym_stg=stg_alloc.local_ptr,
            sym_sig=pool.sym_sig.local_ptr,
            local_src=src_alloc.local_ptr,
            local_dst=dst_ptr,
            count=count,
            rank=pool.rank,
            world_size=pool.world_size,
            epoch=epoch,
            grid_dim=(blocks, 1, 1),
            block_dim=(threads, 1, 1),
            stream=stream,
        )
        if post_launch_copy is not None:
            post_launch_copy()
        pool.record_bank(stream, bidx)

    def _exec_ibgda_allgather_ptrs(
        self,
        pool: _IbgdaPool,
        src_ptr: int,
        dst_ptr: int,
        shard_bytes: int,
        *,
        post_launch_copy: Any = None,
    ) -> None:
        ws = pool.world_size
        total_bytes = ws * shard_bytes
        blocks, threads = _choose_grid(total_bytes, ws)
        loaded = self._get_or_compile_ibgda_kernel(
            pool,
            kernel_key="kcert_ibgda_allgather_bytes",
            entry_point="kcert_ibgda_allgather_bytes",
            cli_args=[
                "emit-ibgda-allgather-bytes",
                "--world-size", str(ws),
                "--bytes", str(max(shard_bytes, 16)),
                "--blocks", str(blocks),
                "--threads", str(threads),
            ],
        )
        self._launch_ibgda_collective(
            pool,
            loaded,
            stg_bytes=total_bytes,
            src_bytes=shard_bytes,
            src_ptr=src_ptr,
            dst_ptr=dst_ptr,
            count=shard_bytes,
            blocks=blocks,
            threads=threads,
            post_launch_copy=post_launch_copy,
        )

    def _exec_ibgda_chunked_bytes(
        self,
        pool: _IbgdaPool,
        src_u8: Any,
        dst_u8: Any,
        unit_bytes: int,
        ptr_exec: Any,
        *,
        slice_2d_src: bool = False,
    ) -> None:
        ws = pool.world_size
        total_bytes = ws * unit_bytes
        if total_bytes > pool.max_stg_bytes and unit_bytes > 0:
            chunk = max(16, (pool.max_stg_bytes // ws) & ~15)
            src_2d = src_u8.contiguous()[:total_bytes].view(ws, unit_bytes) if slice_2d_src else None
            dst_2d = dst_u8[:total_bytes].view(ws, unit_bytes)
            tmp_chunk = torch.empty((ws * chunk,), dtype=torch.uint8, device=src_u8.device)
            off = 0
            while off < unit_bytes:
                sz = min(chunk, unit_bytes - off)
                sub_src = (
                    src_2d[:, off : off + sz].contiguous()
                    if src_2d is not None
                    else src_u8[off : off + sz].contiguous()
                )
                ptr_exec(
                    pool,
                    int(sub_src.data_ptr()),
                    int(tmp_chunk.data_ptr()),
                    sz,
                    post_launch_copy=lambda _off=off, _sz=sz: dst_2d[:, _off : _off + _sz].copy_(
                        tmp_chunk[: ws * _sz].view(ws, _sz), non_blocking=True
                    ),
                )
                off += sz
            return
        src_c = src_u8 if src_u8.is_contiguous() else src_u8.contiguous()
        if dst_u8.is_contiguous():
            ptr_exec(pool, int(src_c.data_ptr()), int(dst_u8.data_ptr()), unit_bytes)
        else:
            cur_stream, _ = self._current_cuda_stream(pool.device_id)
            tmp_dst = pool.get_local_scratch_u8(total_bytes, stream=cur_stream)
            ptr_exec(
                pool,
                int(src_c.data_ptr()),
                int(tmp_dst.data_ptr()),
                unit_bytes,
                post_launch_copy=lambda: dst_u8[:total_bytes].copy_(tmp_dst[:total_bytes], non_blocking=True),
            )

    def _exec_ibgda_allgather_bytes(
        self, pool: _IbgdaPool, src_u8: Any, dst_u8: Any, shard_bytes: int
    ) -> None:
        self._exec_ibgda_chunked_bytes(
            pool, src_u8, dst_u8, shard_bytes, self._exec_ibgda_allgather_ptrs, slice_2d_src=False
        )

    def _exec_ibgda_allreduce(
        self,
        pool: _IbgdaPool,
        tensor: Any,
        dt_str: str,
        op_str: str,
    ) -> None:
        ws = pool.world_size
        is_f16_sum = dt_str == "f16" and op_str == "sum"
        if is_f16_sum:
            max_abs = self.fp16_max_abs_sum
            if not (0 < max_abs and (2048 * max_abs < (2048 - (ws - 1)) * 65504 - 1)):
                raise ValueError(
                    f"kcert.distributed: IBGDA FP16 sum overflow guard rejected "
                    f"fp16_max_abs_sum={max_abs} for world_size={ws} "
                    f"(must satisfy 0 < max_abs and 2048 * max_abs < (2048 - (W - 1)) * 65504 - 1)"
                )
        n_elems = int(tensor.numel())
        elem_size = int(tensor.element_size())
        max_chunk_elems = max(1, (pool.max_stg_bytes // ws) // elem_size)
        if n_elems > max_chunk_elems:
            t_contig = tensor.is_contiguous()
            flat = tensor.view(-1) if t_contig else tensor.contiguous().view(-1)
            off = 0
            while off < n_elems:
                sz = min(max_chunk_elems, n_elems - off)
                self._exec_ibgda_allreduce(pool, flat[off : off + sz], dt_str, op_str)
                off += sz
            if not t_contig:
                tensor.copy_(flat.view(tensor.shape), non_blocking=True)
            return

        nbytes = n_elems * elem_size
        total_stg_bytes = ws * nbytes
        blocks, threads = _choose_grid(total_stg_bytes, ws)
        kernel_key = f"kcert_ibgda_allreduce_{dt_str}_{op_str}"
        cli_args = [
            "emit-ibgda-allreduce",
            "--world-size", str(ws),
            "--elems", str(max(n_elems, 1)),
            "--dtype", dt_str,
            "--op", op_str,
            "--blocks", str(blocks),
            "--threads", str(threads),
        ]
        if is_f16_sum:
            cli_args.extend(["--fp16-max", str(self.fp16_max_abs_sum)])
        loaded = self._get_or_compile_ibgda_kernel(
            pool,
            kernel_key=kernel_key,
            entry_point=kernel_key,
            cli_args=cli_args,
            is_f16_sum=is_f16_sum,
        )
        t_contig = tensor.is_contiguous()
        work_t = tensor if t_contig else tensor.contiguous()
        work_ptr = int(work_t.data_ptr())
        self._launch_ibgda_collective(
            pool,
            loaded,
            stg_bytes=total_stg_bytes,
            src_bytes=nbytes,
            src_ptr=work_ptr,
            dst_ptr=work_ptr,
            count=n_elems,
            blocks=blocks,
            threads=threads,
            post_launch_copy=None if t_contig else (lambda: tensor.copy_(work_t, non_blocking=True)),
        )

    def _exec_ibgda_alltoall_ptrs(
        self,
        pool: _IbgdaPool,
        src_ptr: int,
        dst_ptr: int,
        slice_bytes: int,
        *,
        post_launch_copy: Any = None,
    ) -> None:
        ws = pool.world_size
        total_bytes = ws * slice_bytes
        blocks, threads = _choose_grid(total_bytes, ws)
        loaded = self._get_or_compile_ibgda_kernel(
            pool,
            kernel_key="kcert_ibgda_alltoall_bytes",
            entry_point="kcert_ibgda_alltoall_bytes",
            cli_args=[
                "emit-ibgda-alltoall-bytes",
                "--world-size", str(ws),
                "--bytes", str(max(slice_bytes, 16)),
                "--blocks", str(blocks),
                "--threads", str(threads),
            ],
        )
        self._launch_ibgda_collective(
            pool,
            loaded,
            stg_bytes=total_bytes,
            src_bytes=total_bytes,
            src_ptr=src_ptr,
            dst_ptr=dst_ptr,
            count=slice_bytes,
            blocks=blocks,
            threads=threads,
            post_launch_copy=post_launch_copy,
        )

    def _exec_ibgda_alltoall_bytes(
        self, pool: _IbgdaPool, src_u8: Any, dst_u8: Any, slice_bytes: int
    ) -> None:
        self._exec_ibgda_chunked_bytes(
            pool, src_u8, dst_u8, slice_bytes, self._exec_ibgda_alltoall_ptrs, slice_2d_src=True
        )

    def _exec_ibgda_reducescatter(
        self,
        pool: _IbgdaPool,
        output: Any,
        input_t: Any,
        dt_str: str,
        op_str: str,
    ) -> None:
        ws = pool.world_size
        is_f16_sum = dt_str == "f16" and op_str == "sum"
        if is_f16_sum:
            max_abs = self.fp16_max_abs_sum
            if not (0 < max_abs and (2048 * max_abs < (2048 - (ws - 1)) * 65504 - 1)):
                raise ValueError(
                    f"kcert.distributed: IBGDA FP16 sum overflow guard rejected "
                    f"fp16_max_abs_sum={max_abs} for world_size={ws}"
                )
        out_elems = int(output.numel())
        total_elems = int(input_t.numel())
        elem_size = int(input_t.element_size())
        max_chunk_out = max(1, (pool.max_stg_bytes // ws) // elem_size)
        if out_elems > max_chunk_out:
            in_2d = input_t.contiguous().view(ws, out_elems)
            out_contig = output.is_contiguous()
            out_flat = (
                output.reshape(-1)
                if out_contig
                else torch.empty((out_elems,), dtype=output.dtype, device=output.device)
            )
            off = 0
            while off < out_elems:
                sz = min(max_chunk_out, out_elems - off)
                sub_in = in_2d[:, off : off + sz].contiguous()
                self._exec_ibgda_reducescatter(pool, out_flat[off : off + sz], sub_in, dt_str, op_str)
                off += sz
            if not out_contig:
                output.copy_(out_flat.view(output.shape), non_blocking=True)
            return

        total_bytes = total_elems * elem_size
        out_bytes = out_elems * elem_size
        blocks, threads = _choose_grid(total_bytes, ws)
        kernel_key = f"kcert_ibgda_reducescatter_{dt_str}_{op_str}"
        cli_args = [
            "emit-ibgda-reducescatter",
            "--world-size", str(ws),
            "--elems", str(max(total_elems, 1)),
            "--dtype", dt_str,
            "--op", op_str,
            "--blocks", str(blocks),
            "--threads", str(threads),
        ]
        if is_f16_sum:
            cli_args.extend(["--fp16-max", str(self.fp16_max_abs_sum)])
        loaded = self._get_or_compile_ibgda_kernel(
            pool,
            kernel_key=kernel_key,
            entry_point=kernel_key,
            cli_args=cli_args,
            is_f16_sum=is_f16_sum,
        )
        in_c = input_t if input_t.is_contiguous() else input_t.contiguous()
        out_contig = output.is_contiguous()
        out_work = output if out_contig else torch.empty_like(output).contiguous()
        self._launch_ibgda_collective(
            pool,
            loaded,
            stg_bytes=total_bytes,
            src_bytes=total_bytes,
            src_ptr=int(in_c.data_ptr()),
            dst_ptr=int(out_work.data_ptr()),
            count=out_elems,
            blocks=blocks,
            threads=threads,
            post_launch_copy=None if out_contig else (lambda: output.copy_(out_work, non_blocking=True)),
        )

    def _exec_ibgda_p2p_exchange(
        self,
        pool: _IbgdaPool,
        send_ptr: int,
        recv_ptr: int,
        send_peer: int,
        recv_peer: int,
        send_bytes: int,
        recv_bytes: int,
        *,
        _agreed_max_b: int | None = None,
    ) -> None:
        ws = pool.world_size
        local_max_b = max(int(send_bytes), int(recv_bytes), 16)
        if _agreed_max_b is not None:
            agreed_max_b = max(int(_agreed_max_b), 16)
        elif ws > 2 and dist is not None and dist.is_initialized():
            max_t = torch.tensor([local_max_b], dtype=torch.int64, device=f"cuda:{pool.device_id}")
            with _internal_dist_guard():
                _ORIG_DIST_FUNCS["all_reduce"](max_t, op=dist.ReduceOp.MAX, group=pool.group)
            agreed_max_b = max(int(max_t.item()), 16)
        else:
            agreed_max_b = local_max_b

        if agreed_max_b > pool.max_stg_bytes:
            chunk = max(16, pool.max_stg_bytes & ~15)
            off = 0
            while off < agreed_max_b:
                s_sz = max(0, min(chunk, int(send_bytes) - off))
                r_sz = max(0, min(chunk, int(recv_bytes) - off))
                s_p = (send_ptr + off) if s_sz > 0 else send_ptr
                r_p = (recv_ptr + off) if r_sz > 0 else recv_ptr
                self._exec_ibgda_p2p_exchange(
                    pool,
                    s_p,
                    r_p,
                    send_peer if s_sz > 0 else pool.rank,
                    recv_peer if r_sz > 0 else pool.rank,
                    s_sz,
                    r_sz,
                    _agreed_max_b=min(chunk, agreed_max_b - off),
                )
                off += chunk
            return

        blocks, threads = _choose_grid(agreed_max_b, ws)
        loaded = self._get_or_compile_ibgda_kernel(
            pool,
            kernel_key="kcert_ibgda_p2p_exchange_bytes",
            entry_point="kcert_ibgda_p2p_exchange_bytes",
            cli_args=[
                "emit-ibgda-p2p-exchange-bytes",
                "--world-size", str(ws),
                "--bytes", str(agreed_max_b),
                "--blocks", str(blocks),
                "--threads", str(threads),
            ],
        )
        stream, stream_ptr = self._current_cuda_stream(pool.device_id)
        # nvshmem_malloc inside acquire_banks is collective: every rank must request identical sizes.
        bidx, stg_alloc, src_alloc = pool.acquire_banks(agreed_max_b, agreed_max_b, stream)
        if send_bytes > 0:
            self._fallback_d2d_copy(pool, src_alloc.local_ptr, send_ptr, int(send_bytes), stream_ptr)
        epoch = pool.next_epoch()
        if hasattr(pool.ctx, "launch_ibgda_p2p"):
            pool.ctx.launch_ibgda_p2p(
                loaded,
                sym_stg=stg_alloc.local_ptr,
                sym_sig=pool.sym_sig.local_ptr,
                local_src=src_alloc.local_ptr,
                local_dst=recv_ptr,
                send_peer=int(send_peer),
                recv_peer=int(recv_peer),
                send_bytes=int(send_bytes),
                recv_bytes=int(recv_bytes),
                rank=pool.rank,
                world_size=ws,
                epoch=epoch,
                grid_dim=(blocks, 1, 1),
                block_dim=(threads, 1, 1),
                stream=stream,
            )
        else:
            pool.ctx.launch_ibgda(
                loaded,
                sym_stg=stg_alloc.local_ptr,
                sym_sig=pool.sym_sig.local_ptr,
                local_src=src_alloc.local_ptr,
                local_dst=recv_ptr,
                count=int(agreed_max_b),
                rank=pool.rank,
                world_size=ws,
                epoch=epoch,
                grid_dim=(blocks, 1, 1),
                block_dim=(threads, 1, 1),
                stream=stream,
            )
        pool.record_bank(stream, bidx)

    # ------------------------------------------------------------------
    # Certified Multi-GPU CUDA Graph Collective Primitives (per-CTA device epochs)
    # ------------------------------------------------------------------

    def _exec_graph_allreduce(
        self,
        pool: _SymmetricStagingPool,
        pg: Any,
        tensor: Any,
        dt_str: str,
        op_str: str,
        graph_state: Any,
    ) -> None:
        if "graph_allreduce_typed" not in self._capabilities:
            raise RuntimeError(
                "kcert.dist.cuda_graph: multigpu_core does not expose 'graph_allreduce_typed'; "
                "rebuild Wave 2 multigpu_core to capture multi-GPU all_reduce in CUDA Graphs"
            )
        ws = pool.world_size
        dev = pool.device_id
        n_elems = int(tensor.numel())
        elem_size = int(tensor.element_size())
        total_bytes = n_elems * elem_size
        blocks, threads = _choose_grid(total_bytes, ws)
        fp16_arg = self.fp16_max_abs_sum if (dt_str == "f16" and op_str == "sum") else 0
        art, loaded, _num_ch, _req_ep = self._get_hot_kernel(
            (dev, "graph_allreduce_typed", ws, n_elems, blocks, threads, dt_str, op_str, fp16_arg),
            lambda: [
                "compile", "graph_allreduce_typed", str(ws), str(n_elems),
                str(blocks), str(threads), dt_str, op_str, str(fp16_arg),
            ],
            group=pg,
            pool=pool,
            default_max_ep=2,
        )
        slot: _GraphCollectiveSlot = graph_state.acquire_slot(
            pool, max(ws * total_bytes, 16), blocks, need_out_banks=False
        )
        t_c = tensor if tensor.is_contiguous() else tensor.contiguous()
        t_ptr = int(t_c.data_ptr())
        self._fast_launch_graph(
            pool,
            art,
            loaded,
            [
                ("pointer", t_ptr),
                ("pointer", t_ptr),
                ("pointer", slot.stg_b0.peer_table_ptr),
                ("pointer", slot.stg_b1.peer_table_ptr),
                ("pointer", slot.sig_alloc.peer_table_ptr),
                ("pointer", int(slot.dev_epochs.data_ptr())),
                ("i32", pool.rank),
                ("i64", int(n_elems)),
            ],
        )
        if t_c is not tensor:
            tensor.copy_(t_c, non_blocking=True)

    def _exec_graph_allgather_ptrs(
        self,
        pool: _SymmetricStagingPool,
        pg: Any,
        src_ptr: int,
        dst_ptr: int,
        shard_bytes: int,
        graph_state: Any,
    ) -> _GraphCollectiveSlot:
        if "graph_allgather_bytes" not in self._capabilities:
            raise RuntimeError(
                "kcert.dist.cuda_graph: multigpu_core does not expose 'graph_allgather_bytes'; "
                "rebuild Wave 2 multigpu_core to capture multi-GPU all_gather in CUDA Graphs"
            )
        ws = pool.world_size
        dev = pool.device_id
        total_bytes = ws * shard_bytes
        blocks, threads = _choose_grid(total_bytes, ws)
        art, loaded, _num_ch, _req_ep = self._get_hot_kernel(
            (dev, "graph_allgather_bytes", ws, blocks, threads),
            lambda: ["compile", "graph_allgather_bytes", str(ws), "16", str(blocks), str(threads)],
            group=pg,
            pool=pool,
            default_max_ep=2,
        )
        slot: _GraphCollectiveSlot = graph_state.acquire_slot(
            pool, max(total_bytes, 16), blocks, need_out_banks=False
        )
        self._fast_launch_graph(
            pool,
            art,
            loaded,
            [
                ("pointer", src_ptr),
                ("pointer", slot.stg_b0.peer_table_ptr),
                ("pointer", slot.stg_b1.peer_table_ptr),
                ("pointer", slot.sig_alloc.peer_table_ptr),
                ("pointer", dst_ptr),
                ("pointer", int(slot.dev_epochs.data_ptr())),
                ("i32", pool.rank),
                ("i64", int(shard_bytes)),
            ],
        )
        return slot

    def _exec_graph_p2p(
        self,
        pool: _SymmetricStagingPool,
        pg: Any,
        send_ptr: int,
        recv_ptr: int,
        send_peer: int,
        recv_peer: int,
        send_bytes: int,
        recv_bytes: int,
        graph_state: Any,
    ) -> _GraphCollectiveSlot:
        if "graph_p2p_exchange_bytes" not in self._capabilities:
            raise RuntimeError(
                "kcert.dist.cuda_graph: multigpu_core does not expose 'graph_p2p_exchange_bytes'; "
                "rebuild Wave 2 multigpu_core to capture multi-GPU batch_isend_irecv in CUDA Graphs"
            )
        ws = pool.world_size
        dev = pool.device_id
        max_b = max(int(send_bytes), int(recv_bytes), 16)
        call_idx = graph_state.slot_cursor
        if ws > 2:
            cached_max = graph_state.p2p_agreed_bytes.get(call_idx)
            if cached_max is None:
                if graph_state.capturing:
                    raise RuntimeError(
                        "kcert.dist.cuda_graph: P2P slot missing warmup consensus size during active capture; "
                        "ensure warmup >= 1 executes the same P2P ops"
                    )
                if dist is not None and dist.is_initialized():
                    max_t = torch.tensor([max_b], dtype=torch.int64, device=f"cuda:{dev}")
                    with _internal_dist_guard():
                        _ORIG_DIST_FUNCS["all_reduce"](max_t, op=dist.ReduceOp.MAX, group=pg)
                    agreed_max_b = max(int(max_t.item()), 16)
                else:
                    agreed_max_b = max_b
                graph_state.p2p_agreed_bytes[call_idx] = agreed_max_b
            else:
                if max_b > cached_max:
                    raise RuntimeError(
                        f"kcert.dist.cuda_graph: P2P bytes {max_b} exceed warmup consensus {cached_max} at slot {call_idx}"
                    )
                agreed_max_b = cached_max
        else:
            agreed_max_b = max_b
        blocks, threads = _choose_grid(agreed_max_b, ws)
        art, loaded, _num_ch, _req_ep = self._get_hot_kernel(
            (dev, "graph_p2p_exchange_bytes", ws, blocks, threads),
            lambda: ["compile", "graph_p2p_exchange_bytes", str(ws), "16", str(blocks), str(threads)],
            group=pg,
            pool=pool,
            default_max_ep=2,
        )
        slot: _GraphCollectiveSlot = graph_state.acquire_slot(
            pool, agreed_max_b, blocks, need_out_banks=False
        )
        self._fast_launch_graph(
            pool,
            art,
            loaded,
            [
                ("pointer", send_ptr),
                ("pointer", slot.stg_b0.peer_table_ptr),
                ("pointer", slot.stg_b1.peer_table_ptr),
                ("pointer", slot.sig_alloc.peer_table_ptr),
                ("pointer", recv_ptr),
                ("pointer", int(slot.dev_epochs.data_ptr())),
                ("i32", pool.rank),
                ("i32", int(send_peer)),
                ("i32", int(recv_peer)),
                ("i64", int(send_bytes)),
                ("i64", int(recv_bytes)),
            ],
        )
        return slot

    # ------------------------------------------------------------------
    # Internal certified NVLink byte-exchange primitives
    # ------------------------------------------------------------------

    def _exec_allgather_bytes_ptrs(
        self,
        pool: _SymmetricStagingPool,
        group: Any,
        src_ptr: int,
        dst_ptr: int,
        shard_bytes: int,
        *,
        on_comm_stream: bool = False,
    ) -> IpcSymmetricAllocation:
        """Fast pointer-only all-gather (``w * shard_bytes <= 8 MiB``).

        Keeps ``caller_stream`` (``on_comm_stream=False``) on the 1-barrier C fastlaunch
        ``allgather_bytes`` kernel and uses multi-CTA non-cooperative ``async_allgather_bytes``
        exclusively on ``comm_stream`` (or when ``allgather_bytes`` is unavailable).
        """
        w = pool.world_size
        total_bytes = w * shard_bytes
        if (on_comm_stream or "allgather_bytes" not in self._capabilities) and "async_allgather_bytes" in self._capabilities:
            max_b = 8 if on_comm_stream else 16
            blocks = min(max_b, max(1, (int(total_bytes) + 65535) // 65536))
            threads = 256
            art, loaded, num_ch, req_ep = self._get_hot_kernel(
                (pool.device_id, "async_allgather_bytes", w, blocks, threads),
                lambda: ["compile", "async_allgather_bytes", str(w), "16", str(blocks), str(threads)],
                group=group,
                pool=pool,
                default_max_ep=2,
            )
            pair, bidx = pool.get_stg_bank_pair(max(total_bytes, 16))
            stg = pair.stg_allocs[bidx]
            sig_alloc, ep_mgr, ep_base = pool.acquire_signal_epoch(
                num_channels=num_ch,
                required_max_ep=req_ep,
            )
            direct_out = dst_ptr != 0 and _ranges_disjoint(src_ptr, shard_bytes, dst_ptr, total_bytes)
            out_ptr = dst_ptr if direct_out else stg.local_ptr
            self._fast_launch_generic(
                pool,
                art,
                loaded,
                [
                    ("pointer", src_ptr),
                    ("pointer", stg.peer_table_ptr),
                    ("pointer", sig_alloc.peer_table_ptr),
                    ("pointer", out_ptr),
                    ("i32", pool.rank),
                    ("i32", ep_base),
                    ("i64", int(shard_bytes)),
                ],
                ep_mgr,
                copy_dst=dst_ptr if (dst_ptr != 0 and not direct_out) else 0,
                copy_src=stg.local_ptr if (dst_ptr != 0 and not direct_out) else 0,
                copy_bytes=total_bytes if (dst_ptr != 0 and not direct_out) else 0,
                bank_idx=bidx,
            )
            return stg

        subcmd, blocks, threads = self._select_comm_kernel_grid(
            "allgather_bytes",
            None,
            total_bytes,
            w,
            on_comm_stream=on_comm_stream,
        )
        art, loaded, num_ch, req_ep = self._get_hot_kernel(
            (pool.device_id, subcmd, w, total_bytes, blocks, threads),
            lambda: ["compile", subcmd, str(w), str(total_bytes), str(blocks), str(threads)],
            group=group,
            pool=pool,
            default_max_ep=max(2, w),
        )
        pair, bidx = pool.get_stg_bank_pair(total_bytes)
        stg = pair.stg_allocs[bidx]
        sig_alloc, ep_mgr, ep_base = pool.acquire_signal_epoch(
            num_channels=num_ch,
            required_max_ep=req_ep,
        )
        self._fast_launch_5(
            pool,
            art,
            loaded,
            src_ptr,
            stg.peer_table_ptr,
            sig_alloc.peer_table_ptr,
            pool.rank,
            ep_base,
            ep_mgr,
            copy_dst=dst_ptr,
            copy_src=stg.local_ptr if dst_ptr != 0 else 0,
            copy_bytes=total_bytes if dst_ptr != 0 else 0,
            bank_idx=bidx,
        )
        return stg

    def _exec_async_alltoall_equal_bytes(
        self,
        pool: _SymmetricStagingPool,
        group: Any,
        src_ptr: int,
        dst_ptr: int,
        slice_bytes: int,
        *,
        on_comm_stream: bool = False,
    ) -> IpcSymmetricAllocation:
        """Non-cooperative, size-generic equal-split all-to-all via ``async_alltoall_bytes``."""
        w = pool.world_size
        total_bytes = w * slice_bytes
        max_b = 8 if on_comm_stream else 16
        blocks = min(max_b, max(1, (int(total_bytes) + 65535) // 65536))
        threads = 256
        art, loaded, num_ch, req_ep = self._get_hot_kernel(
            (pool.device_id, "async_alltoall_bytes", w, blocks, threads),
            lambda: ["compile", "async_alltoall_bytes", str(w), "16", str(blocks), str(threads)],
            group=group,
            pool=pool,
            default_max_ep=2,
        )
        pair, bidx = pool.get_stg_bank_pair(max(total_bytes, 16))
        stg = pair.stg_allocs[bidx]
        sig_alloc, ep_mgr, ep_base = pool.acquire_signal_epoch(
            num_channels=num_ch,
            required_max_ep=req_ep,
        )
        out_ptr = dst_ptr if dst_ptr != 0 else stg.local_ptr
        self._fast_launch_generic(
            pool,
            art,
            loaded,
            [
                ("pointer", src_ptr),
                ("pointer", stg.peer_table_ptr),
                ("pointer", sig_alloc.peer_table_ptr),
                ("pointer", out_ptr),
                ("i32", pool.rank),
                ("i32", ep_base),
                ("i64", int(slice_bytes)),
            ],
            ep_mgr,
            bank_idx=bidx,
        )
        return stg

    def _exec_allgather_bytes(
        self,
        pool: _SymmetricStagingPool,
        group: Any,
        src_u8: Any,
        dst_u8: Any,
        shard_bytes: int,
        *,
        on_comm_stream: bool = False,
    ) -> None:
        """Certified all-gather of ``shard_bytes`` raw bytes per rank via ``allgather_bytes``."""
        w = pool.world_size
        max_total = 8 * 1024 * 1024
        comm_bank = pool.next_comm_scratch_bank() if on_comm_stream else None
        src_aligned = _ensure_aligned16_u8(pool, src_u8, comm_bank=comm_bank)
        src_base_ptr = int(src_aligned.data_ptr())
        if w * shard_bytes > max_total and shard_bytes > 0:
            # Zero-alloc streaming: chunk_shard is 16B-aligned so src_base_ptr + off is
            # already contiguous and 16B-aligned; copy directly from stg into dst_2d!
            chunk_shard = max(16, (max_total // w) & ~15)
            dst_2d = dst_u8[: w * shard_bytes].view(w, shard_bytes)
            off = 0
            while off < shard_bytes:
                sz = min(chunk_shard, shard_bytes - off)
                stg = self._exec_allgather_bytes_ptrs(
                    pool,
                    group,
                    src_base_ptr + off,
                    0,
                    sz,
                    on_comm_stream=on_comm_stream,
                )
                dst_2d[:, off : off + sz].copy_(
                    self._alloc_u8_view(stg)[: w * sz].view(w, sz),
                    non_blocking=True,
                )
                off += sz
            return
        total_bytes = w * shard_bytes
        dst_contig = dst_u8.is_contiguous()
        stg = self._exec_allgather_bytes_ptrs(
            pool,
            group,
            src_base_ptr,
            int(dst_u8.data_ptr()) if dst_contig else 0,
            shard_bytes,
            on_comm_stream=on_comm_stream,
        )
        if not dst_contig:
            out_view = self._alloc_u8_view(stg)[:total_bytes]
            dst_u8[:total_bytes].copy_(out_view, non_blocking=True)

    def _exec_alltoall_varlen_bytes(
        self,
        pool: _SymmetricStagingPool,
        group: Any,
        src_ptr: int,
        in_bytes_list: Sequence[int],
        *,
        copy_dst: int = 0,
        copy_bytes: int = 0,
        on_comm_stream: bool = False,
        preacquired: tuple[IpcSymmetricAllocation, IpcSymmetricAllocation, Any, int] | None = None,
    ) -> IpcSymmetricAllocation:
        """Certified 2-sync single-shot variable-length alltoall via ``alltoall_varlen_bytes``."""
        w = pool.world_size
        subcmd, blocks, threads = self._select_comm_kernel_grid(
            "alltoall_varlen_bytes",
            "async_alltoall_varlen_bytes",
            max(sum(in_bytes_list), 16),
            w,
            on_comm_stream=on_comm_stream,
            default_blocks=64,
            default_threads=256,
        )
        art, loaded, num_ch, req_ep = self._get_hot_kernel(
            (pool.device_id, subcmd, w, blocks, threads),
            lambda: ["compile", subcmd, str(w), "16", str(blocks), str(threads)],
            group=group,
            pool=pool,
            default_max_ep=2,
        )
        if preacquired is not None:
            stg, meta, send_counts_dev, bidx = preacquired
        else:
            stg, meta, send_counts_dev = pool.get_varlen_banks()
            bidx = (pool._varlen_bank_seq - 1) & 1
        sig_alloc, ep_mgr, ep_base = pool.acquire_signal_epoch(
            num_channels=num_ch,
            required_max_ep=max(req_ep, 2),
        )
        send_counts_ptr = int(send_counts_dev.data_ptr())
        self._fast_launch_7_h2d_i32(
            pool,
            art,
            loaded,
            src_ptr,
            stg.peer_table_ptr,
            meta.peer_table_ptr,
            send_counts_ptr,
            sig_alloc.peer_table_ptr,
            pool.rank,
            ep_base,
            ep_mgr,
            h2d_dst=send_counts_ptr,
            h2d_vals=in_bytes_list,
            copy_dst=copy_dst,
            copy_src=stg.local_ptr if copy_bytes > 0 else 0,
            copy_bytes=copy_bytes,
            bank_idx=bidx,
        )
        return stg

    def _exec_alltoall_bytes(
        self,
        pool: _SymmetricStagingPool,
        group: Any,
        src_u8: Any,
        dst_u8: Any,
        src_off_bytes: Any,  # int32[W] CUDA
        dst_off_bytes: Any,  # int32[W] CUDA
        cnt_bytes: Any,  # int32[W] CUDA
        max_bytes: int,
        *,
        on_comm_stream: bool = False,
    ) -> None:
        """Certified all-to-all byte exchange via ``alltoall_bytes`` (auto-windowed above cap)."""
        w = pool.world_size
        comm_bank = pool.next_comm_scratch_bank() if on_comm_stream else None
        src_u8 = _ensure_aligned16_u8(pool, src_u8, comm_bank=comm_bank)
        max_win = pool.a2a_cap_bytes
        if max_bytes > max_win:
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
                    d0, c0, s0 = int(dst_off_h[p]), int(cnt_h[p]), int(src_off_h[p])
                    lo = max(d0, win_start)
                    hi = min(d0 + c0, win_end)
                    cl = max(0, hi - lo)
                    w_cnt.append(cl)
                    w_src.append(s0 + (lo - d0) if cl > 0 else 0)
                    w_dst.append(lo - win_start if cl > 0 else 0)
                w_src_t = torch.tensor(w_src, dtype=torch.int32, device=dev_str)
                w_dst_t = torch.tensor(w_dst, dtype=torch.int32, device=dev_str)
                w_cnt_t = torch.tensor(w_cnt, dtype=torch.int32, device=dev_str)
                if on_comm_stream and pool._comm_stream is not None:
                    self._record_tensors_on_stream(pool._comm_stream, w_src_t, w_dst_t, w_cnt_t)
                dst_slice = (
                    dst_u8[win_start : min(win_end, dst_total)]
                    if win_start < dst_total
                    else dst_u8[:0]
                )
                self._exec_alltoall_bytes(
                    pool, group, src_u8, dst_slice, w_src_t, w_dst_t, w_cnt_t, win_len,
                    on_comm_stream=on_comm_stream,
                )
                win_start = win_end
            return

        subcmd, blocks, threads = self._select_comm_kernel_grid(
            "alltoall_bytes",
            None,
            max(max_bytes, 4096),
            w,
            on_comm_stream=on_comm_stream,
        )
        bucket = _next_bucket_bytes(max(max_bytes, 16), min_bucket=4096)
        art, loaded, num_ch, req_ep = self._get_hot_kernel(
            (pool.device_id, subcmd, w, blocks, threads),
            lambda: ["compile", subcmd, str(w), "16", str(blocks), str(threads)],
            group=group,
            pool=pool,
            default_max_ep=2,
        )
        pair, bidx = pool.get_stg_bank_pair(bucket)
        stg = pair.stg_allocs[bidx]
        sig_alloc, ep_mgr, ep_base = pool.acquire_signal_epoch(
            num_channels=num_ch,
            required_max_ep=req_ep,
        )
        recv_n = min(int(dst_u8.numel()), bucket) if (max_bytes > 0 and dst_u8.numel() > 0) else 0
        dst_contig = recv_n > 0 and dst_u8.is_contiguous()
        self._fast_launch_8_a2a(
            pool,
            art,
            loaded,
            int(src_u8.data_ptr()),
            stg.peer_table_ptr,
            int(src_off_bytes.data_ptr()),
            int(dst_off_bytes.data_ptr()),
            int(cnt_bytes.data_ptr()),
            sig_alloc.peer_table_ptr,
            pool.rank,
            ep_base,
            ep_mgr,
            copy_dst=int(dst_u8.data_ptr()) if dst_contig else 0,
            copy_src=stg.local_ptr if dst_contig else 0,
            copy_bytes=recv_n if dst_contig else 0,
            bank_idx=bidx,
        )
        if recv_n > 0 and not dst_contig:
            out_view = self._alloc_u8_view(stg)[:recv_n]
            dst_u8[:recv_n].copy_(out_view, non_blocking=True)

    # ------------------------------------------------------------------
    # Vectorized 4x-ILP twoshot_allreduce* fast path (4K..4M aligned SUM)
    # ------------------------------------------------------------------

    def _exec_twoshot_allreduce_fastpath(
        self,
        pool: _SymmetricStagingPool,
        group: Any,
        tensor: Any,
        n_elems: int,
        subcmd: str,
        *,
        on_comm_stream: bool = False,
    ) -> None:
        """Execute 4x-ILP ``twoshot_allreduce*`` fast path on aligned 4K..4M f32/bf16/f16 SUM.

        Kept exclusively for this aligned range because 2x A100 benchmarks show
        ``twoshot_allreduce_bf16`` (71.7 us) and ``twoshot_allreduce_f16`` (72.7 us)
        outperform ``allreduce_typed`` (117.8 us / 206.9 us) by 1.64x-2.85x.
        """
        w = pool.world_size
        elem_size = int(tensor.element_size())
        total_bytes = n_elems * elem_size
        if on_comm_stream:
            blocks, threads = 1, 256
        else:
            blocks, threads = _choose_grid(total_bytes, w)

        if subcmd == "twoshot_allreduce_f16":
            art, loaded, _num_ch, _req_ep = self._get_hot_kernel(
                (pool.device_id, subcmd, w, n_elems, blocks, threads, self.fp16_max_abs_sum),
                lambda: [
                    "compile", subcmd, str(w), str(n_elems), str(blocks), str(threads), str(self.fp16_max_abs_sum)
                ],
                group=group,
                pool=pool,
                default_max_ep=2,
            )
        else:
            art, loaded, _num_ch, _req_ep = self._get_hot_kernel(
                (pool.device_id, subcmd, w, n_elems, blocks, threads),
                lambda: ["compile", subcmd, str(w), str(n_elems), str(blocks), str(threads)],
                group=group,
                pool=pool,
                default_max_ep=2,
            )

        pair, bidx = pool.get_bank_pair(total_bytes)
        out_alloc = pair.out_allocs[bidx]
        combined_tbl = pair.combined_tables[bidx]
        sig_alloc, ep_mgr, ep_base = pool.acquire_signal_epoch(
            num_channels=1,
            required_max_ep=2,
        )

        tensor_contig = tensor.is_contiguous()
        if tensor_contig and (int(tensor.data_ptr()) % 16 == 0):
            in_ptr = int(tensor.data_ptr())
            copy_dst = in_ptr
            copy_bytes = total_bytes
        else:
            flat_in = tensor.contiguous().view(-1)
            if on_comm_stream and pool._comm_stream is not None:
                flat_in.record_stream(pool._comm_stream)
            if (int(flat_in.data_ptr()) % 16) == 0:
                in_ptr = int(flat_in.data_ptr())
            else:
                scratch_u8 = (
                    pool.get_comm_scratch_u8(total_bytes, bidx)
                    if on_comm_stream
                    else pool.get_local_scratch_u8(total_bytes)
                )
                scratch_t = scratch_u8[:total_bytes].view(tensor.dtype)
                scratch_t.copy_(flat_in, non_blocking=True)
                in_ptr = int(scratch_t.data_ptr())
            copy_dst = int(tensor.data_ptr()) if tensor_contig else 0
            copy_bytes = total_bytes if tensor_contig else 0

        self._fast_launch_6(
            pool,
            art,
            loaded,
            in_ptr,
            out_alloc.local_ptr,
            int(combined_tbl.data_ptr()),
            sig_alloc.peer_table_ptr,
            pool.rank,
            ep_base,
            ep_mgr,
            copy_dst=copy_dst,
            copy_src=out_alloc.local_ptr if copy_bytes > 0 else 0,
            copy_bytes=copy_bytes,
            bank_idx=bidx,
        )
        if not tensor_contig:
            out_view = self._alloc_u8_view(out_alloc)[:total_bytes].view(tensor.dtype).view(tensor.shape)
            tensor.copy_(out_view, non_blocking=True)

    # ------------------------------------------------------------------
    # Public torch.distributed collective implementations
    # ------------------------------------------------------------------

    def all_reduce(
        self,
        tensor: Any,
        op: Any = None,
        group: Any = None,
        async_op: bool = False,
        *,
        _record_stats: bool = True,
        _on_comm_stream: bool = False,
    ) -> Any:
        pg, _rk, ws, _key = self._resolve_group(group)
        if ws == 1 or int(tensor.numel()) == 0:
            if _record_stats:
                self._stats.record_noop("all_reduce")
            return self._wrap_async(async_op, tensor.device.index if tensor.is_cuda else 0)
        if not self._ws_supported(ws, _key):
            return self._checked_fallback("all_reduce", "world_size_gt_8", tensor, op=op, group=group, async_op=async_op)
        if not tensor.is_cuda:
            return self._checked_fallback("all_reduce", "cpu_tensor", tensor, op=op, group=group, async_op=async_op)

        op_str = _reduce_op_name(op)
        dt_str = self._typed_dtype_name_for_backend(tensor.dtype)
        if op_str is None:
            return self._checked_fallback("all_reduce", f"unsupported_reduce_op:{op}", tensor, op=op, group=group, async_op=async_op)
        if dt_str is None:
            return self._checked_fallback("all_reduce", f"unsupported_dtype:{tensor.dtype}", tensor, op=op, group=group, async_op=async_op)

        n_elems = int(tensor.numel())
        dev = int(tensor.device.index)
        pool = self._get_pool_resolved(pg, _rk, ws, _key, dev)
        if isinstance(pool, _IbgdaPool):
            _forbid_cuda_graph_capture("all_reduce[ibgda]")
            if async_op and not _on_comm_stream:
                work = self._launch_async_on_comm_stream(
                    pool, dev, (tensor,), lambda _cs: self._exec_ibgda_allreduce(pool, tensor, dt_str, op_str)
                )
                if _record_stats:
                    self._stats.record_certified("all_reduce")
                return work
            self._exec_ibgda_allreduce(pool, tensor, dt_str, op_str)
            if _record_stats:
                self._stats.record_certified("all_reduce")
            return self._wrap_async(async_op, dev)

        graph_state = get_active_cuda_graph_state()
        if graph_state is not None:
            if _on_comm_stream:
                _forbid_cuda_graph_capture("all_reduce[comm_stream]")
            self._exec_graph_allreduce(pool, pg, tensor, dt_str, op_str, graph_state)
            if _record_stats:
                self._stats.record_certified("all_reduce")
            return self._wrap_async(async_op, dev)

        elem_size = int(tensor.element_size())
        use_twoshot = False
        twoshot_subcmd = ""
        if op_str == "sum" and tensor.dtype in (torch.float32, torch.bfloat16, torch.float16):
            vec_elems = 4 if tensor.dtype == torch.float32 else 8
            cand_sub = (
                "twoshot_allreduce"
                if tensor.dtype == torch.float32
                else ("twoshot_allreduce_bf16" if tensor.dtype == torch.bfloat16 else "twoshot_allreduce_f16")
            )
            if (
                cand_sub in self._capabilities
                and 4096 <= n_elems <= 4 * 1024 * 1024
                and n_elems % (ws * vec_elems) == 0
            ):
                use_twoshot = True
                twoshot_subcmd = cand_sub

        if not use_twoshot and "allreduce_typed" not in self._capabilities:
            return self._checked_fallback(
                "all_reduce",
                f"subcommand_unavailable:allreduce_typed({dt_str},{op_str})",
                tensor,
                op=op,
                group=group,
                async_op=async_op,
            )

        def _exec_nvlink(on_cs: bool) -> None:
            if use_twoshot:
                self._exec_twoshot_allreduce_fastpath(
                    pool, pg, tensor, n_elems, twoshot_subcmd, on_comm_stream=on_cs
                )
                return
            tensor_contig = tensor.is_contiguous()
            # Byte-cap chunks at 8 MiB across all dtypes (including f64/i64) with zero
            # per-chunk tensor allocations via direct pointer offsets.
            max_chunk_elems = max(1, (8 * 1024 * 1024) // elem_size)
            if n_elems > max_chunk_elems:
                flat = tensor.view(-1) if tensor_contig else tensor.contiguous().view(-1)
                if on_cs and pool._comm_stream is not None and not tensor_contig:
                    flat.record_stream(pool._comm_stream)
                base_ptr = int(flat.data_ptr())
                vec_elems = 4 if tensor.dtype == torch.float32 else 8
                cand_twoshot = (
                    "twoshot_allreduce"
                    if tensor.dtype == torch.float32
                    else ("twoshot_allreduce_bf16" if tensor.dtype == torch.bfloat16 else "twoshot_allreduce_f16")
                )
                can_chunk_twoshot = (
                    op_str == "sum"
                    and tensor.dtype in (torch.float32, torch.bfloat16, torch.float16)
                    and cand_twoshot in self._capabilities
                )
                off = 0
                while off < n_elems:
                    sz = min(max_chunk_elems, n_elems - off)
                    chunk_ptr = base_ptr + off * elem_size
                    chunk_bytes = sz * elem_size
                    if (
                        can_chunk_twoshot
                        and 4096 <= sz <= 4 * 1024 * 1024
                        and sz % (ws * vec_elems) == 0
                        and (chunk_ptr % 16) == 0
                    ):
                        c_blocks, c_threads = (1, 256) if on_cs else _choose_grid(chunk_bytes, ws)
                        if cand_twoshot == "twoshot_allreduce_f16":
                            art_c, loaded_c, _nch, _rep = self._get_hot_kernel(
                                (dev, cand_twoshot, ws, sz, c_blocks, c_threads, self.fp16_max_abs_sum),
                                lambda _sz=sz, _cb=c_blocks, _ct=c_threads: [
                                    "compile", cand_twoshot, str(ws), str(_sz), str(_cb), str(_ct), str(self.fp16_max_abs_sum)
                                ],
                                group=pg, pool=pool, default_max_ep=2,
                            )
                        else:
                            art_c, loaded_c, _nch, _rep = self._get_hot_kernel(
                                (dev, cand_twoshot, ws, sz, c_blocks, c_threads),
                                lambda _sz=sz, _cb=c_blocks, _ct=c_threads: [
                                    "compile", cand_twoshot, str(ws), str(_sz), str(_cb), str(_ct)
                                ],
                                group=pg, pool=pool, default_max_ep=2,
                            )
                        pair_c, bidx_c = pool.get_bank_pair(chunk_bytes)
                        out_c = pair_c.out_allocs[bidx_c]
                        tbl_c = pair_c.combined_tables[bidx_c]
                        sig_c, ep_mgr_c, ep_base_c = pool.acquire_signal_epoch(num_channels=1, required_max_ep=2)
                        self._fast_launch_6(
                            pool, art_c, loaded_c, chunk_ptr, out_c.local_ptr,
                            int(tbl_c.data_ptr()), sig_c.peer_table_ptr, pool.rank, ep_base_c, ep_mgr_c,
                            copy_dst=chunk_ptr, copy_src=out_c.local_ptr, copy_bytes=chunk_bytes, bank_idx=bidx_c,
                        )
                    else:
                        c_blocks, c_threads = (1, 256) if on_cs else _choose_grid(chunk_bytes, ws)
                        art_c, loaded_c, nch_c, rep_c = self._get_hot_kernel(
                            (dev, "allreduce_typed", ws, sz, c_blocks, c_threads, dt_str, op_str, self.fp16_max_abs_sum),
                            lambda _sz=sz, _cb=c_blocks, _ct=c_threads: [
                                "compile", "allreduce_typed", str(ws), str(_sz),
                                str(_cb), str(_ct), dt_str, op_str, str(self.fp16_max_abs_sum),
                            ],
                            group=pg, pool=pool, default_max_ep=2,
                        )
                        pair_c, bidx_c = pool.get_bank_pair(max((sz + ws) * elem_size, 16))
                        out_c = pair_c.out_allocs[bidx_c]
                        tbl_c = pair_c.combined_tables[bidx_c]
                        sig_c, ep_mgr_c, ep_base_c = pool.acquire_signal_epoch(
                            num_channels=nch_c, required_max_ep=rep_c,
                        )
                        self._fast_launch_6(
                            pool, art_c, loaded_c, chunk_ptr, out_c.local_ptr,
                            int(tbl_c.data_ptr()), sig_c.peer_table_ptr, pool.rank, ep_base_c, ep_mgr_c,
                            copy_dst=chunk_ptr, copy_src=out_c.local_ptr, copy_bytes=chunk_bytes, bank_idx=bidx_c,
                        )
                    off += sz
                if not tensor_contig:
                    tensor.copy_(flat.view(tensor.shape), non_blocking=True)
                return

            total_bytes = n_elems * elem_size
            blocks, threads = (1, 256) if on_cs else _choose_grid(total_bytes, ws)
            art, loaded, num_ch, req_ep = self._get_hot_kernel(
                (dev, "allreduce_typed", ws, n_elems, blocks, threads, dt_str, op_str, self.fp16_max_abs_sum),
                lambda: [
                    "compile", "allreduce_typed", str(ws), str(n_elems),
                    str(blocks), str(threads), dt_str, op_str, str(self.fp16_max_abs_sum),
                ],
                group=pg,
                pool=pool,
                default_max_ep=2,
            )
            pair, bidx = pool.get_bank_pair(max((n_elems + ws) * elem_size, 16))
            out_alloc = pair.out_allocs[bidx]
            combined_tbl = pair.combined_tables[bidx]
            sig_alloc, ep_mgr, ep_base = pool.acquire_signal_epoch(
                num_channels=num_ch,
                required_max_ep=req_ep,
            )
            if tensor_contig:
                in_ptr = int(tensor.data_ptr())
                copy_dst = in_ptr
                copy_bytes = total_bytes
            else:
                flat_in = tensor.contiguous().view(-1)
                if on_cs and pool._comm_stream is not None:
                    flat_in.record_stream(pool._comm_stream)
                in_ptr = int(flat_in.data_ptr())
                copy_dst = 0
                copy_bytes = 0
            self._fast_launch_6(
                pool,
                art,
                loaded,
                in_ptr,
                out_alloc.local_ptr,
                int(combined_tbl.data_ptr()),
                sig_alloc.peer_table_ptr,
                pool.rank,
                ep_base,
                ep_mgr,
                copy_dst=copy_dst,
                copy_src=out_alloc.local_ptr if copy_bytes > 0 else 0,
                copy_bytes=copy_bytes,
                bank_idx=bidx,
            )
            if not tensor_contig:
                out_view = self._alloc_u8_view(out_alloc)[:total_bytes].view(tensor.dtype).view(tensor.shape)
                tensor.copy_(out_view, non_blocking=True)

        if async_op and not _on_comm_stream:
            work = self._launch_async_on_comm_stream(pool, dev, (tensor,), lambda _cs: _exec_nvlink(True))
            if _record_stats:
                self._stats.record_certified("all_reduce")
            return work
        _exec_nvlink(_on_comm_stream)
        if _record_stats:
            self._stats.record_certified("all_reduce")
        return self._wrap_async(async_op, dev)

    def all_gather_into_tensor(
        self,
        output_tensor: Any,
        input_tensor: Any,
        group: Any = None,
        async_op: bool = False,
        *,
        _on_comm_stream: bool = False,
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
        if not self._ws_supported(ws, _key):
            return self._checked_fallback(
                "all_gather_into_tensor", "world_size_gt_8",
                output_tensor, input_tensor, group=group, async_op=async_op,
            )
        if not (output_tensor.is_cuda and input_tensor.is_cuda):
            return self._checked_fallback(
                "all_gather_into_tensor", "cpu_tensor",
                output_tensor, input_tensor, group=group, async_op=async_op,
            )

        dev = int(output_tensor.device.index)
        pool = self._get_pool_resolved(pg, _rk, ws, _key, dev)
        out_contig = output_tensor.is_contiguous()
        if isinstance(pool, _IbgdaPool):
            _forbid_cuda_graph_capture("all_gather_into_tensor[ibgda]")
            def _exec_ibgda() -> None:
                if ws * shard_bytes <= pool.max_stg_bytes and out_contig and input_tensor.is_contiguous():
                    self._exec_ibgda_allgather_ptrs(
                        pool, int(input_tensor.data_ptr()), int(output_tensor.data_ptr()), shard_bytes
                    )
                else:
                    src_u8 = input_tensor.contiguous().reshape(-1).view(torch.uint8)
                    dst_u8 = (
                        output_tensor.reshape(-1).view(torch.uint8)
                        if out_contig
                        else torch.empty((ws * shard_bytes,), dtype=torch.uint8, device=f"cuda:{dev}")
                    )
                    self._exec_ibgda_allgather_bytes(pool, src_u8, dst_u8, shard_bytes)
                    if not out_contig:
                        output_tensor.copy_(
                            dst_u8.view(output_tensor.dtype).view(output_tensor.shape), non_blocking=True
                        )

            if async_op and not _on_comm_stream:
                work = self._launch_async_on_comm_stream(
                    pool, dev, (output_tensor, input_tensor), lambda _cs: _exec_ibgda()
                )
                self._stats.record_certified("all_gather_into_tensor")
                return work
            _exec_ibgda()
            self._stats.record_certified("all_gather_into_tensor")
            return self._wrap_async(async_op, dev)

        graph_state = get_active_cuda_graph_state()
        if graph_state is not None:
            if _on_comm_stream:
                _forbid_cuda_graph_capture("all_gather_into_tensor[comm_stream]")
            src_c = input_tensor if input_tensor.is_contiguous() else input_tensor.contiguous()
            dst_work = output_tensor if out_contig else torch.empty_like(output_tensor).contiguous()
            self._exec_graph_allgather_ptrs(
                pool, pg, int(src_c.data_ptr()), int(dst_work.data_ptr()), shard_bytes, graph_state
            )
            if not out_contig:
                output_tensor.copy_(dst_work, non_blocking=True)
            self._stats.record_certified("all_gather_into_tensor")
            return self._wrap_async(async_op, dev)

        if "allgather_bytes" not in self._capabilities and "async_allgather_bytes" not in self._capabilities:
            return self._checked_fallback(
                "all_gather_into_tensor", "subcommand_unavailable:allgather_bytes",
                output_tensor, input_tensor, group=group, async_op=async_op,
            )

        def _exec_nvlink(on_cs: bool) -> None:
            if (
                ws * shard_bytes <= 8 * 1024 * 1024
                and out_contig
                and input_tensor.is_contiguous()
                and (int(input_tensor.data_ptr()) % 16 == 0)
            ):
                self._exec_allgather_bytes_ptrs(
                    pool, pg, int(input_tensor.data_ptr()), int(output_tensor.data_ptr()), shard_bytes,
                    on_comm_stream=on_cs,
                )
                return
            src_c = input_tensor.contiguous()
            if on_cs and pool._comm_stream is not None:
                src_c.record_stream(pool._comm_stream)
            src_u8 = src_c.reshape(-1).view(torch.uint8)
            dst_u8 = (
                output_tensor.reshape(-1).view(torch.uint8)
                if out_contig
                else torch.empty((ws * shard_bytes,), dtype=torch.uint8, device=f"cuda:{dev}")
            )
            self._exec_allgather_bytes(pool, pg, src_u8, dst_u8, shard_bytes, on_comm_stream=on_cs)
            if not out_contig:
                output_tensor.copy_(dst_u8.view(output_tensor.dtype).view(output_tensor.shape), non_blocking=True)

        if async_op and not _on_comm_stream:
            work = self._launch_async_on_comm_stream(
                pool, dev, (output_tensor, input_tensor), lambda _cs: _exec_nvlink(True)
            )
            self._stats.record_certified("all_gather_into_tensor")
            return work
        _exec_nvlink(_on_comm_stream)
        self._stats.record_certified("all_gather_into_tensor")
        return self._wrap_async(async_op, dev)

    def all_gather(
        self,
        tensor_list: Sequence[Any],
        tensor: Any,
        group: Any = None,
        async_op: bool = False,
        *,
        _on_comm_stream: bool = False,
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
        if not self._ws_supported(ws, _key):
            return self._checked_fallback("all_gather", "world_size_gt_8", tensor_list, tensor, group=group, async_op=async_op)
        if not tensor.is_cuda or any(not t.is_cuda for t in tensor_list):
            return self._checked_fallback("all_gather", "cpu_tensor", tensor_list, tensor, group=group, async_op=async_op)

        dev = int(tensor.device.index)
        is_varlen = len(out_sizes) == ws and (len(set(out_sizes)) > 1 or out_sizes[0] != shard_bytes)
        if is_varlen:
            _forbid_cuda_graph_capture("all_gather[varlen]")
            if self._is_ibgda_group(_key):
                return self._checked_fallback(
                    "all_gather", "ibgda_unsupported_op:all_gather_varlen",
                    tensor_list, tensor, group=group, async_op=async_op,
                )
            if any(int(t.device.index) != dev for t in tensor_list):
                return self._checked_fallback(
                    "all_gather", "mismatched_cuda_device",
                    tensor_list, tensor, group=group, async_op=async_op,
                )
            pool = self._get_pool_resolved(pg, _rk, ws, _key, dev)
            if isinstance(pool, _IbgdaPool):
                return self._checked_fallback(
                    "all_gather", "ibgda_unsupported_op:all_gather_varlen",
                    tensor_list, tensor, group=group, async_op=async_op,
                )
            if (
                "alltoall_varlen_bytes" not in self._capabilities
                and "alltoall_bytes" not in self._capabilities
                and "async_alltoall_bytes" not in self._capabilities
            ):
                return self._checked_fallback(
                    "all_gather", "subcommand_unavailable:alltoall_varlen_bytes",
                    tensor_list, tensor, group=group, async_op=async_op,
                )

            def _exec_varlen(on_cs: bool) -> None:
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
                    _on_comm_stream=on_cs,
                )
                off = 0
                for out_t, nb in zip(tensor_list, out_sizes):
                    if nb > 0:
                        out_t.copy_(flat_out[off : off + nb].view(out_t.dtype).view(out_t.shape), non_blocking=True)
                    off += nb

            if async_op and not _on_comm_stream:
                work = self._launch_async_on_comm_stream(
                    pool, dev, (tensor, tensor_list), lambda _cs: _exec_varlen(True)
                )
                self._stats.record_certified("all_gather")
                return work
            _exec_varlen(_on_comm_stream)
            self._stats.record_certified("all_gather")
            return self._wrap_async(async_op, dev)

        pool = self._get_pool_resolved(pg, _rk, ws, _key, dev)
        if isinstance(pool, _IbgdaPool):
            _forbid_cuda_graph_capture("all_gather[ibgda]")
        graph_state = get_active_cuda_graph_state()
        if graph_state is not None:
            if _on_comm_stream or not isinstance(pool, _SymmetricStagingPool):
                _forbid_cuda_graph_capture("all_gather[comm_stream]")
            src_c = tensor if tensor.is_contiguous() else tensor.contiguous()
            gathered_u8 = torch.empty((ws * shard_bytes,), dtype=torch.uint8, device=f"cuda:{dev}")
            self._exec_graph_allgather_ptrs(
                pool, pg, int(src_c.data_ptr()), int(gathered_u8.data_ptr()), shard_bytes, graph_state
            )
            for r, out_t in enumerate(tensor_list):
                chunk = gathered_u8[r * shard_bytes : (r + 1) * shard_bytes].view(out_t.dtype).view(out_t.shape)
                out_t.copy_(chunk, non_blocking=True)
            self._stats.record_certified("all_gather")
            return self._wrap_async(async_op, dev)

        if (
            not isinstance(pool, _IbgdaPool)
            and "allgather_bytes" not in self._capabilities
            and "async_allgather_bytes" not in self._capabilities
        ):
            return self._checked_fallback(
                "all_gather", "subcommand_unavailable:allgather_bytes",
                tensor_list, tensor, group=group, async_op=async_op,
            )

        def _exec_eq(on_cs: bool) -> None:
            if isinstance(pool, _IbgdaPool):
                src_u8 = tensor.contiguous().reshape(-1).view(torch.uint8)
                gathered_u8 = torch.empty((ws * shard_bytes,), dtype=torch.uint8, device=f"cuda:{dev}")
                self._exec_ibgda_allgather_bytes(pool, src_u8, gathered_u8, shard_bytes)
                for r, out_t in enumerate(tensor_list):
                    chunk = gathered_u8[r * shard_bytes : (r + 1) * shard_bytes].view(out_t.dtype).view(out_t.shape)
                    out_t.copy_(chunk, non_blocking=True)
                return

            cbank = pool.next_comm_scratch_bank() if on_cs else None
            src_ptr, _src_keepalive = self._aligned16_src_ptr(pool, tensor, comm_bank=cbank)
            max_total = 8 * 1024 * 1024
            if ws * shard_bytes <= max_total:
                stg = self._exec_allgather_bytes_ptrs(
                    pool, pg, src_ptr, 0, shard_bytes, on_comm_stream=on_cs
                )
                cur_s_ptr = int(torch.cuda.current_stream(dev).cuda_stream)
                out_u8_view = None
                for r, out_t in enumerate(tensor_list):
                    if out_t.is_contiguous():
                        _CudaMemcpyHelper.d2d_async(
                            pool.ctx.cuda, int(out_t.data_ptr()), stg.local_ptr + r * shard_bytes, shard_bytes, cur_s_ptr
                        )
                    else:
                        if out_u8_view is None:
                            out_u8_view = self._alloc_u8_view(stg)[: ws * shard_bytes]
                        chunk = out_u8_view[r * shard_bytes : (r + 1) * shard_bytes].view(out_t.dtype).view(out_t.shape)
                        out_t.copy_(chunk, non_blocking=True)
                return

            # Zero-alloc >8 MiB streaming directly into each output tensor!
            chunk_shard = max(16, (max_total // ws) & ~15)
            cur_s_ptr = int(torch.cuda.current_stream(dev).cuda_stream)
            dst_entries: list[tuple[Any, bool, Any, int]] = []
            for out_t in tensor_list:
                is_c = out_t.is_contiguous()
                if is_c:
                    dst_entries.append((out_t, True, None, int(out_t.data_ptr())))
                else:
                    tmp_u8 = torch.empty((shard_bytes,), dtype=torch.uint8, device=f"cuda:{dev}")
                    if on_cs and pool._comm_stream is not None:
                        tmp_u8.record_stream(pool._comm_stream)
                    dst_entries.append((out_t, False, tmp_u8, int(tmp_u8.data_ptr())))
            off = 0
            while off < shard_bytes:
                sz = min(chunk_shard, shard_bytes - off)
                stg = self._exec_allgather_bytes_ptrs(
                    pool, pg, src_ptr + off, 0, sz, on_comm_stream=on_cs
                )
                for r, (_, _, _, dst_base) in enumerate(dst_entries):
                    _CudaMemcpyHelper.d2d_async(
                        pool.ctx.cuda, dst_base + off, stg.local_ptr + r * sz, sz, cur_s_ptr
                    )
                off += sz
            for out_t, is_c, tmp_u8, _ in dst_entries:
                if not is_c and tmp_u8 is not None:
                    out_t.copy_(tmp_u8.view(out_t.dtype).view(out_t.shape), non_blocking=True)

        if async_op and not _on_comm_stream:
            work = self._launch_async_on_comm_stream(
                pool, dev, (tensor, tensor_list), lambda _cs: _exec_eq(True)
            )
            self._stats.record_certified("all_gather")
            return work
        _exec_eq(_on_comm_stream)
        self._stats.record_certified("all_gather")
        return self._wrap_async(async_op, dev)

    def reduce_scatter_tensor(
        self,
        output: Any,
        input: Any,
        op: Any = None,
        group: Any = None,
        async_op: bool = False,
        *,
        _record_stats: bool = True,
        _on_comm_stream: bool = False,
    ) -> Any:
        _forbid_cuda_graph_capture("reduce_scatter_tensor")
        pg, rk, ws, _key = self._resolve_group(group)
        out_elems = int(output.numel())
        if ws == 1:
            if out_elems > 0:
                output.copy_(input.reshape(output.shape), non_blocking=True)
            if _record_stats:
                self._stats.record_noop("reduce_scatter_tensor")
            return self._wrap_async(async_op, output.device.index if output.is_cuda else 0)
        if out_elems == 0 or int(input.numel()) == 0:
            if _record_stats:
                self._stats.record_noop("reduce_scatter_tensor")
            return self._wrap_async(async_op, output.device.index if output.is_cuda else 0)
        ibgda_rs_ok = "emit-ibgda-reducescatter" in self._capabilities
        if self._is_ibgda_group(_key) and not ibgda_rs_ok:
            return self._checked_fallback(
                "reduce_scatter_tensor", "ibgda_unsupported_op:reduce_scatter_tensor",
                output, input, op=op, group=group, async_op=async_op,
            )
        if not self._ws_supported(ws, _key):
            return self._checked_fallback(
                "reduce_scatter_tensor", "world_size_gt_8",
                output, input, op=op, group=group, async_op=async_op,
            )
        if not (output.is_cuda and input.is_cuda):
            return self._checked_fallback(
                "reduce_scatter_tensor", "cpu_tensor",
                output, input, op=op, group=group, async_op=async_op,
            )

        total_elems = int(input.numel())
        if total_elems % ws != 0 or out_elems != total_elems // ws:
            return self._checked_fallback(
                "reduce_scatter_tensor", "uneven_reducescatter_numel",
                output, input, op=op, group=group, async_op=async_op,
            )

        op_str = _reduce_op_name(op)
        dt_str = self._typed_dtype_name_for_backend(input.dtype)
        if op_str is None:
            return self._checked_fallback(
                "reduce_scatter_tensor", f"unsupported_reduce_op:{op}",
                output, input, op=op, group=group, async_op=async_op,
            )
        if dt_str is None or output.dtype != input.dtype:
            return self._checked_fallback(
                "reduce_scatter_tensor", f"unsupported_dtype:{input.dtype}",
                output, input, op=op, group=group, async_op=async_op,
            )
        if dt_str == "f16" and op_str == "sum":
            max_abs = self.fp16_max_abs_sum
            if not (0 < max_abs and (2048 * max_abs < (2048 - (ws - 1)) * 65504 - 1)):
                return self._checked_fallback(
                    "reduce_scatter_tensor", f"fp16_sum_overflow_bound:{max_abs}",
                    output, input, op=op, group=group, async_op=async_op,
                )

        dev = int(output.device.index)
        pool = self._get_pool_resolved(pg, rk, ws, _key, dev)
        if isinstance(pool, _IbgdaPool):
            if not ibgda_rs_ok:
                return self._checked_fallback(
                    "reduce_scatter_tensor", "ibgda_unsupported_op:reduce_scatter_tensor",
                    output, input, op=op, group=group, async_op=async_op,
                )
            if async_op and not _on_comm_stream:
                work = self._launch_async_on_comm_stream(
                    pool, dev, (output, input), lambda _cs: self._exec_ibgda_reducescatter(pool, output, input, dt_str, op_str)
                )
                if _record_stats:
                    self._stats.record_certified("reduce_scatter_tensor")
                return work
            self._exec_ibgda_reducescatter(pool, output, input, dt_str, op_str)
            if _record_stats:
                self._stats.record_certified("reduce_scatter_tensor")
            return self._wrap_async(async_op, dev)
        if "reducescatter_typed" not in self._capabilities:
            return self._checked_fallback(
                "reduce_scatter_tensor", f"subcommand_unavailable:reducescatter_typed({dt_str},{op_str})",
                output, input, op=op, group=group, async_op=async_op,
            )

        def _exec_rs(on_cs: bool) -> None:
            elem_size = int(input.element_size())
            align_elems = max(1, 16 // elem_size)
            raw_chunk_out = max(1, ((8 * 1024 * 1024) // elem_size) // ws)
            max_chunk_out = (
                max(1, (raw_chunk_out // align_elems) * align_elems)
                if raw_chunk_out >= align_elems
                else raw_chunk_out
            )
            max_chunk_total = max_chunk_out * ws
            if total_elems > max_chunk_total:
                # Zero-alloc streaming using pooled scratch buffer for strided rank slices
                chunk_per_rank = max_chunk_out
                in_c = input if input.is_contiguous() else input.contiguous()
                if on_cs and getattr(pool, "_comm_stream", None) is not None and in_c is not input:
                    in_c.record_stream(pool._comm_stream)
                out_contig = output.is_contiguous()
                out_work = (
                    output
                    if out_contig
                    else torch.empty((out_elems,), dtype=output.dtype, device=f"cuda:{dev}")
                )
                in_base = int(in_c.data_ptr())
                out_base = int(out_work.data_ptr())
                pool_ctx = getattr(pool, "ctx", None)
                cur_s_ptr = (
                    int(torch.cuda.current_stream(dev).cuda_stream)
                    if (pool_ctx is not None and torch is not None and torch.cuda.is_available())
                    else 0
                )
                cbank = pool.next_comm_scratch_bank() if on_cs else None
                scratch_in_bytes = max(ws * chunk_per_rank * elem_size, 16)
                scratch_in = (
                    pool.get_comm_scratch_u8(scratch_in_bytes, cbank)
                    if on_cs
                    else pool.get_local_scratch_u8(scratch_in_bytes)
                )
                scratch_in_ptr = int(scratch_in.data_ptr())
                off = 0
                while off < out_elems:
                    sz = min(chunk_per_rank, out_elems - off)
                    sz_bytes = sz * elem_size
                    sub_total = ws * sz
                    if pool_ctx is not None:
                        for r in range(ws):
                            src_r_ptr = in_base + (r * out_elems + off) * elem_size
                            _CudaMemcpyHelper.d2d_async(
                                pool_ctx.cuda, scratch_in_ptr + r * sz_bytes, src_r_ptr, sz_bytes, cur_s_ptr
                            )
                    c_blocks, c_threads = (1, 256) if on_cs else _choose_grid(sub_total * elem_size, ws)
                    art_c, loaded_c, nch_c, rep_c = self._get_hot_kernel(
                        (dev, "reducescatter_typed", ws, sub_total, c_blocks, c_threads, dt_str, op_str, self.fp16_max_abs_sum),
                        lambda _st=sub_total, _cb=c_blocks, _ct=c_threads: [
                            "compile", "reducescatter_typed", str(ws), str(_st),
                            str(_cb), str(_ct), dt_str, op_str, str(self.fp16_max_abs_sum),
                        ],
                        group=pg, pool=pool, default_max_ep=2,
                    )
                    pair_c, bidx_c = pool.get_stg_bank_pair(max((sub_total + ws) * elem_size, 16))
                    stg_c = pair_c.stg_allocs[bidx_c]
                    sig_c, ep_mgr_c, ep_base_c = pool.acquire_signal_epoch(
                        num_channels=nch_c, required_max_ep=rep_c,
                    )
                    self._fast_launch_6(
                        pool, art_c, loaded_c, scratch_in_ptr, out_base + off * elem_size,
                        stg_c.peer_table_ptr, sig_c.peer_table_ptr, pool.rank, ep_base_c, ep_mgr_c,
                        bank_idx=bidx_c,
                    )
                    off += sz
                if not out_contig:
                    output.copy_(out_work.view(output.shape), non_blocking=True)
                return

            elem_size = int(input.element_size())
            total_bytes = total_elems * elem_size
            out_bytes = out_elems * elem_size
            blocks, threads = (1, 256) if on_cs else _choose_grid(total_bytes, ws)
            art, loaded, num_ch, req_ep = self._get_hot_kernel(
                (dev, "reducescatter_typed", ws, total_elems, blocks, threads, dt_str, op_str, self.fp16_max_abs_sum),
                lambda: [
                    "compile", "reducescatter_typed", str(ws), str(total_elems),
                    str(blocks), str(threads), dt_str, op_str, str(self.fp16_max_abs_sum),
                ],
                group=pg,
                pool=pool,
                default_max_ep=2,
            )
            pair, bidx = pool.get_stg_bank_pair(max((total_elems + ws) * elem_size, 16))
            stg = pair.stg_allocs[bidx]
            sig_alloc, ep_mgr, ep_base = pool.acquire_signal_epoch(
                num_channels=num_ch,
                required_max_ep=req_ep,
            )
            in_t = input if input.is_contiguous() else input.contiguous()
            if on_cs and pool._comm_stream is not None and in_t is not input:
                in_t.record_stream(pool._comm_stream)
            in_ptr = int(in_t.data_ptr())
            out_contig = output.is_contiguous()
            out_start = int(output.data_ptr())
            no_alias = (out_start + out_bytes <= in_ptr) or (in_ptr + total_bytes <= out_start)
            if out_contig and no_alias:
                self._fast_launch_6(
                    pool, art, loaded, in_ptr, out_start, stg.peer_table_ptr,
                    sig_alloc.peer_table_ptr, pool.rank, ep_base, ep_mgr, bank_idx=bidx,
                )
            else:
                scratch_out = (
                    pool.get_comm_scratch_u8(max(out_bytes, 16), bidx)
                    if on_cs
                    else pool.get_local_scratch_u8(max(out_bytes, 16))
                )
                scratch_ptr = int(scratch_out.data_ptr())
                self._fast_launch_6(
                    pool, art, loaded, in_ptr, scratch_ptr, stg.peer_table_ptr,
                    sig_alloc.peer_table_ptr, pool.rank, ep_base, ep_mgr,
                    copy_dst=out_start if out_contig else 0,
                    copy_src=scratch_ptr if out_contig else 0,
                    copy_bytes=out_bytes if out_contig else 0,
                    bank_idx=bidx,
                )
                if not out_contig:
                    output.copy_(
                        scratch_out[:out_bytes].view(output.dtype).view(output.shape),
                        non_blocking=True,
                    )

        if async_op and not _on_comm_stream:
            work = self._launch_async_on_comm_stream(pool, dev, (output, input), lambda _cs: _exec_rs(True))
            if _record_stats:
                self._stats.record_certified("reduce_scatter_tensor")
            return work
        _exec_rs(_on_comm_stream)
        if _record_stats:
            self._stats.record_certified("reduce_scatter_tensor")
        return self._wrap_async(async_op, dev)

    def reduce_scatter(
        self,
        output: Any,
        input_list: Sequence[Any],
        op: Any = None,
        group: Any = None,
        async_op: bool = False,
    ) -> Any:
        _forbid_cuda_graph_capture("reduce_scatter")
        pg, _rk, ws, _key = self._resolve_group(group)
        if ws == 1:
            if len(input_list) > 0 and int(output.numel()) > 0:
                output.copy_(input_list[0].reshape(output.shape), non_blocking=True)
            self._stats.record_noop("reduce_scatter")
            return self._wrap_async(async_op, output.device.index if output.is_cuda else 0)
        if int(output.numel()) == 0:
            self._stats.record_noop("reduce_scatter")
            return self._wrap_async(async_op, output.device.index if output.is_cuda else 0)
        ibgda_rs_ok = "emit-ibgda-reducescatter" in self._capabilities
        if self._is_ibgda_group(_key) and not ibgda_rs_ok:
            return self._checked_fallback(
                "reduce_scatter", "ibgda_unsupported_op:reduce_scatter",
                output, input_list, op=op, group=group, async_op=async_op,
            )
        if not self._ws_supported(ws, _key):
            return self._checked_fallback(
                "reduce_scatter", "world_size_gt_8",
                output, input_list, op=op, group=group, async_op=async_op,
            )
        if not (output.is_cuda and all(t.is_cuda for t in input_list)):
            return self._checked_fallback(
                "reduce_scatter", "cpu_tensor",
                output, input_list, op=op, group=group, async_op=async_op,
            )
        out_elems = int(output.numel())
        total_elems = sum(int(t.numel()) for t in input_list)
        if total_elems % ws != 0 or out_elems != total_elems // ws:
            return self._checked_fallback(
                "reduce_scatter", "uneven_reducescatter_numel",
                output, input_list, op=op, group=group, async_op=async_op,
            )
        op_str = _reduce_op_name(op)
        if op_str is None:
            return self._checked_fallback(
                "reduce_scatter", f"unsupported_reduce_op:{op}",
                output, input_list, op=op, group=group, async_op=async_op,
            )
        dt_str = self._typed_dtype_name_for_backend(output.dtype)
        if dt_str is None or any(t.dtype != output.dtype for t in input_list):
            return self._checked_fallback(
                "reduce_scatter", f"unsupported_dtype:{output.dtype}",
                output, input_list, op=op, group=group, async_op=async_op,
            )
        if dt_str == "f16" and op_str == "sum":
            max_abs = self.fp16_max_abs_sum
            if not (0 < max_abs and (2048 * max_abs < (2048 - (ws - 1)) * 65504 - 1)):
                return self._checked_fallback(
                    "reduce_scatter", f"fp16_sum_overflow_bound:{max_abs}",
                    output, input_list, op=op, group=group, async_op=async_op,
                )
        dev = int(output.device.index)
        pool = self._get_pool_resolved(pg, _rk, ws, _key, dev)
        if isinstance(pool, _IbgdaPool):
            if not ibgda_rs_ok:
                return self._checked_fallback(
                    "reduce_scatter", "ibgda_unsupported_op:reduce_scatter",
                    output, input_list, op=op, group=group, async_op=async_op,
                )
            if async_op:
                def _exec_ibgda_rs_list(_cs: Any) -> None:
                    stacked = torch.cat([t.contiguous().reshape(-1) for t in input_list], dim=0)
                    self._exec_ibgda_reducescatter(pool, output, stacked, dt_str, op_str)
                work = self._launch_async_on_comm_stream(pool, dev, (output, input_list), _exec_ibgda_rs_list)
                self._stats.record_certified("reduce_scatter")
                return work
            stacked = torch.cat([t.contiguous().reshape(-1) for t in input_list], dim=0)
            self._exec_ibgda_reducescatter(pool, output, stacked, dt_str, op_str)
            self._stats.record_certified("reduce_scatter")
            return self._wrap_async(async_op, dev)
        if "reducescatter_typed" not in self._capabilities:
            return self._checked_fallback(
                "reduce_scatter", f"subcommand_unavailable:reducescatter_typed({dt_str},{op_str})",
                output, input_list, op=op, group=group, async_op=async_op,
            )
        if async_op:
            def _exec_rs_list(_cs: Any) -> None:
                stacked = torch.cat([t.contiguous().reshape(-1) for t in input_list], dim=0)
                self.reduce_scatter_tensor(
                    output, stacked, op=op, group=group,
                    async_op=False, _record_stats=False, _on_comm_stream=True,
                )
            work = self._launch_async_on_comm_stream(pool, dev, (output, input_list), _exec_rs_list)
            self._stats.record_certified("reduce_scatter_tensor")
            return work
        stacked = torch.cat([t.contiguous().reshape(-1) for t in input_list], dim=0)
        return self.reduce_scatter_tensor(output, stacked, op=op, group=group, async_op=False)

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
        _allow_varlen_fastpath: bool = True,
        _on_comm_stream: bool = False,
    ) -> Any:
        _forbid_cuda_graph_capture("all_to_all_single")
        pg, rk, ws, _key = self._resolve_group(group)
        if ws == 1:
            if int(output.numel()) > 0 and int(input.numel()) > 0:
                output.copy_(input.reshape(output.shape), non_blocking=True)
            if _record_stats:
                self._stats.record_noop("all_to_all_single")
            return self._wrap_async(async_op, output.device.index if output.is_cuda else 0)
        if not self._ws_supported(ws, _key):
            return self._checked_fallback(
                "all_to_all_single", "world_size_gt_8",
                output, input,
                output_split_sizes=output_split_sizes,
                input_split_sizes=input_split_sizes,
                group=group, async_op=async_op,
            )
        if not (output.is_cuda and input.is_cuda):
            return self._checked_fallback(
                "all_to_all_single", "cpu_tensor",
                output, input,
                output_split_sizes=output_split_sizes,
                input_split_sizes=input_split_sizes,
                group=group, async_op=async_op,
            )

        dev = int(output.device.index)
        elem_size = int(input.element_size())
        row_elems = int(input.numel() // input.shape[0]) if input.dim() > 0 and input.shape[0] > 0 else 1
        if input.dim() > 1 and input.shape[0] == 0:
            row_elems = 1
            for d in input.shape[1:]:
                row_elems *= int(d)
        row_bytes = row_elems * elem_size

        has_in_splits = input_split_sizes is not None and len(input_split_sizes) > 0
        has_out_splits = output_split_sizes is not None and len(output_split_sizes) > 0

        if not has_in_splits:
            in_rows = int(input.shape[0]) if input.dim() > 0 else 0
            in_splits = [in_rows // ws] * ws
        elif isinstance(input_split_sizes, torch.Tensor):
            in_splits = [int(x) for x in input_split_sizes.tolist()]
        else:
            in_splits = [int(x) for x in input_split_sizes]

        if not has_out_splits:
            out_rows = int(output.shape[0]) if output.dim() > 0 else 0
            out_splits = [out_rows // ws] * ws
        elif isinstance(output_split_sizes, torch.Tensor):
            out_splits = [int(x) for x in output_split_sizes.tolist()]
        else:
            out_splits = [int(x) for x in output_split_sizes]

        in_bytes_list = [s * row_bytes for s in in_splits]
        out_bytes_list = [s * row_bytes for s in out_splits]
        total_in_bytes = sum(in_bytes_list)
        total_out_bytes = sum(out_bytes_list)

        if not has_in_splits and not has_out_splits and total_in_bytes == 0 and total_out_bytes == 0:
            if _record_stats:
                self._stats.record_noop("all_to_all_single")
            return self._wrap_async(async_op, dev)

        pool = self._get_pool_resolved(pg, rk, ws, _key, dev)
        if isinstance(pool, _IbgdaPool):
            if has_in_splits or has_out_splits:
                return self._checked_fallback(
                    "all_to_all_single", "ibgda_unsupported_op:all_to_all_single_varlen",
                    output, input,
                    output_split_sizes=output_split_sizes,
                    input_split_sizes=input_split_sizes,
                    group=group, async_op=async_op,
                )
            slice_bytes = in_bytes_list[0]
            out_contig = output.is_contiguous()

            def _exec_ibgda() -> None:
                if ws * slice_bytes <= pool.max_stg_bytes and out_contig and input.is_contiguous():
                    self._exec_ibgda_alltoall_ptrs(
                        pool, int(input.data_ptr()), int(output.data_ptr()), slice_bytes
                    )
                else:
                    src_u8 = input.contiguous().reshape(-1).view(torch.uint8)
                    dst_u8 = (
                        output.reshape(-1).view(torch.uint8)
                        if out_contig
                        else torch.empty((ws * slice_bytes,), dtype=torch.uint8, device=f"cuda:{dev}")
                    )
                    self._exec_ibgda_alltoall_bytes(pool, src_u8, dst_u8, slice_bytes)
                    if not out_contig:
                        output.copy_(dst_u8.view(output.dtype).view(output.shape), non_blocking=True)

            if async_op and not _on_comm_stream:
                work = self._launch_async_on_comm_stream(pool, dev, (output, input), lambda _cs: _exec_ibgda())
                if _record_stats:
                    self._stats.record_certified("all_to_all_single")
                return work
            _exec_ibgda()
            if _record_stats:
                self._stats.record_certified("all_to_all_single")
            return self._wrap_async(async_op, dev)

        can_varlen = (
            _allow_varlen_fastpath
            and (has_in_splits or has_out_splits)
            and "alltoall_varlen_bytes" in self._capabilities
        )
        if (
            not can_varlen
            and "alltoall_bytes" not in self._capabilities
            and "async_alltoall_bytes" not in self._capabilities
        ):
            return self._checked_fallback(
                "all_to_all_single", "subcommand_unavailable:alltoall_bytes",
                output, input,
                output_split_sizes=output_split_sizes,
                input_split_sizes=input_split_sizes,
                group=group, async_op=async_op,
            )

        fits_local = total_in_bytes <= pool.a2a_cap_bytes and total_out_bytes <= pool.a2a_cap_bytes

        def _exec_nvlink(on_cs: bool, prechecked_all_fit: bool | None = None) -> None:
            if can_varlen:
                all_fit = (
                    prechecked_all_fit
                    if prechecked_all_fit is not None
                    else self._all_ranks_fit_varlen_cap(pool, pg, fits_local)
                )
                if all_fit:
                    stg, meta, send_counts_dev = pool.get_varlen_banks()
                    bidx = (pool._varlen_bank_seq - 1) & 1
                    if total_in_bytes == 0:
                        _src_keepalive = (
                            pool.get_comm_scratch_u8(16, bidx)
                            if on_cs
                            else pool.get_local_scratch_u8(16)
                        )
                        src_ptr = int(_src_keepalive.data_ptr())
                    else:
                        src_ptr, _src_keepalive = self._aligned16_src_ptr(
                            pool, input, comm_bank=bidx if on_cs else None
                        )
                    out_contig = output.is_contiguous()
                    if out_contig and total_out_bytes > 0:
                        self._exec_alltoall_varlen_bytes(
                            pool, pg, src_ptr, in_bytes_list,
                            copy_dst=int(output.data_ptr()), copy_bytes=total_out_bytes,
                            on_comm_stream=on_cs,
                            preacquired=(stg, meta, send_counts_dev, bidx),
                        )
                    else:
                        self._exec_alltoall_varlen_bytes(
                            pool, pg, src_ptr, in_bytes_list,
                            on_comm_stream=on_cs,
                            preacquired=(stg, meta, send_counts_dev, bidx),
                        )
                        if total_out_bytes > 0:
                            output.copy_(
                                self._alloc_u8_view(stg)[:total_out_bytes].view(output.dtype).view(output.shape),
                                non_blocking=True,
                            )
                    return

            if not has_in_splits and not has_out_splits:
                chunk_b = in_bytes_list[0]
                max_bytes = max(total_in_bytes, total_out_bytes, 16)
                if (
                    (on_cs or "alltoall_bytes" not in self._capabilities)
                    and "async_alltoall_bytes" in self._capabilities
                    and total_in_bytes == total_out_bytes
                    and max_bytes <= pool.a2a_cap_bytes
                ):
                    cbank = pool.next_comm_scratch_bank() if on_cs else None
                    src_ptr, _src_keep = self._aligned16_src_ptr(pool, input, comm_bank=cbank)
                    out_contig = output.is_contiguous()
                    out_ptr = int(output.data_ptr()) if out_contig else 0
                    no_alias = (
                        out_contig
                        and _ranges_disjoint(out_ptr, total_out_bytes, src_ptr, total_in_bytes)
                    )
                    stg = self._exec_async_alltoall_equal_bytes(
                        pool, pg, src_ptr, out_ptr if no_alias else 0, chunk_b, on_comm_stream=on_cs
                    )
                    if not no_alias and total_out_bytes > 0:
                        out_view = self._alloc_u8_view(stg)[:total_out_bytes]
                        output.copy_(out_view.view(output.dtype).view(output.shape), non_blocking=True)
                    return

                cached_meta = pool._eq_a2a_meta_cache.get(chunk_b)
                if cached_meta is None:
                    in_cnt_t = torch.tensor(in_bytes_list, dtype=torch.int32, device=f"cuda:{dev}")
                    in_off_t = torch.tensor([p * chunk_b for p in range(ws)], dtype=torch.int32, device=f"cuda:{dev}")
                    dst_off_t = torch.full((ws,), rk * chunk_b, dtype=torch.int32, device=f"cuda:{dev}")
                    cached_meta = (in_cnt_t, in_off_t, dst_off_t)
                    pool._eq_a2a_meta_cache[chunk_b] = cached_meta
                else:
                    in_cnt_t, in_off_t, dst_off_t = cached_meta
                if (
                    max_bytes <= pool.a2a_cap_bytes
                    and output.is_contiguous()
                    and input.is_contiguous()
                    and (int(input.data_ptr()) % 16 == 0)
                ):
                    subcmd, blocks, threads = self._select_comm_kernel_grid(
                        "alltoall_bytes",
                        None,
                        max(max_bytes, 4096),
                        ws,
                        on_comm_stream=on_cs,
                    )
                    bucket = _next_bucket_bytes(max(max_bytes, 16), min_bucket=4096)
                    art, loaded, num_ch, req_ep = self._get_hot_kernel(
                        (dev, subcmd, ws, blocks, threads),
                        lambda: ["compile", subcmd, str(ws), "16", str(blocks), str(threads)],
                        group=pg,
                        pool=pool,
                        default_max_ep=2,
                    )
                    pair, bidx = pool.get_stg_bank_pair(bucket)
                    stg = pair.stg_allocs[bidx]
                    sig_alloc, ep_mgr, ep_base = pool.acquire_signal_epoch(
                        num_channels=num_ch,
                        required_max_ep=req_ep,
                    )
                    self._fast_launch_8_a2a(
                        pool, art, loaded,
                        int(input.data_ptr()),
                        stg.peer_table_ptr,
                        int(in_off_t.data_ptr()),
                        int(dst_off_t.data_ptr()),
                        int(in_cnt_t.data_ptr()),
                        sig_alloc.peer_table_ptr,
                        pool.rank, ep_base, ep_mgr,
                        copy_dst=int(output.data_ptr()) if total_out_bytes > 0 else 0,
                        copy_src=stg.local_ptr if total_out_bytes > 0 else 0,
                        copy_bytes=total_out_bytes,
                        bank_idx=bidx,
                    )
                    return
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
                    pool, pg, in_cnt_t.view(torch.uint8), mat_u8, ws * 4, on_comm_stream=on_cs
                )
                mat = mat_u8.view(torch.int32).view(ws, ws)
                if rk == 0:
                    dst_off_t = torch.zeros((ws,), dtype=torch.int32, device=f"cuda:{dev}")
                else:
                    dst_off_t = mat[:rk, :].sum(dim=0, dtype=torch.int32).contiguous()
                max_recv_all = int(mat.sum(dim=0).max().item())
                max_bytes = max(max_recv_all, total_out_bytes, 16)

            src_c = input if input.is_contiguous() else input.contiguous()
            if on_cs and pool._comm_stream is not None and src_c is not input:
                src_c.record_stream(pool._comm_stream)
            src_u8 = (
                src_c.reshape(-1).view(torch.uint8)
                if src_c.numel() > 0
                else (pool.get_comm_scratch_u8(16, 0) if on_cs else pool.get_local_scratch_u8(16))
            )
            out_contig = output.is_contiguous()
            if out_contig and output.numel() > 0:
                dst_u8 = output.reshape(-1).view(torch.uint8)
            elif total_out_bytes > 0:
                dst_u8 = torch.empty((total_out_bytes,), dtype=torch.uint8, device=f"cuda:{dev}")
            else:
                dst_u8 = torch.empty((0,), dtype=torch.uint8, device=f"cuda:{dev}")

            self._exec_alltoall_bytes(
                pool, pg, src_u8, dst_u8, in_off_t, dst_off_t, in_cnt_t, max_bytes,
                on_comm_stream=on_cs,
            )
            if not out_contig and total_out_bytes > 0:
                output.copy_(dst_u8.view(output.dtype).view(output.shape), non_blocking=True)

        if async_op and not _on_comm_stream:
            # Zero-stall W=2 async all_to_all_single when both split lists are locally known
            # (e.g. #77_magi1_cso_async_attention): by W=2 matching,
            # max(in_bytes_list[1-rk], out_bytes_list[1-rk]) is mathematically rank-symmetric,
            # eliminating _all_ranks_fit_varlen_cap allreduce + .item() CPU stall and halving NVLink payload!
            if (
                ws == 2
                and has_in_splits
                and has_out_splits
                and len(in_bytes_list) == 2
                and len(out_bytes_list) == 2
                and in_bytes_list[rk] == out_bytes_list[rk]
                and "async_p2p_exchange_bytes" in self._capabilities
            ):
                peer = 1 - rk
                self_b = in_bytes_list[rk]
                rem_send_b = in_bytes_list[peer]
                rem_recv_b = out_bytes_list[peer]
                max_remote = max(rem_send_b, rem_recv_b)
                if max_remote <= pool.a2a_cap_bytes:
                    self_in_off = 0 if rk == 0 else in_bytes_list[0]
                    rem_in_off = in_bytes_list[0] if rk == 0 else 0
                    self_out_off = 0 if rk == 0 else out_bytes_list[0]
                    rem_out_off = out_bytes_list[0] if rk == 0 else 0

                    def _exec_ws2_async_a2a(comm_stream: Any) -> None:
                        cur_s_ptr = int(torch.cuda.current_stream(dev).cuda_stream)
                        in_c = input if input.is_contiguous() else input.contiguous()
                        if comm_stream is not None and in_c is not input:
                            in_c.record_stream(comm_stream)
                        out_contig = output.is_contiguous()
                        if out_contig:
                            out_buf = None
                            out_base = int(output.data_ptr()) if total_out_bytes > 0 else 0
                        else:
                            out_buf = torch.empty((total_out_bytes,), dtype=torch.uint8, device=f"cuda:{dev}")
                            if comm_stream is not None:
                                out_buf.record_stream(comm_stream)
                            out_base = int(out_buf.data_ptr()) if total_out_bytes > 0 else 0
                        in_base = int(in_c.data_ptr()) if total_in_bytes > 0 else 0

                        self_in_ptr = in_base + self_in_off
                        rem_in_ptr = in_base + rem_in_off
                        self_out_ptr = out_base + self_out_off
                        rem_out_ptr = out_base + rem_out_off

                        cbank = pool.next_comm_scratch_bank()
                        # Guard 1: stage rem_in if unaligned or overlapping with self_out
                        need_stage_rem = (
                            rem_send_b > 0
                            and (
                                (rem_in_ptr % 16 != 0)
                                or (self_b > 0 and not _ranges_disjoint(self_out_ptr, self_b, rem_in_ptr, rem_send_b))
                            )
                        )
                        if need_stage_rem:
                            staged_rem = pool.get_comm_scratch_u8(max(rem_send_b, 16), cbank)
                            _CudaMemcpyHelper.d2d_async(
                                pool.ctx.cuda, int(staged_rem.data_ptr()), rem_in_ptr, rem_send_b, cur_s_ptr
                            )
                            send_ptr = int(staged_rem.data_ptr())
                        elif rem_send_b == 0:
                            staged_rem = pool.get_comm_scratch_u8(16, cbank)
                            send_ptr = int(staged_rem.data_ptr())
                        else:
                            send_ptr = rem_in_ptr

                        if self_b > 0 and self_out_ptr != self_in_ptr:
                            if _ranges_disjoint(self_out_ptr, self_b, self_in_ptr, self_b):
                                _CudaMemcpyHelper.d2d_async(
                                    pool.ctx.cuda, self_out_ptr, self_in_ptr, self_b, cur_s_ptr
                                )
                            else:
                                tmp_self = torch.empty((self_b,), dtype=torch.uint8, device=f"cuda:{dev}")
                                if comm_stream is not None:
                                    tmp_self.record_stream(comm_stream)
                                _CudaMemcpyHelper.d2d_async(
                                    pool.ctx.cuda, int(tmp_self.data_ptr()), self_in_ptr, self_b, cur_s_ptr
                                )
                                _CudaMemcpyHelper.d2d_async(
                                    pool.ctx.cuda, self_out_ptr, int(tmp_self.data_ptr()), self_b, cur_s_ptr
                                )

                        if max_remote > 0:
                            bucket = _next_bucket_bytes(max(max_remote, 16), min_bucket=4096)
                            blocks = min(8, max(1, (int(bucket) + 65535) // 65536))
                            threads = 256
                            art, loaded, num_ch, req_ep = self._get_hot_kernel(
                                (dev, "async_p2p_exchange_bytes", 2, blocks, threads),
                                lambda: ["compile", "async_p2p_exchange_bytes", "2", "16", str(blocks), str(threads)],
                                group=pg,
                                pool=pool,
                                default_max_ep=2,
                            )
                            pair, bidx = pool.get_stg_bank_pair(bucket)
                            stg = pair.stg_allocs[bidx]
                            sig_alloc, ep_mgr, ep_base = pool.acquire_signal_epoch(
                                num_channels=num_ch,
                                required_max_ep=req_ep,
                            )
                            # Guard 2: rem_in vs rem_out aliasing check before non-coop multi-CTA launch
                            direct_recv = (
                                rem_recv_b > 0
                                and _ranges_disjoint(send_ptr, rem_send_b, rem_out_ptr, rem_recv_b)
                            )
                            recv_ptr = rem_out_ptr if direct_recv else stg.local_ptr
                            self._fast_launch_generic(
                                pool, art, loaded,
                                [
                                    ("pointer", send_ptr),
                                    ("pointer", stg.peer_table_ptr),
                                    ("pointer", sig_alloc.peer_table_ptr),
                                    ("pointer", recv_ptr),
                                    ("i32", pool.rank),
                                    ("i32", peer if rem_send_b > 0 else pool.rank),
                                    ("i32", peer if rem_recv_b > 0 else pool.rank),
                                    ("i64", int(rem_send_b)),
                                    ("i64", int(rem_recv_b)),
                                    ("i32", ep_base),
                                ],
                                ep_mgr,
                                copy_dst=rem_out_ptr if (rem_recv_b > 0 and not direct_recv) else 0,
                                copy_src=stg.local_ptr if (rem_recv_b > 0 and not direct_recv) else 0,
                                copy_bytes=rem_recv_b if (rem_recv_b > 0 and not direct_recv) else 0,
                                bank_idx=bidx,
                            )

                        if not out_contig and total_out_bytes > 0 and out_buf is not None:
                            output.copy_(out_buf[:total_out_bytes].view(output.dtype).view(output.shape), non_blocking=True)

                    work = self._launch_async_on_comm_stream(pool, dev, (output, input), _exec_ws2_async_a2a)
                    if _record_stats:
                        self._stats.record_certified("all_to_all_single")
                    return work

            # Resolve varlen cap consensus on comm_stream BEFORE wait_event(ready_ev)
            # so fit_t.item() never blocks on caller_stream compute!
            if can_varlen and "alltoall_bytes" not in self._capabilities:
                all_fit_pre = self._all_ranks_fit_varlen_cap(pool, pg, fits_local)
                if not all_fit_pre:
                    return self._checked_fallback(
                        "all_to_all_single", "subcommand_unavailable:alltoall_bytes",
                        output, input,
                        output_split_sizes=output_split_sizes,
                        input_split_sizes=input_split_sizes,
                        group=group, async_op=async_op,
                    )
            else:
                all_fit_pre = None

            if can_varlen and all_fit_pre is None and torch is not None and torch.cuda.is_available():
                caller_stream = torch.cuda.current_stream(dev)
                comm_stream = pool.comm_stream
                if comm_stream is not None and int(comm_stream.cuda_stream) != int(caller_stream.cuda_stream):
                    ready_ev = torch.cuda.Event()
                    ready_ev.record(caller_stream)
                    with torch.cuda.stream(comm_stream):
                        all_fit_cs = self._all_ranks_fit_varlen_cap(pool, pg, fits_local)
                        comm_stream.wait_event(ready_ev)
                        self._record_tensors_on_stream(comm_stream, output, input)
                        _exec_nvlink(True, prechecked_all_fit=all_fit_cs)
                        done_ev = torch.cuda.Event()
                        done_ev.record(comm_stream)
                    if _record_stats:
                        self._stats.record_certified("all_to_all_single")
                    return _KCertWork(event=done_ev, device_id=dev)

            work = self._launch_async_on_comm_stream(
                pool, dev, (output, input), lambda _cs: _exec_nvlink(True, prechecked_all_fit=all_fit_pre)
            )
            if _record_stats:
                self._stats.record_certified("all_to_all_single")
            return work

        # Zero-stall W=2 sync all_to_all_single when both split lists are locally known
        # and remote payload >= 4 KiB (e.g. #27_moe_all2all_primitive):
        # max(in_bytes_list[1-rk], out_bytes_list[1-rk]) is mathematically rank-symmetric,
        # eliminating _all_ranks_fit_varlen_cap allreduce + .item() CPU stall and halving NVLink payload!
        if (
            ws == 2
            and not async_op
            and not _on_comm_stream
            and has_in_splits
            and has_out_splits
            and len(in_bytes_list) == 2
            and len(out_bytes_list) == 2
            and in_bytes_list[rk] == out_bytes_list[rk]
            and "p2p_exchange_bytes" in self._capabilities
        ):
            peer = 1 - rk
            self_b = in_bytes_list[rk]
            rem_send_b = in_bytes_list[peer]
            rem_recv_b = out_bytes_list[peer]
            max_remote = max(rem_send_b, rem_recv_b)
            if 4096 <= max_remote <= pool.a2a_cap_bytes:
                self_in_off = 0 if rk == 0 else in_bytes_list[0]
                rem_in_off = in_bytes_list[0] if rk == 0 else 0
                self_out_off = 0 if rk == 0 else out_bytes_list[0]
                rem_out_off = out_bytes_list[0] if rk == 0 else 0
                cur_s_ptr = int(torch.cuda.current_stream(dev).cuda_stream)
                in_c = input if input.is_contiguous() else input.contiguous()
                out_contig = output.is_contiguous()
                out_buf = (
                    None
                    if out_contig
                    else torch.empty((total_out_bytes,), dtype=torch.uint8, device=f"cuda:{dev}")
                )
                in_base = int(in_c.data_ptr()) if total_in_bytes > 0 else 0
                out_base = (
                    int(output.data_ptr())
                    if (out_contig and total_out_bytes > 0)
                    else (int(out_buf.data_ptr()) if (out_buf is not None and total_out_bytes > 0) else 0)
                )
                self_in_ptr = in_base + self_in_off
                rem_in_ptr = in_base + rem_in_off
                self_out_ptr = out_base + self_out_off
                rem_out_ptr = out_base + rem_out_off

                need_stage_rem = rem_send_b > 0 and (
                    (rem_in_ptr % 16 != 0)
                    or (self_b > 0 and not _ranges_disjoint(self_out_ptr, self_b, rem_in_ptr, rem_send_b))
                )
                if need_stage_rem:
                    staged_rem = pool.get_local_scratch_u8(max(rem_send_b, 16))
                    _CudaMemcpyHelper.d2d_async(
                        pool.ctx.cuda, int(staged_rem.data_ptr()), rem_in_ptr, rem_send_b, cur_s_ptr
                    )
                    send_ptr = int(staged_rem.data_ptr())
                elif rem_send_b == 0:
                    staged_rem = pool.get_local_scratch_u8(16)
                    send_ptr = int(staged_rem.data_ptr())
                else:
                    send_ptr = rem_in_ptr

                if self_b > 0 and self_out_ptr != self_in_ptr:
                    if _ranges_disjoint(self_out_ptr, self_b, self_in_ptr, self_b):
                        _CudaMemcpyHelper.d2d_async(
                            pool.ctx.cuda, self_out_ptr, self_in_ptr, self_b, cur_s_ptr
                        )
                    else:
                        tmp_self = torch.empty((self_b,), dtype=torch.uint8, device=f"cuda:{dev}")
                        _CudaMemcpyHelper.d2d_async(
                            pool.ctx.cuda, int(tmp_self.data_ptr()), self_in_ptr, self_b, cur_s_ptr
                        )
                        _CudaMemcpyHelper.d2d_async(
                            pool.ctx.cuda, self_out_ptr, int(tmp_self.data_ptr()), self_b, cur_s_ptr
                        )

                bucket = _next_bucket_bytes(max(max_remote, 16), min_bucket=4096)
                blocks, threads = _choose_grid(bucket, 2)
                art, loaded, num_ch, req_ep = self._get_hot_kernel(
                    (dev, "p2p_exchange_bytes", 2, blocks, threads),
                    lambda: ["compile", "p2p_exchange_bytes", "2", "16", str(blocks), str(threads)],
                    group=pg,
                    pool=pool,
                    default_max_ep=2,
                )
                pair, bidx = pool.get_stg_bank_pair(bucket)
                stg = pair.stg_allocs[bidx]
                sig_alloc, ep_mgr, ep_base = pool.acquire_signal_epoch(
                    num_channels=num_ch,
                    required_max_ep=req_ep,
                )
                self._fast_launch_8_p2p(
                    pool, art, loaded,
                    send_ptr,
                    stg.peer_table_ptr,
                    sig_alloc.peer_table_ptr,
                    pool.rank,
                    peer if rem_send_b > 0 else pool.rank,
                    peer if rem_recv_b > 0 else pool.rank,
                    int(rem_send_b),
                    ep_base, ep_mgr,
                    copy_dst=rem_out_ptr if rem_recv_b > 0 else 0,
                    copy_src=stg.local_ptr if rem_recv_b > 0 else 0,
                    copy_bytes=rem_recv_b if rem_recv_b > 0 else 0,
                    bank_idx=bidx,
                )
                if not out_contig and total_out_bytes > 0 and out_buf is not None:
                    output.copy_(
                        out_buf[:total_out_bytes].view(output.dtype).view(output.shape),
                        non_blocking=True,
                    )
                if _record_stats:
                    self._stats.record_certified("all_to_all_single")
                return self._wrap_async(async_op, dev)

        if can_varlen and "alltoall_bytes" not in self._capabilities:
            all_fit_sync = self._all_ranks_fit_varlen_cap(pool, pg, fits_local)
            if not all_fit_sync:
                return self._checked_fallback(
                    "all_to_all_single", "subcommand_unavailable:alltoall_bytes",
                    output, input,
                    output_split_sizes=output_split_sizes,
                    input_split_sizes=input_split_sizes,
                    group=group, async_op=async_op,
                )
            _exec_nvlink(_on_comm_stream, prechecked_all_fit=all_fit_sync)
        else:
            _exec_nvlink(_on_comm_stream)
        if _record_stats:
            self._stats.record_certified("all_to_all_single")
        return self._wrap_async(async_op, dev)

    def all_to_all(
        self,
        output_tensor_list: Sequence[Any],
        input_tensor_list: Sequence[Any],
        group: Any = None,
        async_op: bool = False,
        *,
        _on_comm_stream: bool = False,
    ) -> Any:
        _forbid_cuda_graph_capture("all_to_all")
        pg, _rk, ws, _key = self._resolve_group(group)
        if ws == 1:
            if len(output_tensor_list) > 0 and len(input_tensor_list) > 0:
                output_tensor_list[0].copy_(
                    input_tensor_list[0].reshape(output_tensor_list[0].shape), non_blocking=True
                )
            self._stats.record_noop("all_to_all")
            return self._wrap_async(
                async_op, output_tensor_list[0].device.index if output_tensor_list and output_tensor_list[0].is_cuda else 0
            )
        if not self._ws_supported(ws, _key):
            return self._checked_fallback(
                "all_to_all", "world_size_gt_8",
                output_tensor_list, input_tensor_list, group=group, async_op=async_op,
            )
        if any(not t.is_cuda for t in (*output_tensor_list, *input_tensor_list)):
            return self._checked_fallback(
                "all_to_all", "cpu_tensor",
                output_tensor_list, input_tensor_list, group=group, async_op=async_op,
            )

        dev = int(output_tensor_list[0].device.index)
        in_splits = [int(t.numel()) * int(t.element_size()) for t in input_tensor_list]
        out_splits = [int(t.numel()) * int(t.element_size()) for t in output_tensor_list]
        total_in = sum(in_splits)
        total_out = sum(out_splits)
        pool = self._get_pool_resolved(pg, _rk, ws, _key, dev)
        if isinstance(pool, _IbgdaPool):
            equal_sized = (
                len(input_tensor_list) == ws
                and len(output_tensor_list) == ws
                and len(set(in_splits)) == 1
                and len(set(out_splits)) == 1
                and in_splits[0] == out_splits[0]
            )
            if not equal_sized:
                return self._checked_fallback(
                    "all_to_all", "ibgda_unsupported_op:all_to_all_varlen",
                    output_tensor_list, input_tensor_list, group=group, async_op=async_op,
                )
            slice_bytes = in_splits[0]
            if slice_bytes == 0:
                self._stats.record_noop("all_to_all")
                return self._wrap_async(async_op, dev)

            def _exec_ibgda_a2a() -> None:
                in_u8_list = [t.contiguous().reshape(-1).view(torch.uint8) for t in input_tensor_list]
                flat_in = torch.cat(in_u8_list, dim=0)
                flat_out = torch.empty((total_out,), dtype=torch.uint8, device=f"cuda:{dev}")
                self._exec_ibgda_alltoall_bytes(pool, flat_in, flat_out, slice_bytes)
                for p, out_t in enumerate(output_tensor_list):
                    chunk = flat_out[p * slice_bytes : (p + 1) * slice_bytes].view(out_t.dtype).view(out_t.shape)
                    out_t.copy_(chunk, non_blocking=True)

            if async_op and not _on_comm_stream:
                work = self._launch_async_on_comm_stream(
                    pool, dev, (output_tensor_list, input_tensor_list), lambda _cs: _exec_ibgda_a2a()
                )
                self._stats.record_certified("all_to_all")
                return work
            _exec_ibgda_a2a()
            self._stats.record_certified("all_to_all")
            return self._wrap_async(async_op, dev)

        # Fast ws == 2 path for list-form all_to_all (e.g. Ulysses #33/#36-#39):
        # Local self-shard copies directly D2D without crossing NVLink; remote peer (1-rk)
        # uses 1-sync p2p_exchange_bytes with ZERO consensus all_reduce, ZERO .item() stall,
        # ZERO pre-pack copy, ZERO post-unpack copy, and HALF the NVLink payload!
        # By all_to_all matching: rem_send(r0) == rem_recv(r1) and rem_send(r1) == rem_recv(r0),
        # so max(rem_send, rem_recv) is mathematically rank-invariant on ws == 2!
        if (
            ws == 2
            and len(input_tensor_list) == 2
            and len(output_tensor_list) == 2
            and ("p2p_exchange_bytes" in self._capabilities or "async_p2p_exchange_bytes" in self._capabilities)
        ):
            peer = 1 - _rk
            self_in, self_out = input_tensor_list[_rk], output_tensor_list[_rk]
            rem_in, rem_out = input_tensor_list[peer], output_tensor_list[peer]
            self_b = in_splits[_rk]
            rem_send_b, rem_recv_b = in_splits[peer], out_splits[peer]
            max_remote = max(rem_send_b, rem_recv_b)
            if max_remote <= pool.a2a_cap_bytes:
                def _exec_ws2_a2a(on_cs: bool) -> None:
                    cur_s_ptr = int(torch.cuda.current_stream(dev).cuda_stream)
                    # Guard 1 (P0-3): if self_out overlaps rem_in, stage rem_in BEFORE writing self_out!
                    rem_in_effective = rem_in
                    if self_b > 0 and rem_send_b > 0 and not _tensors_disjoint(self_out, self_b, rem_in, rem_send_b):
                        rem_in_effective = rem_in.contiguous().clone()
                        if on_cs and pool._comm_stream is not None:
                            rem_in_effective.record_stream(pool._comm_stream)

                    if self_b > 0:
                        if self_in.is_contiguous() and self_out.is_contiguous():
                            s_in_p, s_out_p = int(self_in.data_ptr()), int(self_out.data_ptr())
                            if s_in_p != s_out_p:
                                if _ranges_disjoint(s_out_p, self_b, s_in_p, self_b):
                                    _CudaMemcpyHelper.d2d_async(
                                        pool.ctx.cuda, s_out_p, s_in_p, self_b, cur_s_ptr
                                    )
                                else:
                                    self_out.copy_(self_in.clone().reshape(self_out.shape), non_blocking=True)
                        else:
                            src_self = self_in if _tensors_disjoint(self_out, self_b, self_in, self_b) else self_in.clone()
                            self_out.copy_(src_self.reshape(self_out.shape), non_blocking=True)
                    if max_remote == 0:
                        return
                    bucket = _next_bucket_bytes(max(max_remote, 16), min_bucket=4096)
                    if "async_p2p_exchange_bytes" in self._capabilities:
                        max_b = 8 if on_cs else 16
                        blocks = min(max_b, max(1, (int(bucket) + 65535) // 65536))
                        threads = 256
                        art, loaded, num_ch, req_ep = self._get_hot_kernel(
                            (dev, "async_p2p_exchange_bytes", 2, blocks, threads),
                            lambda: ["compile", "async_p2p_exchange_bytes", "2", "16", str(blocks), str(threads)],
                            group=pg,
                            pool=pool,
                            default_max_ep=2,
                        )
                        pair, bidx = pool.get_stg_bank_pair(bucket)
                        stg = pair.stg_allocs[bidx]
                        sig_alloc, ep_mgr, ep_base = pool.acquire_signal_epoch(
                            num_channels=num_ch,
                            required_max_ep=req_ep,
                        )
                        if rem_send_b == 0:
                            _src_keep = (
                                pool.get_comm_scratch_u8(16, bidx) if on_cs else pool.get_local_scratch_u8(16)
                            )
                            src_ptr = int(_src_keep.data_ptr())
                        else:
                            src_ptr, _src_keep = self._aligned16_src_ptr(
                                pool, rem_in_effective, comm_bank=bidx if on_cs else None
                            )
                        # Guard 2 (P0-3): require rem_in vs rem_out disjointness before direct recv write!
                        rem_out_contig = rem_recv_b > 0 and rem_out.is_contiguous()
                        rem_out_ptr = int(rem_out.data_ptr()) if rem_out_contig else 0
                        direct_recv = rem_out_contig and _ranges_disjoint(src_ptr, rem_send_b, rem_out_ptr, rem_recv_b)
                        recv_ptr = rem_out_ptr if direct_recv else stg.local_ptr
                        self._fast_launch_generic(
                            pool, art, loaded,
                            [
                                ("pointer", src_ptr),
                                ("pointer", stg.peer_table_ptr),
                                ("pointer", sig_alloc.peer_table_ptr),
                                ("pointer", recv_ptr),
                                ("i32", pool.rank),
                                ("i32", peer if rem_send_b > 0 else pool.rank),
                                ("i32", peer if rem_recv_b > 0 else pool.rank),
                                ("i64", int(rem_send_b)),
                                ("i64", int(rem_recv_b)),
                                ("i32", ep_base),
                            ],
                            ep_mgr,
                            copy_dst=rem_out_ptr if (rem_out_contig and not direct_recv) else 0,
                            copy_src=stg.local_ptr if (rem_out_contig and not direct_recv) else 0,
                            copy_bytes=rem_recv_b if (rem_out_contig and not direct_recv) else 0,
                            bank_idx=bidx,
                        )
                        if rem_recv_b > 0 and not rem_out_contig:
                            out_view = self._alloc_u8_view(stg)[:rem_recv_b]
                            rem_out.copy_(out_view.view(rem_out.dtype).view(rem_out.shape), non_blocking=True)
                        return

                    subcmd, blocks, threads = self._select_comm_kernel_grid(
                        "p2p_exchange_bytes",
                        None,
                        bucket,
                        2,
                        on_comm_stream=on_cs,
                    )
                    art, loaded, num_ch, req_ep = self._get_hot_kernel(
                        (dev, subcmd, 2, blocks, threads),
                        lambda: ["compile", subcmd, "2", "16", str(blocks), str(threads)],
                        group=pg,
                        pool=pool,
                        default_max_ep=2,
                    )
                    pair, bidx = pool.get_stg_bank_pair(bucket)
                    stg = pair.stg_allocs[bidx]
                    sig_alloc, ep_mgr, ep_base = pool.acquire_signal_epoch(
                        num_channels=num_ch,
                        required_max_ep=req_ep,
                    )
                    if rem_send_b == 0:
                        _src_keep = (
                            pool.get_comm_scratch_u8(16, bidx) if on_cs else pool.get_local_scratch_u8(16)
                        )
                        src_ptr = int(_src_keep.data_ptr())
                    else:
                        src_ptr, _src_keep = self._aligned16_src_ptr(
                            pool, rem_in_effective, comm_bank=bidx if on_cs else None
                        )
                    rem_out_contig = rem_recv_b > 0 and rem_out.is_contiguous()
                    self._fast_launch_8_p2p(
                        pool, art, loaded,
                        src_ptr,
                        stg.peer_table_ptr,
                        sig_alloc.peer_table_ptr,
                        pool.rank, peer if rem_send_b > 0 else pool.rank,
                        peer if rem_recv_b > 0 else pool.rank,
                        int(rem_send_b),
                        ep_base, ep_mgr,
                        copy_dst=int(rem_out.data_ptr()) if rem_out_contig else 0,
                        copy_src=stg.local_ptr if rem_out_contig else 0,
                        copy_bytes=rem_recv_b if rem_out_contig else 0,
                        bank_idx=bidx,
                    )
                    if rem_recv_b > 0 and not rem_out_contig:
                        out_view = self._alloc_u8_view(stg)[:rem_recv_b]
                        rem_out.copy_(out_view.view(rem_out.dtype).view(rem_out.shape), non_blocking=True)

                if async_op and not _on_comm_stream:
                    work = self._launch_async_on_comm_stream(
                        pool, dev, (output_tensor_list, input_tensor_list), lambda _cs: _exec_ws2_a2a(True)
                    )
                    self._stats.record_certified("all_to_all")
                    return work
                _exec_ws2_a2a(_on_comm_stream)
                self._stats.record_certified("all_to_all")
                return self._wrap_async(async_op, dev)

        can_varlen = (
            "alltoall_varlen_bytes" in self._capabilities
            and len(input_tensor_list) == ws
            and len(output_tensor_list) == ws
        )
        can_async_eq = (
            "async_alltoall_bytes" in self._capabilities
            and len(input_tensor_list) == ws
            and len(output_tensor_list) == ws
        )
        equal_local = (
            can_async_eq
            and len(set(in_splits)) == 1
            and len(set(out_splits)) == 1
            and in_splits[0] == out_splits[0]
            and in_splits[0] > 0
        )
        fits_local = total_in <= pool.a2a_cap_bytes and total_out <= pool.a2a_cap_bytes
        local_mode = 2 if (equal_local and fits_local) else (1 if (can_varlen and fits_local) else 0)

        def _exec_nvlink_a2a(on_cs: bool, prechecked_mode: int | None = None) -> None:
            if can_varlen or can_async_eq:
                mode_all = (
                    prechecked_mode
                    if prechecked_mode is not None
                    else self._all_ranks_i32_min(pool, pg, local_mode)
                )
                if mode_all == 2:
                    cbank = pool.next_comm_scratch_bank() if on_cs else 0
                    cur_s_ptr = int(torch.cuda.current_stream(dev).cuda_stream)
                    scratch_in = (
                        pool.get_comm_scratch_u8(total_in, cbank)
                        if on_cs
                        else pool.get_local_scratch_u8(total_in)
                    )
                    dst_base = int(scratch_in.data_ptr())
                    s_off = 0
                    for t, nb in zip(input_tensor_list, in_splits):
                        if nb > 0:
                            tc = t if t.is_contiguous() else t.contiguous()
                            if on_cs and pool._comm_stream is not None and tc is not t:
                                tc.record_stream(pool._comm_stream)
                            _CudaMemcpyHelper.d2d_async(
                                pool.ctx.cuda, dst_base + s_off, int(tc.data_ptr()), nb, cur_s_ptr
                            )
                        s_off += nb
                    stg = self._exec_async_alltoall_equal_bytes(
                        pool, pg, dst_base, 0, in_splits[0], on_comm_stream=on_cs
                    )
                    out_u8 = None
                    off = 0
                    for out_t, nbytes in zip(output_tensor_list, out_splits):
                        if nbytes > 0:
                            if out_t.is_contiguous():
                                _CudaMemcpyHelper.d2d_async(
                                    pool.ctx.cuda, int(out_t.data_ptr()), stg.local_ptr + off, nbytes, cur_s_ptr
                                )
                            else:
                                if out_u8 is None:
                                    out_u8 = self._alloc_u8_view(stg)
                                out_t.copy_(
                                    out_u8[off : off + nbytes].view(out_t.dtype).view(out_t.shape),
                                    non_blocking=True,
                                )
                        off += nbytes
                    return
                if mode_all == 1:
                    stg, meta, send_counts_dev = pool.get_varlen_banks()
                    bidx = (pool._varlen_bank_seq - 1) & 1
                    cur_s_ptr = int(torch.cuda.current_stream(dev).cuda_stream)
                    if total_in > 0:
                        scratch_in = (
                            pool.get_comm_scratch_u8(total_in, bidx)
                            if on_cs
                            else pool.get_local_scratch_u8(total_in)
                        )
                        dst_base = int(scratch_in.data_ptr())
                        s_off = 0
                        for t, nb in zip(input_tensor_list, in_splits):
                            if nb > 0:
                                tc = t if t.is_contiguous() else t.contiguous()
                                if on_cs and pool._comm_stream is not None and tc is not t:
                                    tc.record_stream(pool._comm_stream)
                                _CudaMemcpyHelper.d2d_async(
                                    pool.ctx.cuda, dst_base + s_off, int(tc.data_ptr()), nb, cur_s_ptr
                                )
                            s_off += nb
                        src_ptr = dst_base
                    else:
                        _src_keepalive = (
                            pool.get_comm_scratch_u8(16, bidx)
                            if on_cs
                            else pool.get_local_scratch_u8(16)
                        )
                        src_ptr = int(_src_keepalive.data_ptr())
                    self._exec_alltoall_varlen_bytes(
                        pool, pg, src_ptr, in_splits,
                        on_comm_stream=on_cs,
                        preacquired=(stg, meta, send_counts_dev, bidx),
                    )
                    if total_out > 0:
                        out_u8 = None
                        off = 0
                        for out_t, nbytes in zip(output_tensor_list, out_splits):
                            if nbytes > 0:
                                if out_t.is_contiguous():
                                    _CudaMemcpyHelper.d2d_async(
                                        pool.ctx.cuda, int(out_t.data_ptr()), stg.local_ptr + off, nbytes, cur_s_ptr
                                    )
                                else:
                                    if out_u8 is None:
                                        out_u8 = self._alloc_u8_view(stg)
                                    out_t.copy_(
                                        out_u8[off : off + nbytes].view(out_t.dtype).view(out_t.shape),
                                        non_blocking=True,
                                    )
                            off += nbytes
                    return

            in_u8_list = [t.contiguous().reshape(-1).view(torch.uint8) for t in input_tensor_list]
            flat_in = (
                torch.cat(in_u8_list, dim=0)
                if total_in > 0
                else torch.empty((0,), dtype=torch.uint8, device=f"cuda:{dev}")
            )
            flat_out = torch.empty((total_out,), dtype=torch.uint8, device=f"cuda:{dev}")
            self.all_to_all_single(
                flat_out,
                flat_in,
                output_split_sizes=out_splits,
                input_split_sizes=in_splits,
                group=group,
                async_op=False,
                _record_stats=False,
                _allow_varlen_fastpath=False,
                _on_comm_stream=on_cs,
            )
            off = 0
            for out_t, nbytes in zip(output_tensor_list, out_splits):
                if nbytes > 0:
                    out_t.copy_(flat_out[off : off + nbytes].view(out_t.dtype).view(out_t.shape), non_blocking=True)
                off += nbytes

        if async_op and not _on_comm_stream:
            if (can_varlen or can_async_eq) and torch is not None and torch.cuda.is_available():
                caller_stream = torch.cuda.current_stream(dev)
                comm_stream = pool.comm_stream
                if comm_stream is not None and int(comm_stream.cuda_stream) != int(caller_stream.cuda_stream):
                    ready_ev = torch.cuda.Event()
                    ready_ev.record(caller_stream)
                    with torch.cuda.stream(comm_stream):
                        mode_cs = self._all_ranks_i32_min(pool, pg, local_mode)
                        comm_stream.wait_event(ready_ev)
                        self._record_tensors_on_stream(comm_stream, output_tensor_list, input_tensor_list)
                        _exec_nvlink_a2a(True, prechecked_mode=mode_cs)
                        done_ev = torch.cuda.Event()
                        done_ev.record(comm_stream)
                    self._stats.record_certified("all_to_all")
                    return _KCertWork(event=done_ev, device_id=dev)
            work = self._launch_async_on_comm_stream(
                pool, dev, (output_tensor_list, input_tensor_list), lambda _cs: _exec_nvlink_a2a(True)
            )
            self._stats.record_certified("all_to_all")
            return work

        _exec_nvlink_a2a(_on_comm_stream)
        self._stats.record_certified("all_to_all")
        return self._wrap_async(async_op, dev)

    def broadcast(
        self,
        tensor: Any,
        src: int = 0,
        group: Any = None,
        async_op: bool = False,
        group_src: int | None = None,
        *,
        _record_stats: bool = True,
        _on_comm_stream: bool = False,
    ) -> Any:
        _forbid_cuda_graph_capture("broadcast")
        pg, rk, ws, _key = self._resolve_group(group)
        total_bytes = int(tensor.numel()) * int(tensor.element_size())
        if ws == 1 or total_bytes == 0:
            if _record_stats:
                self._stats.record_noop("broadcast")
            return self._wrap_async(async_op, tensor.device.index if tensor.is_cuda else 0)
        extra = {"group_src": group_src} if group_src is not None else {}
        if self._is_ibgda_group(_key):
            return self._checked_fallback("broadcast", "ibgda_unsupported_op:broadcast", tensor, src=src, group=group, async_op=async_op, **extra)
        if ws > 8:
            return self._checked_fallback("broadcast", "world_size_gt_8", tensor, src=src, group=group, async_op=async_op, **extra)
        if not tensor.is_cuda:
            return self._checked_fallback("broadcast", "cpu_tensor", tensor, src=src, group=group, async_op=async_op)

        root = int(group_src) if group_src is not None else self._to_group_rank(pg, src)
        dev = int(tensor.device.index)
        pool = self._get_pool_resolved(pg, rk, ws, _key, dev)
        if isinstance(pool, _IbgdaPool):
            return self._checked_fallback("broadcast", "ibgda_unsupported_op:broadcast", tensor, src=src, group=group, async_op=async_op, **extra)
        if "broadcast_bytes" not in self._capabilities:
            return self._checked_fallback("broadcast", "subcommand_unavailable:broadcast_bytes", tensor, src=src, group=group, async_op=async_op, **extra)

        def _exec_bcast(on_cs: bool) -> None:
            max_chunk_bytes = 8 * 1024 * 1024
            if total_bytes > max_chunk_bytes:
                t_contig = tensor.is_contiguous()
                if t_contig and (int(tensor.data_ptr()) % 16 == 0):
                    work_t = tensor
                    base_ptr = int(tensor.data_ptr())
                else:
                    work_t = tensor.contiguous().reshape(-1).view(torch.uint8)
                    if on_cs and pool._comm_stream is not None:
                        work_t.record_stream(pool._comm_stream)
                    if rk == root and (int(work_t.data_ptr()) % 16 != 0):
                        work_t = _ensure_aligned16_u8(pool, work_t, comm_bank=pool.next_comm_scratch_bank() if on_cs else None)
                    base_ptr = int(work_t.data_ptr())
                dummy_keep = (
                    (pool.get_comm_scratch_u8(16, 0) if on_cs else pool.get_local_scratch_u8(16))
                    if rk != root
                    else None
                )
                dummy_ptr = int(dummy_keep.data_ptr()) if dummy_keep is not None else 0
                off = 0
                while off < total_bytes:
                    sz = min(max_chunk_bytes, total_bytes - off)
                    c_blocks, c_threads = (1, 256) if on_cs else _choose_grid(sz, ws)
                    art_c, loaded_c, nch_c, rep_c = self._get_hot_kernel(
                        (dev, "broadcast_bytes", ws, sz, root, c_blocks, c_threads),
                        lambda _sz=sz, _cb=c_blocks, _ct=c_threads: [
                            "compile", "broadcast_bytes", str(ws), str(_sz), str(root), str(_cb), str(_ct)
                        ],
                        group=pg, pool=pool, default_max_ep=2,
                    )
                    pair_c, bidx_c = pool.get_stg_bank_pair(max(sz, 16))
                    stg_c = pair_c.stg_allocs[bidx_c]
                    sig_c, ep_mgr_c, ep_base_c = pool.acquire_signal_epoch(
                        num_channels=nch_c, required_max_ep=rep_c,
                    )
                    self._fast_launch_5(
                        pool, art_c, loaded_c,
                        (base_ptr + off) if rk == root else dummy_ptr,
                        stg_c.peer_table_ptr, sig_c.peer_table_ptr,
                        pool.rank, ep_base_c, ep_mgr_c,
                        copy_dst=(base_ptr + off) if rk != root else 0,
                        copy_src=stg_c.local_ptr if rk != root else 0,
                        copy_bytes=sz if rk != root else 0,
                        bank_idx=bidx_c,
                    )
                    off += sz
                if rk != root and work_t is not tensor:
                    tensor.copy_(work_t.view(tensor.dtype).view(tensor.shape), non_blocking=True)
                return

            blocks, threads = (1, 256) if on_cs else _choose_grid(total_bytes, ws)
            art, loaded, num_ch, req_ep = self._get_hot_kernel(
                (dev, "broadcast_bytes", ws, total_bytes, root, blocks, threads),
                lambda: ["compile", "broadcast_bytes", str(ws), str(total_bytes), str(root), str(blocks), str(threads)],
                group=pg,
                pool=pool,
                default_max_ep=2,
            )
            pair, bidx = pool.get_stg_bank_pair(max(total_bytes, 16))
            stg = pair.stg_allocs[bidx]
            sig_alloc, ep_mgr, ep_base = pool.acquire_signal_epoch(
                num_channels=num_ch,
                required_max_ep=req_ep,
            )
            t_contig = tensor.is_contiguous()
            if t_contig and (int(tensor.data_ptr()) % 16 == 0):
                _src_keepalive = tensor
                src_ptr = int(tensor.data_ptr())
            elif rk != root:
                _src_keepalive = (
                    pool.get_comm_scratch_u8(16, bidx) if on_cs else pool.get_local_scratch_u8(16)
                )
                src_ptr = int(_src_keepalive.data_ptr())
            else:
                src_ptr, _src_keepalive = self._aligned16_src_ptr(
                    pool, tensor, comm_bank=bidx if on_cs else None
                )
            fused_copy = rk != root and t_contig
            self._fast_launch_5(
                pool, art, loaded, src_ptr, stg.peer_table_ptr, sig_alloc.peer_table_ptr,
                pool.rank, ep_base, ep_mgr,
                copy_dst=int(tensor.data_ptr()) if fused_copy else 0,
                copy_src=stg.local_ptr if fused_copy else 0,
                copy_bytes=total_bytes if fused_copy else 0,
                bank_idx=bidx,
            )
            if rk != root and not t_contig:
                out_view = self._alloc_u8_view(stg)[:total_bytes].view(tensor.dtype).view(tensor.shape)
                tensor.copy_(out_view, non_blocking=True)

        if async_op and not _on_comm_stream:
            work = self._launch_async_on_comm_stream(pool, dev, (tensor,), lambda _cs: _exec_bcast(True))
            if _record_stats:
                self._stats.record_certified("broadcast")
            return work
        _exec_bcast(_on_comm_stream)
        if _record_stats:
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
        *,
        _record_stats: bool = True,
        _on_comm_stream: bool = False,
    ) -> Any:
        _forbid_cuda_graph_capture("reduce")
        pg, rk, ws, _key = self._resolve_group(group)
        n_elems = int(tensor.numel())
        if ws == 1 or n_elems == 0:
            if _record_stats:
                self._stats.record_noop("reduce")
            return self._wrap_async(async_op, tensor.device.index if tensor.is_cuda else 0)
        extra = {"group_dst": group_dst} if group_dst is not None else {}
        if self._is_ibgda_group(_key):
            return self._checked_fallback("reduce", "ibgda_unsupported_op:reduce", tensor, dst=dst, op=op, group=group, async_op=async_op, **extra)
        if ws > 8:
            return self._checked_fallback("reduce", "world_size_gt_8", tensor, dst=dst, op=op, group=group, async_op=async_op, **extra)
        if not tensor.is_cuda:
            return self._checked_fallback("reduce", "cpu_tensor", tensor, dst=dst, op=op, group=group, async_op=async_op)

        op_str = _reduce_op_name(op)
        dt_str = self._typed_dtype_name_for_backend(tensor.dtype)
        if op_str is None:
            return self._checked_fallback("reduce", f"unsupported_reduce_op:{op}", tensor, dst=dst, op=op, group=group, async_op=async_op)
        if dt_str is None:
            return self._checked_fallback("reduce", f"unsupported_dtype:{tensor.dtype}", tensor, dst=dst, op=op, group=group, async_op=async_op)

        root = int(group_dst) if group_dst is not None else self._to_group_rank(pg, dst)
        dev = int(tensor.device.index)
        pool = self._get_pool_resolved(pg, rk, ws, _key, dev)
        if isinstance(pool, _IbgdaPool):
            return self._checked_fallback("reduce", "ibgda_unsupported_op:reduce", tensor, dst=dst, op=op, group=group, async_op=async_op, **extra)
        if "reduce_typed" not in self._capabilities:
            return self._checked_fallback(
                "reduce", f"subcommand_unavailable:reduce_typed({dt_str},{op_str})",
                tensor, dst=dst, op=op, group=group, async_op=async_op,
            )

        def _exec_red(on_cs: bool) -> None:
            elem_size = int(tensor.element_size())
            max_chunk_elems = max(1, (8 * 1024 * 1024) // (ws * elem_size))
            if n_elems > max_chunk_elems:
                t_contig = tensor.is_contiguous()
                flat = tensor.view(-1) if t_contig else tensor.contiguous().view(-1)
                if on_cs and pool._comm_stream is not None and not t_contig:
                    flat.record_stream(pool._comm_stream)
                base_ptr = int(flat.data_ptr())
                off = 0
                while off < n_elems:
                    sz = min(max_chunk_elems, n_elems - off)
                    sz_bytes = sz * elem_size
                    c_blocks, c_threads = (1, 256) if on_cs else _choose_grid(sz_bytes, ws)
                    art_c, loaded_c, nch_c, rep_c = self._get_hot_kernel(
                        (dev, "reduce_typed", ws, sz, root, c_blocks, c_threads, dt_str, op_str, self.fp16_max_abs_sum),
                        lambda _sz=sz, _cb=c_blocks, _ct=c_threads: [
                            "compile", "reduce_typed", str(ws), str(_sz), str(root),
                            str(_cb), str(_ct), dt_str, op_str, str(self.fp16_max_abs_sum),
                        ],
                        group=pg, pool=pool, default_max_ep=2,
                    )
                    pair_c, bidx_c = pool.get_stg_bank_pair(max(ws * sz_bytes, 16))
                    stg_c = pair_c.stg_allocs[bidx_c]
                    sig_c, ep_mgr_c, ep_base_c = pool.acquire_signal_epoch(
                        num_channels=nch_c, required_max_ep=rep_c,
                    )
                    c_ptr = base_ptr + off * elem_size
                    self._fast_launch_6(
                        pool, art_c, loaded_c, c_ptr, c_ptr, stg_c.peer_table_ptr,
                        sig_c.peer_table_ptr, pool.rank, ep_base_c, ep_mgr_c, bank_idx=bidx_c,
                    )
                    off += sz
                if rk == root and not t_contig:
                    tensor.copy_(flat.view(tensor.shape), non_blocking=True)
                return

            total_bytes = n_elems * int(tensor.element_size())
            blocks, threads = (1, 256) if on_cs else _choose_grid(total_bytes, ws)
            art, loaded, num_ch, req_ep = self._get_hot_kernel(
                (dev, "reduce_typed", ws, n_elems, root, blocks, threads, dt_str, op_str, self.fp16_max_abs_sum),
                lambda: [
                    "compile", "reduce_typed", str(ws), str(n_elems), str(root),
                    str(blocks), str(threads), dt_str, op_str, str(self.fp16_max_abs_sum),
                ],
                group=pg,
                pool=pool,
                default_max_ep=2,
            )
            pair, bidx = pool.get_stg_bank_pair(max(ws * total_bytes, 16))
            stg = pair.stg_allocs[bidx]
            sig_alloc, ep_mgr, ep_base = pool.acquire_signal_epoch(
                num_channels=num_ch,
                required_max_ep=req_ep,
            )
            t_contig = tensor.is_contiguous()
            if t_contig:
                in_ptr = out_ptr = int(tensor.data_ptr())
            else:
                flat_in = tensor.contiguous().view(-1)
                if on_cs and pool._comm_stream is not None:
                    flat_in.record_stream(pool._comm_stream)
                in_ptr = out_ptr = int(flat_in.data_ptr())
            self._fast_launch_6(
                pool, art, loaded, in_ptr, out_ptr, stg.peer_table_ptr,
                sig_alloc.peer_table_ptr, pool.rank, ep_base, ep_mgr, bank_idx=bidx,
            )
            if rk == root and not t_contig:
                tensor.copy_(flat_in.view(tensor.shape), non_blocking=True)

        if async_op and not _on_comm_stream:
            work = self._launch_async_on_comm_stream(pool, dev, (tensor,), lambda _cs: _exec_red(True))
            if _record_stats:
                self._stats.record_certified("reduce")
            return work
        _exec_red(_on_comm_stream)
        if _record_stats:
            self._stats.record_certified("reduce")
        return self._wrap_async(async_op, dev)

    def scatter(
        self,
        tensor: Any,
        scatter_list: Sequence[Any] | None = None,
        src: int = 0,
        group: Any = None,
        async_op: bool = False,
        group_src: int | None = None,
        *,
        _record_stats: bool = True,
        _on_comm_stream: bool = False,
    ) -> Any:
        _forbid_cuda_graph_capture("scatter")
        pg, rk, ws, _key = self._resolve_group(group)
        shard_bytes = int(tensor.numel()) * int(tensor.element_size())
        if ws == 1:
            if scatter_list is not None and len(scatter_list) > 0 and shard_bytes > 0:
                tensor.copy_(scatter_list[0].reshape(tensor.shape), non_blocking=True)
            if _record_stats:
                self._stats.record_noop("scatter")
            return self._wrap_async(async_op, tensor.device.index if tensor.is_cuda else 0)
        if shard_bytes == 0:
            if _record_stats:
                self._stats.record_noop("scatter")
            return self._wrap_async(async_op, tensor.device.index if tensor.is_cuda else 0)
        extra = {"group_src": group_src} if group_src is not None else {}
        if self._is_ibgda_group(_key):
            return self._checked_fallback("scatter", "ibgda_unsupported_op:scatter", tensor, scatter_list=scatter_list, src=src, group=group, async_op=async_op, **extra)
        if ws > 8:
            return self._checked_fallback("scatter", "world_size_gt_8", tensor, scatter_list=scatter_list, src=src, group=group, async_op=async_op, **extra)
        if not tensor.is_cuda:
            return self._checked_fallback("scatter", "cpu_tensor", tensor, scatter_list=scatter_list, src=src, group=group, async_op=async_op)

        root = int(group_src) if group_src is not None else self._to_group_rank(pg, src)
        dev = int(tensor.device.index)
        pool = self._get_pool_resolved(pg, rk, ws, _key, dev)
        if isinstance(pool, _IbgdaPool):
            return self._checked_fallback("scatter", "ibgda_unsupported_op:scatter", tensor, scatter_list=scatter_list, src=src, group=group, async_op=async_op, **extra)
        if "scatter_bytes" not in self._capabilities:
            return self._checked_fallback("scatter", "subcommand_unavailable:scatter_bytes", tensor, scatter_list=scatter_list, src=src, group=group, async_op=async_op, **extra)

        def _exec_scat(on_cs: bool) -> None:
            max_chunk_shard = max(16, ((8 * 1024 * 1024) // ws) & ~15)
            if shard_bytes > max_chunk_shard:
                # Zero-alloc streaming using pooled scratch buffer on root + direct pointer offsets
                out_contig = tensor.is_contiguous()
                out_u8 = (
                    tensor.reshape(-1).view(torch.uint8)
                    if out_contig
                    else torch.empty((shard_bytes,), dtype=torch.uint8, device=f"cuda:{dev}")
                )
                out_base = int(out_u8.data_ptr())
                cur_s_ptr = int(torch.cuda.current_stream(dev).cuda_stream)
                cbank = pool.next_comm_scratch_bank() if on_cs else None
                if rk == root and scatter_list is not None:
                    src_keep = [t if t.is_contiguous() else t.contiguous() for t in scatter_list]
                    if on_cs and pool._comm_stream is not None:
                        for sc, orig_t in zip(src_keep, scatter_list):
                            if sc is not orig_t:
                                sc.record_stream(pool._comm_stream)
                    src_ptrs = [int(t.data_ptr()) for t in src_keep]
                    packed_scratch = (
                        pool.get_comm_scratch_u8(ws * max_chunk_shard, cbank)
                        if on_cs
                        else pool.get_local_scratch_u8(ws * max_chunk_shard)
                    )
                else:
                    src_ptrs = None
                    packed_scratch = (
                        pool.get_comm_scratch_u8(16, cbank)
                        if on_cs
                        else pool.get_local_scratch_u8(16)
                    )
                packed_base = int(packed_scratch.data_ptr())
                off = 0
                while off < shard_bytes:
                    sz = min(max_chunk_shard, shard_bytes - off)
                    if src_ptrs is not None:
                        for p, sp in enumerate(src_ptrs):
                            _CudaMemcpyHelper.d2d_async(
                                pool.ctx.cuda, packed_base + p * sz, sp + off, sz, cur_s_ptr
                            )
                    c_blocks, c_threads = (1, 256) if on_cs else _choose_grid(ws * sz, ws)
                    art_c, loaded_c, nch_c, rep_c = self._get_hot_kernel(
                        (dev, "scatter_bytes", ws, sz, root, c_blocks, c_threads),
                        lambda _sz=sz, _cb=c_blocks, _ct=c_threads: [
                            "compile", "scatter_bytes", str(ws), str(_sz), str(root), str(_cb), str(_ct)
                        ],
                        group=pg, pool=pool, default_max_ep=2,
                    )
                    pair_c, bidx_c = pool.get_stg_bank_pair(max(sz, 16))
                    stg_c = pair_c.stg_allocs[bidx_c]
                    sig_c, ep_mgr_c, ep_base_c = pool.acquire_signal_epoch(
                        num_channels=nch_c, required_max_ep=rep_c,
                    )
                    self._fast_launch_5(
                        pool, art_c, loaded_c, packed_base,
                        stg_c.peer_table_ptr, sig_c.peer_table_ptr,
                        pool.rank, ep_base_c, ep_mgr_c,
                        copy_dst=out_base + off,
                        copy_src=stg_c.local_ptr,
                        copy_bytes=sz,
                        bank_idx=bidx_c,
                    )
                    off += sz
                if not out_contig:
                    tensor.copy_(out_u8.view(tensor.dtype).view(tensor.shape), non_blocking=True)
                return

            blocks, threads = (1, 256) if on_cs else _choose_grid(ws * shard_bytes, ws)
            art, loaded, num_ch, req_ep = self._get_hot_kernel(
                (dev, "scatter_bytes", ws, shard_bytes, root, blocks, threads),
                lambda: ["compile", "scatter_bytes", str(ws), str(shard_bytes), str(root), str(blocks), str(threads)],
                group=pg,
                pool=pool,
                default_max_ep=2,
            )
            pair, bidx = pool.get_stg_bank_pair(max(shard_bytes, 16))
            stg = pair.stg_allocs[bidx]
            sig_alloc, ep_mgr, ep_base = pool.acquire_signal_epoch(
                num_channels=num_ch,
                required_max_ep=req_ep,
            )
            if rk == root and scatter_list is not None:
                packed_src = _ensure_aligned16_u8(
                    pool,
                    torch.cat([t.contiguous().reshape(-1).view(torch.uint8) for t in scatter_list], dim=0),
                    comm_bank=bidx if on_cs else None,
                )
            else:
                packed_src = (
                    pool.get_comm_scratch_u8(16, bidx) if on_cs else pool.get_local_scratch_u8(16)
                )
            t_contig = tensor.is_contiguous()
            self._fast_launch_5(
                pool, art, loaded, int(packed_src.data_ptr()),
                stg.peer_table_ptr, sig_alloc.peer_table_ptr,
                pool.rank, ep_base, ep_mgr,
                copy_dst=int(tensor.data_ptr()) if t_contig else 0,
                copy_src=stg.local_ptr if t_contig else 0,
                copy_bytes=shard_bytes if t_contig else 0,
                bank_idx=bidx,
            )
            if not t_contig:
                out_view = self._alloc_u8_view(stg)[:shard_bytes].view(tensor.dtype).view(tensor.shape)
                tensor.copy_(out_view, non_blocking=True)

        if async_op and not _on_comm_stream:
            work = self._launch_async_on_comm_stream(
                pool, dev, (tensor, scatter_list), lambda _cs: _exec_scat(True)
            )
            if _record_stats:
                self._stats.record_certified("scatter")
            return work
        _exec_scat(_on_comm_stream)
        if _record_stats:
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
        *,
        _record_stats: bool = True,
        _on_comm_stream: bool = False,
    ) -> Any:
        _forbid_cuda_graph_capture("gather")
        pg, rk, ws, _key = self._resolve_group(group)
        shard_bytes = int(tensor.numel()) * int(tensor.element_size())
        if ws == 1:
            if gather_list is not None and len(gather_list) > 0 and shard_bytes > 0:
                gather_list[0].copy_(tensor.reshape(gather_list[0].shape), non_blocking=True)
            if _record_stats:
                self._stats.record_noop("gather")
            return self._wrap_async(async_op, tensor.device.index if tensor.is_cuda else 0)
        if shard_bytes == 0:
            if _record_stats:
                self._stats.record_noop("gather")
            return self._wrap_async(async_op, tensor.device.index if tensor.is_cuda else 0)
        extra = {"group_dst": group_dst} if group_dst is not None else {}
        if self._is_ibgda_group(_key):
            return self._checked_fallback("gather", "ibgda_unsupported_op:gather", tensor, gather_list=gather_list, dst=dst, group=group, async_op=async_op, **extra)
        if ws > 8:
            return self._checked_fallback("gather", "world_size_gt_8", tensor, gather_list=gather_list, dst=dst, group=group, async_op=async_op, **extra)
        if not tensor.is_cuda:
            return self._checked_fallback("gather", "cpu_tensor", tensor, gather_list=gather_list, dst=dst, group=group, async_op=async_op)

        root = int(group_dst) if group_dst is not None else self._to_group_rank(pg, dst)
        dev = int(tensor.device.index)
        pool = self._get_pool_resolved(pg, rk, ws, _key, dev)
        if isinstance(pool, _IbgdaPool):
            return self._checked_fallback("gather", "ibgda_unsupported_op:gather", tensor, gather_list=gather_list, dst=dst, group=group, async_op=async_op, **extra)
        if "gather_bytes" not in self._capabilities:
            return self._checked_fallback("gather", "subcommand_unavailable:gather_bytes", tensor, gather_list=gather_list, dst=dst, group=group, async_op=async_op, **extra)

        def _exec_gath(on_cs: bool) -> None:
            max_chunk_shard = max(16, ((8 * 1024 * 1024) // ws) & ~15)
            if shard_bytes > max_chunk_shard:
                # Zero-alloc streaming: align src once and copy stg directly into each gather_list tensor!
                cbank = pool.next_comm_scratch_bank() if on_cs else None
                src_base_ptr, _src_keep = self._aligned16_src_ptr(pool, tensor, comm_bank=cbank)
                cur_s_ptr = int(torch.cuda.current_stream(dev).cuda_stream)
                dst_entries: list[tuple[Any, bool, Any, int]] | None = None
                if rk == root and gather_list is not None:
                    dst_entries = []
                    for out_t in gather_list:
                        is_c = out_t.is_contiguous()
                        if is_c:
                            dst_entries.append((out_t, True, None, int(out_t.data_ptr())))
                        else:
                            tmp_u8 = torch.empty((shard_bytes,), dtype=torch.uint8, device=f"cuda:{dev}")
                            if on_cs and pool._comm_stream is not None:
                                tmp_u8.record_stream(pool._comm_stream)
                            dst_entries.append((out_t, False, tmp_u8, int(tmp_u8.data_ptr())))
                off = 0
                while off < shard_bytes:
                    sz = min(max_chunk_shard, shard_bytes - off)
                    c_blocks, c_threads = (1, 256) if on_cs else _choose_grid(ws * sz, ws)
                    art_c, loaded_c, nch_c, rep_c = self._get_hot_kernel(
                        (dev, "gather_bytes", ws, sz, root, c_blocks, c_threads),
                        lambda _sz=sz, _cb=c_blocks, _ct=c_threads: [
                            "compile", "gather_bytes", str(ws), str(_sz), str(root), str(_cb), str(_ct)
                        ],
                        group=pg, pool=pool, default_max_ep=2,
                    )
                    pair_c, bidx_c = pool.get_stg_bank_pair(max(ws * sz, 16))
                    stg_c = pair_c.stg_allocs[bidx_c]
                    sig_c, ep_mgr_c, ep_base_c = pool.acquire_signal_epoch(
                        num_channels=nch_c, required_max_ep=rep_c,
                    )
                    self._fast_launch_5(
                        pool, art_c, loaded_c, src_base_ptr + off,
                        stg_c.peer_table_ptr, sig_c.peer_table_ptr,
                        pool.rank, ep_base_c, ep_mgr_c, bank_idx=bidx_c,
                    )
                    if dst_entries is not None:
                        for p, (_, _, _, dst_base) in enumerate(dst_entries):
                            _CudaMemcpyHelper.d2d_async(
                                pool.ctx.cuda, dst_base + off, stg_c.local_ptr + p * sz, sz, cur_s_ptr
                            )
                    off += sz
                if dst_entries is not None:
                    for out_t, is_c, tmp_u8, _ in dst_entries:
                        if not is_c and tmp_u8 is not None:
                            out_t.copy_(tmp_u8.view(out_t.dtype).view(out_t.shape), non_blocking=True)
                return

            blocks, threads = (1, 256) if on_cs else _choose_grid(ws * shard_bytes, ws)
            art, loaded, num_ch, req_ep = self._get_hot_kernel(
                (dev, "gather_bytes", ws, shard_bytes, root, blocks, threads),
                lambda: ["compile", "gather_bytes", str(ws), str(shard_bytes), str(root), str(blocks), str(threads)],
                group=pg,
                pool=pool,
                default_max_ep=2,
            )
            pair, bidx = pool.get_stg_bank_pair(max(ws * shard_bytes, 16))
            stg = pair.stg_allocs[bidx]
            sig_alloc, ep_mgr, ep_base = pool.acquire_signal_epoch(
                num_channels=num_ch,
                required_max_ep=req_ep,
            )
            src_ptr, _src_keepalive = self._aligned16_src_ptr(
                pool, tensor, comm_bank=bidx if on_cs else None
            )
            self._fast_launch_5(
                pool, art, loaded, src_ptr, stg.peer_table_ptr, sig_alloc.peer_table_ptr,
                pool.rank, ep_base, ep_mgr, bank_idx=bidx,
            )
            if rk == root and gather_list is not None:
                out_view = self._alloc_u8_view(stg)[: ws * shard_bytes]
                for p, out_t in enumerate(gather_list):
                    chunk = out_view[p * shard_bytes : (p + 1) * shard_bytes].view(out_t.dtype).view(out_t.shape)
                    out_t.copy_(chunk, non_blocking=True)

        if async_op and not _on_comm_stream:
            work = self._launch_async_on_comm_stream(
                pool, dev, (tensor, gather_list), lambda _cs: _exec_gath(True)
            )
            if _record_stats:
                self._stats.record_certified("gather")
            return work
        _exec_gath(_on_comm_stream)
        if _record_stats:
            self._stats.record_certified("gather")
        return self._wrap_async(async_op, dev)

    def batch_isend_irecv(self, p2p_op_list: Sequence[Any]) -> list[Any]:
        if not p2p_op_list:
            self._stats.record_noop("batch_isend_irecv")
            return []
        ibgda_p2p_ok = "emit-ibgda-p2p-exchange-bytes" in self._capabilities
        if self.transport == "ibgda" and not ibgda_p2p_ok:
            return self._checked_fallback("batch_isend_irecv", "ibgda_unsupported_op:batch_isend_irecv", p2p_op_list)
        if (
            not ibgda_p2p_ok
            and "p2p_exchange_bytes" not in self._capabilities
            and "async_p2p_exchange_bytes" not in self._capabilities
            and "graph_p2p_exchange_bytes" not in self._capabilities
        ):
            return self._checked_fallback("batch_isend_irecv", "subcommand_unavailable:p2p_exchange_bytes", p2p_op_list)

        groups = {getattr(op, "group", None) for op in p2p_op_list}
        if len(groups) != 1:
            return self._checked_fallback("batch_isend_irecv", "multi_group_p2p", p2p_op_list)
        pg_raw = next(iter(groups))
        pg, rk, ws, _key = self._resolve_group(pg_raw)
        if ws == 1:
            self._stats.record_noop("batch_isend_irecv")
            return [_KCertWork()]
        if self._is_ibgda_group(_key) and not ibgda_p2p_ok:
            return self._checked_fallback("batch_isend_irecv", "ibgda_unsupported_op:batch_isend_irecv", p2p_op_list)
        if not self._ws_supported(ws, _key):
            return self._checked_fallback("batch_isend_irecv", "world_size_gt_8", p2p_op_list)
        if any(not op.tensor.is_cuda for op in p2p_op_list):
            return self._checked_fallback("batch_isend_irecv", "cpu_tensor", p2p_op_list)

        dev = int(p2p_op_list[0].tensor.device.index)
        pool = self._get_pool_resolved(pg, rk, ws, _key, dev)
        if isinstance(pool, _IbgdaPool) and not ibgda_p2p_ok:
            return self._checked_fallback("batch_isend_irecv", "ibgda_unsupported_op:batch_isend_irecv", p2p_op_list)

        isend_fns = {dist.isend, _ORIG_DIST_FUNCS.get("isend")}
        irecv_fns = {dist.irecv, _ORIG_DIST_FUNCS.get("irecv")}

        self_sends: list[tuple[Any, int]] = []
        self_recvs: list[tuple[Any, int]] = []
        send_entries: dict[int, list[tuple[Any, int]]] = {}
        recv_entries: dict[int, list[tuple[Any, int]]] = {}
        all_user_tensors: list[Any] = []
        for op in p2p_op_list:
            peer_global = getattr(op, "peer", None)
            group_peer = getattr(op, "group_peer", None)
            peer = int(group_peer) if group_peer is not None else self._to_group_rank(pg, int(peer_global))
            nbytes = int(op.tensor.numel()) * int(op.tensor.element_size())
            all_user_tensors.append(op.tensor)
            if op.op in isend_fns:
                if peer == rk:
                    self_sends.append((op.tensor, nbytes))
                else:
                    send_entries.setdefault(peer, []).append((op.tensor, nbytes))
            elif op.op in irecv_fns:
                if peer == rk:
                    self_recvs.append((op.tensor, nbytes))
                else:
                    recv_entries.setdefault(peer, []).append((op.tensor, nbytes))
            else:
                return self._checked_fallback("batch_isend_irecv", f"unknown_p2p_op:{op.op}", p2p_op_list)

        if len(self_sends) != len(self_recvs):
            return self._checked_fallback("batch_isend_irecv", "mismatched_self_p2p", p2p_op_list)
        self_pairs = list(zip(self_sends, self_recvs))

        # Case 1 (P0-3): Only take early local return without group consensus when ws == 2!
        # When ws > 2, a self-only rank MUST fall through to Case 3 (coord_t all_reduce)
        # so it never deadlocks peers that have remote P2P ops.
        if ws == 2 and not send_entries and not recv_entries:
            staged_self: list[tuple[Any, Any]] = []
            for idx_p, ((src_t, nb), (dst_t, dst_nb)) in enumerate(self_pairs):
                if nb > 0:
                    need_clone = not _tensors_disjoint(dst_t, dst_nb, src_t, nb)
                    if not need_clone:
                        for prev_i in range(idx_p):
                            prev_dst, prev_dst_nb = self_pairs[prev_i][1]
                            if not _tensors_disjoint(prev_dst, prev_dst_nb, src_t, nb):
                                need_clone = True
                                break
                    src_eff = src_t.clone() if need_clone else src_t
                    staged_self.append((src_eff, dst_t))
            for src_eff, dst_t in staged_self:
                dst_t.copy_(src_eff.reshape(dst_t.shape), non_blocking=True)
            self._stats.record_certified("batch_isend_irecv")
            ev = torch.cuda.Event()
            ev.record(torch.cuda.current_stream(dev))
            return [_KCertWork(event=ev, device_id=dev)]

        total_send = sum(nb for ops in send_entries.values() for _, nb in ops)
        total_recv = sum(nb for ops in recv_entries.values() for _, nb in ops)
        local_max_bytes = _next_bucket_bytes(max(total_send, total_recv, 16), min_bucket=4096)

        # Multi-node IBGDA P2P ring exchange (Ring Attention #54-#57 & Hyena #71 over IB)
        if isinstance(pool, _IbgdaPool):
            _forbid_cuda_graph_capture("batch_isend_irecv[ibgda]")
            if len(send_entries) > 1 or len(recv_entries) > 1 or self_pairs:
                return self._checked_fallback("batch_isend_irecv", "ibgda_multi_peer_p2p", p2p_op_list)
            s_peer = next(iter(send_entries.keys())) if send_entries else rk
            r_peer = next(iter(recv_entries.keys())) if recv_entries else rk
            s_ops = send_entries.get(s_peer, ())
            r_ops = recv_entries.get(r_peer, ())

            def _run_ibgda_p2p(_cs: Any) -> None:
                if len(s_ops) == 1 and s_ops[0][0].is_contiguous():
                    s_ptr = int(s_ops[0][0].data_ptr())
                    _s_keep = s_ops[0][0]
                elif total_send > 0:
                    _s_keep = torch.cat([t.contiguous().reshape(-1).view(torch.uint8) for t, _ in s_ops], dim=0)
                    s_ptr = int(_s_keep.data_ptr())
                else:
                    _s_keep = pool.get_local_scratch_u8(16)
                    s_ptr = int(_s_keep.data_ptr())
                single_r = len(r_ops) == 1 and r_ops[0][0].is_contiguous()
                if single_r:
                    r_buf = None
                    r_ptr = int(r_ops[0][0].data_ptr())
                elif total_recv > 0:
                    r_buf = torch.empty((total_recv,), dtype=torch.uint8, device=f"cuda:{dev}")
                    r_ptr = int(r_buf.data_ptr())
                else:
                    r_buf = pool.get_local_scratch_u8(16)
                    r_ptr = int(r_buf.data_ptr())
                self._exec_ibgda_p2p_exchange(
                    pool, s_ptr, r_ptr, s_peer, r_peer, total_send, total_recv
                )
                if not single_r and total_recv > 0 and r_buf is not None:
                    off = 0
                    for rt, nb in r_ops:
                        if nb > 0:
                            rt.copy_(r_buf[off : off + nb].view(rt.dtype).view(rt.shape), non_blocking=True)
                        off += nb

            work = self._launch_async_on_comm_stream(pool, dev, all_user_tensors, _run_ibgda_p2p)
            self._stats.record_certified("batch_isend_irecv")
            return [work]

        # CUDA Graph capture mode: single-peer ring exchange via graph_p2p_exchange_bytes
        graph_state = get_active_cuda_graph_state()
        if graph_state is not None:
            if len(send_entries) > 1 or len(recv_entries) > 1 or self_pairs:
                raise RuntimeError("kcert.dist.cuda_graph: batch_isend_irecv graph capture supports 1 send peer & 1 recv peer")
            s_peer = next(iter(send_entries.keys())) if send_entries else rk
            r_peer = next(iter(recv_entries.keys())) if recv_entries else rk
            s_ops = send_entries.get(s_peer, ())
            r_ops = recv_entries.get(r_peer, ())
            if len(s_ops) == 1 and s_ops[0][0].is_contiguous():
                _s_keep: Any = s_ops[0][0]
                s_ptr = int(_s_keep.data_ptr())
            elif total_send > 0:
                _s_keep = torch.cat([t.contiguous().reshape(-1).view(torch.uint8) for t, _ in s_ops], dim=0)
                s_ptr = int(_s_keep.data_ptr())
            else:
                _s_keep = torch.empty((16,), dtype=torch.uint8, device=f"cuda:{dev}")
                s_ptr = int(_s_keep.data_ptr())
            single_r = len(r_ops) == 1 and r_ops[0][0].is_contiguous()
            r_buf = None if single_r else torch.empty((max(total_recv, 16),), dtype=torch.uint8, device=f"cuda:{dev}")
            r_ptr = int(r_ops[0][0].data_ptr()) if single_r else int(r_buf.data_ptr())
            self._exec_graph_p2p(
                pool, pg, s_ptr, r_ptr, s_peer, r_peer, total_send, total_recv, graph_state
            )
            if not single_r and total_recv > 0 and r_buf is not None:
                off = 0
                for rt, nb in r_ops:
                    if nb > 0:
                        rt.copy_(r_buf[off : off + nb].view(rt.dtype).view(rt.shape), non_blocking=True)
                    off += nb
            self._stats.record_certified("batch_isend_irecv")
            return [_KCertWork(device_id=dev)]

        # Case 2: ws == 2 zero-stall, zero-coord_t fast path on high-priority comm_stream!
        # After stripping self-sends, peer = 1 - rk is the ONLY remote peer; P2P matching
        # guarantees S_0 == R_1 and S_1 == R_0, so max(total_send, total_recv) is rank-invariant!
        if ws == 2:
            send_peer = next(iter(send_entries.keys())) if send_entries else rk
            send_ops = send_entries.get(send_peer, ()) if send_entries else ()
            recv_peer = next(iter(recv_entries.keys())) if recv_entries else rk
            recv_ops = recv_entries.get(recv_peer, ()) if recv_entries else ()
            recv_unpack: list[tuple[Any, int, int]] = []
            r_off = 0
            for t, nb in recv_ops:
                recv_unpack.append((t, r_off, nb))
                r_off += nb
            max_bytes = local_max_bytes

            def _run_ws2_p2p(comm_stream: Any) -> None:
                cur_s_ptr = int(torch.cuda.current_stream(dev).cuda_stream)
                pair, bidx = pool.get_stg_bank_pair(max(max_bytes, 16))
                stg = pair.stg_allocs[bidx]

                # Guard against self_pair dst overwriting a zero-copy send_ops tensor
                self_overlaps_send = any(
                    not _tensors_disjoint(dst_t, dst_nb, s_t, s_nb)
                    for (_, _), (dst_t, dst_nb) in self_pairs
                    for s_t, s_nb in send_ops
                )
                # Zero-copy direct send when a single contiguous 16B-aligned tensor is sent
                if (
                    not self_overlaps_send
                    and len(send_ops) == 1
                    and send_ops[0][1] > 0
                    and send_ops[0][0].is_contiguous()
                    and (int(send_ops[0][0].data_ptr()) % 16 == 0)
                ):
                    send_ptr = int(send_ops[0][0].data_ptr())
                    _keepalive = send_ops[0][0]
                elif total_send == 0:
                    _keepalive = pool.get_comm_scratch_u8(16, bidx)
                    send_ptr = int(_keepalive.data_ptr())
                else:
                    packed_send = pool.get_comm_scratch_u8(max_bytes, bidx)
                    dst_base = int(packed_send.data_ptr())
                    s_off = 0
                    for t, nb in send_ops:
                        if nb > 0:
                            tc = t if t.is_contiguous() else t.contiguous()
                            if comm_stream is not None and tc is not t:
                                tc.record_stream(comm_stream)
                            _CudaMemcpyHelper.d2d_async(
                                pool.ctx.cuda, dst_base + s_off, int(tc.data_ptr()), nb, cur_s_ptr
                            )
                        s_off += nb
                    send_ptr = dst_base
                    _keepalive = packed_send

                staged_self2: list[tuple[Any, Any]] = []
                for idx_p, ((src_t, nb), (dst_t, dst_nb)) in enumerate(self_pairs):
                    if nb > 0:
                        need_clone = not _tensors_disjoint(dst_t, dst_nb, src_t, nb)
                        if not need_clone:
                            for prev_i in range(idx_p):
                                prev_dst, prev_dst_nb = self_pairs[prev_i][1]
                                if not _tensors_disjoint(prev_dst, prev_dst_nb, src_t, nb):
                                    need_clone = True
                                    break
                        if need_clone:
                            src_eff = src_t.clone()
                            if comm_stream is not None:
                                src_eff.record_stream(comm_stream)
                        else:
                            src_eff = src_t
                        staged_self2.append((src_eff, dst_t))
                for src_eff, dst_t in staged_self2:
                    dst_t.copy_(src_eff.reshape(dst_t.shape), non_blocking=True)

                subcmd, blocks, threads = self._select_comm_kernel_grid(
                    "p2p_exchange_bytes",
                    "async_p2p_exchange_bytes",
                    max(max_bytes, 16),
                    ws,
                    on_comm_stream=True,
                )
                art, loaded, num_ch, req_ep = self._get_hot_kernel(
                    (dev, subcmd, ws, blocks, threads),
                    lambda: ["compile", subcmd, str(ws), "16", str(blocks), str(threads)],
                    group=pg,
                    pool=pool,
                    default_max_ep=2,
                )
                sig_alloc, ep_mgr, ep_base = pool.acquire_signal_epoch(
                    num_channels=num_ch,
                    required_max_ep=req_ep,
                )
                recv_cand_ptr = (
                    int(recv_unpack[0][0].data_ptr())
                    if (len(recv_unpack) == 1 and recv_unpack[0][2] > 0)
                    else 0
                )
                recv_cand_bytes = recv_unpack[0][2] if len(recv_unpack) == 1 else 0
                single_fused_recv = (
                    len(recv_unpack) == 1
                    and recv_unpack[0][1] == 0
                    and recv_cand_bytes > 0
                    and recv_unpack[0][0].is_contiguous()
                    and _ranges_disjoint(send_ptr, total_send, recv_cand_ptr, recv_cand_bytes)
                )
                if subcmd == "async_p2p_exchange_bytes":
                    recv_ptr = int(recv_unpack[0][0].data_ptr()) if single_fused_recv else stg.local_ptr
                    self._fast_launch_generic(
                        pool, art, loaded,
                        [
                            ("pointer", send_ptr),
                            ("pointer", stg.peer_table_ptr),
                            ("pointer", sig_alloc.peer_table_ptr),
                            ("pointer", recv_ptr),
                            ("i32", pool.rank),
                            ("i32", int(send_peer)),
                            ("i32", int(recv_peer)),
                            ("i64", int(total_send)),
                            ("i64", int(total_recv)),
                            ("i32", ep_base),
                        ],
                        ep_mgr,
                        bank_idx=bidx,
                    )
                else:
                    self._fast_launch_8_p2p(
                        pool, art, loaded,
                        send_ptr,
                        stg.peer_table_ptr,
                        sig_alloc.peer_table_ptr,
                        pool.rank, int(send_peer), int(recv_peer), int(total_send),
                        ep_base, ep_mgr,
                        copy_dst=int(recv_unpack[0][0].data_ptr()) if single_fused_recv else 0,
                        copy_src=stg.local_ptr if single_fused_recv else 0,
                        copy_bytes=recv_unpack[0][2] if single_fused_recv else 0,
                        bank_idx=bidx,
                    )
                if total_recv > 0 and not single_fused_recv:
                    out_view = None
                    for t, off, nb in recv_unpack:
                        if nb > 0:
                            if t.is_contiguous():
                                _CudaMemcpyHelper.d2d_async(
                                    pool.ctx.cuda, int(t.data_ptr()), stg.local_ptr + off, nb, cur_s_ptr
                                )
                            else:
                                if out_view is None:
                                    out_view = self._alloc_u8_view(stg)[:total_recv]
                                t.copy_(out_view[off : off + nb].view(t.dtype).view(t.shape), non_blocking=True)

            work = self._launch_async_on_comm_stream(pool, dev, all_user_tensors, _run_ws2_p2p)
            self._stats.record_certified("batch_isend_irecv")
            return [work]

        # Case 3: ws > 2 general multi-peer P2P on comm_stream
        meta_rows = [[0, 0, 0, 0] for _ in range(ws)]
        s_off = 0
        for p, ops in sorted(send_entries.items()):
            p_start = s_off
            p_bytes = sum(nb for _, nb in ops)
            s_off += p_bytes
            meta_rows[p][0] = p_start
            meta_rows[p][1] = p_bytes

        r_off = 0
        recv_unpack_multi: list[tuple[Any, int, int]] = []
        for p, ops in sorted(recv_entries.items()):
            p_start = r_off
            p_bytes = 0
            for t, nb in ops:
                recv_unpack_multi.append((t, r_off, nb))
                r_off += nb
                p_bytes += nb
            meta_rows[p][2] = p_start
            meta_rows[p][3] = p_bytes

        local_need_a2a = 0 if (len(send_entries) <= 1 and len(recv_entries) <= 1) else 1
        coord_t = torch.tensor([local_max_bytes, local_need_a2a], dtype=torch.int64, device=f"cuda:{dev}")
        with _internal_dist_guard():
            _ORIG_DIST_FUNCS["all_reduce"](coord_t, op=dist.ReduceOp.MAX, group=pg)
        max_bytes_multi = int(coord_t[0].item())
        need_alltoall = int(coord_t[1].item()) != 0

        def _run_multi_p2p(comm_stream: Any) -> None:
            cur_s_ptr = int(torch.cuda.current_stream(dev).cuda_stream)
            # Pack remote send_entries BEFORE self_pairs copies so a self-recv
            # destination aliasing a remote-send source cannot corrupt remote sends.
            cbank = pool.next_comm_scratch_bank()
            packed_send = pool.get_comm_scratch_u8(max(max_bytes_multi, 16), cbank)
            dst_base = int(packed_send.data_ptr())
            cur_off = 0
            for _p, ops in sorted(send_entries.items()):
                for t, nb in ops:
                    if nb > 0:
                        tc = t if t.is_contiguous() else t.contiguous()
                        if comm_stream is not None and tc is not t:
                            tc.record_stream(comm_stream)
                        _CudaMemcpyHelper.d2d_async(
                            pool.ctx.cuda, dst_base + cur_off, int(tc.data_ptr()), nb, cur_s_ptr
                        )
                    cur_off += nb

            staged_self3: list[tuple[Any, Any]] = []
            for idx_p, ((src_t, nb), (dst_t, dst_nb)) in enumerate(self_pairs):
                if nb > 0:
                    need_clone = not _tensors_disjoint(dst_t, dst_nb, src_t, nb)
                    if not need_clone:
                        for prev_i in range(idx_p):
                            prev_dst, prev_dst_nb = self_pairs[prev_i][1]
                            if not _tensors_disjoint(prev_dst, prev_dst_nb, src_t, nb):
                                need_clone = True
                                break
                    if need_clone:
                        src_eff = src_t.clone()
                        if comm_stream is not None:
                            src_eff.record_stream(comm_stream)
                    else:
                        src_eff = src_t
                    staged_self3.append((src_eff, dst_t))
            for src_eff, dst_t in staged_self3:
                dst_t.copy_(src_eff.reshape(dst_t.shape), non_blocking=True)

            if not need_alltoall:
                send_peer = next(iter(send_entries.keys())) if send_entries else rk
                send_bytes = meta_rows[send_peer][1] if send_entries else 0
                recv_peer = next(iter(recv_entries.keys())) if recv_entries else rk
                subcmd, blocks, threads = self._select_comm_kernel_grid(
                    "p2p_exchange_bytes",
                    "async_p2p_exchange_bytes",
                    max(max_bytes_multi, 16),
                    ws,
                    on_comm_stream=True,
                )
                art, loaded, num_ch, req_ep = self._get_hot_kernel(
                    (dev, subcmd, ws, blocks, threads),
                    lambda: ["compile", subcmd, str(ws), "16", str(blocks), str(threads)],
                    group=pg,
                    pool=pool,
                    default_max_ep=2,
                )
                pair, bidx = pool.get_stg_bank_pair(max(max_bytes_multi, 16))
                stg = pair.stg_allocs[bidx]
                sig_alloc, ep_mgr, ep_base = pool.acquire_signal_epoch(
                    num_channels=num_ch,
                    required_max_ep=req_ep,
                )
                recv_multi_ptr = (
                    int(recv_unpack_multi[0][0].data_ptr())
                    if (len(recv_unpack_multi) == 1 and recv_unpack_multi[0][2] > 0)
                    else 0
                )
                recv_multi_bytes = recv_unpack_multi[0][2] if len(recv_unpack_multi) == 1 else 0
                single_fused_recv = (
                    len(recv_unpack_multi) == 1
                    and recv_unpack_multi[0][1] == 0
                    and recv_multi_bytes > 0
                    and recv_unpack_multi[0][0].is_contiguous()
                    and _ranges_disjoint(
                        int(packed_send.data_ptr()), int(send_bytes), recv_multi_ptr, recv_multi_bytes
                    )
                )
                if subcmd == "async_p2p_exchange_bytes":
                    recv_ptr = int(recv_unpack_multi[0][0].data_ptr()) if single_fused_recv else stg.local_ptr
                    self._fast_launch_generic(
                        pool, art, loaded,
                        [
                            ("pointer", int(packed_send.data_ptr())),
                            ("pointer", stg.peer_table_ptr),
                            ("pointer", sig_alloc.peer_table_ptr),
                            ("pointer", recv_ptr),
                            ("i32", pool.rank),
                            ("i32", int(send_peer)),
                            ("i32", int(recv_peer)),
                            ("i64", int(send_bytes)),
                            ("i64", int(total_recv)),
                            ("i32", ep_base),
                        ],
                        ep_mgr,
                        bank_idx=bidx,
                    )
                else:
                    self._fast_launch_8_p2p(
                        pool, art, loaded,
                        int(packed_send.data_ptr()),
                        stg.peer_table_ptr,
                        sig_alloc.peer_table_ptr,
                        pool.rank, int(send_peer), int(recv_peer), int(send_bytes),
                        ep_base, ep_mgr,
                        copy_dst=int(recv_unpack_multi[0][0].data_ptr()) if single_fused_recv else 0,
                        copy_src=stg.local_ptr if single_fused_recv else 0,
                        copy_bytes=recv_unpack_multi[0][2] if single_fused_recv else 0,
                        bank_idx=bidx,
                    )
                if total_recv > 0 and not single_fused_recv:
                    out_view = None
                    for t, off, nb in recv_unpack_multi:
                        if nb > 0:
                            if t.is_contiguous():
                                _CudaMemcpyHelper.d2d_async(
                                    pool.ctx.cuda, int(t.data_ptr()), stg.local_ptr + off, nb, cur_s_ptr
                                )
                            else:
                                if out_view is None:
                                    out_view = self._alloc_u8_view(stg)[:total_recv]
                                t.copy_(out_view[off : off + nb].view(t.dtype).view(t.shape), non_blocking=True)
            else:
                src_off_list = [meta_rows[p][0] for p in range(ws)]
                cnt_list = [meta_rows[p][1] for p in range(ws)]
                my_recv_offs = [meta_rows[p][2] for p in range(ws)]
                my_recv_t = torch.tensor(my_recv_offs, dtype=torch.int32, device=f"cuda:{dev}")
                all_recv_u8 = torch.empty((ws * ws * 4,), dtype=torch.uint8, device=f"cuda:{dev}")
                self._exec_allgather_bytes(
                    pool, pg, my_recv_t.view(torch.uint8), all_recv_u8, ws * 4, on_comm_stream=True
                )
                all_recv_mat = all_recv_u8.view(torch.int32).view(ws, ws)
                dst_off_t = all_recv_mat[:, pool.rank].contiguous()
                src_off_t = torch.tensor(src_off_list, dtype=torch.int32, device=f"cuda:{dev}")
                cnt_t = torch.tensor(cnt_list, dtype=torch.int32, device=f"cuda:{dev}")
                dst_packed = torch.empty((total_recv,), dtype=torch.uint8, device=f"cuda:{dev}")
                self._exec_alltoall_bytes(
                    pool, pg, packed_send, dst_packed, src_off_t, dst_off_t, cnt_t, max(max_bytes_multi, 16),
                    on_comm_stream=True,
                )
                if total_recv > 0:
                    for t, off, nb in recv_unpack_multi:
                        if nb > 0:
                            t.copy_(dst_packed[off : off + nb].view(t.dtype).view(t.shape), non_blocking=True)

        work = self._launch_async_on_comm_stream(pool, dev, all_user_tensors, _run_multi_p2p)
        self._stats.record_certified("batch_isend_irecv")
        return [work]

    # Point-to-point & host-object wrappers (honest fallback accounting)
    def isend(self, *args: Any, **kwargs: Any) -> Any:
        _forbid_cuda_graph_capture("isend")
        return self._checked_fallback("isend", "p2p_single_op", *args, **kwargs)

    def irecv(self, *args: Any, **kwargs: Any) -> Any:
        _forbid_cuda_graph_capture("irecv")
        return self._checked_fallback("irecv", "p2p_single_op", *args, **kwargs)

    def send(self, *args: Any, **kwargs: Any) -> Any:
        _forbid_cuda_graph_capture("send")
        return self._checked_fallback("send", "p2p_single_op", *args, **kwargs)

    def recv(self, *args: Any, **kwargs: Any) -> Any:
        _forbid_cuda_graph_capture("recv")
        return self._checked_fallback("recv", "p2p_single_op", *args, **kwargs)

    def all_gather_object(self, *args: Any, **kwargs: Any) -> Any:
        _forbid_cuda_graph_capture("all_gather_object")
        return self._checked_fallback("all_gather_object", "host_python_object", *args, **kwargs)

    def broadcast_object_list(self, *args: Any, **kwargs: Any) -> Any:
        _forbid_cuda_graph_capture("broadcast_object_list")
        return self._checked_fallback("broadcast_object_list", "host_python_object", *args, **kwargs)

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
        _forbid_cuda_graph_capture("gemm_reduce_scatter_tf32")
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
        pool = self._get_pool_resolved(pg, rk, ws, _key, dev)
        if isinstance(pool, _IbgdaPool):
            raise RuntimeError(
                "kcert.distributed: gemm_reduce_scatter_tf32 requires NVLink IPC transport (unsupported on IBGDA)"
            )
        tiles_total = (m // bm) * (n // bn)

        art, loaded, _num_ch, _req_ep = self._get_hot_kernel(
            (dev, "tp_gemm_rs_tf32_bk32", ws, m, n, k, bm, bn, blocks),
            lambda: [
                "compile", "tp_gemm_rs_tf32_bk32", str(ws),
                str(m), str(n), str(k), str(bm), str(bn), str(blocks),
            ],
            group=pg,
            pool=pool,
            default_max_ep=2,
        )
        shard_m = m // ws
        buf_bytes = max(1, ws - 1) * shard_m * n * 4
        pair, bidx = pool.get_stg_bank_pair(buf_bytes)
        stg = pair.stg_allocs[bidx]
        sig_alloc, ep_mgr, ep_base = pool.acquire_signal_epoch(
            num_channels=max(2, ws * tiles_total),
            required_max_ep=2,
        )

        a_c = a_local if a_local.is_contiguous() else a_local.contiguous()
        b_c = b_local if b_local.is_contiguous() else b_local.contiguous()
        out_shard = torch.empty((shard_m, n), dtype=torch.float32, device=f"cuda:{dev}")

        self._fast_launch_7_h2d_i32(
            pool, art, loaded,
            int(a_c.data_ptr()),
            int(b_c.data_ptr()),
            int(out_shard.data_ptr()),
            stg.peer_table_ptr,
            sig_alloc.peer_table_ptr,
            rk, ep_base, ep_mgr,
            bank_idx=bidx,
        )
        self._stats.record_certified("tp_gemm_rs_tf32_bk32", fused=True)
        return out_shard

    def multimem_allreduce(
        self,
        tensor: Any,
        op: Any = None,
        group: Any = None,
        async_op: bool = False,
    ) -> Any:
        """Execute Hopper NVSwitch hardware multicast ``multimem_allreduce`` when supported, else unicast ``all_reduce``."""
        _forbid_cuda_graph_capture("multimem_allreduce")
        pg, rk, ws, _key = self._resolve_group(group)
        if ws == 1 or int(tensor.numel()) == 0:
            self._stats.record_noop("multimem_allreduce")
            return self._wrap_async(async_op, tensor.device.index if tensor.is_cuda else 0)
        if not tensor.is_cuda or ws > 8:
            return self.all_reduce(tensor, op=op, group=group, async_op=async_op)
        dev = int(tensor.device.index)
        if not (self.supports_multicast(dev) and "multimem_allreduce" in self._capabilities):
            return self.all_reduce(tensor, op=op, group=group, async_op=async_op)
        op_str = _reduce_op_name(op)
        dt_str = self._typed_dtype_name_for_backend(tensor.dtype)
        n_elems = int(tensor.numel())
        if op_str != "sum" or dt_str not in ("f32", "bf16", "f16"):
            return self.all_reduce(tensor, op=op, group=group, async_op=async_op)
        if dt_str in ("bf16", "f16") and (n_elems % 2 != 0):
            return self.all_reduce(tensor, op=op, group=group, async_op=async_op)
        pool = self._get_pool_resolved(pg, rk, ws, _key, dev)
        if not isinstance(pool, _SymmetricStagingPool):
            return self.all_reduce(tensor, op=op, group=group, async_op=async_op)
        mc_getter = getattr(pool, "get_multicast_bank_pair", None) or getattr(
            pool.ctx, "get_multicast_allocation", None
        )
        if mc_getter is None:
            return self.all_reduce(tensor, op=op, group=group, async_op=async_op)
        total_bytes = n_elems * int(tensor.element_size())
        mc_res = mc_getter(max(total_bytes, 16))
        if mc_res is None:
            return self.all_reduce(tensor, op=op, group=group, async_op=async_op)
        if isinstance(mc_res, tuple) and len(mc_res) == 2 and hasattr(mc_res[0], "local_uc_ptr"):
            mc_alloc, bidx = mc_res
        elif isinstance(mc_res, tuple) and len(mc_res) == 2:
            mc_alloc, bidx = mc_res[0], int(mc_res[1])
        else:
            mc_alloc, bidx = mc_res, 0
        local_uc_ptr = getattr(mc_alloc, "local_uc_ptr", None)
        mc_va_ptr = getattr(mc_alloc, "mc_va_ptr", None)
        if not local_uc_ptr or not mc_va_ptr:
            return self.all_reduce(tensor, op=op, group=group, async_op=async_op)
        blocks, threads = _choose_grid(total_bytes, ws)
        if dt_str == "f16":
            max_abs = self.fp16_max_abs_sum
            if not (0 < max_abs and (2048 * max_abs < (2048 - (ws - 1)) * 65504 - 1)):
                raise ValueError(
                    f"kcert.distributed: multimem_allreduce FP16 sum overflow guard rejected "
                    f"fp16_max_abs_sum={max_abs} for world_size={ws} "
                    f"(must satisfy 0 < max_abs and 2048 * max_abs < (2048 - (W - 1)) * 65504 - 1)"
                )
            fp16_arg = max_abs // max(1, ws)
            if fp16_arg <= 0:
                raise ValueError(
                    f"kcert.distributed: multimem_allreduce per-rank fp16_arg={fp16_arg} must be > 0 "
                    f"(fp16_max_abs_sum={max_abs}, world_size={ws})"
                )
        else:
            fp16_arg = 0
        art, loaded, num_ch, req_ep = self._get_hot_kernel(
            (dev, "multimem_allreduce", ws, n_elems, blocks, threads, dt_str, op_str, fp16_arg),
            lambda: [
                "compile", "multimem_allreduce", str(ws), str(n_elems),
                str(blocks), str(threads), dt_str, op_str, str(fp16_arg),
            ],
            group=pg,
            pool=pool,
            default_max_ep=2,
        )
        sig_alloc, ep_mgr, ep_base = pool.acquire_signal_epoch(
            num_channels=num_ch, required_max_ep=req_ep,
        )
        t_c = tensor if tensor.is_contiguous() else tensor.contiguous()
        if dt_str in ("bf16", "f16") and (int(t_c.data_ptr()) % 4 != 0):
            t_c = t_c.clone()
        t_ptr = int(t_c.data_ptr())
        self._fast_launch_7_h2d_i32(
            pool, art, loaded,
            t_ptr,
            t_ptr,
            int(local_uc_ptr),
            int(mc_va_ptr),
            sig_alloc.peer_table_ptr,
            pool.rank, ep_base, ep_mgr,
            bank_idx=bidx,
        )
        if t_c is not tensor:
            tensor.copy_(t_c, non_blocking=True)
        self._stats.record_certified("multimem_allreduce")
        return self._wrap_async(async_op, dev)

    def gemm_reduce_scatter_bf16(
        self,
        a_local: Any,
        b_local: Any,
        *,
        group: Any = None,
        bm: int = 64,
        bn: int = 64,
        blocks: int = 16,
    ) -> Any:
        """Execute certified Mode 1 BF16/FP16 Tensor-Core GEMM+ReduceScatter (sm_80 TC / Hopper wgmma)."""
        _forbid_cuda_graph_capture("gemm_reduce_scatter_bf16")
        pg, rk, ws, _key = self._resolve_group(group)
        if a_local.dtype not in (torch.bfloat16, torch.float16) or a_local.dtype != b_local.dtype:
            raise ValueError(f"gemm_reduce_scatter_bf16 requires matching bfloat16/float16 inputs, got {a_local.dtype}, {b_local.dtype}")
        if a_local.dim() != 2 or b_local.dim() != 2:
            raise ValueError("gemm_reduce_scatter_bf16 requires 2D tensors")
        m, k = int(a_local.shape[0]), int(a_local.shape[1])
        k_b, n = int(b_local.shape[0]), int(b_local.shape[1])
        if k != k_b:
            raise ValueError(f"Inner dimension mismatch: A has K={k}, B has K={k_b}")
        if ws == 1:
            self._stats.record_noop("gemm_reduce_scatter_bf16")
            return torch.matmul(a_local, b_local)
        if ws > 8:
            raise ValueError(f"gemm_reduce_scatter_bf16 supports world_size <= 8, got {ws}")

        dev = int(a_local.device.index)
        pool = self._get_pool_resolved(pg, rk, ws, _key, dev)
        if not isinstance(pool, _SymmetricStagingPool):
            raise RuntimeError("gemm_reduce_scatter_bf16 requires NVLink IPC transport")

        cc_major = int(torch.cuda.get_device_capability(dev)[0]) if torch.cuda.is_available() else 8
        if (
            cc_major >= 9
            and a_local.dtype == torch.bfloat16
            and "hopper_wgmma_gemm_reducescatter_bf16" in self._capabilities
        ):
            subcmd = "hopper_wgmma_gemm_reducescatter_bf16"
            hot_key = (dev, subcmd, ws, m, n, k, blocks)
            cli_fn = lambda: ["compile", subcmd, str(ws), str(m), str(n), str(k), str(blocks)]
        elif a_local.dtype == torch.bfloat16 and "tp_gemm_rs_bf16_tc" in self._capabilities:
            subcmd = "tp_gemm_rs_bf16_tc"
            hot_key = (dev, subcmd, ws, m, n, k, bm, bn, blocks)
            cli_fn = lambda: ["compile", subcmd, str(ws), str(m), str(n), str(k), str(bm), str(bn), str(blocks)]
        elif a_local.dtype == torch.float16 and "tp_gemm_rs_f16_tc" in self._capabilities:
            subcmd = "tp_gemm_rs_f16_tc"
            hot_key = (dev, subcmd, ws, m, n, k, bm, bn, blocks)
            cli_fn = lambda: ["compile", subcmd, str(ws), str(m), str(n), str(k), str(bm), str(bn), str(blocks)]
        else:
            raise RuntimeError(
                f"kcert.distributed: multigpu_core does not expose BF16/FP16 TC GEMM+RS kernel for {a_local.dtype}"
            )

        tiles_total = max(1, (m // bm) * (n // bn))
        art, loaded, num_ch, req_ep = self._get_hot_kernel(
            hot_key, cli_fn, group=pg, pool=pool, default_max_ep=2,
        )
        shard_m = m // ws
        elem_size = int(a_local.element_size())
        buf_bytes = max(16, max(1, ws - 1) * shard_m * n * elem_size)
        pair, bidx = pool.get_stg_bank_pair(buf_bytes)
        stg = pair.stg_allocs[bidx]
        sig_alloc, ep_mgr, ep_base = pool.acquire_signal_epoch(
            num_channels=max(num_ch, 2, ws * tiles_total),
            required_max_ep=max(req_ep, 2),
        )
        a_c = a_local if a_local.is_contiguous() else a_local.contiguous()
        b_c = b_local if b_local.is_contiguous() else b_local.contiguous()
        out_shard = torch.empty((shard_m, n), dtype=a_local.dtype, device=f"cuda:{dev}")
        self._fast_launch_7_h2d_i32(
            pool, art, loaded,
            int(a_c.data_ptr()),
            int(b_c.data_ptr()),
            int(out_shard.data_ptr()),
            stg.peer_table_ptr,
            sig_alloc.peer_table_ptr,
            rk, ep_base, ep_mgr,
            bank_idx=bidx,
        )
        self._stats.record_certified(subcmd, fused=True)
        return out_shard

    def allgather_gemm_bf16(
        self,
        a_local: Any,
        b: Any,
        *,
        group: Any = None,
        bm: int = 64,
        bn: int = 64,
        bk: int = 32,
        blocks: int = 16,
    ) -> Any:
        """Execute certified Mode 1 ``tp_allgather_gemm_bf16_tc`` over the IPC pool."""
        _forbid_cuda_graph_capture("allgather_gemm_bf16")
        pg, rk, ws, _key = self._resolve_group(group)
        if a_local.dtype != torch.bfloat16 or b.dtype != torch.bfloat16:
            raise ValueError(f"allgather_gemm_bf16 requires bfloat16 inputs, got {a_local.dtype}, {b.dtype}")
        if a_local.dim() != 2 or b.dim() != 2:
            raise ValueError("allgather_gemm_bf16 requires 2D tensors")
        m_local, k = int(a_local.shape[0]), int(a_local.shape[1])
        k_b, n = int(b.shape[0]), int(b.shape[1])
        if k != k_b:
            raise ValueError(f"Inner dimension mismatch: A has K={k}, B has K={k_b}")
        if ws == 1:
            self._stats.record_noop("allgather_gemm_bf16")
            return torch.matmul(a_local, b)
        if ws > 8:
            raise ValueError(f"allgather_gemm_bf16 supports world_size <= 8, got {ws}")
        if "tp_allgather_gemm_bf16_tc" not in self._capabilities:
            raise RuntimeError("kcert.distributed: multigpu_core does not expose 'tp_allgather_gemm_bf16_tc'")

        dev = int(a_local.device.index)
        pool = self._get_pool_resolved(pg, rk, ws, _key, dev)
        if not isinstance(pool, _SymmetricStagingPool):
            raise RuntimeError("allgather_gemm_bf16 requires NVLink IPC transport")
        m_global = ws * m_local
        art, loaded, num_ch, req_ep = self._get_hot_kernel(
            (dev, "tp_allgather_gemm_bf16_tc", ws, m_global, n, k, bm, bn, bk, blocks),
            lambda: [
                "compile", "tp_allgather_gemm_bf16_tc", str(ws),
                str(m_global), str(n), str(k), str(bm), str(bn), str(bk), str(blocks),
            ],
            group=pg, pool=pool, default_max_ep=2,
        )
        buf_bytes = max(16, m_global * k * 2)
        pair, bidx = pool.get_stg_bank_pair(buf_bytes)
        stg = pair.stg_allocs[bidx]
        sig_alloc, ep_mgr, ep_base = pool.acquire_signal_epoch(
            num_channels=max(num_ch, 2),
            required_max_ep=max(req_ep, 2),
        )
        a_c = a_local if a_local.is_contiguous() else a_local.contiguous()
        b_c = b if b.is_contiguous() else b.contiguous()
        out_global = torch.empty((m_global, n), dtype=torch.bfloat16, device=f"cuda:{dev}")
        self._fast_launch_7_h2d_i32(
            pool, art, loaded,
            int(a_c.data_ptr()),
            int(b_c.data_ptr()),
            int(out_global.data_ptr()),
            stg.peer_table_ptr,
            sig_alloc.peer_table_ptr,
            rk, ep_base, ep_mgr,
            bank_idx=bidx,
        )
        self._stats.record_certified("tp_allgather_gemm_bf16_tc", fused=True)
        return out_global

    # ------------------------------------------------------------------
    # Phase 8 Certified Mode 1 Region-Fused Collectives
    # ------------------------------------------------------------------

    @staticmethod
    def _float_dtype_tag(dtype: Any) -> str:
        if dtype == torch.float32:
            return "f32"
        if dtype == torch.bfloat16:
            return "bf16"
        if dtype == torch.float16:
            return "f16"
        raise ValueError(f"Mode 1 region-fused kernels require f32/bf16/f16, got {dtype}")

    def fused_rope_allgather(
        self,
        q_local: Any,
        k_local: Any,
        cos_local: Any,
        sin_local: Any,
        *,
        group: Any = None,
    ) -> tuple[Any, Any]:
        """Execute certified Mode 1 ``fused_region_allgather:rope`` on ``(q_local, k_local)``."""
        _forbid_cuda_graph_capture("fused_rope_allgather")
        pg, rk, ws, _key = self._resolve_group(group)
        if q_local.dim() != 4 or k_local.dim() != 4:
            raise ValueError("fused_rope_allgather requires 4D (B, S_local, H, D) q_local and k_local")
        b_q, s_q, h_q, d_q = (int(x) for x in q_local.shape)
        b_k, s_k, h_k, d_k = (int(x) for x in k_local.shape)
        if d_q < 2 or d_q % 2 != 0 or d_k < 2 or d_k % 2 != 0:
            raise ValueError(f"fused_rope_allgather requires even head_dim >= 2, got {d_q}, {d_k}")

        def _normalize_rope_cs(t: Any, b: int, s_local: int, d: int, name: str) -> Any:
            if t.dim() == 4:
                if int(t.shape[2]) != 1:
                    raise ValueError(
                        f"fused_rope_allgather {name} 4D tensor must have head dim=1, got shape {tuple(t.shape)}"
                    )
                t3 = t.squeeze(2)
            elif t.dim() == 2:
                if tuple(int(v) for v in t.shape) != (s_local, d):
                    raise ValueError(
                        f"fused_rope_allgather 2D {name} expected shape ({s_local}, {d}), got {tuple(t.shape)}"
                    )
                t3 = t.unsqueeze(0)
            elif t.dim() == 3:
                t3 = t
            else:
                raise ValueError(
                    f"fused_rope_allgather {name} must be 2D/3D/4D, got {t.dim()}D shape {tuple(t.shape)}"
                )
            if int(t3.shape[0]) == 1 and b >= 1 and int(t3.shape[1]) == s_local and int(t3.shape[2]) == d:
                t3 = t3.expand(b, s_local, d)
            if tuple(int(v) for v in t3.shape) != (b, s_local, d):
                raise ValueError(
                    f"fused_rope_allgather {name} expected shape ({b}, {s_local}, {d}), got {tuple(t3.shape)}"
                )
            return t3

        def _local_rope(x: Any, c: Any, s: Any) -> Any:
            b, s_local, _h, d = (int(v) for v in x.shape)
            c3 = _normalize_rope_cs(c, b, s_local, d, "cos_local")
            s3 = _normalize_rope_cs(s, b, s_local, d, "sin_local")
            hd = d // 2
            rot = torch.cat((-x[..., hd:], x[..., :hd]), dim=-1)
            return (x * c3.unsqueeze(2)) + (rot * s3.unsqueeze(2))

        if ws == 1:
            self._stats.record_noop("fused_region_allgather:rope")
            return _local_rope(q_local, cos_local, sin_local), _local_rope(k_local, cos_local, sin_local)
        if ws > 8:
            raise ValueError(f"fused_rope_allgather supports world_size <= 8, got {ws}")
        if "fused_region_allgather" not in self._capabilities:
            raise RuntimeError("multigpu_core does not expose 'fused_region_allgather'")

        dev = int(q_local.device.index)
        pool = self._get_pool_resolved(pg, rk, ws, _key, dev)
        if not isinstance(pool, _SymmetricStagingPool):
            raise RuntimeError("fused_rope_allgather requires NVLink IPC transport")

        def _run_one(x_loc: Any, c_loc: Any, s_loc: Any) -> Any:
            b, s_local, h, d = (int(v) for v in x_loc.shape)
            dt_tag = self._float_dtype_tag(x_loc.dtype)
            c_t = _normalize_rope_cs(c_loc, b, s_local, d, "cos_local")
            s_t = _normalize_rope_cs(s_loc, b, s_local, d, "sin_local")
            c_c = c_t.to(dtype=x_loc.dtype).contiguous()
            s_c = s_t.to(dtype=x_loc.dtype).contiguous()
            expected_cs_numel = b * s_local * d
            if int(c_c.numel()) != expected_cs_numel or int(s_c.numel()) != expected_cs_numel:
                raise ValueError(
                    f"fused_rope_allgather cos/sin numel mismatch: expected {expected_cs_numel}, "
                    f"got cos={int(c_c.numel())}, sin={int(s_c.numel())}"
                )
            elem_size = int(x_loc.element_size())
            total_elems = b * s_local * h * d
            inner_shard_elems = s_local * h * d
            total_bytes = ws * total_elems * elem_size
            blocks, threads = _choose_grid(total_bytes, ws)

            art, loaded, num_ch, req_ep = self._get_hot_kernel(
                (dev, "fused_region_allgather:rope", ws, dt_tag, blocks, threads),
                lambda: [
                    "compile", "fused_region_allgather", str(ws), "16",
                    str(blocks), str(threads), dt_tag, "rope",
                ],
                group=pg,
                pool=pool,
                default_max_ep=2,
            )
            x_c = x_loc if x_loc.is_contiguous() else x_loc.contiguous()

            out = torch.empty((b, ws * s_local, h, d), dtype=x_loc.dtype, device=x_loc.device)
            pair, bidx = pool.get_stg_bank_pair(max(total_bytes, 16))
            stg = pair.stg_allocs[bidx]
            sig_alloc, ep_mgr, ep_base = pool.acquire_signal_epoch(
                num_channels=num_ch,
                required_max_ep=req_ep,
            )
            self._fast_launch_generic(
                pool, art, loaded,
                [
                    ("pointer", int(x_c.data_ptr())),
                    ("pointer", int(c_c.data_ptr())),
                    ("pointer", int(s_c.data_ptr())),
                    ("pointer", stg.peer_table_ptr),
                    ("pointer", sig_alloc.peer_table_ptr),
                    ("pointer", int(out.data_ptr())),
                    ("i32", rk),
                    ("i32", ep_base),
                    ("i64", int(total_elems)),
                    ("i32", int(h)),
                    ("i32", int(d)),
                    ("i32", int(b)),
                    ("i64", int(inner_shard_elems)),
                ],
                ep_mgr,
                bank_idx=bidx,
            )
            return out

        q_global = _run_one(q_local, cos_local, sin_local)
        k_global = _run_one(k_local, cos_local, sin_local)
        self._stats.record_fused("fused_region_allgather:rope")
        return q_global, k_global

    def fused_rope_allgather_single(
        self,
        x_local: Any,
        cos_local: Any,
        sin_local: Any,
        *,
        group: Any = None,
    ) -> Any:
        """Execute certified Mode 1 ``fused_region_allgather:rope`` on a single 4D tensor ``x_local``."""
        _forbid_cuda_graph_capture("fused_rope_allgather_single")
        pg, rk, ws, _key = self._resolve_group(group)
        if x_local.dim() != 4:
            raise ValueError("fused_rope_allgather_single requires 4D (B, S_local, H, D) x_local")
        b, s_local, h, d = (int(v) for v in x_local.shape)
        if d < 2 or d % 2 != 0:
            raise ValueError(f"fused_rope_allgather_single requires even head_dim >= 2, got {d}")

        def _norm_cs(t: Any) -> Any:
            if t.dim() == 4:
                t3 = t.squeeze(2)
            elif t.dim() == 2:
                t3 = t.unsqueeze(0)
            else:
                t3 = t
            if int(t3.shape[0]) == 1 and b >= 1:
                t3 = t3.expand(b, s_local, d)
            return t3

        if ws == 1:
            c3 = _norm_cs(cos_local)
            s3 = _norm_cs(sin_local)
            hd = d // 2
            rot = torch.cat((-x_local[..., hd:], x_local[..., :hd]), dim=-1)
            self._stats.record_noop("fused_region_allgather:rope")
            return (x_local * c3.unsqueeze(2)) + (rot * s3.unsqueeze(2))
        if ws > 8:
            raise ValueError(f"fused_rope_allgather_single supports world_size <= 8, got {ws}")
        if "fused_region_allgather" not in self._capabilities:
            raise RuntimeError("multigpu_core does not expose 'fused_region_allgather'")
        dev = int(x_local.device.index)
        pool = self._get_pool_resolved(pg, rk, ws, _key, dev)
        if not isinstance(pool, _SymmetricStagingPool):
            raise RuntimeError("fused_rope_allgather_single requires NVLink IPC transport")
        dt_tag = self._float_dtype_tag(x_local.dtype)
        c_c = _norm_cs(cos_local).to(dtype=x_local.dtype).contiguous()
        s_c = _norm_cs(sin_local).to(dtype=x_local.dtype).contiguous()
        elem_size = int(x_local.element_size())
        total_elems = b * s_local * h * d
        inner_shard_elems = s_local * h * d
        total_bytes = ws * total_elems * elem_size
        blocks, threads = _choose_grid(total_bytes, ws)
        art, loaded, num_ch, req_ep = self._get_hot_kernel(
            (dev, "fused_region_allgather:rope", ws, dt_tag, blocks, threads),
            lambda: ["compile", "fused_region_allgather", str(ws), "16", str(blocks), str(threads), dt_tag, "rope"],
            group=pg, pool=pool, default_max_ep=2,
        )
        x_c = x_local if x_local.is_contiguous() else x_local.contiguous()
        out = torch.empty((b, ws * s_local, h, d), dtype=x_local.dtype, device=x_local.device)
        pair, bidx = pool.get_stg_bank_pair(max(total_bytes, 16))
        stg = pair.stg_allocs[bidx]
        sig_alloc, ep_mgr, ep_base = pool.acquire_signal_epoch(
            num_channels=num_ch, required_max_ep=req_ep,
        )
        self._fast_launch_generic(
            pool, art, loaded,
            [
                ("pointer", int(x_c.data_ptr())),
                ("pointer", int(c_c.data_ptr())),
                ("pointer", int(s_c.data_ptr())),
                ("pointer", stg.peer_table_ptr),
                ("pointer", sig_alloc.peer_table_ptr),
                ("pointer", int(out.data_ptr())),
                ("i32", rk),
                ("i32", ep_base),
                ("i64", int(total_elems)),
                ("i32", int(h)),
                ("i32", int(d)),
                ("i32", int(b)),
                ("i64", int(inner_shard_elems)),
            ],
            ep_mgr,
            bank_idx=bidx,
        )
        self._stats.record_fused("fused_region_allgather:rope")
        return out

    def fused_adam_allgather(
        self,
        grad_shard: Any,
        master_shard: Any,
        exp_avg: Any,
        exp_avg_sq: Any,
        lr: float,
        beta1: float,
        beta2: float,
        eps: float,
        step: int,
        *,
        mutate_state: bool = False,
        group: Any = None,
    ) -> Any:
        """Execute certified Mode 1 ``fused_region_allgather:adam``."""
        _forbid_cuda_graph_capture("fused_adam_allgather")
        if isinstance(step, bool) or int(step) < 1:
            raise ValueError(f"fused_adam_allgather requires step >= 1, got {step!r}")
        if not (
            grad_shard.shape == master_shard.shape == exp_avg.shape == exp_avg_sq.shape
            and int(grad_shard.numel()) == int(master_shard.numel()) == int(exp_avg.numel()) == int(exp_avg_sq.numel())
        ):
            raise ValueError(
                f"fused_adam_allgather requires matching tensor shapes, got "
                f"grad={tuple(grad_shard.shape)}, master={tuple(master_shard.shape)}, "
                f"exp_avg={tuple(exp_avg.shape)}, exp_avg_sq={tuple(exp_avg_sq.shape)}"
            )
        pg, rk, ws, _key = self._resolve_group(group)
        nelems = int(grad_shard.numel())
        bc1_inv = float(1.0 / (1.0 - math.pow(float(beta1), int(step))))
        bc2_inv = float(1.0 / (1.0 - math.pow(float(beta2), int(step))))
        out_shape = (
            (ws * int(master_shard.shape[0]), *(int(d) for d in master_shard.shape[1:]))
            if master_shard.dim() >= 1
            else (ws,)
        )

        if ws == 1:
            m = exp_avg if mutate_state else exp_avg.clone()
            v = exp_avg_sq if mutate_state else exp_avg_sq.clone()
            w = master_shard if mutate_state else master_shard.clone()
            if nelems > 0:
                m.mul_(beta1).add_(grad_shard, alpha=1.0 - beta1)
                v.mul_(beta2).addcmul_(grad_shard, grad_shard, value=1.0 - beta2)
                w.add_((m * bc1_inv).div((v * bc2_inv).sqrt().add(eps)).mul(-lr))
            self._stats.record_noop("fused_region_allgather:adam")
            return w.reshape(master_shard.shape)
        if nelems == 0:
            self._stats.record_noop("fused_region_allgather:adam")
            return torch.empty(out_shape, dtype=master_shard.dtype, device=master_shard.device)
        if ws > 8:
            raise ValueError(f"fused_adam_allgather supports world_size <= 8, got {ws}")
        if "fused_region_allgather" not in self._capabilities:
            raise RuntimeError("multigpu_core does not expose 'fused_region_allgather'")

        dt_tag = self._float_dtype_tag(master_shard.dtype)
        elem_size = int(master_shard.element_size())
        dev = int(grad_shard.device.index)
        pool = self._get_pool_resolved(pg, rk, ws, _key, dev)
        if not isinstance(pool, _SymmetricStagingPool):
            raise RuntimeError("fused_adam_allgather requires NVLink IPC transport")

        total_bytes = ws * nelems * elem_size
        blocks, threads = _choose_grid(total_bytes, ws)
        art, loaded, num_ch, req_ep = self._get_hot_kernel(
            (dev, "fused_region_allgather:adam", ws, dt_tag, blocks, threads),
            lambda: [
                "compile", "fused_region_allgather", str(ws), "16",
                str(blocks), str(threads), dt_tag, "adam",
            ],
            group=pg,
            pool=pool,
            default_max_ep=2,
        )

        g_c = grad_shard.to(dtype=master_shard.dtype).contiguous()
        if mutate_state:
            m_c = exp_avg if (exp_avg.is_contiguous() and exp_avg.dtype == master_shard.dtype) else exp_avg.to(dtype=master_shard.dtype).contiguous()
            v_c = exp_avg_sq if (exp_avg_sq.is_contiguous() and exp_avg_sq.dtype == master_shard.dtype) else exp_avg_sq.to(dtype=master_shard.dtype).contiguous()
            w_c = master_shard if master_shard.is_contiguous() else master_shard.contiguous()
        else:
            m_c = exp_avg.to(dtype=master_shard.dtype).clone().contiguous()
            v_c = exp_avg_sq.to(dtype=master_shard.dtype).clone().contiguous()
            w_c = master_shard.clone().contiguous()

        gathered = torch.empty(out_shape, dtype=master_shard.dtype, device=master_shard.device)
        pair, bidx = pool.get_stg_bank_pair(max(total_bytes, 16))
        stg = pair.stg_allocs[bidx]
        sig_alloc, ep_mgr, ep_base = pool.acquire_signal_epoch(
            num_channels=num_ch,
            required_max_ep=req_ep,
        )
        self._fast_launch_generic(
            pool, art, loaded,
            [
                ("pointer", int(g_c.data_ptr())),
                ("pointer", int(m_c.data_ptr())),
                ("pointer", int(v_c.data_ptr())),
                ("pointer", int(w_c.data_ptr())),
                ("pointer", stg.peer_table_ptr),
                ("pointer", sig_alloc.peer_table_ptr),
                ("pointer", int(gathered.data_ptr())),
                ("i32", rk),
                ("i32", ep_base),
                ("i64", int(nelems)),
                ("f32", float(beta1)),
                ("f32", float(beta2)),
                ("f32", float(bc1_inv)),
                ("f32", float(bc2_inv)),
                ("f32", float(lr)),
                ("f32", float(eps)),
            ],
            ep_mgr,
            bank_idx=bidx,
        )
        if mutate_state:
            if m_c is not exp_avg:
                exp_avg.copy_(m_c, non_blocking=True)
            if v_c is not exp_avg_sq:
                exp_avg_sq.copy_(v_c, non_blocking=True)
            if w_c is not master_shard:
                master_shard.copy_(w_c, non_blocking=True)
        self._stats.record_fused("fused_region_allgather:adam")
        return gathered

    def fused_alltoall_fp8_dequant(
        self,
        local_y: Any,
        local_s: Any,
        block_size: int = 128,
        *,
        out_dtype: Any = None,
        group: Any = None,
    ) -> Any:
        """Execute certified Mode 1 ``fused_region_alltoall:fp8_dequant`` (4x less NVLink traffic)."""
        _forbid_cuda_graph_capture("fused_alltoall_fp8_dequant")
        if out_dtype is None:
            out_dtype = torch.float32
        pg, rk, ws, _key = self._resolve_group(group)
        bs = int(block_size)
        if bs <= 0:
            raise ValueError(f"block_size must be positive, got {bs}")
        allowed_fp8 = {torch.uint8} | (
            {torch.float8_e4m3fn} if hasattr(torch, "float8_e4m3fn") else set()
        )
        if local_y.dtype not in allowed_fp8:
            raise ValueError(
                f"Unsupported FP8 input dtype {local_y.dtype}; expected float8_e4m3fn or uint8"
            )
        if local_y.dim() < 1 or int(local_y.shape[0]) % ws != 0:
            raise ValueError(
                f"fused_alltoall_fp8_dequant requires local_y.dim() >= 1 with shape[0] divisible by ws={ws}, "
                f"got shape {tuple(local_y.shape)}"
            )
        out_shape = tuple(local_y.shape)
        num_elements = int(local_y.numel())
        if num_elements == 0:
            self._stats.record_noop("fused_region_alltoall:fp8_dequant")
            return torch.empty(out_shape, dtype=out_dtype, device=local_y.device)
        if ws == 1:
            req_scales = (num_elements + bs - 1) // bs
            if int(local_s.numel()) < req_scales:
                raise ValueError(
                    f"fused_alltoall_fp8_dequant requires at least {req_scales} scales, got {int(local_s.numel())}"
                )
            y_f = local_y.view(torch.float8_e4m3fn).float() if local_y.dtype == torch.uint8 else local_y.float()
            s_exp = local_s.reshape(-1)[:req_scales].repeat_interleave(bs)[:num_elements].reshape(local_y.shape)
            self._stats.record_noop("fused_region_alltoall:fp8_dequant")
            return (y_f * s_exp).to(dtype=out_dtype)
        if ws > 8:
            raise ValueError(f"fused_alltoall_fp8_dequant supports world_size <= 8, got {ws}")
        if "fused_region_alltoall" not in self._capabilities:
            raise RuntimeError("multigpu_core does not expose 'fused_region_alltoall'")

        chunk_elems = num_elements // ws
        if num_elements % ws != 0 or chunk_elems % bs != 0:
            raise ValueError(
                f"fused_alltoall_fp8_dequant requires numel={num_elements} divisible by ws={ws} "
                f"and chunk_elems={chunk_elems} divisible by block_size={bs}"
            )
        n_scales_per_chunk = chunk_elems // bs
        if int(local_s.numel()) < ws * n_scales_per_chunk:
            raise ValueError(
                f"fused_alltoall_fp8_dequant requires local_s.numel() >= {ws * n_scales_per_chunk}, "
                f"got {int(local_s.numel())}"
            )
        dt_tag = self._float_dtype_tag(out_dtype)
        dev = int(local_y.device.index)
        pool = self._get_pool_resolved(pg, rk, ws, _key, dev)
        if not isinstance(pool, _SymmetricStagingPool):
            raise RuntimeError("fused_alltoall_fp8_dequant requires NVLink IPC transport")

        scale_bytes = n_scales_per_chunk * 4
        slot_bytes = ((chunk_elems + 15) & ~15) + ((scale_bytes + 15) & ~15)
        stg_bytes = max(ws * slot_bytes, 16)
        blocks, threads = _choose_grid(stg_bytes, ws)

        art, loaded, num_ch, req_ep = self._get_hot_kernel(
            (dev, "fused_region_alltoall:fp8_dequant", ws, dt_tag, blocks, threads),
            lambda: [
                "compile", "fused_region_alltoall", str(ws), "16",
                str(blocks), str(threads), dt_tag, "fp8_dequant",
            ],
            group=pg,
            pool=pool,
            default_max_ep=2,
        )
        y_u8 = local_y.contiguous().reshape(-1).view(torch.uint8)
        s_f32 = local_s.contiguous().reshape(-1).to(torch.float32)
        out = torch.empty(out_shape, dtype=out_dtype, device=local_y.device)

        pair, bidx = pool.get_stg_bank_pair(stg_bytes)
        stg = pair.stg_allocs[bidx]
        sig_alloc, ep_mgr, ep_base = pool.acquire_signal_epoch(
            num_channels=num_ch,
            required_max_ep=req_ep,
        )
        self._fast_launch_generic(
            pool, art, loaded,
            [
                ("pointer", int(y_u8.data_ptr())),
                ("pointer", int(s_f32.data_ptr())),
                ("pointer", stg.peer_table_ptr),
                ("pointer", sig_alloc.peer_table_ptr),
                ("pointer", int(out.data_ptr())),
                ("i32", rk),
                ("i32", ep_base),
                ("i64", int(chunk_elems)),
                ("i64", int(bs)),
            ],
            ep_mgr,
            bank_idx=bidx,
        )
        self._stats.record_fused("fused_region_alltoall:fp8_dequant")
        return out

    def fused_allgather_fp8_dequant(
        self,
        local_y: Any,
        local_s: Any,
        block_size: int,
        *,
        out_dtype: Any = None,
        group: Any = None,
    ) -> Any:
        """Execute certified Mode 1 ``fused_region_allgather:fp8_dequant`` (compressed FP8 gather + dequant)."""
        _forbid_cuda_graph_capture("fused_allgather_fp8_dequant")
        if out_dtype is None:
            out_dtype = torch.bfloat16
        pg, rk, ws, _key = self._resolve_group(group)
        bs = int(block_size)
        if bs <= 0:
            raise ValueError(f"block_size must be positive, got {bs}")
        allowed_fp8 = {torch.uint8} | (
            {torch.float8_e4m3fn} if hasattr(torch, "float8_e4m3fn") else set()
        )
        if local_y.dtype not in allowed_fp8:
            raise ValueError(
                f"Unsupported FP8 input dtype {local_y.dtype}; expected float8_e4m3fn or uint8"
            )
        nelems = int(local_y.numel())
        out_shape = (ws * local_y.shape[0], *local_y.shape[1:]) if local_y.dim() >= 1 else (ws,)
        if nelems == 0:
            self._stats.record_noop("fused_region_allgather:fp8_dequant")
            return torch.empty(out_shape, dtype=out_dtype, device=local_y.device)
        n_scales = (nelems + bs - 1) // bs
        if int(local_s.numel()) < n_scales:
            raise ValueError(
                f"fused_allgather_fp8_dequant requires local_s.numel() >= {n_scales}, got {int(local_s.numel())}"
            )
        if ws == 1:
            y_f = local_y.view(torch.float8_e4m3fn).float() if local_y.dtype == torch.uint8 else local_y.float()
            s_exp = local_s.reshape(-1)[:n_scales].repeat_interleave(bs)[:nelems].reshape(local_y.shape)
            self._stats.record_noop("fused_region_allgather:fp8_dequant")
            return (y_f * s_exp).to(dtype=out_dtype)
        if ws > 8:
            raise ValueError(f"fused_allgather_fp8_dequant supports world_size <= 8, got {ws}")
        if "fused_region_allgather" not in self._capabilities:
            raise RuntimeError("multigpu_core does not expose 'fused_region_allgather'")

        dt_tag = self._float_dtype_tag(out_dtype)
        dev = int(local_y.device.index)
        pool = self._get_pool_resolved(pg, rk, ws, _key, dev)
        if not isinstance(pool, _SymmetricStagingPool):
            raise RuntimeError("fused_allgather_fp8_dequant requires NVLink IPC transport")

        scale_bytes = n_scales * 4
        slot_bytes = ((nelems + 15) & ~15) + ((scale_bytes + 15) & ~15)
        stg_bytes = max(ws * slot_bytes, 16)
        blocks, threads = _choose_grid(stg_bytes, ws)

        art, loaded, num_ch, req_ep = self._get_hot_kernel(
            (dev, "fused_region_allgather:fp8_dequant", ws, dt_tag, blocks, threads),
            lambda: [
                "compile", "fused_region_allgather", str(ws), "16",
                str(blocks), str(threads), dt_tag, "fp8_dequant",
            ],
            group=pg,
            pool=pool,
            default_max_ep=2,
        )
        y_u8 = local_y.contiguous().reshape(-1).view(torch.uint8)
        s_f32 = local_s.contiguous().reshape(-1).to(torch.float32)
        out = torch.empty(out_shape, dtype=out_dtype, device=local_y.device)

        pair, bidx = pool.get_stg_bank_pair(stg_bytes)
        stg = pair.stg_allocs[bidx]
        sig_alloc, ep_mgr, ep_base = pool.acquire_signal_epoch(
            num_channels=num_ch,
            required_max_ep=req_ep,
        )
        self._fast_launch_generic(
            pool, art, loaded,
            [
                ("pointer", int(y_u8.data_ptr())),
                ("pointer", int(s_f32.data_ptr())),
                ("pointer", stg.peer_table_ptr),
                ("pointer", sig_alloc.peer_table_ptr),
                ("pointer", int(out.data_ptr())),
                ("i32", rk),
                ("i32", ep_base),
                ("i64", int(nelems)),
                ("i64", int(bs)),
            ],
            ep_mgr,
            bank_idx=bidx,
        )
        self._stats.record_fused("fused_region_allgather:fp8_dequant")
        return out

    def fused_allreduce_region(
        self,
        x: Any,
        *,
        pro_reg: str = "id",
        epi_reg: str = "id",
        reduce_op: str = "sum",
        scale: float = 1.0,
        bias: float = 0.0,
        fp16_max_abs: int | None = None,
        group: Any = None,
        out: Any = None,
    ) -> Any:
        """Execute certified Mode 1 ``fused_region_allreduce`` with prologue/epilogue region ops."""
        _forbid_cuda_graph_capture("fused_allreduce_region")
        pg, rk, ws, _key = self._resolve_group(group)
        nelems = int(x.numel())
        fp16_max = int(self.fp16_max_abs_sum if fp16_max_abs is None else fp16_max_abs)

        def _apply_reg_local(t: Any, reg: str) -> Any:
            r = reg.lower()
            if r in ("id", "identity"):
                return t
            if r == "affine":
                return (t.float() * float(scale) + float(bias)).to(t.dtype)
            if r == "relu":
                return torch.relu(t)
            if r == "square":
                return (t.float() * t.float()).to(t.dtype)
            if r == "abs":
                return torch.abs(t)
            raise ValueError(f"Unsupported fused_allreduce_region op: {reg!r}")

        if ws == 1 or nelems == 0:
            self._stats.record_noop(f"fused_region_allreduce:{pro_reg}+{epi_reg}")
            return _apply_reg_local(_apply_reg_local(x, pro_reg), epi_reg)
        if ws > 8:
            raise ValueError(f"fused_allreduce_region supports world_size <= 8, got {ws}")
        if "fused_region_allreduce" not in self._capabilities:
            raise RuntimeError("multigpu_core does not expose 'fused_region_allreduce'")

        dt_tag = self._typed_dtype_name_for_backend(x.dtype)
        if dt_tag is None:
            raise ValueError(f"fused_allreduce_region unsupported dtype: {x.dtype}")
        if dt_tag == "f16" and reduce_op.lower() == "sum" and pro_reg.lower() == "square":
            if fp16_max <= 0 or ws * (fp16_max * fp16_max) > 65504:
                raise ValueError(
                    f"fused_allreduce_region FP16 square+sum overflow guard rejected "
                    f"fp16_max={fp16_max} for world_size={ws} "
                    f"(must satisfy ws * (fp16_max * fp16_max) <= 65504)"
                )

        max_chunk_elems = max(1, (8 * 1024 * 1024) // int(x.element_size()))
        if nelems > max_chunk_elems:
            flat_in = x.contiguous().view(-1)
            flat_out = torch.empty_like(flat_in)
            off = 0
            while off < nelems:
                sz = min(max_chunk_elems, nelems - off)
                flat_out[off : off + sz] = self.fused_allreduce_region(
                    flat_in[off : off + sz],
                    pro_reg=pro_reg,
                    epi_reg=epi_reg,
                    reduce_op=reduce_op,
                    scale=scale,
                    bias=bias,
                    fp16_max_abs=fp16_max,
                    group=pg,
                )
                off += sz
            return flat_out.view(x.shape)

        elem_size = int(x.element_size())
        total_bytes = nelems * elem_size
        dev = int(x.device.index)
        pool = self._get_pool_resolved(pg, rk, ws, _key, dev)
        if not isinstance(pool, _SymmetricStagingPool):
            raise RuntimeError("fused_allreduce_region requires NVLink IPC transport")

        blocks, threads = _choose_grid(total_bytes, ws)
        art, loaded, num_ch, req_ep = self._get_hot_kernel(
            (
                dev, "fused_region_allreduce", ws, nelems, blocks, threads,
                dt_tag, reduce_op, fp16_max, pro_reg, epi_reg,
            ),
            lambda: [
                "compile", "fused_region_allreduce", str(ws), str(nelems),
                str(blocks), str(threads), dt_tag, reduce_op,
                str(fp16_max), pro_reg, epi_reg,
            ],
            group=pg,
            pool=pool,
            default_max_ep=2,
        )
        pair, bidx = pool.get_bank_pair(max((nelems + ws) * elem_size, 16))
        out_alloc = pair.out_allocs[bidx]
        combined_tbl = pair.combined_tables[bidx]
        sig_alloc, ep_mgr, ep_base = pool.acquire_signal_epoch(
            num_channels=num_ch,
            required_max_ep=req_ep,
        )
        in_c = x if x.is_contiguous() else x.contiguous()
        if out is not None and out.is_contiguous() and out.dtype == x.dtype and out.device == x.device and int(out.numel()) == nelems:
            out_t = out
        else:
            out_t = torch.empty(x.shape, dtype=x.dtype, device=x.device)
        self._fast_launch_generic(
            pool, art, loaded,
            [
                ("pointer", int(in_c.data_ptr())),
                ("pointer", out_alloc.local_ptr),
                ("pointer", int(combined_tbl.data_ptr())),
                ("pointer", sig_alloc.peer_table_ptr),
                ("i32", rk),
                ("i32", ep_base),
                ("f32", float(scale)),
                ("f32", float(bias)),
            ],
            ep_mgr,
            copy_dst=int(out_t.data_ptr()),
            copy_src=out_alloc.local_ptr,
            copy_bytes=total_bytes,
            bank_idx=bidx,
        )
        self._stats.record_fused(f"fused_region_allreduce:{pro_reg}+{epi_reg}")
        return out_t


__all__ = [
    "CollectivesMixin",
    "ProvenanceStats",
    "_ranges_disjoint",
    "_resolve_facade_attr",
    "_tensors_disjoint",
]
