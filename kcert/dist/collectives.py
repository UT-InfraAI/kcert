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
import sys
from typing import Any, Sequence

from kcert.dist.pools import (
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
from runtime.launch.multigpu_ipc import IpcSymmetricAllocation


def _resolve_facade_attr(name: str, default: Any) -> Any:
    """Allow tests that ``monkeypatch.setattr(kcert.distributed, name, ...)`` to take effect."""
    mod = sys.modules.get("kcert.distributed")
    return getattr(mod, name, default) if mod is not None else default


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
# Collective dispatch mixin
# ---------------------------------------------------------------------------


class CollectivesMixin:
    """All ``torch.distributed`` collectives, IBGDA dispatch, and fused Path A ops."""

    # ------------------------------------------------------------------
    # Shared guard helpers
    # ------------------------------------------------------------------

    def _is_ibgda_group(self, key: tuple[int, ...]) -> bool:
        return self.transport == "ibgda" or isinstance(self._pools.get(key), _IbgdaPool)

    def _current_cuda_stream(self, device_id: int) -> tuple[Any, int]:
        if torch is not None and torch.cuda.is_available():
            stream = torch.cuda.current_stream(device_id)
            return stream, int(stream.cuda_stream)
        return None, 0

    def _aligned16_src_ptr(self, pool: _SymmetricStagingPool, tensor: Any) -> tuple[int, Any]:
        if tensor.is_contiguous() and (int(tensor.data_ptr()) % 16 == 0):
            return int(tensor.data_ptr()), tensor
        src_u8 = _ensure_aligned16_u8(pool, tensor.contiguous().reshape(-1).view(torch.uint8))
        return int(src_u8.data_ptr()), src_u8

    def _all_ranks_fit_varlen_cap(
        self,
        pool: _SymmetricStagingPool,
        pg: Any,
        fits_local: bool,
    ) -> bool:
        """All-rank consensus so every rank chooses the exact same varlen kernel protocol."""
        if pool.world_size <= 1 or dist is None or not dist.is_initialized():
            return bool(fits_local)
        fit_t = getattr(pool, "_varlen_fit_t", None)
        if fit_t is None:
            fit_t = torch.empty((1,), dtype=torch.int32, device=f"cuda:{pool.device_id}")
            pool._varlen_fit_t = fit_t
        fit_t.fill_(1 if fits_local else 0)
        with _internal_dist_guard():
            orig_ar = _ORIG_DIST_FUNCS.get("all_reduce", dist.all_reduce)
            orig_ar(fit_t, op=dist.ReduceOp.MIN, group=pg)
        return bool(fit_t.item() == 1)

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
    ) -> IpcSymmetricAllocation:
        """Fast pointer-only ``allgather_bytes`` (``w * shard_bytes <= 8 MiB``)."""
        w = pool.world_size
        total_bytes = w * shard_bytes
        blocks, threads = _choose_grid(total_bytes, w)
        art, loaded, num_ch, req_ep = self._get_hot_kernel(
            (pool.device_id, "allgather_bytes", w, total_bytes, blocks, threads),
            lambda: ["compile", "allgather_bytes", str(w), str(total_bytes), str(blocks), str(threads)],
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

    def _exec_allgather_bytes(
        self,
        pool: _SymmetricStagingPool,
        group: Any,
        src_u8: Any,
        dst_u8: Any,
        shard_bytes: int,
    ) -> None:
        """Certified all-gather of ``shard_bytes`` raw bytes per rank via ``allgather_bytes``."""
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
        src_aligned = _ensure_aligned16_u8(pool, src_u8)
        dst_contig = dst_u8.is_contiguous()
        stg = self._exec_allgather_bytes_ptrs(
            pool,
            group,
            int(src_aligned.data_ptr()),
            int(dst_u8.data_ptr()) if dst_contig else 0,
            shard_bytes,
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
    ) -> IpcSymmetricAllocation:
        """Certified 2-sync single-shot variable-length alltoall via ``alltoall_varlen_bytes``."""
        w = pool.world_size
        blocks, threads = 64, 256
        art, loaded, num_ch, req_ep = self._get_hot_kernel(
            (pool.device_id, "alltoall_varlen_bytes", w, blocks, threads),
            lambda: ["compile", "alltoall_varlen_bytes", str(w), "16", str(blocks), str(threads)],
            group=group,
            pool=pool,
            default_max_ep=2,
        )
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
    ) -> None:
        """Certified all-to-all byte exchange via ``alltoall_bytes`` (auto-windowed above cap)."""
        w = pool.world_size
        src_u8 = _ensure_aligned16_u8(pool, src_u8)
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
                dst_slice = (
                    dst_u8[win_start : min(win_end, dst_total)]
                    if win_start < dst_total
                    else dst_u8[:0]
                )
                self._exec_alltoall_bytes(
                    pool, group, src_u8, dst_slice, w_src_t, w_dst_t, w_cnt_t, win_len
                )
                win_start = win_end
            return

        blocks, threads = _choose_grid(max(max_bytes, 4096), w)
        bucket = _next_bucket_bytes(max(max_bytes, 16), min_bucket=4096)
        art, loaded, num_ch, req_ep = self._get_hot_kernel(
            (pool.device_id, "alltoall_bytes", w, blocks, threads),
            lambda: ["compile", "alltoall_bytes", str(w), "16", str(blocks), str(threads)],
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
    ) -> None:
        """Execute 4x-ILP ``twoshot_allreduce*`` fast path on aligned 4K..4M f32/bf16/f16 SUM.

        Kept exclusively for this aligned range because 2x A100 benchmarks show
        ``twoshot_allreduce_bf16`` (71.7 us) and ``twoshot_allreduce_f16`` (72.7 us)
        outperform ``allreduce_typed`` (117.8 us / 206.9 us) by 1.64x-2.85x.
        """
        w = pool.world_size
        elem_size = int(tensor.element_size())
        total_bytes = n_elems * elem_size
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
            if (int(flat_in.data_ptr()) % 16) == 0:
                in_ptr = int(flat_in.data_ptr())
            else:
                scratch_u8 = pool.get_local_scratch_u8(total_bytes)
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
    ) -> Any:
        pg, _rk, ws, _key = self._resolve_group(group)
        if ws == 1 or int(tensor.numel()) == 0:
            if _record_stats:
                self._stats.record_noop("all_reduce")
            return self._wrap_async(async_op, tensor.device.index if tensor.is_cuda else 0)
        if not self._ws_supported(ws, _key):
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
        pool = self._get_pool_resolved(pg, _rk, ws, _key, dev)
        if isinstance(pool, _IbgdaPool):
            self._exec_ibgda_allreduce(pool, tensor, dt_str, op_str)
            if _record_stats:
                self._stats.record_certified("all_reduce")
            return self._wrap_async(async_op, dev)

        elem_size = int(tensor.element_size())
        tensor_contig = tensor.is_contiguous()

        # Fast 4x-ILP 128-bit path: twoshot_allreduce* for aligned 4K..4M SUM
        if op_str == "sum" and tensor.dtype in (torch.float32, torch.bfloat16, torch.float16):
            vec_elems = 4 if tensor.dtype == torch.float32 else 8
            subcmd = (
                "twoshot_allreduce"
                if tensor.dtype == torch.float32
                else ("twoshot_allreduce_bf16" if tensor.dtype == torch.bfloat16 else "twoshot_allreduce_f16")
            )
            if (
                subcmd in self._capabilities
                and 4096 <= n_elems <= 4 * 1024 * 1024
                and n_elems % (ws * vec_elems) == 0
            ):
                self._exec_twoshot_allreduce_fastpath(pool, pg, tensor, n_elems, subcmd)
                if _record_stats:
                    self._stats.record_certified("all_reduce")
                return self._wrap_async(async_op, dev)

        if "allreduce_typed" not in self._capabilities:
            return self._fallback(
                "all_reduce",
                f"subcommand_unavailable:allreduce_typed({dt_str},{op_str})",
                tensor,
                op=op,
                group=group,
                async_op=async_op,
            )

        max_chunk_elems = 4 * 1024 * 1024
        if n_elems > max_chunk_elems:
            flat = tensor.contiguous().view(-1)
            off = 0
            while off < n_elems:
                sz = min(max_chunk_elems, n_elems - off)
                self.all_reduce(flat[off : off + sz], op=op, group=pg, async_op=False, _record_stats=False)
                off += sz
            if not tensor_contig:
                tensor.copy_(flat.view(tensor.shape), non_blocking=True)
            if _record_stats:
                self._stats.record_certified("all_reduce")
            return self._wrap_async(async_op, dev)

        total_bytes = n_elems * elem_size
        blocks, threads = _choose_grid(total_bytes, ws)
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
        if _record_stats:
            self._stats.record_certified("all_reduce")
        return self._wrap_async(async_op, dev)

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
        if not self._ws_supported(ws, _key):
            return self._fallback(
                "all_gather_into_tensor", "world_size_gt_8",
                output_tensor, input_tensor, group=group, async_op=async_op,
            )
        if not (output_tensor.is_cuda and input_tensor.is_cuda):
            return self._fallback(
                "all_gather_into_tensor", "cpu_tensor",
                output_tensor, input_tensor, group=group, async_op=async_op,
            )

        dev = int(output_tensor.device.index)
        pool = self._get_pool_resolved(pg, _rk, ws, _key, dev)
        out_contig = output_tensor.is_contiguous()
        if isinstance(pool, _IbgdaPool):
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
            self._stats.record_certified("all_gather_into_tensor")
            return self._wrap_async(async_op, dev)

        if "allgather_bytes" not in self._capabilities:
            return self._fallback(
                "all_gather_into_tensor", "subcommand_unavailable:allgather_bytes",
                output_tensor, input_tensor, group=group, async_op=async_op,
            )

        if (
            ws * shard_bytes <= 8 * 1024 * 1024
            and out_contig
            and input_tensor.is_contiguous()
            and (int(input_tensor.data_ptr()) % 16 == 0)
        ):
            self._exec_allgather_bytes_ptrs(
                pool, pg, int(input_tensor.data_ptr()), int(output_tensor.data_ptr()), shard_bytes
            )
            self._stats.record_certified("all_gather_into_tensor")
            return self._wrap_async(async_op, dev)

        src_u8 = input_tensor.contiguous().reshape(-1).view(torch.uint8)
        dst_u8 = (
            output_tensor.reshape(-1).view(torch.uint8)
            if out_contig
            else torch.empty((ws * shard_bytes,), dtype=torch.uint8, device=f"cuda:{dev}")
        )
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
        if not self._ws_supported(ws, _key):
            return self._fallback("all_gather", "world_size_gt_8", tensor_list, tensor, group=group, async_op=async_op)
        if not tensor.is_cuda or any(not t.is_cuda for t in tensor_list):
            return self._fallback("all_gather", "cpu_tensor", tensor_list, tensor, group=group, async_op=async_op)

        dev = int(tensor.device.index)
        is_varlen = len(out_sizes) == ws and (len(set(out_sizes)) > 1 or out_sizes[0] != shard_bytes)
        if is_varlen:
            if self._is_ibgda_group(_key):
                return self._fallback(
                    "all_gather", "ibgda_unsupported_op:all_gather_varlen",
                    tensor_list, tensor, group=group, async_op=async_op,
                )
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

        pool = self._get_pool_resolved(pg, _rk, ws, _key, dev)
        if isinstance(pool, _IbgdaPool):
            src_u8 = tensor.contiguous().reshape(-1).view(torch.uint8)
            gathered_u8 = torch.empty((ws * shard_bytes,), dtype=torch.uint8, device=f"cuda:{dev}")
            self._exec_ibgda_allgather_bytes(pool, src_u8, gathered_u8, shard_bytes)
        else:
            if "allgather_bytes" not in self._capabilities:
                return self._fallback(
                    "all_gather", "subcommand_unavailable:allgather_bytes",
                    tensor_list, tensor, group=group, async_op=async_op,
                )
            if ws * shard_bytes <= 8 * 1024 * 1024:
                src_ptr, _src_keepalive = self._aligned16_src_ptr(pool, tensor)
                stg = self._exec_allgather_bytes_ptrs(pool, pg, src_ptr, 0, shard_bytes)
                gathered_u8 = self._alloc_u8_view(stg)[: ws * shard_bytes]
            else:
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
        *,
        _record_stats: bool = True,
    ) -> Any:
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
        if self._is_ibgda_group(_key):
            return self._fallback(
                "reduce_scatter_tensor", "ibgda_unsupported_op:reduce_scatter_tensor",
                output, input, op=op, group=group, async_op=async_op,
            )
        if ws > 8:
            return self._fallback(
                "reduce_scatter_tensor", "world_size_gt_8",
                output, input, op=op, group=group, async_op=async_op,
            )
        if not (output.is_cuda and input.is_cuda):
            return self._fallback(
                "reduce_scatter_tensor", "cpu_tensor",
                output, input, op=op, group=group, async_op=async_op,
            )

        total_elems = int(input.numel())
        if total_elems % ws != 0 or out_elems != total_elems // ws:
            return self._fallback(
                "reduce_scatter_tensor", "uneven_reducescatter_numel",
                output, input, op=op, group=group, async_op=async_op,
            )

        op_str = _reduce_op_name(op)
        dt_str = _typed_dtype_name(input.dtype)
        if op_str is None:
            return self._fallback(
                "reduce_scatter_tensor", f"unsupported_reduce_op:{op}",
                output, input, op=op, group=group, async_op=async_op,
            )
        if dt_str is None or output.dtype != input.dtype:
            return self._fallback(
                "reduce_scatter_tensor", f"unsupported_dtype:{input.dtype}",
                output, input, op=op, group=group, async_op=async_op,
            )

        dev = int(output.device.index)
        pool = self._get_pool_resolved(pg, rk, ws, _key, dev)
        if isinstance(pool, _IbgdaPool):
            return self._fallback(
                "reduce_scatter_tensor", "ibgda_unsupported_op:reduce_scatter_tensor",
                output, input, op=op, group=group, async_op=async_op,
            )
        if "reducescatter_typed" not in self._capabilities:
            return self._fallback(
                "reduce_scatter_tensor", f"subcommand_unavailable:reducescatter_typed({dt_str},{op_str})",
                output, input, op=op, group=group, async_op=async_op,
            )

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
                self.reduce_scatter_tensor(
                    out_flat[off : off + sz], in_2d[:, off : off + sz].contiguous(),
                    op=op, group=pg, async_op=False, _record_stats=False,
                )
                off += sz
            if not out_contig:
                output.copy_(out_flat.view(output.shape), non_blocking=True)
            if _record_stats:
                self._stats.record_certified("reduce_scatter_tensor")
            return self._wrap_async(async_op, dev)

        elem_size = int(input.element_size())
        total_bytes = total_elems * elem_size
        out_bytes = out_elems * elem_size
        blocks, threads = _choose_grid(total_bytes, ws)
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
            scratch_out = pool.get_local_scratch_u8(max(out_bytes, 16))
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
        pg, _rk, ws, _key = self._resolve_group(group)
        if ws == 1:
            if len(input_list) > 0 and int(output.numel()) > 0:
                output.copy_(input_list[0].reshape(output.shape), non_blocking=True)
            self._stats.record_noop("reduce_scatter")
            return self._wrap_async(async_op, output.device.index if output.is_cuda else 0)
        if int(output.numel()) == 0:
            self._stats.record_noop("reduce_scatter")
            return self._wrap_async(async_op, output.device.index if output.is_cuda else 0)
        if self._is_ibgda_group(_key):
            return self._fallback(
                "reduce_scatter", "ibgda_unsupported_op:reduce_scatter",
                output, input_list, op=op, group=group, async_op=async_op,
            )
        if ws > 8:
            return self._fallback(
                "reduce_scatter", "world_size_gt_8",
                output, input_list, op=op, group=group, async_op=async_op,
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
        _allow_varlen_fastpath: bool = True,
    ) -> Any:
        pg, rk, ws, _key = self._resolve_group(group)
        if ws == 1:
            if int(output.numel()) > 0 and int(input.numel()) > 0:
                output.copy_(input.reshape(output.shape), non_blocking=True)
            if _record_stats:
                self._stats.record_noop("all_to_all_single")
            return self._wrap_async(async_op, output.device.index if output.is_cuda else 0)
        if not self._ws_supported(ws, _key):
            return self._fallback(
                "all_to_all_single", "world_size_gt_8",
                output, input,
                output_split_sizes=output_split_sizes,
                input_split_sizes=input_split_sizes,
                group=group, async_op=async_op,
            )
        if not (output.is_cuda and input.is_cuda):
            return self._fallback(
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
                return self._fallback(
                    "all_to_all_single", "ibgda_unsupported_op:all_to_all_single_varlen",
                    output, input,
                    output_split_sizes=output_split_sizes,
                    input_split_sizes=input_split_sizes,
                    group=group, async_op=async_op,
                )
            slice_bytes = in_bytes_list[0]
            out_contig = output.is_contiguous()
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
            if _record_stats:
                self._stats.record_certified("all_to_all_single")
            return self._wrap_async(async_op, dev)

        # Fast 2-sync single-shot certified varlen path for explicit splits (all-rank consensus)
        if (
            _allow_varlen_fastpath
            and (has_in_splits or has_out_splits)
            and "alltoall_varlen_bytes" in self._capabilities
            and self._all_ranks_fit_varlen_cap(
                pool, pg, total_in_bytes <= pool.a2a_cap_bytes and total_out_bytes <= pool.a2a_cap_bytes
            )
        ):
            if total_in_bytes == 0:
                _src_keepalive = pool.get_local_scratch_u8(16)
                src_ptr = int(_src_keepalive.data_ptr())
            else:
                src_ptr, _src_keepalive = self._aligned16_src_ptr(pool, input)
            out_contig = output.is_contiguous()
            if out_contig and total_out_bytes > 0:
                self._exec_alltoall_varlen_bytes(
                    pool, pg, src_ptr, in_bytes_list,
                    copy_dst=int(output.data_ptr()), copy_bytes=total_out_bytes,
                )
            else:
                stg = self._exec_alltoall_varlen_bytes(pool, pg, src_ptr, in_bytes_list)
                if total_out_bytes > 0:
                    output.copy_(
                        self._alloc_u8_view(stg)[:total_out_bytes].view(output.dtype).view(output.shape),
                        non_blocking=True,
                    )
            if _record_stats:
                self._stats.record_certified("all_to_all_single")
            return self._wrap_async(async_op, dev)

        if "alltoall_bytes" not in self._capabilities:
            return self._fallback(
                "all_to_all_single", "subcommand_unavailable:alltoall_bytes",
                output, input,
                output_split_sizes=output_split_sizes,
                input_split_sizes=input_split_sizes,
                group=group, async_op=async_op,
            )

        if not has_in_splits and not has_out_splits:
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
            if (
                max_bytes <= pool.a2a_cap_bytes
                and output.is_contiguous()
                and input.is_contiguous()
                and (int(input.data_ptr()) % 16 == 0)
            ):
                blocks, threads = _choose_grid(max(max_bytes, 4096), ws)
                bucket = _next_bucket_bytes(max(max_bytes, 16), min_bucket=4096)
                art, loaded, num_ch, req_ep = self._get_hot_kernel(
                    (dev, "alltoall_bytes", ws, blocks, threads),
                    lambda: ["compile", "alltoall_bytes", str(ws), "16", str(blocks), str(threads)],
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
                if _record_stats:
                    self._stats.record_certified("all_to_all_single")
                return self._wrap_async(async_op, dev)
        else:
            in_cnt_t = torch.tensor(in_bytes_list, dtype=torch.int32, device=f"cuda:{dev}")
            in_off_list: list[int] = []
            acc = 0
            for b in in_bytes_list:
                in_off_list.append(acc)
                acc += b
            in_off_t = torch.tensor(in_off_list, dtype=torch.int32, device=f"cuda:{dev}")
            mat_u8 = torch.empty((ws * ws * 4,), dtype=torch.uint8, device=f"cuda:{dev}")
            self._exec_allgather_bytes(pool, pg, in_cnt_t.view(torch.uint8), mat_u8, ws * 4)
            mat = mat_u8.view(torch.int32).view(ws, ws)
            if rk == 0:
                dst_off_t = torch.zeros((ws,), dtype=torch.int32, device=f"cuda:{dev}")
            else:
                dst_off_t = mat[:rk, :].sum(dim=0, dtype=torch.int32).contiguous()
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

        self._exec_alltoall_bytes(pool, pg, src_u8, dst_u8, in_off_t, dst_off_t, in_cnt_t, max_bytes)
        if not out_contig and total_out_bytes > 0:
            output.copy_(dst_u8.view(output.dtype).view(output.shape), non_blocking=True)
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
                output_tensor_list[0].copy_(
                    input_tensor_list[0].reshape(output_tensor_list[0].shape), non_blocking=True
                )
            self._stats.record_noop("all_to_all")
            return self._wrap_async(
                async_op, output_tensor_list[0].device.index if output_tensor_list and output_tensor_list[0].is_cuda else 0
            )
        if not self._ws_supported(ws, _key):
            return self._fallback(
                "all_to_all", "world_size_gt_8",
                output_tensor_list, input_tensor_list, group=group, async_op=async_op,
            )
        if any(not t.is_cuda for t in (*output_tensor_list, *input_tensor_list)):
            return self._fallback(
                "all_to_all", "cpu_tensor",
                output_tensor_list, input_tensor_list, group=group, async_op=async_op,
            )

        dev = int(output_tensor_list[0].device.index)
        in_u8_list = [t.contiguous().reshape(-1).view(torch.uint8) for t in input_tensor_list]
        in_splits = [int(t.numel()) for t in in_u8_list]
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
                return self._fallback(
                    "all_to_all", "ibgda_unsupported_op:all_to_all_varlen",
                    output_tensor_list, input_tensor_list, group=group, async_op=async_op,
                )
            slice_bytes = in_splits[0]
            if slice_bytes == 0:
                self._stats.record_noop("all_to_all")
                return self._wrap_async(async_op, dev)
            flat_in = torch.cat(in_u8_list, dim=0)
            flat_out = torch.empty((total_out,), dtype=torch.uint8, device=f"cuda:{dev}")
            self._exec_ibgda_alltoall_bytes(pool, flat_in, flat_out, slice_bytes)
            for p, out_t in enumerate(output_tensor_list):
                chunk = flat_out[p * slice_bytes : (p + 1) * slice_bytes].view(out_t.dtype).view(out_t.shape)
                out_t.copy_(chunk, non_blocking=True)
            self._stats.record_certified("all_to_all")
            return self._wrap_async(async_op, dev)

        if (
            "alltoall_varlen_bytes" in self._capabilities
            and len(input_tensor_list) == ws
            and len(output_tensor_list) == ws
            and self._all_ranks_fit_varlen_cap(
                pool, pg, total_in <= pool.a2a_cap_bytes and total_out <= pool.a2a_cap_bytes
            )
        ):
            if total_in > 0:
                flat_in = _ensure_aligned16_u8(pool, torch.cat(in_u8_list, dim=0))
                src_ptr = int(flat_in.data_ptr())
            else:
                _src_keepalive = pool.get_local_scratch_u8(16)
                src_ptr = int(_src_keepalive.data_ptr())
            stg = self._exec_alltoall_varlen_bytes(pool, pg, src_ptr, in_splits)
            if total_out > 0:
                out_u8 = self._alloc_u8_view(stg)
                off = 0
                for out_t, nbytes in zip(output_tensor_list, out_splits):
                    if nbytes > 0:
                        out_t.copy_(
                            out_u8[off : off + nbytes].view(out_t.dtype).view(out_t.shape),
                            non_blocking=True,
                        )
                    off += nbytes
            self._stats.record_certified("all_to_all")
            return self._wrap_async(async_op, dev)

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
        )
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
        *,
        _record_stats: bool = True,
    ) -> Any:
        pg, rk, ws, _key = self._resolve_group(group)
        total_bytes = int(tensor.numel()) * int(tensor.element_size())
        if ws == 1 or total_bytes == 0:
            if _record_stats:
                self._stats.record_noop("broadcast")
            return self._wrap_async(async_op, tensor.device.index if tensor.is_cuda else 0)
        extra = {"group_src": group_src} if group_src is not None else {}
        if self._is_ibgda_group(_key):
            return self._fallback("broadcast", "ibgda_unsupported_op:broadcast", tensor, src=src, group=group, async_op=async_op, **extra)
        if ws > 8:
            return self._fallback("broadcast", "world_size_gt_8", tensor, src=src, group=group, async_op=async_op, **extra)
        if not tensor.is_cuda:
            return self._fallback("broadcast", "cpu_tensor", tensor, src=src, group=group, async_op=async_op)

        root = int(group_src) if group_src is not None else self._to_group_rank(pg, src)
        dev = int(tensor.device.index)
        pool = self._get_pool_resolved(pg, rk, ws, _key, dev)
        if isinstance(pool, _IbgdaPool):
            return self._fallback("broadcast", "ibgda_unsupported_op:broadcast", tensor, src=src, group=group, async_op=async_op, **extra)
        if "broadcast_bytes" not in self._capabilities:
            return self._fallback("broadcast", "subcommand_unavailable:broadcast_bytes", tensor, src=src, group=group, async_op=async_op, **extra)

        max_chunk_bytes = 8 * 1024 * 1024
        if total_bytes > max_chunk_bytes:
            flat_u8 = tensor.contiguous().reshape(-1).view(torch.uint8)
            off = 0
            while off < total_bytes:
                sz = min(max_chunk_bytes, total_bytes - off)
                self.broadcast(
                    flat_u8[off : off + sz], src=src, group=pg, async_op=False,
                    group_src=group_src, _record_stats=False,
                )
                off += sz
            if rk != root and not tensor.is_contiguous():
                tensor.copy_(flat_u8.view(tensor.dtype).view(tensor.shape), non_blocking=True)
            if _record_stats:
                self._stats.record_certified("broadcast")
            return self._wrap_async(async_op, dev)

        blocks, threads = _choose_grid(total_bytes, ws)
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
            _src_keepalive = pool.get_local_scratch_u8(16)
            src_ptr = int(_src_keepalive.data_ptr())
        else:
            src_ptr, _src_keepalive = self._aligned16_src_ptr(pool, tensor)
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
    ) -> Any:
        pg, rk, ws, _key = self._resolve_group(group)
        n_elems = int(tensor.numel())
        if ws == 1 or n_elems == 0:
            if _record_stats:
                self._stats.record_noop("reduce")
            return self._wrap_async(async_op, tensor.device.index if tensor.is_cuda else 0)
        extra = {"group_dst": group_dst} if group_dst is not None else {}
        if self._is_ibgda_group(_key):
            return self._fallback("reduce", "ibgda_unsupported_op:reduce", tensor, dst=dst, op=op, group=group, async_op=async_op, **extra)
        if ws > 8:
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
        pool = self._get_pool_resolved(pg, rk, ws, _key, dev)
        if isinstance(pool, _IbgdaPool):
            return self._fallback("reduce", "ibgda_unsupported_op:reduce", tensor, dst=dst, op=op, group=group, async_op=async_op, **extra)
        if "reduce_typed" not in self._capabilities:
            return self._fallback(
                "reduce", f"subcommand_unavailable:reduce_typed({dt_str},{op_str})",
                tensor, dst=dst, op=op, group=group, async_op=async_op,
            )

        max_chunk_elems = 4 * 1024 * 1024
        if n_elems > max_chunk_elems:
            flat = tensor.contiguous().view(-1)
            off = 0
            while off < n_elems:
                sz = min(max_chunk_elems, n_elems - off)
                self.reduce(
                    flat[off : off + sz], dst=dst, op=op, group=pg, async_op=False,
                    group_dst=group_dst, _record_stats=False,
                )
                off += sz
            if rk == root and not tensor.is_contiguous():
                tensor.copy_(flat.view(tensor.shape), non_blocking=True)
            if _record_stats:
                self._stats.record_certified("reduce")
            return self._wrap_async(async_op, dev)

        total_bytes = n_elems * int(tensor.element_size())
        blocks, threads = _choose_grid(total_bytes, ws)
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
            in_ptr = out_ptr = int(flat_in.data_ptr())
        self._fast_launch_6(
            pool, art, loaded, in_ptr, out_ptr, stg.peer_table_ptr,
            sig_alloc.peer_table_ptr, pool.rank, ep_base, ep_mgr, bank_idx=bidx,
        )
        if rk == root and not t_contig:
            tensor.copy_(flat_in.view(tensor.shape), non_blocking=True)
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
    ) -> Any:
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
            return self._fallback("scatter", "ibgda_unsupported_op:scatter", tensor, scatter_list=scatter_list, src=src, group=group, async_op=async_op, **extra)
        if ws > 8:
            return self._fallback("scatter", "world_size_gt_8", tensor, scatter_list=scatter_list, src=src, group=group, async_op=async_op, **extra)
        if not tensor.is_cuda:
            return self._fallback("scatter", "cpu_tensor", tensor, scatter_list=scatter_list, src=src, group=group, async_op=async_op)

        root = int(group_src) if group_src is not None else self._to_group_rank(pg, src)
        dev = int(tensor.device.index)
        pool = self._get_pool_resolved(pg, rk, ws, _key, dev)
        if isinstance(pool, _IbgdaPool):
            return self._fallback("scatter", "ibgda_unsupported_op:scatter", tensor, scatter_list=scatter_list, src=src, group=group, async_op=async_op, **extra)
        if "scatter_bytes" not in self._capabilities:
            return self._fallback("scatter", "subcommand_unavailable:scatter_bytes", tensor, scatter_list=scatter_list, src=src, group=group, async_op=async_op, **extra)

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
                sub_list = [s[off : off + sz] for s in src_u8_list] if src_u8_list is not None else None
                self.scatter(
                    out_u8[off : off + sz], scatter_list=sub_list, src=src, group=pg,
                    async_op=False, group_src=group_src, _record_stats=False,
                )
                off += sz
            if not out_contig:
                tensor.copy_(out_u8.view(tensor.dtype).view(tensor.shape), non_blocking=True)
            if _record_stats:
                self._stats.record_certified("scatter")
            return self._wrap_async(async_op, dev)

        blocks, threads = _choose_grid(ws * shard_bytes, ws)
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
            )
        else:
            packed_src = pool.get_local_scratch_u8(16)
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
    ) -> Any:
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
            return self._fallback("gather", "ibgda_unsupported_op:gather", tensor, gather_list=gather_list, dst=dst, group=group, async_op=async_op, **extra)
        if ws > 8:
            return self._fallback("gather", "world_size_gt_8", tensor, gather_list=gather_list, dst=dst, group=group, async_op=async_op, **extra)
        if not tensor.is_cuda:
            return self._fallback("gather", "cpu_tensor", tensor, gather_list=gather_list, dst=dst, group=group, async_op=async_op)

        root = int(group_dst) if group_dst is not None else self._to_group_rank(pg, dst)
        dev = int(tensor.device.index)
        pool = self._get_pool_resolved(pg, rk, ws, _key, dev)
        if isinstance(pool, _IbgdaPool):
            return self._fallback("gather", "ibgda_unsupported_op:gather", tensor, gather_list=gather_list, dst=dst, group=group, async_op=async_op, **extra)
        if "gather_bytes" not in self._capabilities:
            return self._fallback("gather", "subcommand_unavailable:gather_bytes", tensor, gather_list=gather_list, dst=dst, group=group, async_op=async_op, **extra)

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
                sub_list = [dst_u8[off : off + sz] for _, _, dst_u8 in dst_entries] if dst_entries is not None else None
                self.gather(
                    src_u8_full[off : off + sz], gather_list=sub_list, dst=dst, group=pg,
                    async_op=False, group_dst=group_dst, _record_stats=False,
                )
                off += sz
            if dst_entries is not None:
                for out_t, is_c, dst_u8 in dst_entries:
                    if not is_c:
                        out_t.copy_(dst_u8.view(out_t.dtype).view(out_t.shape), non_blocking=True)
            if _record_stats:
                self._stats.record_certified("gather")
            return self._wrap_async(async_op, dev)

        blocks, threads = _choose_grid(ws * shard_bytes, ws)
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
        src_ptr, _src_keepalive = self._aligned16_src_ptr(pool, tensor)
        self._fast_launch_5(
            pool, art, loaded, src_ptr, stg.peer_table_ptr, sig_alloc.peer_table_ptr,
            pool.rank, ep_base, ep_mgr, bank_idx=bidx,
        )
        if rk == root and gather_list is not None:
            out_view = self._alloc_u8_view(stg)[: ws * shard_bytes]
            for p, out_t in enumerate(gather_list):
                chunk = out_view[p * shard_bytes : (p + 1) * shard_bytes].view(out_t.dtype).view(out_t.shape)
                out_t.copy_(chunk, non_blocking=True)
        if _record_stats:
            self._stats.record_certified("gather")
        return self._wrap_async(async_op, dev)

    def batch_isend_irecv(self, p2p_op_list: Sequence[Any]) -> list[Any]:
        if not p2p_op_list:
            self._stats.record_noop("batch_isend_irecv")
            return []
        if self.transport == "ibgda":
            return self._fallback("batch_isend_irecv", "ibgda_unsupported_op:batch_isend_irecv", p2p_op_list)
        if "p2p_exchange_bytes" not in self._capabilities:
            return self._fallback("batch_isend_irecv", "subcommand_unavailable:p2p_exchange_bytes", p2p_op_list)

        groups = {getattr(op, "group", None) for op in p2p_op_list}
        if len(groups) != 1:
            return self._fallback("batch_isend_irecv", "multi_group_p2p", p2p_op_list)
        pg_raw = next(iter(groups))
        pg, _rk, ws, _key = self._resolve_group(pg_raw)
        if ws == 1:
            self._stats.record_noop("batch_isend_irecv")
            return [_KCertWork()]
        if isinstance(self._pools.get(_key), _IbgdaPool):
            return self._fallback("batch_isend_irecv", "ibgda_unsupported_op:batch_isend_irecv", p2p_op_list)
        if ws > 8:
            return self._fallback("batch_isend_irecv", "world_size_gt_8", p2p_op_list)
        if any(not op.tensor.is_cuda for op in p2p_op_list):
            return self._fallback("batch_isend_irecv", "cpu_tensor", p2p_op_list)

        dev = int(p2p_op_list[0].tensor.device.index)
        pool = self._get_pool(pg, dev)
        if isinstance(pool, _IbgdaPool):
            return self._fallback("batch_isend_irecv", "ibgda_unsupported_op:batch_isend_irecv", p2p_op_list)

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

        packed_send = pool.get_local_scratch_u8(max_bytes)
        meta_rows = [[0, 0, 0, 0] for _ in range(ws)]
        s_off = 0
        for p, ops in sorted(send_entries.items()):
            p_start = s_off
            p_bytes = 0
            for t, nb in ops:
                if nb > 0:
                    packed_send[s_off : s_off + nb].copy_(
                        t.contiguous().reshape(-1).view(torch.uint8), non_blocking=True
                    )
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

        if not need_alltoall:
            send_peer = next(iter(send_entries.keys())) if send_entries else pool.rank
            send_bytes = meta_rows[send_peer][1] if send_entries else 0
            recv_peer = next(iter(recv_entries.keys())) if recv_entries else pool.rank
            blocks, threads = _choose_grid(max(max_bytes, 16), ws)
            art, loaded, num_ch, req_ep = self._get_hot_kernel(
                (dev, "p2p_exchange_bytes", ws, blocks, threads),
                lambda: ["compile", "p2p_exchange_bytes", str(ws), "16", str(blocks), str(threads)],
                group=pg,
                pool=pool,
                default_max_ep=2,
            )
            pair, bidx = pool.get_stg_bank_pair(max(max_bytes, 16))
            stg = pair.stg_allocs[bidx]
            sig_alloc, ep_mgr, ep_base = pool.acquire_signal_epoch(
                num_channels=num_ch,
                required_max_ep=req_ep,
            )
            single_fused_recv = (
                len(recv_unpack) == 1
                and recv_unpack[0][1] == 0
                and recv_unpack[0][2] > 0
                and recv_unpack[0][0].is_contiguous()
            )
            self._fast_launch_8_p2p(
                pool, art, loaded,
                int(packed_send.data_ptr()),
                stg.peer_table_ptr,
                sig_alloc.peer_table_ptr,
                pool.rank, int(send_peer), int(recv_peer), int(send_bytes),
                ep_base, ep_mgr,
                copy_dst=int(recv_unpack[0][0].data_ptr()) if single_fused_recv else 0,
                copy_src=stg.local_ptr if single_fused_recv else 0,
                copy_bytes=recv_unpack[0][2] if single_fused_recv else 0,
                bank_idx=bidx,
            )
            if total_recv > 0 and not single_fused_recv:
                out_view = self._alloc_u8_view(stg)[:total_recv]
                for t, off, nb in recv_unpack:
                    if nb > 0:
                        t.copy_(out_view[off : off + nb].view(t.dtype).view(t.shape), non_blocking=True)
        else:
            src_off_list = [meta_rows[p][0] for p in range(ws)]
            cnt_list = [meta_rows[p][1] for p in range(ws)]
            my_recv_offs = [meta_rows[p][2] for p in range(ws)]
            my_recv_t = torch.tensor(my_recv_offs, dtype=torch.int32, device=f"cuda:{dev}")
            all_recv_u8 = torch.empty((ws * ws * 4,), dtype=torch.uint8, device=f"cuda:{dev}")
            self._exec_allgather_bytes(pool, pg, my_recv_t.view(torch.uint8), all_recv_u8, ws * 4)
            all_recv_mat = all_recv_u8.view(torch.int32).view(ws, ws)
            dst_off_t = all_recv_mat[:, pool.rank].contiguous()
            src_off_t = torch.tensor(src_off_list, dtype=torch.int32, device=f"cuda:{dev}")
            cnt_t = torch.tensor(cnt_list, dtype=torch.int32, device=f"cuda:{dev}")
            dst_packed = torch.empty((total_recv,), dtype=torch.uint8, device=f"cuda:{dev}")
            self._exec_alltoall_bytes(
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


__all__ = [
    "CollectivesMixin",
    "ProvenanceStats",
    "_resolve_facade_attr",
]
