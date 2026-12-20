"""Low-level CUDA kernel launch and fastlaunch dispatch helpers for ``kcert.dist``.

Delegates ``libcuda.so.1`` memcpy/error bindings to ``runtime.launch._cuda_driver``
and collapses the 5 fastlaunch arities into a single shared cold/fallback dispatcher
paired with zero-overhead hot-path callers preserving ``4.7-9.6 us`` fastlaunch speed.
"""
from __future__ import annotations

import ctypes
from typing import Any, Callable, Sequence

from kcert.dist.compiler import _CompiledCollectiveArtifact
from kcert.dist.pools import _SymmetricStagingPool, torch
from runtime.launch._cuda_driver import bind_cuda_driver, check_cuda
from runtime.launch.multigpu import SignalEpochManager
from runtime.launch.multigpu_ipc import IpcLoadedKernel

try:
    from runtime.launch import fastlaunch as _fastlaunch
except Exception:  # pragma: no cover - graceful fallback when fastlaunch unavailable
    _fastlaunch = None  # type: ignore[assignment]


class _FastLaunchSpec:
    """Compact cached launch descriptor for zero-overhead C fast-launch calls."""

    __slots__ = ("loaded", "fn_ptr", "gx", "bx", "smem", "needs_coop", "counter_ptr")

    def __init__(
        self,
        loaded: IpcLoadedKernel,
        fn_ptr: int,
        gx: int,
        bx: int,
        smem: int,
        needs_coop: int,
        counter_ptr: int,
    ) -> None:
        self.loaded = loaded
        self.fn_ptr = fn_ptr
        self.gx = gx
        self.bx = bx
        self.smem = smem
        self.needs_coop = needs_coop
        self.counter_ptr = counter_ptr


class _CudaMemcpyHelper:
    """Unified async D2D / H2D-i32 copy helper backed by ``runtime.launch._cuda_driver``."""

    @staticmethod
    def d2d_async(
        cuda: Any,
        copy_dst: int,
        copy_src: int,
        copy_bytes: int,
        stream_ptr: int,
    ) -> None:
        if copy_bytes <= 0 or copy_dst == copy_src:
            return
        bind_cuda_driver(cuda)
        res = cuda.cuMemcpyDtoDAsync_v2(
            int(copy_dst), int(copy_src), int(copy_bytes), ctypes.c_void_p(stream_ptr)
        )
        check_cuda(res, "cuMemcpyDtoDAsync_v2", prefix="kcert.distributed", cuda=cuda)

    @staticmethod
    def h2d_i32_async(
        cuda: Any,
        h2d_dst: int,
        h2d_vals: Sequence[int],
        stream_ptr: int,
    ) -> None:
        n = len(h2d_vals)
        if n <= 0 or h2d_dst == 0:
            return
        bind_cuda_driver(cuda)
        arr = (ctypes.c_int32 * n)(*h2d_vals)
        res = cuda.cuMemcpyHtoDAsync_v2(
            int(h2d_dst),
            ctypes.c_void_p(ctypes.addressof(arr)),
            n * 4,
            ctypes.c_void_p(stream_ptr),
        )
        check_cuda(res, "cuMemcpyHtoDAsync_v2", prefix="kcert.distributed", cuda=cuda)


class LaunchMixin:
    """Shared certified kernel launch + fastlaunch dispatch methods."""

    def _launch_on_current_stream(
        self,
        pool: _SymmetricStagingPool,
        art: _CompiledCollectiveArtifact,
        loaded: IpcLoadedKernel,
        kernel_args: Sequence[tuple[str, Any]],
        ep_mgr: SignalEpochManager,
        *,
        bank_idx: int = 0,
    ) -> None:
        dev = pool.device_id
        stream = torch.cuda.current_stream(dev)
        stream_ptr = int(stream.cuda_stream)
        if stream_ptr != pool._stream_guard._uniform_stream_id:
            pool.bridge_stream(stream, stream_ptr, bank_idx)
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
            check_cuda(res, "cuMemsetD32Async", prefix="kcert.distributed", cuda=cuda)
        gx, gy, gz = prepared._grid_dim
        bx, by, bz = prepared._block_dim
        if prepared._needs_coresidency:
            res = cuda.cuLaunchCooperativeKernel(
                prepared._fn,
                gx,
                gy,
                gz,
                bx,
                by,
                bz,
                prepared._dynamic_smem,
                stream_ptr,
                prepared._packed_array,
            )
            check_cuda(res, "cuLaunchCooperativeKernel", prefix="kcert.distributed", cuda=cuda)
        else:
            res = cuda.cuLaunchKernel(
                prepared._fn,
                gx,
                gy,
                gz,
                bx,
                by,
                bz,
                prepared._dynamic_smem,
                stream_ptr,
                prepared._packed_array,
                None,
            )
            check_cuda(res, "cuLaunchKernel", prefix="kcert.distributed", cuda=cuda)
        ep_mgr.commit_launch()

    def _fallback_d2d_copy(
        self,
        pool: Any,
        copy_dst: int,
        copy_src: int,
        copy_bytes: int,
        stream_ptr: int,
    ) -> None:
        _CudaMemcpyHelper.d2d_async(pool.ctx.cuda, copy_dst, copy_src, copy_bytes, stream_ptr)

    def _fallback_h2d_i32(
        self,
        pool: Any,
        h2d_dst: int,
        h2d_vals: Sequence[int],
        stream_ptr: int,
    ) -> None:
        _CudaMemcpyHelper.h2d_i32_async(pool.ctx.cuda, h2d_dst, h2d_vals, stream_ptr)

    def _build_fast_spec(
        self,
        pool: _SymmetricStagingPool,
        art: _CompiledCollectiveArtifact,
        loaded: IpcLoadedKernel,
        init_kernel_args: Sequence[tuple[str, Any]],
        stream: Any,
    ) -> _FastLaunchSpec | None:
        prepared = pool.ctx.prepare_launch(
            loaded,
            art.binding,
            init_kernel_args,
            stream=stream,
        )
        pkey = (pool.device_id, art.key)
        self._prepared_launches[pkey] = prepared
        gx, gy, gz = prepared._grid_dim
        bx, by, bz = prepared._block_dim
        if gy != 1 or gz != 1 or by != 1 or bz != 1:
            self._fast_specs[pkey] = None
            return None
        fn_raw = prepared._fn
        fn_ptr = int(fn_raw.value) if hasattr(fn_raw, "value") else int(fn_raw)
        counter_ptr = (
            int(prepared._counter_ptr)
            if (prepared._uses_grid_barrier and prepared._counter_ptr is not None)
            else 0
        )
        spec = _FastLaunchSpec(
            loaded=loaded,
            fn_ptr=fn_ptr,
            gx=int(gx),
            bx=int(bx),
            smem=int(prepared._dynamic_smem),
            needs_coop=1 if prepared._needs_coresidency else 0,
            counter_ptr=counter_ptr,
        )
        self._fast_specs[pkey] = spec
        return spec

    def _fast_launch_dispatch(
        self,
        pool: _SymmetricStagingPool,
        art: _CompiledCollectiveArtifact,
        loaded: IpcLoadedKernel,
        stream: Any,
        stream_ptr: int,
        ep_mgr: SignalEpochManager,
        *,
        fast_name: str,
        fast_fn: Callable[..., int] | None,
        abi_args: Sequence[tuple[str, Any]],
        fast_tail_args: tuple[Any, ...],
        copy_dst: int = 0,
        copy_src: int = 0,
        copy_bytes: int = 0,
        h2d_dst: int = 0,
        h2d_vals: Sequence[int] = (),
        bank_idx: int = 0,
    ) -> None:
        """Shared cold-spec build + fallback launch path across all 5 fastlaunch arities."""
        if self._use_fastlaunch and fast_fn is not None:
            pkey = (pool.device_id, art.key)
            spec = self._fast_specs.get(pkey)
            if pkey not in self._fast_specs or (
                spec is not None and (spec.loaded is not loaded or loaded.unloaded)
            ):
                spec = self._build_fast_spec(pool, art, loaded, abi_args, stream)
            if spec is not None:
                rc = fast_fn(
                    spec.fn_ptr,
                    spec.gx,
                    spec.bx,
                    spec.smem,
                    stream_ptr,
                    spec.needs_coop,
                    spec.counter_ptr,
                    *fast_tail_args,
                )
                if rc != 0:
                    raise RuntimeError(f"kcert.distributed: fastlaunch.{fast_name} failed (code={rc})")
                ep_mgr.commit_launch()
                return
        if h2d_vals and h2d_dst:
            self._fallback_h2d_i32(pool, h2d_dst, h2d_vals, stream_ptr)
        self._launch_on_current_stream(pool, art, loaded, abi_args, ep_mgr, bank_idx=bank_idx)
        if copy_bytes > 0 and copy_dst != copy_src:
            self._fallback_d2d_copy(pool, copy_dst, copy_src, copy_bytes, stream_ptr)

    # ------------------------------------------------------------------
    # Zero-overhead hot-path callers (direct fastlaunch.launch_* invocation)
    # ------------------------------------------------------------------

    def _fast_launch_5(
        self,
        pool: _SymmetricStagingPool,
        art: _CompiledCollectiveArtifact,
        loaded: IpcLoadedKernel,
        p0: int,
        p1: int,
        p2: int,
        rank: int,
        ep_base: int,
        ep_mgr: SignalEpochManager,
        copy_dst: int = 0,
        copy_src: int = 0,
        copy_bytes: int = 0,
        bank_idx: int = 0,
    ) -> None:
        dev = pool.device_id
        stream = torch.cuda.current_stream(dev)
        stream_ptr = int(stream.cuda_stream)
        if stream_ptr != pool._stream_guard._uniform_stream_id:
            pool.bridge_stream(stream, stream_ptr, bank_idx)
        if self._use_fastlaunch:
            spec = self._fast_specs.get((dev, art.key))
            if spec is not None and spec.loaded is loaded and not loaded.unloaded:
                rc = _fastlaunch.launch_5(
                    spec.fn_ptr, spec.gx, spec.bx, spec.smem, stream_ptr,
                    spec.needs_coop, spec.counter_ptr,
                    p0, p1, p2, rank, ep_base, copy_dst, copy_src, copy_bytes,
                )
                if rc != 0:
                    raise RuntimeError(f"kcert.distributed: fastlaunch.launch_5 failed (code={rc})")
                ep_mgr.commit_launch()
                return
        self._fast_launch_dispatch(
            pool, art, loaded, stream, stream_ptr, ep_mgr,
            fast_name="launch_5",
            fast_fn=_fastlaunch.launch_5 if _fastlaunch is not None else None,
            abi_args=(
                ("pointer", p0), ("pointer", p1), ("pointer", p2),
                ("i32", rank), ("i32", ep_base),
            ),
            fast_tail_args=(p0, p1, p2, rank, ep_base, copy_dst, copy_src, copy_bytes),
            copy_dst=copy_dst, copy_src=copy_src, copy_bytes=copy_bytes, bank_idx=bank_idx,
        )

    def _fast_launch_6(
        self,
        pool: _SymmetricStagingPool,
        art: _CompiledCollectiveArtifact,
        loaded: IpcLoadedKernel,
        p0: int,
        p1: int,
        p2: int,
        p3: int,
        rank: int,
        ep_base: int,
        ep_mgr: SignalEpochManager,
        copy_dst: int = 0,
        copy_src: int = 0,
        copy_bytes: int = 0,
        bank_idx: int = 0,
    ) -> None:
        dev = pool.device_id
        stream = torch.cuda.current_stream(dev)
        stream_ptr = int(stream.cuda_stream)
        if stream_ptr != pool._stream_guard._uniform_stream_id:
            pool.bridge_stream(stream, stream_ptr, bank_idx)
        if self._use_fastlaunch:
            spec = self._fast_specs.get((dev, art.key))
            if spec is not None and spec.loaded is loaded and not loaded.unloaded:
                rc = _fastlaunch.launch_6(
                    spec.fn_ptr, spec.gx, spec.bx, spec.smem, stream_ptr,
                    spec.needs_coop, spec.counter_ptr,
                    p0, p1, p2, p3, rank, ep_base, copy_dst, copy_src, copy_bytes,
                )
                if rc != 0:
                    raise RuntimeError(f"kcert.distributed: fastlaunch.launch_6 failed (code={rc})")
                ep_mgr.commit_launch()
                return
        self._fast_launch_dispatch(
            pool, art, loaded, stream, stream_ptr, ep_mgr,
            fast_name="launch_6",
            fast_fn=_fastlaunch.launch_6 if _fastlaunch is not None else None,
            abi_args=(
                ("pointer", p0), ("pointer", p1), ("pointer", p2), ("pointer", p3),
                ("i32", rank), ("i32", ep_base),
            ),
            fast_tail_args=(p0, p1, p2, p3, rank, ep_base, copy_dst, copy_src, copy_bytes),
            copy_dst=copy_dst, copy_src=copy_src, copy_bytes=copy_bytes, bank_idx=bank_idx,
        )

    def _fast_launch_7_h2d_i32(
        self,
        pool: _SymmetricStagingPool,
        art: _CompiledCollectiveArtifact,
        loaded: IpcLoadedKernel,
        p0: int,
        p1: int,
        p2: int,
        p3: int,
        p4: int,
        rank: int,
        ep_base: int,
        ep_mgr: SignalEpochManager,
        h2d_dst: int = 0,
        h2d_vals: Sequence[int] = (),
        copy_dst: int = 0,
        copy_src: int = 0,
        copy_bytes: int = 0,
        bank_idx: int = 0,
    ) -> None:
        dev = pool.device_id
        stream = torch.cuda.current_stream(dev)
        stream_ptr = int(stream.cuda_stream)
        if stream_ptr != pool._stream_guard._uniform_stream_id:
            pool.bridge_stream(stream, stream_ptr, bank_idx)
        if self._use_fastlaunch:
            spec = self._fast_specs.get((dev, art.key))
            if spec is not None and spec.loaded is loaded and not loaded.unloaded:
                rc = _fastlaunch.launch_7_with_h2d_i32(
                    spec.fn_ptr, spec.gx, spec.bx, spec.smem, stream_ptr,
                    spec.needs_coop, spec.counter_ptr,
                    p0, p1, p2, p3, p4, rank, ep_base,
                    h2d_dst, h2d_vals, copy_dst, copy_src, copy_bytes,
                )
                if rc != 0:
                    raise RuntimeError(
                        f"kcert.distributed: fastlaunch.launch_7_with_h2d_i32 failed (code={rc})"
                    )
                ep_mgr.commit_launch()
                return
        self._fast_launch_dispatch(
            pool, art, loaded, stream, stream_ptr, ep_mgr,
            fast_name="launch_7_with_h2d_i32",
            fast_fn=_fastlaunch.launch_7_with_h2d_i32 if _fastlaunch is not None else None,
            abi_args=(
                ("pointer", p0), ("pointer", p1), ("pointer", p2),
                ("pointer", p3), ("pointer", p4), ("i32", rank), ("i32", ep_base),
            ),
            fast_tail_args=(
                p0, p1, p2, p3, p4, rank, ep_base,
                h2d_dst, h2d_vals, copy_dst, copy_src, copy_bytes,
            ),
            copy_dst=copy_dst, copy_src=copy_src, copy_bytes=copy_bytes,
            h2d_dst=h2d_dst, h2d_vals=h2d_vals, bank_idx=bank_idx,
        )

    def _fast_launch_8_a2a(
        self,
        pool: _SymmetricStagingPool,
        art: _CompiledCollectiveArtifact,
        loaded: IpcLoadedKernel,
        p0: int,
        p1: int,
        p2: int,
        p3: int,
        p4: int,
        p5: int,
        rank: int,
        ep_base: int,
        ep_mgr: SignalEpochManager,
        copy_dst: int = 0,
        copy_src: int = 0,
        copy_bytes: int = 0,
        bank_idx: int = 0,
    ) -> None:
        dev = pool.device_id
        stream = torch.cuda.current_stream(dev)
        stream_ptr = int(stream.cuda_stream)
        if stream_ptr != pool._stream_guard._uniform_stream_id:
            pool.bridge_stream(stream, stream_ptr, bank_idx)
        if self._use_fastlaunch:
            spec = self._fast_specs.get((dev, art.key))
            if spec is not None and spec.loaded is loaded and not loaded.unloaded:
                rc = _fastlaunch.launch_8_a2a(
                    spec.fn_ptr, spec.gx, spec.bx, spec.smem, stream_ptr,
                    spec.needs_coop, spec.counter_ptr,
                    p0, p1, p2, p3, p4, p5, rank, ep_base, copy_dst, copy_src, copy_bytes,
                )
                if rc != 0:
                    raise RuntimeError(f"kcert.distributed: fastlaunch.launch_8_a2a failed (code={rc})")
                ep_mgr.commit_launch()
                return
        self._fast_launch_dispatch(
            pool, art, loaded, stream, stream_ptr, ep_mgr,
            fast_name="launch_8_a2a",
            fast_fn=_fastlaunch.launch_8_a2a if _fastlaunch is not None else None,
            abi_args=(
                ("pointer", p0), ("pointer", p1), ("pointer", p2),
                ("pointer", p3), ("pointer", p4), ("pointer", p5),
                ("i32", rank), ("i32", ep_base),
            ),
            fast_tail_args=(p0, p1, p2, p3, p4, p5, rank, ep_base, copy_dst, copy_src, copy_bytes),
            copy_dst=copy_dst, copy_src=copy_src, copy_bytes=copy_bytes, bank_idx=bank_idx,
        )

    def _fast_launch_8_p2p(
        self,
        pool: _SymmetricStagingPool,
        art: _CompiledCollectiveArtifact,
        loaded: IpcLoadedKernel,
        p0: int,
        p1: int,
        p2: int,
        rank: int,
        send_peer: int,
        recv_peer: int,
        send_bytes: int,
        ep_base: int,
        ep_mgr: SignalEpochManager,
        copy_dst: int = 0,
        copy_src: int = 0,
        copy_bytes: int = 0,
        bank_idx: int = 0,
    ) -> None:
        dev = pool.device_id
        stream = torch.cuda.current_stream(dev)
        stream_ptr = int(stream.cuda_stream)
        if stream_ptr != pool._stream_guard._uniform_stream_id:
            pool.bridge_stream(stream, stream_ptr, bank_idx)
        if self._use_fastlaunch:
            spec = self._fast_specs.get((dev, art.key))
            if spec is not None and spec.loaded is loaded and not loaded.unloaded:
                rc = _fastlaunch.launch_8_p2p(
                    spec.fn_ptr, spec.gx, spec.bx, spec.smem, stream_ptr,
                    spec.needs_coop, spec.counter_ptr,
                    p0, p1, p2, rank, send_peer, recv_peer, send_bytes, ep_base,
                    copy_dst, copy_src, copy_bytes,
                )
                if rc != 0:
                    raise RuntimeError(f"kcert.distributed: fastlaunch.launch_8_p2p failed (code={rc})")
                ep_mgr.commit_launch()
                return
        self._fast_launch_dispatch(
            pool, art, loaded, stream, stream_ptr, ep_mgr,
            fast_name="launch_8_p2p",
            fast_fn=_fastlaunch.launch_8_p2p if _fastlaunch is not None else None,
            abi_args=(
                ("pointer", p0), ("pointer", p1), ("pointer", p2),
                ("i32", rank), ("i32", send_peer), ("i32", recv_peer),
                ("i32", send_bytes), ("i32", ep_base),
            ),
            fast_tail_args=(
                p0, p1, p2, rank, send_peer, recv_peer, send_bytes, ep_base,
                copy_dst, copy_src, copy_bytes,
            ),
            copy_dst=copy_dst, copy_src=copy_src, copy_bytes=copy_bytes, bank_idx=bank_idx,
        )


__all__ = [
    "LaunchMixin",
    "_CudaMemcpyHelper",
    "_FastLaunchSpec",
    "_fastlaunch",
]
