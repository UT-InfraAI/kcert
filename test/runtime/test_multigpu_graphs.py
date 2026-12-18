"""Unit and live 2x A100 NV12 tests for CUDA Graphs capture/replay and torch.library ops."""
from __future__ import annotations

import ctypes
from dataclasses import dataclass
import gc
from pathlib import Path
import sys
import time
from typing import Any

import pytest

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from runtime.backend.multigpu_build import compile_certified_multigpu_kernel
from runtime.launch.cooperative import (
    CU_DEVICE_ATTRIBUTE_COOPERATIVE_LAUNCH,
    CU_DEVICE_ATTRIBUTE_MULTIPROCESSOR_COUNT,
)
from runtime.launch.multigpu import (
    SIGNAL_ALIGNMENT,
    U32_MAX,
    MultiGpuPlanRejected,
    SignalEpochManager,
    load_cuda_driver,
    query_device_count,
)
import runtime.launch.multigpu_graphs as mg_graphs
from runtime.launch.multigpu_graphs import (
    CU_KERNEL_NODE_ATTRIBUTE_COOPERATIVE,
    CUDA_KERNEL_NODE_PARAMS_v2,
    CUDA_MEMSET_NODE_PARAMS,
    CUlaunchAttributeValue,
    KCertMultiGpuOpCache,
    MultiGpuCapturedGraph,
    MultiGpuGraphExecutor,
    MultiGpuGraphHandle,
    MultiGpuGraphRing,
    _ring_allgather_max_ep_per_launch,
    clear_kcert_multigpu_op_cache,
    get_kcert_multigpu_op_cache,
    register_kcert_multigpu_ops,
)
from runtime.launch.multigpu_torch import MultiGpuTorchContext

MULTIGPU_CORE = ROOT / "outputs" / "public" / "multigpu_core"


# ---------------------------------------------------------------------------
# Helpers & Fake CUDA Driver for deterministic unit tests
# ---------------------------------------------------------------------------


class _FakeCudaGraphDriver:
    """In-memory mock of CUDA Driver Graph APIs for deterministic anti-ABA unit tests."""

    _kdsl_multigpu_bound = True
    _kdsl_multigpu_torch_bound = True
    _kdsl_multigpu_graphs_bound = True

    def __init__(self, *, sm_count: int = 108, blocks_per_sm: int = 4) -> None:
        self.sm_count = sm_count
        self.blocks_per_sm = blocks_per_sm
        self.current_ctx: int = 0xCAFE0000
        self._next_handle = 100
        self.graphs: set[int] = set()
        self.execs: set[int] = set()
        self.memset_nodes: list[tuple[int, int, int]] = []  # (graph, dst, value)
        self.kernel_nodes: dict[int, dict[str, Any]] = {}
        self.exec_to_node: dict[int, int] = {}
        self.node_coop_attrs: dict[int, int] = {}
        self.param_updates: list[tuple[int, int, int]] = []  # (exec, node, epoch_val)
        self.launches: list[tuple[int, int, int | None]] = []  # (exec, stream, baked_epoch)
        self.stream_syncs: list[int] = []
        self.memsets_async: list[tuple[int, int, int]] = []
        self.destroyed_execs: list[int] = []
        self.destroyed_graphs: list[int] = []
        self._epoch_arg_index: int = 1

    def _alloc_handle(self) -> int:
        h = self._next_handle
        self._next_handle += 1
        return h

    def _read_epoch_from_params(self, params_ptr: Any) -> int | None:
        if not params_ptr:
            return None
        params = ctypes.cast(params_ptr, ctypes.POINTER(CUDA_KERNEL_NODE_PARAMS_v2)).contents
        if not params.kernelParams:
            return None
        arg_ptr = params.kernelParams[self._epoch_arg_index]
        if not arg_ptr:
            return None
        return int(ctypes.cast(arg_ptr, ctypes.POINTER(ctypes.c_uint32)).contents.value)

    def cuCtxGetCurrent(self, out_ctx: Any) -> int:
        out_ctx._obj.value = self.current_ctx
        return 0

    def cuCtxSetCurrent(self, ctx: Any) -> int:
        self.current_ctx = int(ctx.value if isinstance(ctx, ctypes.c_void_p) else ctx)
        return 0

    def cuDeviceGetAttribute(self, out_val: Any, attrib: int, dev: int) -> int:
        if attrib == CU_DEVICE_ATTRIBUTE_COOPERATIVE_LAUNCH:
            out_val._obj.value = 1
        elif attrib == CU_DEVICE_ATTRIBUTE_MULTIPROCESSOR_COUNT:
            out_val._obj.value = self.sm_count
        else:
            out_val._obj.value = 1
        return 0

    def cuOccupancyMaxActiveBlocksPerMultiprocessor(
        self, out_val: Any, fn: Any, threads: int, smem: int
    ) -> int:
        out_val._obj.value = self.blocks_per_sm
        return 0

    def cuGraphCreate(self, out_graph: Any, flags: int) -> int:
        g = self._alloc_handle()
        self.graphs.add(g)
        out_graph._obj.value = g
        return 0

    def cuGraphAddMemsetNode(
        self, out_node: Any, graph: Any, deps: Any, num_deps: int, params_ptr: Any, ctx: Any
    ) -> int:
        n = self._alloc_handle()
        mp = ctypes.cast(params_ptr, ctypes.POINTER(CUDA_MEMSET_NODE_PARAMS)).contents
        self.memset_nodes.append((int(graph.value), int(mp.dst), int(mp.value)))
        out_node._obj.value = n
        return 0

    def cuGraphAddKernelNode_v2(
        self, out_node: Any, graph: Any, deps: Any, num_deps: int, params_ptr: Any
    ) -> int:
        n = self._alloc_handle()
        ep = self._read_epoch_from_params(params_ptr)
        self.kernel_nodes[n] = {
            "graph": int(graph.value),
            "num_deps": int(num_deps),
            "baked_epoch": ep,
        }
        out_node._obj.value = n
        return 0

    def cuGraphKernelNodeSetAttribute(self, node: Any, attr_id: int, val_ptr: Any) -> int:
        val = ctypes.cast(val_ptr, ctypes.POINTER(CUlaunchAttributeValue)).contents
        if attr_id == CU_KERNEL_NODE_ATTRIBUTE_COOPERATIVE:
            self.node_coop_attrs[int(node.value)] = int(val.cooperative)
        return 0

    def cuGraphKernelNodeGetAttribute(self, node: Any, attr_id: int, out_ptr: Any) -> int:
        if attr_id == CU_KERNEL_NODE_ATTRIBUTE_COOPERATIVE:
            out_ptr._obj.cooperative = self.node_coop_attrs.get(int(node.value), 0)
        return 0

    def cuGraphInstantiateWithFlags(self, out_exec: Any, graph: Any, flags: int) -> int:
        ge = self._alloc_handle()
        self.execs.add(ge)
        g_id = int(graph.value)
        for nid, info in self.kernel_nodes.items():
            if info["graph"] == g_id:
                self.exec_to_node[ge] = nid
                break
        out_exec._obj.value = ge
        return 0

    def cuGraphExecKernelNodeSetParams_v2(self, ge: Any, node: Any, params_ptr: Any) -> int:
        ep = self._read_epoch_from_params(params_ptr)
        assert ep is not None
        nid = int(node.value)
        self.kernel_nodes[nid]["baked_epoch"] = ep
        self.param_updates.append((int(ge.value), nid, ep))
        return 0

    def cuGraphLaunch(self, ge: Any, stream: Any) -> int:
        ge_id = int(ge.value)
        nid = self.exec_to_node[ge_id]
        ep = self.kernel_nodes[nid]["baked_epoch"]
        s_id = int(stream.value if isinstance(stream, ctypes.c_void_p) else stream)
        self.launches.append((ge_id, s_id, ep))
        return 0

    def cuStreamSynchronize(self, stream: Any) -> int:
        s_id = int(stream.value if isinstance(stream, ctypes.c_void_p) else stream)
        self.stream_syncs.append(s_id)
        return 0

    def cuMemsetD32Async(self, dst: int, val: int, count: int, stream: Any) -> int:
        self.memsets_async.append((int(dst), int(val), int(count)))
        return 0

    def cuGraphExecDestroy(self, ge: Any) -> int:
        ge_id = int(ge.value)
        self.execs.discard(ge_id)
        self.destroyed_execs.append(ge_id)
        return 0

    def cuGraphDestroy(self, graph: Any) -> int:
        g_id = int(graph.value)
        self.graphs.discard(g_id)
        self.destroyed_graphs.append(g_id)
        return 0


class _FakeLoadedKernel:
    def __init__(self, device_ids: tuple[int, ...] = (0, 1)) -> None:
        self.device_ids = device_ids
        self.cubin_sha256 = "0" * 64
        self.entry_point = "fake_collective"
        self.unloaded = False
        self._fns = {d: ctypes.c_void_p(0xF000 + d) for d in device_ids}

    def function_for(self, dev: int) -> ctypes.c_void_p:
        if self.unloaded:
            raise RuntimeError("unloaded")
        return self._fns[dev]

    def unload(self) -> None:
        self.unloaded = True


@dataclass
class _FakeWorkspace:
    device_ids: tuple[int, ...]
    signal_ptrs: tuple[int, ...]
    signal_bytes: int
    grid_counter_ptrs: tuple[int, ...]
    epoch_manager: SignalEpochManager
    closed: bool = False

    def prepare_epoch(self) -> tuple[int, int]:
        return self.epoch_manager.prepare_launch()

    def commit_epoch(self) -> int:
        return self.epoch_manager.commit_launch()

    def reset_epochs(self, context: Any, streams: Any = None) -> None:
        stream_ptrs = context._resolve_streams(streams)
        ctxs = [context.primary_contexts[d] for d in self.device_ids]
        self.epoch_manager.reset_after_all_rank_sync(
            context.cuda,
            streams=stream_ptrs,
            signal_bases=self.signal_ptrs,
            signal_bytes=self.signal_bytes,
            contexts=ctxs,
        )

    def close(self) -> None:
        self.closed = True


class _FakeContext:
    def __init__(self, cuda: _FakeCudaGraphDriver, device_ids: tuple[int, ...] = (0, 1)) -> None:
        self.cuda = cuda
        self.device_ids = device_ids
        self.primary_contexts = {d: ctypes.c_void_p(0xA000 + d) for d in device_ids}
        self._coop_capacity_checked: set[Any] = set()

    def _resolve_streams(self, streams: Any = None) -> list[ctypes.c_void_p]:
        if streams is None:
            return [ctypes.c_void_p(0x5000 + d) for d in self.device_ids]
        return [
            s if isinstance(s, ctypes.c_void_p) else ctypes.c_void_p(int(s))
            for s in streams
        ]


def _make_fake_setup(
    *,
    initial_gen: int = 0,
    max_ep_per_launch: int = 2,
    cooperative: bool = True,
) -> tuple[_FakeCudaGraphDriver, _FakeContext, _FakeLoadedKernel, _FakeWorkspace, dict[str, Any]]:
    cuda = _FakeCudaGraphDriver()
    ctx = _FakeContext(cuda, (0, 1))
    loaded = _FakeLoadedKernel((0, 1))
    ws = _FakeWorkspace(
        device_ids=(0, 1),
        signal_ptrs=(0x100000, 0x200000),
        signal_bytes=SIGNAL_ALIGNMENT,
        grid_counter_ptrs=(0x300000, 0x400000),
        epoch_manager=SignalEpochManager(
            world_size=2,
            num_channels=1,
            max_ep_per_launch=max_ep_per_launch,
            initial_gen=initial_gen,
        ),
    )
    binding = {
        "entry_point": "fake_collective",
        "argument_abi": ["pointer", "i32"],
        "grid_dim": [16, 1, 1],
        "block_dim": [256, 1, 1],
        "dynamic_smem_bytes": 0,
        "cooperative": cooperative,
        "requires_coresidency": True,
    }
    return cuda, ctx, loaded, ws, binding


def _require_2_gpus() -> None:
    try:
        cuda = load_cuda_driver()
        count = query_device_count(cuda)
    except (OSError, RuntimeError) as exc:
        pytest.skip(f"CUDA driver unavailable: {exc}")
    if count < 2:
        pytest.skip(f"Need >= 2 GPUs for live NVLink graph test, found {count}")


def _make_deterministic_f32(seed: int, shape: tuple[int, ...]) -> Any:
    import torch

    g = torch.Generator(device="cpu")
    g.manual_seed(seed)
    return (torch.randn(shape, generator=g, dtype=torch.float32) * 0.25).contiguous()


# ---------------------------------------------------------------------------
# 1. Deterministic Unit Tests (Anti-ABA, u32 Wrap, Ring Pool, Guards, Cleanup)
# ---------------------------------------------------------------------------


def test_unit_graph_handle_anti_aba_epoch_advancement_and_cleanup():
    cuda, ctx, loaded, ws, binding = _make_fake_setup(max_ep_per_launch=2, cooperative=True)
    orig_ctx = cuda.current_ctx

    args = [[("pointer", 0x500000), ("i32", 0)], [("pointer", 0x600000), ("i32", 0)]]

    with MultiGpuGraphExecutor(ctx) as ex:
        handle = ex.build_graph(
            loaded,
            binding,
            args,
            workspace=ws,
            epoch_arg_index=1,
        )
        assert isinstance(handle, MultiGpuGraphHandle)
        assert handle.uses_grid_barrier is True
        assert handle.cooperative_graph_node is True
        assert cuda.current_ctx == orig_ctx

        # Cooperative graph must add kgrid_counter memset nodes and set COOPERATIVE=1
        assert len(cuda.memset_nodes) == 2
        assert [dst for _, dst, _ in cuda.memset_nodes] == [0x300000, 0x400000]
        assert list(cuda.node_coop_attrs.values()) == [1, 1]

        # Replay 8 times -> monotonic epoch_base = 0, 2, 4, ..., 14 on both ranks
        seen_epochs = []
        for k in range(8):
            ep = handle.replay()
            seen_epochs.append(ep)
            assert cuda.current_ctx == orig_ctx

        assert seen_epochs == [2 * k for k in range(8)]
        assert handle.replay_count == 8
        assert ws.epoch_manager.launch_gen == 8
        assert len(cuda.launches) == 16
        # Every replay updated both ranks with the exact monotonic epoch before launching
        launched_epochs = [ep for _, _, ep in cuda.launches]
        expected_pairs = [2 * k for k in range(8) for _ in range(2)]
        assert launched_epochs == expected_pairs

    # Exiting executor deterministically destroys all CUgraphExec & CUgraph handles
    assert handle.closed is True
    assert len(cuda.execs) == 0
    assert len(cuda.graphs) == 0
    assert len(cuda.destroyed_execs) == 2
    assert len(cuda.destroyed_graphs) == 2
    assert cuda.current_ctx == orig_ctx

    # Idempotent close
    handle.close()
    assert len(cuda.destroyed_execs) == 2


def test_unit_graph_handle_u32_wrap_refusal_and_auto_reset():
    # Near u32 overflow: initial_gen = (U32_MAX // 2) - 1 -> gen fits once, next overflows!
    max_ep = 2
    near_limit_gen = (U32_MAX // max_ep) - 1
    cuda, ctx, loaded, ws, binding = _make_fake_setup(
        initial_gen=near_limit_gen, max_ep_per_launch=max_ep, cooperative=False
    )
    args = [[("pointer", 0x500000), ("i32", 0)], [("pointer", 0x600000), ("i32", 0)]]

    # Case A: Strict fail-closed (auto_reset_on_overflow=False)
    with MultiGpuGraphExecutor(ctx) as ex:
        strict_handle = ex.build_graph(
            loaded,
            binding,
            args,
            workspace=ws,
            epoch_arg_index=1,
            auto_reset_on_overflow=False,
        )
        ep0 = strict_handle.replay()
        assert ep0 == near_limit_gen * max_ep
        launches_before = len(cuda.launches)

        with pytest.raises(MultiGpuPlanRejected, match="u32 epoch overflow"):
            strict_handle.replay()
        # No GPU launch occurred on rejected overflow
        assert len(cuda.launches) == launches_before

    # Case B: Auto host-synced reset (auto_reset_on_overflow=True)
    with MultiGpuGraphExecutor(ctx) as ex:
        auto_handle = ex.build_graph(
            loaded,
            binding,
            args,
            workspace=ws,
            epoch_arg_index=1,
            auto_reset_on_overflow=True,
        )
        ep_wrapped = auto_handle.replay()
        assert ep_wrapped == 0
        assert ws.epoch_manager.launch_gen == 1
        # Host-synced reset zeroed both ranks' signal buffers and synced before/after
        assert len(cuda.memsets_async) == 2
        assert [dst for dst, _, _ in cuda.memsets_async] == [0x100000, 0x200000]
        assert len(cuda.stream_syncs) == 4  # 2 pre-zero + 2 post-zero
        assert cuda.launches[-2][2] == 0
        assert cuda.launches[-1][2] == 0


def test_unit_graph_handle_invalid_and_closed_guards():
    cuda, ctx, loaded, ws, binding = _make_fake_setup(cooperative=False)
    args = [[("pointer", 0x500000), ("i32", 0)], [("pointer", 0x600000), ("i32", 0)]]

    with MultiGpuGraphExecutor(ctx) as ex:
        # Missing epoch_arg_index with attached workspace must be rejected (prevents silent ABA)
        with pytest.raises(MultiGpuPlanRejected, match="epoch_arg_index"):
            ex.build_graph(loaded, binding, args, workspace=ws, epoch_arg_index=None)

        # Explicit non-workspace monotonic anti-ABA guard
        manual_handle = ex.build_graph(
            loaded, binding, args, workspace=None, epoch_arg_index=1, enforce_monotonic_epoch=True
        )
        assert manual_handle.replay(epoch_base=4) == 4
        with pytest.raises(MultiGpuPlanRejected, match="anti-ABA violation"):
            manual_handle.replay(epoch_base=4)
        with pytest.raises(MultiGpuPlanRejected, match="anti-ABA violation"):
            manual_handle.replay(epoch_base=2)
        manual_handle.reset_epoch_tracking()
        assert manual_handle.replay(epoch_base=0) == 0

        # Mutating epoch_base via update_arg is refused
        with pytest.raises(ValueError, match="epoch_base"):
            manual_handle.update_arg(0, 1, 99)

        # Updating non-epoch arg succeeds and triggers param update on next replay
        manual_handle.update_arg(0, 0, 0x999000)
        assert manual_handle.replay(epoch_base=2) == 2

        # Closed handle rejects replay and update_arg
        manual_handle.close()
        with pytest.raises(RuntimeError, match="closed"):
            manual_handle.replay(epoch_base=6)
        with pytest.raises(RuntimeError, match="closed"):
            manual_handle.update_arg(0, 0, 0x888000)

        # Closed workspace rejects replay
        ws_handle = ex.build_graph(loaded, binding, args, workspace=ws, epoch_arg_index=1)
        ws.close()
        with pytest.raises(RuntimeError, match="closed MultiGpuWorkspace"):
            ws_handle.replay()

        # Unloaded kernel rejects replay
        ws.closed = False
        loaded.unload()
        with pytest.raises(RuntimeError, match="unloaded MultiGpuLoadedKernel"):
            ws_handle.replay()


def test_unit_graph_ring_prebound_zero_update_then_in_place_advance():
    cuda, ctx, loaded, ws, binding = _make_fake_setup(max_ep_per_launch=2, cooperative=True)
    args = [[("pointer", 0x500000), ("i32", 0)], [("pointer", 0x600000), ("i32", 0)]]

    with MultiGpuGraphExecutor(ctx) as ex:
        ring = ex.build_ring(
            loaded,
            binding,
            args,
            num_slots=4,
            workspace=ws,
            epoch_arg_index=1,
            prebind_epochs=True,
        )
        assert isinstance(ring, MultiGpuGraphRing)
        assert ring.num_slots == 4

        # Revolution 1 (replays 0..3): pre-bound epochs 0, 2, 4, 6 -> ZERO param updates!
        rev1 = [ring.replay() for _ in range(4)]
        assert rev1 == [(0, 0), (1, 2), (2, 4), (3, 6)]
        assert ring.zero_update_replay_count == 4
        assert ring.param_update_count == 0
        assert len(cuda.param_updates) == 0

        # Revolution 2 (replays 4..7): slots 0..3 advance in-place to 8, 10, 12, 14!
        rev2 = [ring.replay() for _ in range(4)]
        assert rev2 == [(0, 8), (1, 10), (2, 12), (3, 14)]
        assert ring.zero_update_replay_count == 4
        assert ring.param_update_count == 4
        assert len(cuda.param_updates) == 8  # 4 replays * 2 ranks
        assert ws.epoch_manager.launch_gen == 8

        # Verify exact epochs launched across all 8 replays (both ranks)
        launched_epochs = [ep for _, _, ep in cuda.launches]
        assert launched_epochs == [2 * k for k in range(8) for _ in range(2)]

    assert ring.closed is True
    assert len(cuda.execs) == 0
    assert len(cuda.graphs) == 0
    assert len(cuda.destroyed_execs) == 8
    assert len(cuda.destroyed_graphs) == 8


# ---------------------------------------------------------------------------
# 2. Live 2x A100 80GB NV12 CUDA Graph Replay & Latency Tests
# ---------------------------------------------------------------------------


def test_live_2x_a100_twoshot_allreduce_16_graph_replays_and_latency(tmp_path: Path):
    """Compile certified twoshot_allreduce, run 16 back-to-back cooperative CUDA Graph replays
    with changing inputs on every replay, verify bit-exact FP32 accuracy, and measure
    steady-state eager vs CUDA Graph replay latency on 2x A100 NV12.
    """
    _require_2_gpus()
    if not MULTIGPU_CORE.is_file():
        pytest.skip(f"multigpu_core binary not found at {MULTIGPU_CORE}")

    import torch

    n_total = 16384
    blocks = 16
    threads = 256
    num_replays = 16

    receipt = compile_certified_multigpu_kernel(
        MULTIGPU_CORE,
        ["compile", "twoshot_allreduce", "2", str(n_total), str(blocks), str(threads)],
        tmp_path / "twoshot_ar_graph",
        profile="a100@v0",
        disassemble=False,
    )
    assert receipt["compiler_provenance"]["protocol_verified"] is True
    binding = receipt["binding"]
    assert binding["cooperative"] is True
    assert binding["requires_coresidency"] is True

    with MultiGpuTorchContext((0, 1), require_native_atomics=True) as ctx:
        loaded = ctx.load_cubin(
            Path(receipt["cubin_path"]),
            binding["entry_point"],
            expected_sha256=receipt["files"]["cubin"]["sha256"],
        )
        ws = ctx.allocate_workspace(
            buf_bytes=n_total * 4,
            num_signal_channels=1,
            max_ep_per_launch=2,
            cooperative=True,
        )
        streams = [torch.cuda.Stream(device=d) for d in (0, 1)]
        in_bufs = [torch.empty((n_total,), dtype=torch.float32, device=f"cuda:{d}") for d in (0, 1)]
        out_bufs = [torch.full((n_total,), -999.0, dtype=torch.float32, device=f"cuda:{d}") for d in (0, 1)]

        combined_ptrs = list(ws.payload_ptrs) + [int(t.data_ptr()) for t in out_bufs]
        peer_tables = [
            torch.tensor(
                [ctypes.c_int64(p).value for p in combined_ptrs], dtype=torch.int64, device=f"cuda:{d}"
            )
            for d in (0, 1)
        ]

        args_per_rank = [
            [
                ("pointer", int(in_bufs[r].data_ptr())),
                ("pointer", int(out_bufs[r].data_ptr())),
                ("pointer", int(peer_tables[r].data_ptr())),
                ("pointer", ws.sig_buf_table_ptrs[r]),
                ("i32", r),
                ("i32", 0),
            ]
            for r in (0, 1)
        ]

        prepared = ctx.prepare_launch(
            loaded,
            binding,
            args_per_rank,
            streams=streams,
            workspace=ws,
            epoch_arg_index=5,
        )

        with MultiGpuGraphExecutor(ctx) as ex:
            handle = ex.from_prepared(prepared, streams=streams, upload=True)
            assert handle.uses_grid_barrier is True
            assert handle.cooperative_graph_node is True

            # 16 back-to-back graph replays with fresh distinct inputs on EVERY replay!
            for k in range(num_replays):
                x0 = _make_deterministic_f32(1000 + 37 * k, (n_total,))
                x1 = _make_deterministic_f32(2000 + 53 * k, (n_total,))
                in_bufs[0].copy_(x0, non_blocking=False)
                in_bufs[1].copy_(x1, non_blocking=False)
                torch.cuda.synchronize(0)
                torch.cuda.synchronize(1)

                ep_used = handle.replay(synchronize=True, watchdog_seconds=15.0)
                assert ep_used == 2 * k

                ref = x0 + x1
                y0 = out_bufs[0].cpu()
                y1 = out_bufs[1].cpu()
                assert torch.equal(y0.view(torch.int32), y1.view(torch.int32)), (
                    f"replay {k}: GPU 0 and GPU 1 outputs not bit-identical"
                )
                assert torch.equal(y0.view(torch.int32), ref.view(torch.int32)), (
                    f"replay {k}: twoshot_allreduce graph output differs from bit-exact FP32 sum"
                )

            assert handle.replay_count == num_replays
            assert ws.epoch_manager.launch_gen == num_replays
            for r in (0, 1):
                assert int(ws.signal_bufs[r].cpu()[0]) == 2 * num_replays

            # Steady-state latency comparison: eager PreparedMultiGpuLaunch vs MultiGpuGraphHandle
            # vs pre-bound MultiGpuGraphRing (100 back-to-back launches after 16 warmup launches).
            iters = 100
            for _ in range(16):
                prepared.launch()
            ctx.synchronize(streams=streams, watchdog_seconds=15.0)

            t0 = time.perf_counter()
            for _ in range(iters):
                prepared.launch()
            eager_enqueue_us = (time.perf_counter() - t0) * 1e6 / iters
            ctx.synchronize(streams=streams, watchdog_seconds=15.0)
            eager_us = (time.perf_counter() - t0) * 1e6 / iters

            for _ in range(16):
                handle.replay()
            ctx.synchronize(streams=streams, watchdog_seconds=15.0)

            t1 = time.perf_counter()
            for _ in range(iters):
                handle.replay()
            graph_enqueue_us = (time.perf_counter() - t1) * 1e6 / iters
            ctx.synchronize(streams=streams, watchdog_seconds=15.0)
            graph_us = (time.perf_counter() - t1) * 1e6 / iters

            ring = ex.build_ring(
                loaded,
                binding,
                args_per_rank,
                num_slots=iters,
                workspace=ws,
                streams=streams,
                epoch_arg_index=5,
                prebind_epochs=True,
                upload=True,
            )
            ctx.synchronize(streams=streams, watchdog_seconds=15.0)

            t2 = time.perf_counter()
            for _ in range(iters):
                ring.replay()
            ring_enqueue_us = (time.perf_counter() - t2) * 1e6 / iters
            ctx.synchronize(streams=streams, watchdog_seconds=15.0)
            ring_zero_upd_us = (time.perf_counter() - t2) * 1e6 / iters

            assert ring.zero_update_replay_count == iters
            assert ring.param_update_count == 0
            assert eager_us > 0.0 and graph_us > 0.0 and ring_zero_upd_us > 0.0
            print(
                f"\n[2x A100 NV12 twoshot_allreduce N={n_total}] "
                f"eager={eager_us:.2f} us (enqueue={eager_enqueue_us:.2f} us), "
                f"graph={graph_us:.2f} us (enqueue={graph_enqueue_us:.2f} us), "
                f"ring(zero-upd)={ring_zero_upd_us:.2f} us (enqueue={ring_enqueue_us:.2f} us)"
            )


def test_live_2x_a100_graph_ring_ring_allgather_16_replays(tmp_path: Path):
    """Test 4-slot MultiGpuGraphRing with 4 distinct input buffers over 16 replays
    (4 full revolutions) of certified ring_allgather on 2x A100 NV12.
    """
    _require_2_gpus()
    if not MULTIGPU_CORE.is_file():
        pytest.skip(f"multigpu_core binary not found at {MULTIGPU_CORE}")

    import torch

    n_total = 16384
    shard_n = n_total // 2
    blocks = 8
    threads = 256
    num_slots = 4
    num_replays = 16

    receipt = compile_certified_multigpu_kernel(
        MULTIGPU_CORE,
        ["compile", "ring_allgather", "2", str(n_total), str(blocks), str(threads)],
        tmp_path / "ring_ag_graph",
        profile="a100@v0",
        disassemble=False,
    )
    binding = receipt["binding"]

    with MultiGpuTorchContext((0, 1), require_native_atomics=True) as ctx:
        loaded = ctx.load_cubin(
            Path(receipt["cubin_path"]),
            binding["entry_point"],
            expected_sha256=receipt["files"]["cubin"]["sha256"],
        )
        ws = ctx.allocate_workspace(
            buf_bytes=n_total * 4,
            num_signal_channels=1,
            max_ep_per_launch=1,
            cooperative=True,
        )
        streams = [torch.cuda.Stream(device=d) for d in (0, 1)]
        slot_inputs = [
            [torch.empty((shard_n,), dtype=torch.float32, device=f"cuda:{d}") for d in (0, 1)]
            for _ in range(num_slots)
        ]
        slot_args = [
            [
                [
                    ("pointer", int(slot_inputs[s][r].data_ptr())),
                    ("pointer", ws.peer_buf_table_ptrs[r]),
                    ("pointer", ws.sig_buf_table_ptrs[r]),
                    ("i32", r),
                    ("i32", 0),
                ]
                for r in (0, 1)
            ]
            for s in range(num_slots)
        ]

        with MultiGpuGraphExecutor(ctx) as ex:
            ring = ex.build_ring(
                loaded,
                binding,
                slot_args_per_rank=slot_args,
                workspace=ws,
                streams=streams,
                epoch_arg_index=4,
                prebind_epochs=True,
                upload=True,
            )

            for k in range(num_replays):
                s = k % num_slots
                s0 = _make_deterministic_f32(3000 + 29 * k, (shard_n,))
                s1 = _make_deterministic_f32(4000 + 41 * k, (shard_n,))
                slot_inputs[s][0].copy_(s0, non_blocking=False)
                slot_inputs[s][1].copy_(s1, non_blocking=False)
                torch.cuda.synchronize(0)
                torch.cuda.synchronize(1)

                used_slot, ep = ring.replay(synchronize=True, watchdog_seconds=15.0)
                assert used_slot == s
                assert ep == k

                expected = torch.cat([s0, s1], dim=0)
                for r in (0, 1):
                    out_r = ws.payload_bufs[r].view(torch.float32)[:n_total].cpu()
                    assert torch.equal(out_r.view(torch.int32), expected.view(torch.int32)), (
                        f"ring replay {k} (slot {s}): rank {r} output mismatch"
                    )

            assert ring.zero_update_replay_count == num_slots
            assert ring.param_update_count == num_replays - num_slots
            assert ws.epoch_manager.launch_gen == num_replays
            for r in (0, 1):
                assert int(ws.signal_bufs[r].cpu()[0]) == num_replays


def test_live_2x_a100_captured_composite_pytorch_plus_kcert_graph(tmp_path: Path):
    """Capture PyTorch pre-op + KCert certified cooperative twoshot_allreduce + PyTorch post-op
    into a single CUDA Graph per GPU via cuStreamBeginCapture_v2, and replay 8 times with
    changing inputs and anti-ABA epoch advancement.
    """
    _require_2_gpus()
    if not MULTIGPU_CORE.is_file():
        pytest.skip(f"multigpu_core binary not found at {MULTIGPU_CORE}")

    import torch

    n_total = 8192
    blocks = 8
    threads = 256

    receipt = compile_certified_multigpu_kernel(
        MULTIGPU_CORE,
        ["compile", "twoshot_allreduce", "2", str(n_total), str(blocks), str(threads)],
        tmp_path / "captured_ar",
        profile="a100@v0",
        disassemble=False,
    )
    binding = receipt["binding"]

    with MultiGpuTorchContext((0, 1), require_native_atomics=True) as ctx:
        loaded = ctx.load_cubin(
            Path(receipt["cubin_path"]),
            binding["entry_point"],
            expected_sha256=receipt["files"]["cubin"]["sha256"],
        )
        ws = ctx.allocate_workspace(
            buf_bytes=n_total * 4,
            num_signal_channels=1,
            max_ep_per_launch=2,
            cooperative=True,
        )
        streams = [torch.cuda.Stream(device=d) for d in (0, 1)]
        in_bufs = [torch.ones((n_total,), dtype=torch.float32, device=f"cuda:{d}") for d in (0, 1)]
        out_bufs = [torch.zeros((n_total,), dtype=torch.float32, device=f"cuda:{d}") for d in (0, 1)]
        combined_ptrs = list(ws.payload_ptrs) + [int(t.data_ptr()) for t in out_bufs]
        peer_tables = [
            torch.tensor(
                [ctypes.c_int64(p).value for p in combined_ptrs], dtype=torch.int64, device=f"cuda:{d}"
            )
            for d in (0, 1)
        ]
        args_per_rank = [
            [
                ("pointer", int(in_bufs[r].data_ptr())),
                ("pointer", int(out_bufs[r].data_ptr())),
                ("pointer", int(peer_tables[r].data_ptr())),
                ("pointer", ws.sig_buf_table_ptrs[r]),
                ("i32", r),
                ("i32", 0),
            ]
            for r in (0, 1)
        ]

        # Warm up PyTorch elementwise kernels on each GPU before stream capture
        for r in (0, 1):
            with torch.cuda.stream(streams[r]):
                in_bufs[r].mul_(1.0)
                out_bufs[r].add_(0.0)
        ctx.synchronize(streams=streams)

        with MultiGpuGraphExecutor(ctx) as ex:
            captured = ex.capture_graph(
                loaded,
                binding,
                args_per_rank,
                pre_op=lambda rank, dev, s: in_bufs[rank].mul_(2.0),
                post_op=lambda rank, dev, s: out_bufs[rank].add_(1.5),
                streams=streams,
                workspace=ws,
                epoch_arg_index=5,
            )
            # Each captured graph has >= 4 nodes: pre_op + memset(kgrid_counter) + KCert kernel + post_op
            assert all(c >= 4 for c in captured.captured_node_counts)

            for k in range(8):
                x0 = _make_deterministic_f32(5000 + 19 * k, (n_total,))
                x1 = _make_deterministic_f32(6000 + 23 * k, (n_total,))
                in_bufs[0].copy_(x0, non_blocking=False)
                in_bufs[1].copy_(x1, non_blocking=False)
                torch.cuda.synchronize(0)
                torch.cuda.synchronize(1)

                ep = captured.replay(synchronize=True, watchdog_seconds=15.0)
                assert ep == 2 * k

                ref = (x0 * 2.0) + (x1 * 2.0) + 1.5
                for r in (0, 1):
                    y = out_bufs[r].cpu()
                    assert torch.equal(y.view(torch.int32), ref.view(torch.int32)), (
                        f"captured replay {k}: rank {r} mismatch"
                    )

            assert captured.replay_count == 8
            assert ws.epoch_manager.launch_gen == 8

            # Measure composite PyTorch + KCert eager vs captured graph latency (100 iterations)
            prepared = ctx.prepare_launch(
                loaded, binding, args_per_rank, streams=streams, workspace=ws, epoch_arg_index=5
            )
            iters = 100
            for _ in range(16):
                for r in (0, 1):
                    with torch.cuda.stream(streams[r]):
                        in_bufs[r].mul_(1.0)
                prepared.launch()
                for r in (0, 1):
                    with torch.cuda.stream(streams[r]):
                        out_bufs[r].add_(0.0)
            ctx.synchronize(streams=streams, watchdog_seconds=15.0)

            t_e0 = time.perf_counter()
            for _ in range(iters):
                for r in (0, 1):
                    with torch.cuda.stream(streams[r]):
                        in_bufs[r].mul_(1.0)
                prepared.launch()
                for r in (0, 1):
                    with torch.cuda.stream(streams[r]):
                        out_bufs[r].add_(0.0)
            comp_eager_enqueue_us = (time.perf_counter() - t_e0) * 1e6 / iters
            ctx.synchronize(streams=streams, watchdog_seconds=15.0)
            comp_eager_us = (time.perf_counter() - t_e0) * 1e6 / iters

            for _ in range(16):
                captured.replay()
            ctx.synchronize(streams=streams, watchdog_seconds=15.0)

            t_g0 = time.perf_counter()
            for _ in range(iters):
                captured.replay()
            comp_graph_enqueue_us = (time.perf_counter() - t_g0) * 1e6 / iters
            ctx.synchronize(streams=streams, watchdog_seconds=15.0)
            comp_graph_us = (time.perf_counter() - t_g0) * 1e6 / iters

            print(
                f"\n[2x A100 NV12 composite pre_op+twoshot_allreduce+post_op N={n_total}] "
                f"eager={comp_eager_us:.2f} us (enqueue={comp_eager_enqueue_us:.2f} us), "
                f"captured_graph={comp_graph_us:.2f} us (enqueue={comp_graph_enqueue_us:.2f} us), "
                f"speedup={comp_eager_us / comp_graph_us:.2f}x"
            )


def test_live_2x_a100_graph_handle_tp_gemm_rs_tf32_bk32(tmp_path: Path):
    """Test explicit MultiGpuGraphHandle on certified non-grid-barrier, co-resident
    BK=32 TF32 Tensor Core fused GEMM + ReduceScatter (dynamic SMEM = 48 KB).
    """
    _require_2_gpus()
    if not MULTIGPU_CORE.is_file():
        pytest.skip(f"multigpu_core binary not found at {MULTIGPU_CORE}")

    import torch

    m, n, k = 256, 256, 128
    bm, bn, blocks = 64, 64, 16
    tiles_total = (m // bm) * (n // bn)

    receipt = compile_certified_multigpu_kernel(
        MULTIGPU_CORE,
        ["compile", "tp_gemm_rs_tf32_bk32", "2", str(m), str(n), str(k), str(bm), str(bn), str(blocks)],
        tmp_path / "gemm_rs_graph",
        profile="a100@v0",
        disassemble=False,
    )
    binding = receipt["binding"]
    assert binding["cooperative"] is False
    assert binding["requires_coresidency"] is True
    assert binding["dynamic_smem_bytes"] > 0

    with MultiGpuTorchContext((0, 1), require_native_atomics=True) as ctx:
        loaded = ctx.load_cubin(
            Path(receipt["cubin_path"]),
            binding["entry_point"],
            expected_sha256=receipt["files"]["cubin"]["sha256"],
            dynamic_smem_bytes=int(binding["dynamic_smem_bytes"]),
        )
        ws = ctx.allocate_workspace(
            buf_bytes=(m // 2) * n * 4,
            num_signal_channels=2 * tiles_total,
            max_ep_per_launch=2,
            cooperative=False,
        )
        streams = [torch.cuda.Stream(device=d) for d in (0, 1)]
        a_bufs = [torch.empty((m, k), dtype=torch.float32, device=f"cuda:{d}") for d in (0, 1)]
        b_bufs = [torch.empty((k, n), dtype=torch.float32, device=f"cuda:{d}") for d in (0, 1)]
        out_shards = [torch.empty((m // 2, n), dtype=torch.float32, device=f"cuda:{d}") for d in (0, 1)]

        args_per_rank = [
            [
                ("pointer", int(a_bufs[r].data_ptr())),
                ("pointer", int(b_bufs[r].data_ptr())),
                ("pointer", int(out_shards[r].data_ptr())),
                ("pointer", ws.peer_buf_table_ptrs[r]),
                ("pointer", ws.sig_buf_table_ptrs[r]),
                ("i32", r),
                ("i32", 0),
            ]
            for r in (0, 1)
        ]

        with MultiGpuGraphExecutor(ctx) as ex:
            handle = ex.build_graph(
                loaded,
                binding,
                args_per_rank,
                streams=streams,
                workspace=ws,
                epoch_arg_index=6,
                upload=True,
            )
            assert handle.uses_grid_barrier is False
            assert handle.cooperative_graph_node is True

            for step in range(8):
                a0 = _make_deterministic_f32(7000 + 13 * step, (m, k))
                a1 = _make_deterministic_f32(7500 + 17 * step, (m, k))
                b0 = _make_deterministic_f32(8000 + 19 * step, (k, n))
                b1 = _make_deterministic_f32(8500 + 23 * step, (k, n))
                a_bufs[0].copy_(a0, non_blocking=False)
                a_bufs[1].copy_(a1, non_blocking=False)
                b_bufs[0].copy_(b0, non_blocking=False)
                b_bufs[1].copy_(b1, non_blocking=False)
                torch.cuda.synchronize(0)
                torch.cuda.synchronize(1)

                ep = handle.replay(synchronize=True, watchdog_seconds=15.0)
                assert ep == 2 * step

                ref_full = a0.double() @ b0.double() + a1.double() @ b1.double()
                for r in (0, 1):
                    ref_shard = ref_full[r * (m // 2) : (r + 1) * (m // 2), :].float()
                    actual = out_shards[r].cpu()
                    max_err = float((actual - ref_shard).abs().max().item())
                    # TF32 has 10-bit mantissa (~1e-3 relative); with 0.25 std and K=128 max_err < 1e-2
                    assert max_err < 1e-2, f"step {step} rank {r} TF32 GEMM+RS max_err={max_err}"


# ---------------------------------------------------------------------------
# 3. Live 2x A100 torch.library Custom Ops (torch.ops.kcert_mgpu.*) Tests
# ---------------------------------------------------------------------------


def test_live_2x_a100_torch_library_kcert_mgpu_custom_ops():
    """Verify idempotent registration, Meta/FakeTensor dispatch, cubin caching, contract guards,
    and live 2x A100 NV12 execution of all four torch.ops.kcert_mgpu.* custom ops.
    """
    _require_2_gpus()
    if not MULTIGPU_CORE.is_file():
        pytest.skip(f"multigpu_core binary not found at {MULTIGPU_CORE}")

    import torch

    ns = register_kcert_multigpu_ops()
    assert register_kcert_multigpu_ops() is ns  # idempotent

    # 1. Meta/FakeTensor shape inference for all 4 ops
    m_in = [torch.empty((64,), dtype=torch.float32, device="meta") for _ in range(2)]
    m_ar = ns.twoshot_allreduce(m_in)
    assert [tuple(t.shape) for t in m_ar] == [(64,), (64,)]
    m_ag = ns.ring_allgather(m_in)
    assert [tuple(t.shape) for t in m_ag] == [(128,), (128,)]
    m_a = [torch.empty((128, 64), dtype=torch.float32, device="meta") for _ in range(2)]
    m_b = [torch.empty((64, 128), dtype=torch.float32, device="meta") for _ in range(2)]
    m_g = [torch.empty((128,), dtype=torch.float32, device="meta") for _ in range(2)]
    m_rs = ns.tp_gemm_reducescatter_tf32(m_a, m_b)
    assert [tuple(t.shape) for t in m_rs] == [(64, 128), (64, 128)]
    m_rms = ns.tp_gemm_allreduce_rmsnorm_tf32(m_a, m_b, m_g)
    assert [tuple(t.shape) for t in m_rms] == [(128, 128), (128, 128)]

    clear_kcert_multigpu_op_cache()
    cache = get_kcert_multigpu_op_cache()
    try:
        # 2. Contract rejection checks (CPU tensor, duplicate device, invalid eps)
        with pytest.raises(MultiGpuPlanRejected, match="CUDA tensor"):
            ns.twoshot_allreduce([torch.ones(16), torch.ones(16)])
        with pytest.raises(MultiGpuPlanRejected, match="distinct GPUs"):
            ns.twoshot_allreduce(
                [torch.ones(16, device="cuda:0"), torch.ones(16, device="cuda:0")]
            )
        with pytest.raises(MultiGpuPlanRejected, match="eps > 0"):
            ns.tp_gemm_allreduce_rmsnorm_tf32(
                [torch.ones((128, 64), device="cuda:0"), torch.ones((128, 64), device="cuda:1")],
                [torch.ones((64, 128), device="cuda:0"), torch.ones((64, 128), device="cuda:1")],
                [torch.ones((128,), device="cuda:0"), torch.ones((128,), device="cuda:1")],
                0.0,
            )

        # 3. kcert_mgpu::twoshot_allreduce (3 calls: 1 compile + 2 cache hits, changing data)
        compiles_before = cache.compile_count
        hits_before = cache.cache_hits
        for step in range(3):
            x0 = _make_deterministic_f32(9000 + step * 11, (32, 128))
            x1 = _make_deterministic_f32(9100 + step * 13, (32, 128))
            outs = torch.ops.kcert_mgpu.twoshot_allreduce(
                [x0.to("cuda:0"), x1.to("cuda:1")], 8, 128
            )
            torch.cuda.synchronize(0)
            torch.cuda.synchronize(1)
            ref = x0 + x1
            assert len(outs) == 2
            assert tuple(outs[0].shape) == (32, 128)
            assert torch.equal(outs[0].cpu().view(torch.int32), ref.view(torch.int32))
            assert torch.equal(outs[1].cpu().view(torch.int32), ref.view(torch.int32))
        assert cache.compile_count == compiles_before + 1
        assert cache.cache_hits == hits_before + 2

        # 4. kcert_mgpu::ring_allgather
        s0 = _make_deterministic_f32(9200, (16, 128))
        s1 = _make_deterministic_f32(9300, (16, 128))
        ag_outs = torch.ops.kcert_mgpu.ring_allgather(
            [s0.to("cuda:0"), s1.to("cuda:1")], 8, 128
        )
        torch.cuda.synchronize(0)
        torch.cuda.synchronize(1)
        ag_ref = torch.cat([s0, s1], dim=0)
        assert [tuple(t.shape) for t in ag_outs] == [(32, 128), (32, 128)]
        assert torch.equal(ag_outs[0].cpu().view(torch.int32), ag_ref.view(torch.int32))
        assert torch.equal(ag_outs[1].cpu().view(torch.int32), ag_ref.view(torch.int32))

        # 5. kcert_mgpu::tp_gemm_reducescatter_tf32 (BK=32)
        m, n, k = 128, 128, 64
        a0 = _make_deterministic_f32(9400, (m, k))
        a1 = _make_deterministic_f32(9500, (m, k))
        b0 = _make_deterministic_f32(9600, (k, n))
        b1 = _make_deterministic_f32(9700, (k, n))
        rs_outs = torch.ops.kcert_mgpu.tp_gemm_reducescatter_tf32(
            [a0.to("cuda:0"), a1.to("cuda:1")],
            [b0.to("cuda:0"), b1.to("cuda:1")],
            64,
            64,
            32,
            8,
        )
        torch.cuda.synchronize(0)
        torch.cuda.synchronize(1)
        full_ref = (a0.double() @ b0.double() + a1.double() @ b1.double()).float()
        assert [tuple(t.shape) for t in rs_outs] == [(64, 128), (64, 128)]
        assert float((rs_outs[0].cpu() - full_ref[:64]).abs().max().item()) < 1e-2
        assert float((rs_outs[1].cpu() - full_ref[64:]).abs().max().item()) < 1e-2

        # 6. kcert_mgpu::tp_gemm_allreduce_rmsnorm_tf32
        gamma = _make_deterministic_f32(9800, (n,)) + 1.0
        eps = 1e-5
        rms_outs = torch.ops.kcert_mgpu.tp_gemm_allreduce_rmsnorm_tf32(
            [a0.to("cuda:0"), a1.to("cuda:1")],
            [b0.to("cuda:0"), b1.to("cuda:1")],
            [gamma.to("cuda:0"), gamma.to("cuda:1")],
            eps,
            8,
        )
        torch.cuda.synchronize(0)
        torch.cuda.synchronize(1)
        x_sum = a0.double() @ b0.double() + a1.double() @ b1.double()
        rms = torch.sqrt(x_sum.pow(2).mean(dim=-1, keepdim=True) + eps)
        rms_ref = ((x_sum / rms) * gamma.double()).float()
        assert [tuple(t.shape) for t in rms_outs] == [(m, n), (m, n)]
        # Replicated outputs across GPU 0 and GPU 1 must be bit-identical
        assert torch.equal(rms_outs[0].cpu().view(torch.int32), rms_outs[1].cpu().view(torch.int32))
        assert float((rms_outs[0].cpu() - rms_ref).abs().max().item()) < 2e-2
    finally:
        clear_kcert_multigpu_op_cache()


# ---------------------------------------------------------------------------
# 4. Regression Tests (Bugs #1, #2, #9, #10, #11, #12, #13)
# ---------------------------------------------------------------------------


def test_regression_bug1_ring_allgather_max_ep_per_launch_w_ge_3(monkeypatch: pytest.MonkeyPatch):
    """Bug #1: ring_allgather emits W-1 ring rounds + exit bracket at epoch_base + W for W >= 3,
    so max_ep_per_launch must be 1 for W=2 and W for W=3, 4, 8 (never W-1).
    """
    assert _ring_allgather_max_ep_per_launch(2) == 1
    assert _ring_allgather_max_ep_per_launch(3) == 3
    assert _ring_allgather_max_ep_per_launch(4) == 4
    assert _ring_allgather_max_ep_per_launch(8) == 8
    with pytest.raises(MultiGpuPlanRejected, match="world_size >= 2"):
        _ring_allgather_max_ep_per_launch(1)

    # Also verify _ring_allgather_cuda passes the exact max_ep_per_launch to _OP_CACHE.get_or_build
    import torch

    if not torch.cuda.is_available():
        return

    ns = register_kcert_multigpu_ops()
    seen_max_ep: dict[int, int] = {}

    class _StopAfterCapture(RuntimeError):
        pass

    for w, expected_ep in ((2, 1), (3, 3), (4, 4), (8, 8)):
        def _fake_validate(tensors: Any, name: str, **kwargs: Any) -> tuple[tuple[int, ...], tuple[int, ...]]:
            return tuple(range(len(tensors))), tuple(int(d) for d in tensors[0].shape)

        def _fake_get_or_build(
            key: Any,
            device_ids: tuple[int, ...],
            kernel_args: list[str],
            *,
            buf_bytes: int,
            num_signal_channels: int,
            max_ep_per_launch: int,
            **kwargs: Any,
        ) -> Any:
            seen_max_ep[len(device_ids)] = max_ep_per_launch
            raise _StopAfterCapture("captured max_ep_per_launch")

        monkeypatch.setattr(mg_graphs, "_validate_tensor_list", _fake_validate)
        monkeypatch.setattr(mg_graphs._OP_CACHE, "get_or_build", _fake_get_or_build)

        dummy_shards = [torch.zeros((16,), dtype=torch.float32, device="cuda:0") for _ in range(w)]
        with pytest.raises(_StopAfterCapture):
            ns.ring_allgather(dummy_shards, 8, 128)
        assert seen_max_ep[w] == expected_ep


def test_regression_bug2_live_2x_a100_ring_allgather_16_zero_sync_back_to_back():
    """Bug #2: 16 back-to-back zero-sync kcert_mgpu::ring_allgather calls on 2x A100 with
    distinct large inputs per call must produce bit-exact outputs with zero WAR corruption.
    """
    _require_2_gpus()
    if not MULTIGPU_CORE.is_file():
        pytest.skip(f"multigpu_core binary not found at {MULTIGPU_CORE}")

    import torch

    register_kcert_multigpu_ops()
    clear_kcert_multigpu_op_cache()
    cache = get_kcert_multigpu_op_cache()
    num_calls = 16
    shard_shape = (256, 256)  # 65536 f32 per shard -> 512 KB gathered per call

    try:
        # Prepare 16 distinct input pairs ahead of time on GPU 0 and GPU 1.
        cpu_pairs = [
            (
                _make_deterministic_f32(12000 + 31 * k, shard_shape),
                _make_deterministic_f32(13000 + 37 * k, shard_shape),
            )
            for k in range(num_calls)
        ]
        gpu_pairs = [
            (s0.to("cuda:0", non_blocking=False), s1.to("cuda:1", non_blocking=False))
            for s0, s1 in cpu_pairs
        ]
        torch.cuda.synchronize(0)
        torch.cuda.synchronize(1)

        # Warmup 1 call so compilation is outside the back-to-back zero-sync burst.
        _ = torch.ops.kcert_mgpu.ring_allgather([gpu_pairs[0][0], gpu_pairs[0][1]], 16, 256)
        torch.cuda.synchronize(0)
        torch.cuda.synchronize(1)

        # Verify ping-pong double-buffering (2 workspace banks) is active.
        ring_states = [s for k, s in cache._ops.items() if k[0] == "ring_allgather"]
        assert len(ring_states) == 1
        assert len(ring_states[0].workspaces) == 2

        # Enqueue 16 back-to-back calls with ZERO host synchronization between calls!
        all_outputs: list[list[Any]] = []
        for k in range(num_calls):
            outs = torch.ops.kcert_mgpu.ring_allgather(
                [gpu_pairs[k][0], gpu_pairs[k][1]], 16, 256
            )
            all_outputs.append(outs)

        # Single final sync after all 16 calls have been enqueued asynchronously.
        torch.cuda.synchronize(0)
        torch.cuda.synchronize(1)

        # Verify every single one of the 16 output pairs is bit-exact.
        for k in range(num_calls):
            s0, s1 = cpu_pairs[k]
            expected = torch.cat([s0, s1], dim=0)
            y0 = all_outputs[k][0].cpu()
            y1 = all_outputs[k][1].cpu()
            assert torch.equal(y0.view(torch.int32), expected.view(torch.int32)), (
                f"zero-sync ring_allgather call {k} GPU 0 output corrupted (WAR race)"
            )
            assert torch.equal(y1.view(torch.int32), expected.view(torch.int32)), (
                f"zero-sync ring_allgather call {k} GPU 1 output corrupted (WAR race)"
            )
    finally:
        clear_kcert_multigpu_op_cache()


def test_regression_bug9_explicit_epoch_base_wraparound_and_workspace_rejection():
    """Bug #9: Reject explicit epoch_base when a workspace is attached, and reject u32
    wraparound (epoch_base = U32_MAX or U32_MAX - max_ep + 1) when unmanaged.
    """
    cuda, ctx, loaded, ws, binding = _make_fake_setup(max_ep_per_launch=2, cooperative=False)
    args = [[("pointer", 0x500000), ("i32", 0)], [("pointer", 0x600000), ("i32", 0)]]

    with MultiGpuGraphExecutor(ctx) as ex:
        # 1. Workspace attached -> explicit epoch_base MUST be rejected (handle & ring)
        ws_handle = ex.build_graph(loaded, binding, args, workspace=ws, epoch_arg_index=1)
        with pytest.raises(MultiGpuPlanRejected, match="explicit epoch_base"):
            ws_handle.replay(epoch_base=0)
        with pytest.raises(MultiGpuPlanRejected, match="explicit epoch_base"):
            ws_handle.replay(epoch_base=10)
        assert ws.epoch_manager.launch_gen == 0
        assert len(cuda.launches) == 0

        ws_ring = ex.build_ring(loaded, binding, args, num_slots=2, workspace=ws, epoch_arg_index=1)
        with pytest.raises(MultiGpuPlanRejected, match="explicit epoch_base"):
            ws_ring.replay(epoch_base=0)
        assert ws.epoch_manager.launch_gen == 0

        # Direct MultiGpuCapturedGraph with workspace attached also rejects explicit epoch_base
        captured_ws = MultiGpuCapturedGraph(
            context=ctx,
            loaded=loaded,
            binding=binding,
            packed_scalars=ws_handle._packed_scalars,
            packed_arrays=ws_handle._packed_arrays,
            stream_ptrs=ws_handle._stream_ptrs,
            graphs=[ctypes.c_void_p(0), ctypes.c_void_p(0)],
            kcert_nodes=ws_handle._kernel_nodes,
            graph_execs=ws_handle._graph_execs,
            node_params=ws_handle._node_params,
            captured_node_counts=[1, 1],
            use_v2=True,
            workspace=ws,
            epoch_arg_index=1,
        )
        try:
            with pytest.raises(MultiGpuPlanRejected, match="explicit epoch_base"):
                captured_ws.replay(epoch_base=0)
        finally:
            captured_ws._closed = True  # handles owned by ws_handle

        # 2. Invalid max_ep_per_launch <= 0 rejected
        with pytest.raises(MultiGpuPlanRejected, match="max_ep_per_launch"):
            ex.build_graph(
                loaded, binding, args, workspace=None, epoch_arg_index=1, max_ep_per_launch=0
            )

        # 3. Unmanaged handle with default max_ep_per_launch=1 rejects epoch_base = U32_MAX
        manual_1 = ex.build_graph(
            loaded, binding, args, workspace=None, epoch_arg_index=1, max_ep_per_launch=1
        )
        assert manual_1.max_ep_per_launch == 1
        with pytest.raises(MultiGpuPlanRejected, match="u32 epoch range"):
            manual_1.replay(epoch_base=U32_MAX)
        with pytest.raises(MultiGpuPlanRejected, match="u32 epoch range"):
            manual_1.replay(epoch_base=-1)
        # U32_MAX - 1 fits (U32_MAX - 1 + 1 == U32_MAX)
        assert manual_1.replay(epoch_base=U32_MAX - 1) == U32_MAX - 1

        # 4. Unmanaged handle with max_ep_per_launch=4 rejects U32_MAX - max_ep + 1 and U32_MAX
        max_ep = 4
        manual_4 = ex.build_graph(
            loaded, binding, args, workspace=None, epoch_arg_index=1, max_ep_per_launch=max_ep
        )
        assert manual_4.max_ep_per_launch == max_ep
        with pytest.raises(MultiGpuPlanRejected, match="u32 epoch range"):
            manual_4.replay(epoch_base=U32_MAX)
        with pytest.raises(MultiGpuPlanRejected, match="u32 epoch range"):
            manual_4.replay(epoch_base=U32_MAX - max_ep + 1)
        # U32_MAX - max_ep fits exactly
        assert manual_4.replay(epoch_base=U32_MAX - max_ep) == U32_MAX - max_ep


def test_regression_bug10_captured_graph_owns_streams_and_synchronizes(tmp_path: Path):
    """Bug #10: capture_graph(streams=None) must retain strong references to created
    torch.cuda.Stream objects via read-only .streams property and expose .synchronize().
    """
    _require_2_gpus()
    if not MULTIGPU_CORE.is_file():
        pytest.skip(f"multigpu_core binary not found at {MULTIGPU_CORE}")

    import torch

    n_total = 4096
    receipt = compile_certified_multigpu_kernel(
        MULTIGPU_CORE,
        ["compile", "twoshot_allreduce", "2", str(n_total), "8", "256"],
        tmp_path / "captured_streams_bug10",
        profile="a100@v0",
        disassemble=False,
    )
    binding = receipt["binding"]

    with MultiGpuTorchContext((0, 1), require_native_atomics=True) as ctx:
        loaded = ctx.load_cubin(
            Path(receipt["cubin_path"]),
            binding["entry_point"],
            expected_sha256=receipt["files"]["cubin"]["sha256"],
        )
        ws = ctx.allocate_workspace(
            buf_bytes=n_total * 4,
            num_signal_channels=1,
            max_ep_per_launch=2,
            cooperative=True,
        )
        in_bufs = [torch.ones((n_total,), dtype=torch.float32, device=f"cuda:{d}") for d in (0, 1)]
        out_bufs = [torch.zeros((n_total,), dtype=torch.float32, device=f"cuda:{d}") for d in (0, 1)]
        combined_ptrs = list(ws.payload_ptrs) + [int(t.data_ptr()) for t in out_bufs]
        peer_tables = [
            torch.tensor(
                [ctypes.c_int64(p).value for p in combined_ptrs], dtype=torch.int64, device=f"cuda:{d}"
            )
            for d in (0, 1)
        ]
        args_per_rank = [
            [
                ("pointer", int(in_bufs[r].data_ptr())),
                ("pointer", int(out_bufs[r].data_ptr())),
                ("pointer", int(peer_tables[r].data_ptr())),
                ("pointer", ws.sig_buf_table_ptrs[r]),
                ("i32", r),
                ("i32", 0),
            ]
            for r in (0, 1)
        ]

        with MultiGpuGraphExecutor(ctx) as ex:
            captured = ex.capture_graph(
                loaded,
                binding,
                args_per_rank,
                streams=None,
                workspace=ws,
                epoch_arg_index=5,
            )
            # Force GC to confirm created streams stay alive on MultiGpuCapturedGraph
            gc.collect()
            assert isinstance(captured.streams, tuple)
            assert len(captured.streams) == 2
            for r, dev in enumerate((0, 1)):
                s = captured.streams[r]
                assert isinstance(s, torch.cuda.Stream)
                assert s.device.index == dev
                assert int(s.cuda_stream) == int(captured._stream_ptrs[r].value)
            # Read-only property
            with pytest.raises(AttributeError):
                captured.streams = ()  # type: ignore[misc]

            # Async replay + captured.synchronize() must produce bit-exact output
            x0 = _make_deterministic_f32(15001, (n_total,))
            x1 = _make_deterministic_f32(15002, (n_total,))
            in_bufs[0].copy_(x0, non_blocking=False)
            in_bufs[1].copy_(x1, non_blocking=False)
            torch.cuda.synchronize(0)
            torch.cuda.synchronize(1)

            ep = captured.replay(synchronize=False)
            assert ep == 0
            captured.synchronize(watchdog_seconds=15.0)

            ref = x0 + x1
            assert torch.equal(out_bufs[0].cpu().view(torch.int32), ref.view(torch.int32))
            assert torch.equal(out_bufs[1].cpu().view(torch.int32), ref.view(torch.int32))

        with pytest.raises(RuntimeError, match="closed"):
            captured.synchronize()


def test_regression_bug11_graph_exec_destroyed_on_cuGraphUpload_failure():
    """Bug #11: If cuGraphUpload fails on rank k, rank k's newly instantiated CUgraphExec
    must be destroyed along with all prior ranks' CUgraphExec and CUgraph handles.
    """
    for fail_on_call in (1, 2):
        cuda, ctx, loaded, ws, binding = _make_fake_setup(cooperative=True)
        args = [[("pointer", 0x500000), ("i32", 0)], [("pointer", 0x600000), ("i32", 0)]]

        upload_calls = 0

        def _failing_upload(ge: Any, stream: Any) -> int:
            nonlocal upload_calls
            upload_calls += 1
            if upload_calls == fail_on_call:
                return 700  # CUDA_ERROR_ILLEGAL_ADDRESS
            return 0

        cuda.cuGraphUpload = _failing_upload  # type: ignore[attr-defined]

        with MultiGpuGraphExecutor(ctx) as ex:
            with pytest.raises(RuntimeError, match="cuGraphUpload"):
                ex.build_graph(loaded, binding, args, workspace=ws, epoch_arg_index=1, upload=True)

        assert upload_calls == fail_on_call
        assert len(cuda.execs) == 0, f"Leaked CUgraphExec handles on fail_on_call={fail_on_call}"
        assert len(cuda.graphs) == 0, f"Leaked CUgraph handles on fail_on_call={fail_on_call}"
        assert len(cuda.destroyed_execs) == fail_on_call
        assert len(cuda.destroyed_graphs) == fail_on_call


def test_regression_bug12_custom_ops_reject_zero_dims_and_tiles_without_ZeroDivisionError():
    """Bug #12: Zero or negative tile sizes, dimensions, blocks, and threads must raise
    MultiGpuPlanRejected (never ZeroDivisionError) across all 4 kcert_mgpu ops (Meta & CUDA).
    """
    import torch

    ns = register_kcert_multigpu_ops()

    # 1. Meta dispatch checks (run everywhere, no GPU needed)
    m_vec_ok = [torch.empty((64,), dtype=torch.float32, device="meta") for _ in range(2)]
    m_vec_zero = [torch.empty((0,), dtype=torch.float32, device="meta") for _ in range(2)]
    m_a_ok = [torch.empty((128, 64), dtype=torch.float32, device="meta") for _ in range(2)]
    m_b_ok = [torch.empty((64, 128), dtype=torch.float32, device="meta") for _ in range(2)]
    m_g_ok = [torch.empty((128,), dtype=torch.float32, device="meta") for _ in range(2)]

    # twoshot_allreduce (Meta)
    for bad_in, blk, thr in (
        (m_vec_zero, 16, 256),
        (m_vec_ok, 0, 256),
        (m_vec_ok, 16, 0),
        (m_vec_ok, -1, 256),
    ):
        with pytest.raises(MultiGpuPlanRejected):
            ns.twoshot_allreduce(bad_in, blk, thr)

    # ring_allgather (Meta)
    for bad_in, blk, thr in (
        (m_vec_zero, 16, 256),
        (m_vec_ok, 0, 256),
        (m_vec_ok, 16, 0),
    ):
        with pytest.raises(MultiGpuPlanRejected):
            ns.ring_allgather(bad_in, blk, thr)

    # tp_gemm_reducescatter_tf32 (Meta): bm=0, bn=0, bk=0, blocks=0, m=0, n=0, k=0
    for bm, bn, bk, blk in (
        (0, 64, 32, 16),
        (64, 0, 32, 16),
        (64, 64, 0, 16),
        (64, 64, 32, 0),
        (-64, 64, 32, 16),
    ):
        with pytest.raises(MultiGpuPlanRejected):
            ns.tp_gemm_reducescatter_tf32(m_a_ok, m_b_ok, bm, bn, bk, blk)

    m_a_m0 = [torch.empty((0, 64), dtype=torch.float32, device="meta") for _ in range(2)]
    m_b_n0 = [torch.empty((64, 0), dtype=torch.float32, device="meta") for _ in range(2)]
    m_a_k0 = [torch.empty((128, 0), dtype=torch.float32, device="meta") for _ in range(2)]
    m_b_k0 = [torch.empty((0, 128), dtype=torch.float32, device="meta") for _ in range(2)]
    m_g_n0 = [torch.empty((0,), dtype=torch.float32, device="meta") for _ in range(2)]

    with pytest.raises(MultiGpuPlanRejected):
        ns.tp_gemm_reducescatter_tf32(m_a_m0, m_b_ok, 64, 64, 32, 16)
    with pytest.raises(MultiGpuPlanRejected):
        ns.tp_gemm_reducescatter_tf32(m_a_ok, m_b_n0, 64, 64, 32, 16)
    with pytest.raises(MultiGpuPlanRejected):
        ns.tp_gemm_reducescatter_tf32(m_a_k0, m_b_k0, 64, 64, 32, 16)

    # tp_gemm_allreduce_rmsnorm_tf32 (Meta): m=0, n=0, k=0, blocks=0
    with pytest.raises(MultiGpuPlanRejected):
        ns.tp_gemm_allreduce_rmsnorm_tf32(m_a_ok, m_b_ok, m_g_ok, 1e-5, 0)
    with pytest.raises(MultiGpuPlanRejected):
        ns.tp_gemm_allreduce_rmsnorm_tf32(m_a_m0, m_b_ok, m_g_ok, 1e-5, 16)
    with pytest.raises(MultiGpuPlanRejected):
        ns.tp_gemm_allreduce_rmsnorm_tf32(m_a_ok, m_b_n0, m_g_n0, 1e-5, 16)
    with pytest.raises(MultiGpuPlanRejected):
        ns.tp_gemm_allreduce_rmsnorm_tf32(m_a_k0, m_b_k0, m_g_ok, 1e-5, 16)

    # 2. CUDA dispatch checks when >= 2 GPUs are available
    if torch.cuda.is_available() and torch.cuda.device_count() >= 2:
        c_vec_ok = [torch.empty((64,), dtype=torch.float32, device=f"cuda:{d}") for d in (0, 1)]
        c_vec_zero = [torch.empty((0,), dtype=torch.float32, device=f"cuda:{d}") for d in (0, 1)]
        c_a_ok = [torch.empty((128, 64), dtype=torch.float32, device=f"cuda:{d}") for d in (0, 1)]
        c_b_ok = [torch.empty((64, 128), dtype=torch.float32, device=f"cuda:{d}") for d in (0, 1)]
        c_g_ok = [torch.empty((128,), dtype=torch.float32, device=f"cuda:{d}") for d in (0, 1)]
        c_a_m0 = [torch.empty((0, 64), dtype=torch.float32, device=f"cuda:{d}") for d in (0, 1)]
        c_b_n0 = [torch.empty((64, 0), dtype=torch.float32, device=f"cuda:{d}") for d in (0, 1)]
        c_a_k0 = [torch.empty((128, 0), dtype=torch.float32, device=f"cuda:{d}") for d in (0, 1)]
        c_b_k0 = [torch.empty((0, 128), dtype=torch.float32, device=f"cuda:{d}") for d in (0, 1)]
        c_g_n0 = [torch.empty((0,), dtype=torch.float32, device=f"cuda:{d}") for d in (0, 1)]

        for bad_in, blk, thr in ((c_vec_zero, 16, 256), (c_vec_ok, 0, 256), (c_vec_ok, 16, 0)):
            with pytest.raises(MultiGpuPlanRejected):
                ns.twoshot_allreduce(bad_in, blk, thr)
            with pytest.raises(MultiGpuPlanRejected):
                ns.ring_allgather(bad_in, blk, thr)

        for bm, bn, bk, blk in (
            (0, 64, 32, 16),
            (64, 0, 32, 16),
            (64, 64, 0, 16),
            (64, 64, 32, 0),
        ):
            with pytest.raises(MultiGpuPlanRejected):
                ns.tp_gemm_reducescatter_tf32(c_a_ok, c_b_ok, bm, bn, bk, blk)

        with pytest.raises(MultiGpuPlanRejected):
            ns.tp_gemm_reducescatter_tf32(c_a_m0, c_b_ok, 64, 64, 32, 16)
        with pytest.raises(MultiGpuPlanRejected):
            ns.tp_gemm_reducescatter_tf32(c_a_ok, c_b_n0, 64, 64, 32, 16)
        with pytest.raises(MultiGpuPlanRejected):
            ns.tp_gemm_reducescatter_tf32(c_a_k0, c_b_k0, 64, 64, 32, 16)

        with pytest.raises(MultiGpuPlanRejected):
            ns.tp_gemm_allreduce_rmsnorm_tf32(c_a_ok, c_b_ok, c_g_ok, 1e-5, 0)
        with pytest.raises(MultiGpuPlanRejected):
            ns.tp_gemm_allreduce_rmsnorm_tf32(c_a_m0, c_b_ok, c_g_ok, 1e-5, 16)
        with pytest.raises(MultiGpuPlanRejected):
            ns.tp_gemm_allreduce_rmsnorm_tf32(c_a_ok, c_b_n0, c_g_n0, 1e-5, 16)
        with pytest.raises(MultiGpuPlanRejected):
            ns.tp_gemm_allreduce_rmsnorm_tf32(c_a_k0, c_b_k0, c_g_ok, 1e-5, 16)


def test_regression_bug13_op_cache_closes_workspace_on_extra_out_oom(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
):
    """Bug #13: If extra_out_bytes or second-bank allocation fails with OOM inside
    KCertMultiGpuOpCache.get_or_build(), every already-allocated workspace must be closed.
    """
    cache = KCertMultiGpuOpCache()
    allocated_workspaces: list[Any] = []

    class _TrackedWorkspace:
        def __init__(self) -> None:
            self.payload_ptrs = (0x100000, 0x200000)
            self.closed = False
            self.close_calls = 0

        def close(self) -> None:
            self.closed = True
            self.close_calls += 1

    fail_on_ws_call: int | None = None
    ws_call_count = 0

    class _FakeOpCtx:
        def load_cubin(self, *args: Any, **kwargs: Any) -> _FakeLoadedKernel:
            return _FakeLoadedKernel((0, 1))

        def allocate_workspace(self, **kwargs: Any) -> _TrackedWorkspace:
            nonlocal ws_call_count
            ws_call_count += 1
            if fail_on_ws_call is not None and ws_call_count == fail_on_ws_call:
                raise RuntimeError("CUDA out of memory during bank-2 workspace allocation")
            ws = _TrackedWorkspace()
            allocated_workspaces.append(ws)
            return ws

        def close(self) -> None:
            pass

    fake_ctx = _FakeOpCtx()

    class _FakeEventNoop:
        def record(self, stream: Any) -> None:
            pass

    class _FakeCudaNs:
        def current_device(self) -> int:
            return 0

        def set_device(self, dev: int) -> None:
            pass

        def current_stream(self, dev: int) -> object:
            return object()

        def Event(self) -> _FakeEventNoop:
            return _FakeEventNoop()

    class _FakeTorchOom:
        float32 = "float32"
        int64 = "int64"
        cuda = _FakeCudaNs()

        def empty(self, *args: Any, **kwargs: Any) -> Any:
            raise RuntimeError("CUDA out of memory during extra_out_bytes allocation")

        def tensor(self, *args: Any, **kwargs: Any) -> Any:
            return object()

    fake_receipt = {
        "cubin_path": str(tmp_path / "fake.cubin"),
        "binding": {"entry_point": "fake_op", "cooperative": True, "dynamic_smem_bytes": 0},
        "files": {"cubin": {"sha256": "0" * 64}},
    }

    monkeypatch.setattr(cache, "get_context", lambda device_ids: fake_ctx)
    monkeypatch.setattr(mg_graphs, "_require_torch", lambda: _FakeTorchOom())
    monkeypatch.setattr(mg_graphs, "_resolve_multigpu_core_path", lambda: tmp_path / "multigpu_core")
    monkeypatch.setattr(
        mg_graphs, "compile_certified_multigpu_kernel", lambda *a, **kw: fake_receipt
    )

    try:
        # Case A: OOM during extra_out_bytes allocation closes the allocated workspace
        key_a = ("twoshot_allreduce", (0, 1), 1024, 8, 128)
        with pytest.raises(RuntimeError, match="extra_out_bytes"):
            cache.get_or_build(
                key_a,
                (0, 1),
                ["compile", "twoshot_allreduce", "2", "1024", "8", "128"],
                buf_bytes=4096,
                num_signal_channels=1,
                max_ep_per_launch=2,
                extra_out_bytes=4096,
                num_banks=1,
            )
        assert len(allocated_workspaces) == 1
        assert allocated_workspaces[0].closed is True
        assert allocated_workspaces[0].close_calls == 1
        assert key_a not in cache._ops

        # Case B: OOM during bank-2 workspace allocation closes bank-1 workspace
        allocated_workspaces.clear()
        ws_call_count = 0
        fail_on_ws_call = 2
        key_b = ("ring_allgather", (0, 1), 1024, 8, 128)
        with pytest.raises(RuntimeError, match="bank-2"):
            cache.get_or_build(
                key_b,
                (0, 1),
                ["compile", "ring_allgather", "2", "1024", "8", "128"],
                buf_bytes=4096,
                num_signal_channels=1,
                max_ep_per_launch=1,
                num_banks=2,
            )
        assert len(allocated_workspaces) == 1
        assert allocated_workspaces[0].closed is True
        assert allocated_workspaces[0].close_calls == 1
        assert key_b not in cache._ops
    finally:
        cache.clear()


def test_regression_second_pass_cold_start_init_events_recorded(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
):
    """Second-pass Bug #1: KCertMultiGpuOpCache.get_or_build() must record per-device
    init events on every bank's current stream and set bank_event_recorded = [True] * n_banks,
    preventing cold-start cross-device/cross-stream races against th.zeros/pointer-table H2D copies.
    """
    cache = KCertMultiGpuOpCache()
    recorded: list[tuple[int, str]] = []

    class _FakeWs:
        def __init__(self) -> None:
            self.payload_ptrs = [0x1000, 0x2000]

        def close(self) -> None:
            pass

    class _FakeCtx:
        def load_cubin(self, *args: Any, **kwargs: Any) -> object:
            return object()

        def allocate_workspace(self, **kwargs: Any) -> _FakeWs:
            return _FakeWs()

        def close(self) -> None:
            pass

    class _FakeEvent:
        def __init__(self, dev: int) -> None:
            self.dev = dev

        def record(self, stream: Any) -> None:
            recorded.append((self.dev, str(stream)))

    class _FakeCuda:
        def __init__(self) -> None:
            self._dev = 0

        def current_device(self) -> int:
            return self._dev

        def set_device(self, d: int) -> None:
            self._dev = d

        def current_stream(self, d: int) -> str:
            return f"stream_dev_{d}"

        def Event(self) -> _FakeEvent:
            return _FakeEvent(self._dev)

    class _FakeTorch:
        float32 = "f32"
        int64 = "i64"

        def __init__(self) -> None:
            self.cuda = _FakeCuda()

    fake_receipt = {
        "cubin_path": str(tmp_path / "fake.cubin"),
        "binding": {"entry_point": "fake_op", "cooperative": False, "dynamic_smem_bytes": 0},
        "files": {"cubin": {"sha256": "0" * 64}},
    }

    monkeypatch.setattr(cache, "get_context", lambda device_ids: _FakeCtx())
    monkeypatch.setattr(mg_graphs, "_require_torch", lambda: _FakeTorch())
    monkeypatch.setattr(mg_graphs, "_resolve_multigpu_core_path", lambda: tmp_path / "multigpu_core")
    monkeypatch.setattr(
        mg_graphs, "compile_certified_multigpu_kernel", lambda *a, **kw: fake_receipt
    )

    try:
        _, state = cache.get_or_build(
            ("ring_allgather", (0, 1), 1024, 8, 128),
            (0, 1),
            ["compile", "ring_allgather", "2", "1024", "8", "128"],
            buf_bytes=4096,
            num_signal_channels=1,
            max_ep_per_launch=1,
            num_banks=2,
        )
        assert state.bank_event_recorded == [True, True]
        assert recorded == [
            (0, "stream_dev_0"),
            (1, "stream_dev_1"),
            (0, "stream_dev_0"),
            (1, "stream_dev_1"),
        ]
    finally:
        cache.clear()


def test_regression_second_pass_live_2x_a100_tp_gemm_rs_2bank_cross_stream():
    """Second-pass Bug #2: kcert_mgpu::tp_gemm_reducescatter_tf32 must use 2 ping-pong banks
    with _wait_bank_ready() and per-bank event recording so alternating cross-stream calls
    execute cleanly with zero cold-start or cross-stream workspace races.
    """
    _require_2_gpus()
    import torch

    clear_kcert_multigpu_op_cache()
    register_kcert_multigpu_ops()
    cache = get_kcert_multigpu_op_cache()
    m, n, k = 128, 128, 64
    try:
        s_a0, s_a1 = torch.cuda.Stream(device=0), torch.cuda.Stream(device=1)
        s_b0, s_b1 = torch.cuda.Stream(device=0), torch.cuda.Stream(device=1)
        refs: list[torch.Tensor] = []
        outputs: list[list[torch.Tensor]] = []

        for step in range(8):
            a0 = _make_deterministic_f32(15000 + step * 17, (m, k))
            a1 = _make_deterministic_f32(15100 + step * 19, (m, k))
            b0 = _make_deterministic_f32(15200 + step * 23, (k, n))
            b1 = _make_deterministic_f32(15300 + step * 29, (k, n))
            refs.append((a0.double() @ b0.double() + a1.double() @ b1.double()).float())

            st0, st1 = (s_a0, s_a1) if step % 2 == 0 else (s_b0, s_b1)
            with torch.cuda.stream(st0), torch.cuda.stream(st1):
                outs = torch.ops.kcert_mgpu.tp_gemm_reducescatter_tf32(
                    [a0.to("cuda:0", non_blocking=True), a1.to("cuda:1", non_blocking=True)],
                    [b0.to("cuda:0", non_blocking=True), b1.to("cuda:1", non_blocking=True)],
                    64,
                    64,
                    32,
                    8,
                )
            outputs.append(outs)

        torch.cuda.synchronize(0)
        torch.cuda.synchronize(1)

        key = ("tp_gemm_reducescatter_tf32", (0, 1), m, n, k, 64, 64, 32, 8)
        state = cache._ops[key]
        assert len(state.workspaces) == 2
        assert state.bank_event_recorded == [True, True]

        for step, (outs, ref) in enumerate(zip(outputs, refs)):
            err0 = float((outs[0].cpu() - ref[:64]).abs().max().item())
            err1 = float((outs[1].cpu() - ref[64:]).abs().max().item())
            assert err0 < 1e-2, f"step {step} GPU 0 err={err0}"
            assert err1 < 1e-2, f"step {step} GPU 1 err={err1}"
    finally:
        clear_kcert_multigpu_op_cache()


def test_regression_third_pass_current_device_preserved_on_cold_start_and_clear():
    """Third-pass Bug #1: Cold-start custom op invocation (get_context/load_cubin/allocate_workspace)
    and clear_kcert_multigpu_op_cache() must preserve torch.cuda.current_device() == 0.
    """
    _require_2_gpus()
    import torch

    clear_kcert_multigpu_op_cache()
    register_kcert_multigpu_ops()
    torch.cuda.set_device(0)
    assert torch.cuda.current_device() == 0
    try:
        x0 = _make_deterministic_f32(16000, (16, 64)).to("cuda:0")
        x1 = _make_deterministic_f32(16100, (16, 64)).to("cuda:1")
        outs = torch.ops.kcert_mgpu.twoshot_allreduce([x0, x1], 8, 128)
        assert torch.cuda.current_device() == 0
        torch.cuda.synchronize(0)
        torch.cuda.synchronize(1)
        assert torch.equal(outs[0].cpu().view(torch.int32), (x0.cpu() + x1.cpu()).view(torch.int32))
    finally:
        clear_kcert_multigpu_op_cache()
        assert torch.cuda.current_device() == 0


def test_regression_third_pass_update_arg_rejects_negative_epoch_index():
    """Third-pass Bug #2: MultiGpuGraphHandle.update_arg() must normalize negative arg_index
    before checking epoch_arg_index so -1 / -2 cannot bypass the anti-ABA guard.
    """
    fake_cuda = _FakeCudaGraphDriver()
    fake_ctx = _FakeContext(fake_cuda)
    loaded = _FakeLoadedKernel((0, 1))
    binding = {
        "entry_point": "fake_k",
        "grid_dim": [1, 1, 1],
        "block_dim": [128, 1, 1],
        "cooperative": False,
        "requires_coresidency": True,
        "dynamic_smem_bytes": 0,
    }
    args = [[("pointer", 0x1000), ("i32", r), ("i32", 0)] for r in range(2)]
    with MultiGpuGraphExecutor(fake_ctx) as ex:
        h = ex.build_graph(loaded, binding, args, epoch_arg_index=2)
        with pytest.raises(ValueError, match="epoch_base"):
            h.update_arg(0, -1, 999)
        with pytest.raises(IndexError, match="out of range"):
            h.update_arg(0, -4, 0)
        with pytest.raises(IndexError, match="out of range"):
            h.update_arg(0, 3, 0)
        # Non-epoch negative index (-2 -> index 1) is still allowed
        h.update_arg(0, -2, 7)
        assert h._packed_scalars[0][1].value == 7


def test_regression_third_pass_clone_oom_still_records_bank_events(
    monkeypatch: pytest.MonkeyPatch,
):
    """Third-pass Bug #3: If .clone() raises OOM mid-loop after ctx.launch_kernel(),
    the remaining ranks' bank_events must still be recorded and next_bank rotated.
    """
    _require_2_gpus()
    import torch

    clear_kcert_multigpu_op_cache()
    register_kcert_multigpu_ops()
    cache = get_kcert_multigpu_op_cache()
    try:
        x0 = _make_deterministic_f32(17000, (16, 64)).to("cuda:0")
        x1 = _make_deterministic_f32(17100, (16, 64)).to("cuda:1")
        # Prime cache on call 0 (bank 0)
        torch.ops.kcert_mgpu.ring_allgather([x0, x1], 8, 128)
        torch.cuda.synchronize(0)
        torch.cuda.synchronize(1)

        key = ("ring_allgather", (0, 1), 2 * 16 * 64, 8, 128)
        state = cache._ops[key]
        assert state.next_bank == 1
        bank = state.next_bank

        # Replace bank 1's events with tracking wrappers and fail .clone() on rank 1
        recorded: list[int] = []
        orig_events = state.bank_events[bank]

        class _TrackEvent:
            def __init__(self, r: int, real: Any) -> None:
                self._r = r
                self._real = real

            def record(self, stream: Any) -> None:
                recorded.append(self._r)
                self._real.record(stream)

            def __getattr__(self, name: str) -> Any:
                return getattr(self._real, name)

        state.bank_events[bank] = [_TrackEvent(r, ev) for r, ev in enumerate(orig_events)]
        orig_clone = torch.Tensor.clone
        clone_calls = 0

        def _failing_clone(self: torch.Tensor, *a: Any, **kw: Any) -> torch.Tensor:
            nonlocal clone_calls
            clone_calls += 1
            if clone_calls == 2:
                raise RuntimeError("Simulated CUDA OOM on rank 1 clone")
            return orig_clone(self, *a, **kw)

        monkeypatch.setattr(torch.Tensor, "clone", _failing_clone)
        with pytest.raises(RuntimeError, match="Simulated CUDA OOM"):
            torch.ops.kcert_mgpu.ring_allgather([x0, x1], 8, 128)
        monkeypatch.undo()

        # Both rank 0 and rank 1 events MUST have been recorded, and next_bank rotated to 0
        assert recorded == [0, 1]
        assert state.bank_event_recorded[bank] is True
        assert state.next_bank == 0
        torch.cuda.synchronize(0)
        torch.cuda.synchronize(1)
    finally:
        clear_kcert_multigpu_op_cache()
