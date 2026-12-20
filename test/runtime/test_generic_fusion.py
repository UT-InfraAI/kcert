"""Unit and live 2x A100 tests for Phase 8 Generic Fusion, High-Priority ``comm_stream``, and Zero-Stall P2P."""
from __future__ import annotations

import json
import os
from pathlib import Path
import socket
import stat
import sys
import time
from typing import Any

import pytest

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

import torch
import torch.distributed as dist
import torch.nn.functional as F

from kcert.distributed import (
    AxisRole,
    AxisSpec,
    FusionMode,
    compile_sharded_function,
    default_multigpu_core_path,
    patch_torch_distributed,
)
from kcert.generic_fusion import (
    RegionComputeKind,
    check_fusion_axis_soundness,
    detect_mode1_region_kind,
    execute_dual_stream_consumer_pipe,
    execute_dual_stream_producer_pipe,
    execute_dual_stream_ulysses_sdpa,
    propagate_aten_axis_roles,
    propagate_op_axis_roles,
    trace_and_plan_generic_fusion,
    validate_generic_fusion_ir,
)
from kcert.multigpu_intake import detect_rank_dependent_control_flow
from kcert.multigpu_session import ShardedSession, ShardedVerificationError


MULTIGPU_CORE = default_multigpu_core_path()


def _find_free_port() -> int:
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as s:
        s.bind(("127.0.0.1", 0))
        return int(s.getsockname()[1])


def _require_cuda_gpus(n: int = 2) -> None:
    if not torch.cuda.is_available() or torch.cuda.device_count() < n:
        pytest.skip(f"Requires >= {n} CUDA GPUs")


def _write_fake_core(path: Path, body: str) -> Path:
    path.write_text("#!/bin/sh\n" + body, encoding="utf-8")
    path.chmod(path.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
    return path


# ---------------------------------------------------------------------------
# Part A: Unit Tests for ATen tile_axis_role Propagator & Soundness Rules
# ---------------------------------------------------------------------------


def test_axis_soundness_rmsnorm_hidden_dim_refused_and_outer_dim_accepted():
    """RMSNorm hidden-dim ReduceScatter is AxisCoupled -> REFUSED; outer token dim -> ACCEPTED."""
    refused = check_fusion_axis_soundness(
        direction="producer_pipe",
        collective_op="reduce_scatter_tensor",
        collective_dim=-1,  # hidden dim H of [B, S, H]
        compute_op="rms_norm",
        input_shapes=[(4, 128, 1024)],
        output_shape=(4, 128, 1024),
        reduce_op="sum",
        attrs={"normalized_shape": (1024,)},
    )
    assert not refused.admitted
    assert refused.pipe_kind == "Refused"
    assert refused.axis_spec is not None
    assert refused.axis_spec.role == AxisRole.COUPLED

    accepted = check_fusion_axis_soundness(
        direction="producer_pipe",
        collective_op="reduce_scatter_tensor",
        collective_dim=0,  # batch/token outer dim is AxisIndependent!
        compute_op="rms_norm",
        input_shapes=[(4, 128, 1024)],
        output_shape=(4, 128, 1024),
        reduce_op="sum",
        attrs={"normalized_shape": (1024,)},
    )
    assert accepted.admitted
    assert accepted.pipe_kind == "FgsProducerPipe"
    assert accepted.axis_spec is not None
    assert accepted.axis_spec.role == AxisRole.INDEPENDENT


def test_axis_soundness_allgather_gemm_m_accepted_and_k_refused():
    """AllGather(dim=0) -> GEMM M-dim ACCEPTED; AllGather(dim=1) -> GEMM K-dim REFUSED."""
    refused_k = check_fusion_axis_soundness(
        direction="consumer_pipe",
        collective_op="all_gather_into_tensor",
        collective_dim=1,  # K contraction axis of A [M, K]
        compute_op="mm",
        input_shapes=[(256, 512), (512, 1024)],
        output_shape=(256, 1024),
        input_index=0,
    )
    assert not refused_k.admitted
    assert refused_k.pipe_kind == "Refused"
    assert refused_k.axis_spec is not None
    assert refused_k.axis_spec.role == AxisRole.HOMOMORPHIC
    assert refused_k.axis_spec.reduce_op == "sum"

    accepted_m = check_fusion_axis_soundness(
        direction="consumer_pipe",
        collective_op="all_gather_into_tensor",
        collective_dim=0,  # M axis of A [M, K]
        compute_op="mm",
        input_shapes=[(256, 512), (512, 1024)],
        output_shape=(256, 1024),
        input_index=0,
    )
    assert accepted_m.admitted
    assert accepted_m.pipe_kind == "FgsConsumerPipe"
    assert accepted_m.mode == FusionMode.MODE2_DUAL_STREAM
    assert accepted_m.axis_spec is not None
    assert accepted_m.axis_spec.role == AxisRole.INDEPENDENT


def test_axis_soundness_ulysses_head_sdpa_accepted_and_noncommutative_scan_refused():
    """Ulysses head-axis SDPA ACCEPTED; SDPA Seq_KV ring ACCEPTED; non-commutative scan ring REFUSED."""
    ulysses_ok = check_fusion_axis_soundness(
        direction="consumer_pipe",
        collective_op="all_to_all",
        collective_dim=1,  # H in [B, H, S, D]
        compute_op="scaled_dot_product_attention",
        input_shapes=[(2, 8, 512, 64), (2, 8, 512, 64), (2, 8, 512, 64)],
        output_shape=(2, 8, 512, 64),
        input_index=0,
    )
    assert ulysses_ok.admitted
    assert ulysses_ok.pipe_kind == "FgsConsumerPipe"
    assert ulysses_ok.axis_spec.role == AxisRole.INDEPENDENT

    ring_sdpa_ok = check_fusion_axis_soundness(
        direction="ring_online",
        collective_op="p2p_exchange",
        collective_dim=2,  # Seq_KV in K [B, H, S_kv, D]
        compute_op="scaled_dot_product_attention",
        input_shapes=[(2, 8, 512, 64), (2, 8, 512, 64), (2, 8, 512, 64)],
        output_shape=(2, 8, 512, 64),
        input_index=1,
    )
    assert ring_sdpa_ok.admitted
    assert ring_sdpa_ok.pipe_kind == "FgsRingOnline"
    assert ring_sdpa_ok.axis_spec.role == AxisRole.ONLINE_MONOID
    assert ring_sdpa_ok.axis_spec.is_commutative is True

    scan_ring_refused = check_fusion_axis_soundness(
        direction="ring_online",
        collective_op="p2p_exchange",
        collective_dim=1,  # sequence dim of cumsum [B, S, D]
        compute_op="cumsum",
        input_shapes=[(2, 512, 64)],
        output_shape=(2, 512, 64),
        input_index=0,
        attrs={"dim": 1},
    )
    assert not scan_ring_refused.admitted
    assert scan_ring_refused.pipe_kind == "Refused"
    assert scan_ring_refused.axis_spec.role == AxisRole.ONLINE_MONOID
    assert scan_ring_refused.axis_spec.is_commutative is False


def test_axis_propagation_through_views_merges_and_permutations():
    """Verify shape/view propagation preserves outer independent dims and couples merged coupled dims."""
    dag = [
        {
            "name": "normed",
            "op": "rms_norm",
            "inputs": ["x"],
            "input_shapes": [(4, 8, 64)],
            "output_shape": (4, 8, 64),
            "attrs": {"normalized_shape": (64,)},
        },
        {
            "name": "split_heads",
            "op": "view",
            "inputs": ["normed"],
            "input_shapes": [(4, 8, 64)],
            "output_shape": (4, 8, 4, 16),
            "attrs": {},
        },
        {
            "name": "transposed",
            "op": "transpose",
            "inputs": ["split_heads"],
            "input_shapes": [(4, 8, 4, 16)],
            "output_shape": (4, 4, 8, 16),
            "attrs": {"dim0": 1, "dim1": 2},
        },
        {
            "name": "merged_coupled",
            "op": "reshape",
            "inputs": ["transposed"],
            "input_shapes": [(4, 4, 8, 16)],
            "output_shape": (4, 4, 128),  # merges seq(8, Indep) with d(16, Coupled) -> Coupled!
            "attrs": {},
        },
    ]
    roles = propagate_aten_axis_roles(dag)
    assert [r.role for r in roles["normed"]] == [AxisRole.INDEPENDENT, AxisRole.INDEPENDENT, AxisRole.COUPLED]
    assert [r.role for r in roles["split_heads"]] == [
        AxisRole.INDEPENDENT, AxisRole.INDEPENDENT, AxisRole.COUPLED, AxisRole.COUPLED
    ]
    assert [r.role for r in roles["transposed"]] == [
        AxisRole.INDEPENDENT, AxisRole.COUPLED, AxisRole.INDEPENDENT, AxisRole.COUPLED
    ]
    # Outer dim 0 stays Independent; merged (8, 16) -> 128 becomes Coupled!
    assert [r.role for r in roles["merged_coupled"]] == [
        AxisRole.INDEPENDENT, AxisRole.COUPLED, AxisRole.COUPLED
    ]


def test_mode1_region_recognizers():
    """Verify compound Mode 1 region recognizers (RoPE, Adam, BlockFP8, VarianceSumSq)."""
    assert detect_mode1_region_kind(["slice", "neg", "cat", "cos", "sin", "mul", "add"]) == RegionComputeKind.ROPE_PAIR
    assert (
        detect_mode1_region_kind(["mul", "add", "addcmul", "sqrt", "add", "addcdiv"])
        == RegionComputeKind.FUSED_ADAM_STEP
    )
    assert (
        detect_mode1_region_kind(["_to_copy", "mul"], dtypes=["float8_e4m3fn", "bfloat16"])
        == RegionComputeKind.BLOCK_FP8_DEQUANT
    )
    assert detect_mode1_region_kind(["pow", "sum"]) == RegionComputeKind.UNARY_SQUARE
    assert detect_mode1_region_kind(["square", "sum"]) == RegionComputeKind.UNARY_SQUARE
    assert detect_mode1_region_kind(["silu"]) == RegionComputeKind.UNARY_SILU


def test_fx_soundness_gates_autograd_rank_dependence_and_opaque_fallback():
    """Verify autograd refusal, AST+hook rank-dependence refusal, and exception-safe fallback."""
    # 1. Autograd gate
    def simple_ar(x: torch.Tensor) -> torch.Tensor:
        y = x * 2.0
        dist.all_reduce(y)
        return y

    x_grad = torch.randn(8, 16, requires_grad=True)
    plan_grad = trace_and_plan_generic_fusion(simple_ar, (x_grad,), world_size=2)
    assert not plan_grad.admitted
    assert plan_grad.refusal_reason == "autograd_requires_grad"

    # 2. Rank-dependent control flow gate (AST pre-scan)
    def rank_branch_fn(x: torch.Tensor) -> torch.Tensor:
        rk = dist.get_rank()
        if rk == 0:
            return x + 1.0
        return x - 1.0

    assert detect_rank_dependent_control_flow(
        "def f(x):\n    rk = dist.get_rank()\n    if rk == 0:\n        return x\n"
    )
    with torch.no_grad():
        plan_rk = trace_and_plan_generic_fusion(rank_branch_fn, (torch.randn(4, 4),), world_size=2)
    assert not plan_rk.admitted
    assert "rank_dependent" in plan_rk.refusal_reason

    # 3. Runtime dist.get_rank hook gate (even when no `if` statement on rank)
    def rank_scale_fn(x: torch.Tensor) -> torch.Tensor:
        return x + float(dist.get_rank())

    with torch.no_grad():
        plan_rk2 = trace_and_plan_generic_fusion(rank_scale_fn, (torch.randn(4, 4),), world_size=2)
    assert not plan_rk2.admitted
    assert "rank_dependent" in plan_rk2.refusal_reason

    # 4. Exception-safe opaque op fallback
    def opaque_fn(x: torch.Tensor) -> torch.Tensor:
        if x.sum().item() > 0:  # data-dependent host sync fails fake tracing!
            return x + 1.0
        return x - 1.0

    with torch.no_grad():
        plan_opaque = trace_and_plan_generic_fusion(opaque_fn, (torch.randn(4, 4),), world_size=2)
    assert not plan_opaque.admitted
    assert plan_opaque.refusal_reason.startswith("fx_trace_failed:")

    # 5. Positive FX fake trace: AllGather(dim=0) |> Matmul -> Admitted FgsConsumerPipe!
    def ag_matmul_fn(x_local: torch.Tensor, w: torch.Tensor) -> torch.Tensor:
        ws = dist.get_world_size()
        out = torch.empty((x_local.shape[0] * ws, x_local.shape[1]), dtype=x_local.dtype, device=x_local.device)
        dist.all_gather_into_tensor(out, x_local)
        return torch.mm(out, w)

    with torch.no_grad():
        plan_ag = trace_and_plan_generic_fusion(
            ag_matmul_fn, (torch.randn(16, 32), torch.randn(32, 64)), world_size=2
        )
    assert plan_ag.admitted
    assert plan_ag.pipe_kind == "FgsConsumerPipe"
    assert plan_ag.plan_digest63 > 0

    # 6. Negative FX fake trace: AllGather |> cat(dim=1) |> Matmul -> Refused!
    def ag_dim1_matmul_fn(x_local: torch.Tensor, w: torch.Tensor) -> torch.Tensor:
        ws = dist.get_world_size()
        parts = [torch.empty_like(x_local) for _ in range(ws)]
        dist.all_gather(parts, x_local)
        full = torch.cat(parts, dim=1)
        return torch.mm(full, w)

    with torch.no_grad():
        plan_ag_bad = trace_and_plan_generic_fusion(
            ag_dim1_matmul_fn, (torch.randn(16, 32), torch.randn(64, 48)), world_size=2
        )
    assert not plan_ag_bad.admitted
    assert plan_ag_bad.plan_digest63 == 0


def test_sharded_session_verify_and_fuse_generic_fail_closed_and_mock_subcommand(tmp_path: Path):
    """Verify ShardedSession.verify_and_fuse_generic fails closed without fuse-generic-ir and parses when present."""
    sample_ir = {
        "schema": "kcert.generic-fusion-ir/v1",
        "world_size": 2,
        "target": "a100@v0",
        "stages": [
            {"id": "c0", "kind": "GsCompute", "op": "mm"},
            {"id": "d1", "kind": "GsCollective", "op": "reduce_scatter_tensor"},
        ],
    }
    # Core without fuse-generic-ir -> fail-closed ShardedVerificationError!
    core_no_generic = _write_fake_core(
        tmp_path / "core_no_generic.sh",
        'if [ "$1" = "--help" ]; then echo "multigpu_core compile-pipeline"; exit 0; fi\nexit 2\n',
    )
    sess = ShardedSession.from_pipeline({"name": "g", "stages": []}, world_size=2, core_path=core_no_generic)
    with pytest.raises(ShardedVerificationError, match="fuse-generic-ir"):
        sess.verify_and_fuse_generic(sample_ir)

    # Core WITH fuse-generic-ir -> validates & returns certified result!
    resp = json.dumps(
        {
            "status": "verified",
            "pipeline_ok": True,
            "stages": [
                {
                    "id": "fg0",
                    "kind": "FgsProducerPipe",
                    "op": "fused_region_reducescatter",
                    "mode": "ModeInKernelRegion",
                    "region_kind": "RcUnaryAct(SiLU)",
                    "source_stages": ["c0", "d1"],
                }
            ],
            "fusion_refusals": [],
        }
    )
    core_with_generic = _write_fake_core(
        tmp_path / "core_with_generic.sh",
        'if [ "$1" = "--help" ]; then echo "multigpu_core fuse-generic-ir"; exit 0; fi\n'
        f"printf '%s\\n' '{resp}'\nexit 0\n",
    )
    sess_ok = ShardedSession.from_pipeline({"name": "g", "stages": []}, world_size=2, core_path=core_with_generic)
    res = sess_ok.verify_and_fuse_generic(sample_ir)
    assert res.ok is True
    assert res.verified_by == "multigpu_core:fuse-generic-ir"
    assert len(res.stages) == 1
    assert res.stages[0].mode == FusionMode.MODE1_IN_KERNEL
    assert res.stages[0].region_kind == RegionComputeKind.UNARY_SILU


# ---------------------------------------------------------------------------
# Part B: Live 2x A100 Multi-GPU Workers & Tests
# ---------------------------------------------------------------------------


def _worker_comm_stream_record_stream_safety(rank: int, world_size: int, port: int, cache_dir: str) -> None:
    os.environ["MASTER_ADDR"] = "127.0.0.1"
    os.environ["MASTER_PORT"] = str(port)
    dist.init_process_group(backend="gloo", rank=rank, world_size=world_size)
    try:
        torch.cuda.set_device(rank)
        dev = torch.device(f"cuda:{rank}")
        peer = 1 - rank
        with patch_torch_distributed(cache_dir=cache_dir, transport="nvlink") as backend:
            # 1. Verify high-priority comm_stream and 2-banked varlen/comm scratch under allocator churn
            for it in range(50):
                # Create non-contiguous transposed source -> forces temporary .contiguous()!
                base = (torch.arange(64 * 128, dtype=torch.float32, device=dev) + float(rank * 10000 + it)).view(128, 64)
                temp_send = base.t().contiguous()  # temporary that goes out of scope immediately!
                recv_buf = torch.empty((64, 128), dtype=torch.float32, device=dev)

                reqs = dist.batch_isend_irecv([
                    dist.P2POp(dist.isend, temp_send, peer),
                    dist.P2POp(dist.irecv, recv_buf, peer),
                ])
                # Drop reference to temp_send AND churn the caching allocator heavily on caller_stream!
                del temp_send
                for _ in range(4):
                    churn = torch.full((64, 128), -999.0, dtype=torch.float32, device=dev)
                    churn.mul_(2.0)
                    del churn

                for r in reqs:
                    r.wait()

                expected = (torch.arange(64 * 128, dtype=torch.float32, device=dev) + float(peer * 10000 + it)).view(128, 64).t().contiguous()
                assert torch.equal(recv_buf, expected), f"rank {rank} iter {it} P2P record_stream corruption!"

                # 2. Async all_to_all_single with temporary .contiguous() + allocator churn
                a2a_in = (torch.arange(2 * 64, dtype=torch.float32, device=dev) + float(rank * 1000 + it)).view(2, 64)
                a2a_out = torch.empty_like(a2a_in)
                w_a2a = dist.all_to_all_single(
                    a2a_out,
                    a2a_in.clone().contiguous(),
                    output_split_sizes=[1, 1],
                    input_split_sizes=[1, 1],
                    async_op=True,
                )
                churn2 = torch.full((2, 64), -777.0, dtype=torch.float32, device=dev)
                churn2.add_(1.0)
                del churn2
                w_a2a.wait()
                exp_r0 = torch.arange(64, dtype=torch.float32, device=dev) + float(0 * 1000 + it + rank * 64)
                exp_r1 = torch.arange(64, dtype=torch.float32, device=dev) + float(1 * 1000 + it + rank * 64)
                assert torch.equal(a2a_out[0], exp_r0), f"rank {rank} iter {it} async a2a[0] mismatch"
                assert torch.equal(a2a_out[1], exp_r1), f"rank {rank} iter {it} async a2a[1] mismatch"

                # 3. Async all_gather_into_tensor + allocator churn
                ag_in = torch.full((32, 32), float(rank + 1 + it), dtype=torch.float32, device=dev)
                ag_out = torch.empty((2, 32, 32), dtype=torch.float32, device=dev)
                w_ag = dist.all_gather_into_tensor(ag_out, ag_in.clone(), async_op=True)
                churn3 = torch.full((32, 32), -555.0, dtype=torch.float32, device=dev)
                del churn3
                w_ag.wait()
                assert torch.all(ag_out[0] == float(1 + it)).item()
                assert torch.all(ag_out[1] == float(2 + it)).item()

            # Also exercise sync varlen bank allocation so 2-banked varlen pool is verified
            v_in = torch.arange(2 * 16, dtype=torch.float32, device=dev).view(2, 16)
            v_out = torch.empty_like(v_in)
            dist.all_to_all_single(v_out, v_in, output_split_sizes=[1, 1], input_split_sizes=[1, 1], async_op=False)
            torch.cuda.synchronize(rank)
            pool = next(iter(backend._pools.values()))
            assert pool._comm_stream is not None
            assert int(pool._comm_stream.cuda_stream) != int(torch.cuda.current_stream(rank).cuda_stream)
            assert isinstance(pool._varlen_send_counts_dev, tuple) and len(pool._varlen_send_counts_dev) == 2
            stats = backend.stats()
            assert stats["nccl_fallback_calls"] == 0, f"Unexpected fallback: {stats}"
    finally:
        dist.destroy_process_group()


def test_live_2x_a100_comm_stream_record_stream_lifetime_safety(tmp_path: Path):
    """Live 2x A100: comm_stream async_op + batch_isend_irecv + record_stream under heavy allocator churn."""
    _require_cuda_gpus(2)
    if not MULTIGPU_CORE.is_file():
        pytest.skip(f"multigpu_core not found at {MULTIGPU_CORE}")
    import torch.multiprocessing as mp

    port = _find_free_port()
    mp.spawn(
        _worker_comm_stream_record_stream_safety,
        args=(2, port, str(tmp_path / "cache")),
        nprocs=2,
        join=True,
    )


def _worker_ws2_p2p_self_bidir_unidir(rank: int, world_size: int, port: int, cache_dir: str) -> None:
    os.environ["MASTER_ADDR"] = "127.0.0.1"
    os.environ["MASTER_PORT"] = str(port)
    dist.init_process_group(backend="gloo", rank=rank, world_size=world_size)
    try:
        torch.cuda.set_device(rank)
        dev = torch.device(f"cuda:{rank}")
        peer = 1 - rank
        with patch_torch_distributed(cache_dir=cache_dir, transport="nvlink") as backend:
            # 1. Self-only P2P (zero remote ops -> zero NVLink traffic, zero deadlock!)
            s0 = torch.arange(32, dtype=torch.float32, device=dev) + float(rank * 100)
            r0 = torch.empty(32, dtype=torch.float32, device=dev)
            for req in dist.batch_isend_irecv([dist.P2POp(dist.isend, s0, rank), dist.P2POp(dist.irecv, r0, rank)]):
                req.wait()
            assert torch.equal(r0, s0)

            # 2. Self-send + peer-send asymmetric (Rank 0 sends to 0 AND 1; Rank 1 recvs from 0)
            if rank == 0:
                self_s = torch.arange(16, dtype=torch.float32, device=dev) + 11.0
                self_r = torch.empty(16, dtype=torch.float32, device=dev)
                peer_s = torch.arange(64, dtype=torch.float32, device=dev) + 22.0
                reqs = dist.batch_isend_irecv([
                    dist.P2POp(dist.isend, self_s, 0),
                    dist.P2POp(dist.irecv, self_r, 0),
                    dist.P2POp(dist.isend, peer_s, 1),
                ])
            else:
                peer_r = torch.empty(64, dtype=torch.float32, device=dev)
                reqs = dist.batch_isend_irecv([dist.P2POp(dist.irecv, peer_r, 0)])
            for req in reqs:
                req.wait()
            if rank == 0:
                assert torch.equal(self_r, self_s)
            else:
                assert torch.equal(peer_r, torch.arange(64, dtype=torch.float32, device=dev) + 22.0)

            # 3. Unidirectional Rank 1 -> Rank 0 (#56 pattern)
            if rank == 1:
                uni_s = torch.arange(256, dtype=torch.bfloat16, device=dev) * 0.5
                reqs = dist.batch_isend_irecv([dist.P2POp(dist.isend, uni_s, 0)])
            else:
                uni_r = torch.empty(256, dtype=torch.bfloat16, device=dev)
                reqs = dist.batch_isend_irecv([dist.P2POp(dist.irecv, uni_r, 1)])
            for req in reqs:
                req.wait()
            if rank == 0:
                assert torch.equal(uni_r, torch.arange(256, dtype=torch.bfloat16, device=dev) * 0.5)

            # 4. Bidirectional single-tensor zero-copy fast path (#71 Hyena pattern)
            hy_s = torch.randn(4, 128, 16, dtype=torch.float32, device=dev)
            hy_s.fill_(float(rank + 3))
            hy_r = torch.empty_like(hy_s)
            for req in dist.batch_isend_irecv([
                dist.P2POp(dist.isend, hy_s, peer),
                dist.P2POp(dist.irecv, hy_r, peer),
            ]):
                req.wait()
            assert torch.all(hy_r == float(peer + 3)).item()

            # 5. Bidirectional multi-tensor KV ring (#54 pattern)
            k_s = torch.full((2, 64, 4, 64), float(rank * 10 + 1), dtype=torch.bfloat16, device=dev)
            v_s = torch.full((2, 64, 4, 64), float(rank * 10 + 2), dtype=torch.bfloat16, device=dev)
            k_r = torch.empty_like(k_s)
            v_r = torch.empty_like(v_s)
            for req in dist.batch_isend_irecv([
                dist.P2POp(dist.isend, k_s, peer),
                dist.P2POp(dist.irecv, k_r, peer),
                dist.P2POp(dist.isend, v_s, peer),
                dist.P2POp(dist.irecv, v_r, peer),
            ]):
                req.wait()
            assert torch.all(k_r == float(peer * 10 + 1)).item()
            assert torch.all(v_r == float(peer * 10 + 2)).item()

            torch.cuda.synchronize(rank)
            stats = backend.stats()
            assert stats["nccl_fallback_calls"] == 0, f"Unexpected fallback: {stats}"
            assert stats["kcert_certified_calls"] == 5
    finally:
        dist.destroy_process_group()


def test_live_2x_a100_ws2_p2p_self_bidir_unidir_zero_stall(tmp_path: Path):
    """Live 2x A100: W=2 self-send + asymmetric + unidirectional + bidirectional P2P with zero coord_t stall."""
    _require_cuda_gpus(2)
    if not MULTIGPU_CORE.is_file():
        pytest.skip(f"multigpu_core not found at {MULTIGPU_CORE}")
    import torch.multiprocessing as mp

    port = _find_free_port()
    mp.spawn(
        _worker_ws2_p2p_self_bidir_unidir,
        args=(2, port, str(tmp_path / "cache")),
        nprocs=2,
        join=True,
    )


def _worker_mode2_dual_stream_correctness(rank: int, world_size: int, port: int, cache_dir: str) -> None:
    os.environ["MASTER_ADDR"] = "127.0.0.1"
    os.environ["MASTER_PORT"] = str(port)
    dist.init_process_group(backend="gloo", rank=rank, world_size=world_size)
    try:
        torch.cuda.set_device(rank)
        dev = torch.device(f"cuda:{rank}")
        torch.manual_seed(42)
        with patch_torch_distributed(cache_dir=cache_dir, transport="nvlink") as backend:
            # --- 1. Mode 2 ConsumerPipe: AllGather(dim=0) |> GEMM ---
            m_shard, k_dim, n_dim = 128, 256, 192
            full_a = torch.randn(world_size * m_shard, k_dim, dtype=torch.float32, device=dev)
            w_mat = torch.randn(k_dim, n_dim, dtype=torch.float32, device=dev)
            a_local = full_a[rank * m_shard : (rank + 1) * m_shard].contiguous()
            ref_ag_mm = torch.matmul(full_a, w_mat)

            out_strat_a = execute_dual_stream_consumer_pipe(
                backend, a_local, lambda x: torch.matmul(x, w_mat), num_chunks=None
            )
            out_strat_b = execute_dual_stream_consumer_pipe(
                backend, a_local, lambda x: torch.matmul(x, w_mat), num_chunks=2
            )
            torch.cuda.synchronize(rank)
            assert torch.allclose(out_strat_a, ref_ag_mm, atol=1e-4, rtol=1e-4), (
                f"ConsumerPipe Strat A max diff: {(out_strat_a - ref_ag_mm).abs().max().item()}"
            )
            assert torch.allclose(out_strat_b, ref_ag_mm, atol=1e-4, rtol=1e-4), (
                f"ConsumerPipe Strat B max diff: {(out_strat_b - ref_ag_mm).abs().max().item()}"
            )

            # --- 2. Mode 2 ProducerPipe: GEMM |> ReduceScatter(dim=0, SUM) ---
            m_full, k_shard, n_dim2 = 256, 128, 192
            torch.manual_seed(100)
            a_all = [torch.randn(m_full, k_shard, dtype=torch.float32, device=dev) for _ in range(world_size)]
            b_all = [torch.randn(k_shard, n_dim2, dtype=torch.float32, device=dev) for _ in range(world_size)]
            a_r, b_r = a_all[rank], b_all[rank]
            ref_full_sum = sum(torch.matmul(a_all[r], b_all[r]) for r in range(world_size))
            ref_rs = ref_full_sum[rank * (m_full // world_size) : (rank + 1) * (m_full // world_size)]

            # Chunk along each rank's M shard: for chunk c of K, compute rows [r*shard + c*cs : r*shard + (c+1)*cs]
            shard_rows = m_full // world_size

            def _chunk_gemm(c: int, k_chunks: int) -> torch.Tensor:
                cs = shard_rows // k_chunks
                a_slices = [a_r[r * shard_rows + c * cs : r * shard_rows + (c + 1) * cs] for r in range(world_size)]
                return torch.matmul(torch.cat(a_slices, dim=0), b_r)

            out_rs_2 = execute_dual_stream_producer_pipe(
                backend, _chunk_gemm, collective="reduce_scatter_tensor", op=dist.ReduceOp.SUM, num_chunks=2
            )
            out_rs_4 = execute_dual_stream_producer_pipe(
                backend, _chunk_gemm, collective="reduce_scatter_tensor", op=dist.ReduceOp.SUM, num_chunks=4
            )
            torch.cuda.synchronize(rank)
            assert torch.allclose(out_rs_2, ref_rs, atol=1e-4, rtol=1e-4), (
                f"ProducerPipe K=2 max diff: {(out_rs_2 - ref_rs).abs().max().item()}"
            )
            assert torch.allclose(out_rs_4, ref_rs, atol=1e-4, rtol=1e-4), (
                f"ProducerPipe K=4 max diff: {(out_rs_4 - ref_rs).abs().max().item()}"
            )

            # --- 3. Mode 2 Ulysses AllToAll |> Head-Chunked SDPA |> AllToAll ---
            bsz, s_local, h_total, d_head = 2, 128, 8, 64
            torch.manual_seed(777)
            q_full = torch.randn(bsz, world_size * s_local, h_total, d_head, dtype=torch.bfloat16, device=dev)
            k_full = torch.randn(bsz, world_size * s_local, h_total, d_head, dtype=torch.bfloat16, device=dev)
            v_full = torch.randn(bsz, world_size * s_local, h_total, d_head, dtype=torch.bfloat16, device=dev)

            q_loc = q_full[:, rank * s_local : (rank + 1) * s_local].contiguous()
            k_loc = k_full[:, rank * s_local : (rank + 1) * s_local].contiguous()
            v_loc = v_full[:, rank * s_local : (rank + 1) * s_local].contiguous()

            for is_causal in (False, True):
                ref_full = F.scaled_dot_product_attention(
                    q_full.transpose(1, 2), k_full.transpose(1, 2), v_full.transpose(1, 2),
                    is_causal=is_causal,
                ).transpose(1, 2)
                ref_loc = ref_full[:, rank * s_local : (rank + 1) * s_local].contiguous()

                out_ul = execute_dual_stream_ulysses_sdpa(
                    backend, q_loc, k_loc, v_loc, num_chunks=2, is_causal=is_causal
                )
                torch.cuda.synchronize(rank)
                max_diff = (out_ul - ref_loc).abs().max().item()
                assert max_diff < 2e-2, f"Ulysses SDPA (causal={is_causal}) max diff {max_diff}"

            # --- 4. Transparent compile_sharded_function wrapper + 1-time consensus + cache hit ---
            def ulysses_ref_fn(q: torch.Tensor, k: torch.Tensor, v: torch.Tensor) -> torch.Tensor:
                ws = dist.get_world_size()
                def _a2a_sh(x: torch.Tensor) -> torch.Tensor:
                    in_l = [t.contiguous() for t in torch.tensor_split(x, ws, dim=2)]
                    out_l = [torch.empty_like(in_l[0]) for _ in range(ws)]
                    dist.all_to_all(out_l, in_l)
                    return torch.cat(out_l, dim=1).contiguous()
                def _a2a_hs(x: torch.Tensor) -> torch.Tensor:
                    in_l = [t.contiguous() for t in torch.tensor_split(x, ws, dim=1)]
                    out_l = [torch.empty_like(in_l[0]) for _ in range(ws)]
                    dist.all_to_all(out_l, in_l)
                    return torch.cat(out_l, dim=2).contiguous()
                qf, kf, vf = _a2a_sh(q), _a2a_sh(k), _a2a_sh(v)
                ao = F.scaled_dot_product_attention(qf.transpose(1, 2), kf.transpose(1, 2), vf.transpose(1, 2)).transpose(1, 2)
                return _a2a_hs(ao)

            compiled_ul = compile_sharded_function(ulysses_ref_fn, backend=backend, world_size=world_size, num_chunks=2)
            with torch.no_grad():
                c_out0 = compiled_ul(q_loc, k_loc, v_loc)
                c_out1 = compiled_ul(q_loc, k_loc, v_loc)
            torch.cuda.synchronize(rank)
            assert compiled_ul.cache_misses == 1
            assert compiled_ul.cache_hits == 1
            ref_nc = F.scaled_dot_product_attention(
                q_full.transpose(1, 2), k_full.transpose(1, 2), v_full.transpose(1, 2), is_causal=False
            ).transpose(1, 2)[:, rank * s_local : (rank + 1) * s_local]
            assert (c_out0 - ref_nc).abs().max().item() < 2e-2
            assert torch.equal(c_out0, c_out1)

            stats = backend.stats()
            assert stats["nccl_fallback_calls"] == 0, f"Unexpected fallback: {stats}"
    finally:
        dist.destroy_process_group()


def test_live_2x_a100_mode2_dual_stream_correctness(tmp_path: Path):
    """Live 2x A100: Mode 2 ConsumerPipe (AG|>GEMM), ProducerPipe (GEMM|>RS), and Ulysses SDPA correctness."""
    _require_cuda_gpus(2)
    if not MULTIGPU_CORE.is_file():
        pytest.skip(f"multigpu_core not found at {MULTIGPU_CORE}")
    import torch.multiprocessing as mp

    port = _find_free_port()
    mp.spawn(
        _worker_mode2_dual_stream_correctness,
        args=(2, port, str(tmp_path / "cache")),
        nprocs=2,
        join=True,
    )


def _worker_ring_and_hyena_spotcheck(
    rank: int, world_size: int, port: int, cache_dir: str, out_json_path: str
) -> None:
    os.environ["MASTER_ADDR"] = "127.0.0.1"
    os.environ["MASTER_PORT"] = str(port)
    dist.init_process_group(backend="nccl", rank=rank, world_size=world_size)
    try:
        torch.cuda.set_device(rank)
        dev = torch.device(f"cuda:{rank}")
        peer = 1 - rank

        # Workload 1: Ring Attention (#54 pattern)
        bsz, s_loc, heads, d_head = 2, 512, 8, 64
        torch.manual_seed(123 + rank)
        q = torch.randn(bsz, s_loc, heads, d_head, dtype=torch.bfloat16, device=dev)
        k = torch.randn(bsz, s_loc, heads, d_head, dtype=torch.bfloat16, device=dev)
        v = torch.randn(bsz, s_loc, heads, d_head, dtype=torch.bfloat16, device=dev)
        scale = d_head ** -0.5

        def _ring_step(q_: torch.Tensor, k_: torch.Tensor, v_: torch.Tensor) -> torch.Tensor:
            cur_k, cur_v = k_, v_
            out_acc = None
            lse_acc = None
            for step in range(world_size):
                if step + 1 != world_size:
                    nk = torch.empty_like(cur_k)
                    nv = torch.empty_like(cur_v)
                    reqs = dist.batch_isend_irecv([
                        dist.P2POp(dist.isend, cur_k, peer),
                        dist.P2POp(dist.irecv, nk, peer),
                        dist.P2POp(dist.isend, cur_v, peer),
                        dist.P2POp(dist.irecv, nv, peer),
                    ])
                qh, kh, vh = q_.transpose(1, 2).float(), cur_k.transpose(1, 2).float(), cur_v.transpose(1, 2).float()
                scores = torch.matmul(qh, kh.transpose(-2, -1)) * scale
                blse = torch.logsumexp(scores, dim=-1).transpose(-2, -1).unsqueeze(-1)
                bout = torch.matmul(torch.softmax(scores, dim=-1), vh).transpose(1, 2)
                if out_acc is None:
                    out_acc, lse_acc = bout, blse
                else:
                    out_acc = out_acc - torch.sigmoid(blse - lse_acc) * (out_acc - bout)
                    lse_acc = lse_acc - F.logsigmoid(lse_acc - blse)
                if step + 1 != world_size:
                    for r in reqs:
                        r.wait()
                    cur_k, cur_v = nk, nv
            return out_acc.to(q_.dtype)

        # Workload 2: Hyena Conv1D boundary exchange (#71 pattern)
        h_x = torch.randn(2, 256, 2048, dtype=torch.float32, device=dev)
        h_w = torch.randn(256, 1, 17, dtype=torch.float32, device=dev)

        def _hyena_step(x: torch.Tensor, weight: torch.Tensor) -> torch.Tensor:
            b, h, lseq = x.shape
            clen = lseq // 2
            pad = weight.shape[-1] - 1
            chunks = x.reshape(b, h, 2, clen).permute(2, 0, 1, 3)
            ca, cb = chunks[0, :, :, -pad:], chunks[1, :, :, -pad:]
            ops = []
            recv_a = recv_b = None
            if rank > 0:
                recv_a = torch.empty_like(ca)
                ops.append(dist.P2POp(dist.irecv, recv_a, rank - 1))
            if rank < world_size - 1:
                ops.append(dist.P2POp(dist.isend, ca.contiguous(), rank + 1))
                recv_b = torch.empty_like(cb)
                ops.append(dist.P2POp(dist.irecv, recv_b, rank + 1))
            if rank > 0:
                ops.append(dist.P2POp(dist.isend, cb.contiguous(), rank - 1))
            for r in dist.batch_isend_irecv(ops):
                r.wait()
            if recv_a is None:
                recv_a = torch.zeros_like(ca)
            if recv_b is None:
                recv_b = ca.clone().contiguous()
            xc = chunks.reshape(2 * b, h, clen)
            xp = torch.cat([torch.cat([recv_a, recv_b], dim=0), xc], dim=-1)
            y = F.conv1d(xp, weight, groups=h)
            return y.reshape(2, b, h, clen).permute(1, 2, 0, 3).reshape(b, h, lseq)

        # Workload 3: Ulysses all_to_all list (#39 pattern)
        ul_q = torch.randn(2, 256, 8, 64, dtype=torch.bfloat16, device=dev)

        def _ulysses_a2a(x: torch.Tensor) -> torch.Tensor:
            in_l = [t.contiguous() for t in torch.tensor_split(x, world_size, dim=2)]
            out_l = [torch.empty_like(in_l[0]) for _ in range(world_size)]
            dist.all_to_all(out_l, in_l)
            return torch.cat(out_l, dim=1).contiguous()

        def _bench(fn: Any, *args: Any, warmup: int = 15, iters: int = 40) -> tuple[torch.Tensor, float]:
            with torch.no_grad():
                for _ in range(warmup):
                    res = fn(*args)
                torch.cuda.synchronize(rank)
                dist.barrier()
                t0 = time.perf_counter()
                for _ in range(iters):
                    res = fn(*args)
                torch.cuda.synchronize(rank)
                dt_ms = (time.perf_counter() - t0) * 1000.0 / iters
            return res, dt_ms

        ref_ring, nccl_ring_ms = _bench(_ring_step, q, k, v)
        ref_hyena, nccl_hyena_ms = _bench(_hyena_step, h_x, h_w)
        ref_ul, nccl_ul_ms = _bench(_ulysses_a2a, ul_q)

        with patch_torch_distributed(cache_dir=cache_dir, transport="nvlink") as backend:
            kc_ring, kc_ring_ms = _bench(_ring_step, q, k, v)
            kc_hyena, kc_hyena_ms = _bench(_hyena_step, h_x, h_w)
            kc_ul, kc_ul_ms = _bench(_ulysses_a2a, ul_q)
            stats = backend.stats()

        assert torch.allclose(kc_ring, ref_ring, atol=1e-2, rtol=1e-2)
        assert torch.allclose(kc_hyena, ref_hyena, atol=1e-4, rtol=1e-4)
        assert torch.equal(kc_ul, ref_ul)
        assert stats["nccl_fallback_calls"] == 0, f"Unexpected fallback: {stats}"

        if rank == 0:
            Path(out_json_path).write_text(
                json.dumps(
                    {
                        "ring_nccl_ms": round(nccl_ring_ms, 4),
                        "ring_kcert_ms": round(kc_ring_ms, 4),
                        "hyena_nccl_ms": round(nccl_hyena_ms, 4),
                        "hyena_kcert_ms": round(kc_hyena_ms, 4),
                        "ulysses_a2a_nccl_ms": round(nccl_ul_ms, 4),
                        "ulysses_a2a_kcert_ms": round(kc_ul_ms, 4),
                    },
                    indent=2,
                ),
                encoding="utf-8",
            )
    finally:
        dist.destroy_process_group()


def test_live_2x_a100_ring_hyena_ulysses_benchmark_spotcheck(tmp_path: Path):
    """Live 2x A100 benchmark spot-check for Ring Attention (#54), Hyena (#71), and Ulysses (#39)."""
    _require_cuda_gpus(2)
    if not MULTIGPU_CORE.is_file():
        pytest.skip(f"multigpu_core not found at {MULTIGPU_CORE}")
    import torch.multiprocessing as mp

    port = _find_free_port()
    out_json = tmp_path / "spotcheck.json"
    mp.spawn(
        _worker_ring_and_hyena_spotcheck,
        args=(2, port, str(tmp_path / "cache"), str(out_json)),
        nprocs=2,
        join=True,
    )
    data = json.loads(out_json.read_text(encoding="utf-8"))
    print(f"\n[2x A100 Spot-Check] {json.dumps(data)}")
    assert data["ring_kcert_ms"] > 0
    assert data["hyena_kcert_ms"] > 0
    assert data["ulysses_a2a_kcert_ms"] > 0


def _worker_async_noncoop_multicta_overlap(
    rank: int, world_size: int, port: int, cache_dir: str
) -> None:
    os.environ["MASTER_ADDR"] = "127.0.0.1"
    os.environ["MASTER_PORT"] = str(port)
    dist.init_process_group(backend="gloo", rank=rank, world_size=world_size)
    try:
        torch.cuda.set_device(rank)
        dev = torch.device(f"cuda:{rank}")
        peer = 1 - rank
        with patch_torch_distributed(cache_dir=cache_dir, transport="nvlink") as backend:
            assert "async_p2p_exchange_bytes" in backend._capabilities
            assert "async_allgather_bytes" in backend._capabilities
            assert "async_alltoall_bytes" in backend._capabilities

            # Concurrent compute matrices on caller_stream
            mat_a = torch.randn(512, 512, dtype=torch.float32, device=dev)
            mat_b = torch.randn(512, 512, dtype=torch.float32, device=dev)
            ref_mm = torch.matmul(mat_a, mat_b)

            # 1. Multi-CTA async_p2p_exchange_bytes (>512 KiB -> blocks=8, non-coop) overlapped with GEMM
            n_p2p = 131072  # 512 KiB f32 -> 8 CTAs on comm_stream!
            p2p_send = torch.arange(n_p2p, dtype=torch.float32, device=dev) + float(rank * 1000000)
            p2p_recv = torch.empty(n_p2p, dtype=torch.float32, device=dev)
            reqs = dist.batch_isend_irecv([
                dist.P2POp(dist.isend, p2p_send, peer),
                dist.P2POp(dist.irecv, p2p_recv, peer),
            ])
            mm_out1 = torch.matmul(mat_a, mat_b)
            for r in reqs:
                r.wait()
            exp_p2p = torch.arange(n_p2p, dtype=torch.float32, device=dev) + float(peer * 1000000)
            assert torch.equal(p2p_recv, exp_p2p)
            torch.testing.assert_close(mm_out1, ref_mm, atol=1e-4, rtol=1e-4)

            # 2. Multi-CTA async_allgather_bytes (>512 KiB total -> blocks=8) overlapped with GEMM
            n_ag = 65536  # 256 KiB/rank -> 512 KiB total -> 8 CTAs
            ag_in = torch.arange(n_ag, dtype=torch.float32, device=dev) + float(rank * 500000)
            ag_out = torch.empty(world_size * n_ag, dtype=torch.float32, device=dev)
            w_ag = dist.all_gather_into_tensor(ag_out, ag_in, async_op=True)
            mm_out2 = torch.matmul(mat_a, mat_b)
            w_ag.wait()
            exp_ag = torch.cat([
                torch.arange(n_ag, dtype=torch.float32, device=dev),
                torch.arange(n_ag, dtype=torch.float32, device=dev) + 500000.0,
            ])
            assert torch.equal(ag_out, exp_ag)
            torch.testing.assert_close(mm_out2, ref_mm, atol=1e-4, rtol=1e-4)

            # 3. Multi-CTA async_alltoall_bytes (>512 KiB total -> blocks=8) overlapped with GEMM
            a2a_in = (torch.arange(2 * n_ag, dtype=torch.float32, device=dev) + float(rank * 1000000)).view(2, n_ag)
            a2a_out = torch.empty_like(a2a_in)
            w_a2a = dist.all_to_all_single(a2a_out, a2a_in, async_op=True)
            mm_out3 = torch.matmul(mat_a, mat_b)
            w_a2a.wait()
            exp_a2a0 = torch.arange(n_ag, dtype=torch.float32, device=dev) + float(rank * n_ag)
            exp_a2a1 = torch.arange(n_ag, dtype=torch.float32, device=dev) + float(1000000 + rank * n_ag)
            assert torch.equal(a2a_out[0], exp_a2a0)
            assert torch.equal(a2a_out[1], exp_a2a1)
            torch.testing.assert_close(mm_out3, ref_mm, atol=1e-4, rtol=1e-4)

            # 4. Mode 1 fused_region_allreduce (pro_reg + epi_reg)
            torch.manual_seed(99)
            x0 = torch.randn(4096, dtype=torch.float32, device=dev)
            x1 = torch.randn(4096, dtype=torch.float32, device=dev)
            x_loc = x0 if rank == 0 else x1
            out_sq = backend.fused_allreduce_region(x_loc, pro_reg="square", epi_reg="affine", reduce_op="sum", scale=0.5, bias=1e-5)
            exp_sq = (x0 * x0 + x1 * x1) * 0.5 + 1e-5
            torch.testing.assert_close(out_sq, exp_sq, atol=1e-4, rtol=1e-4)

            out_abs_relu = backend.fused_allreduce_region(x_loc, pro_reg="abs", epi_reg="relu", reduce_op="max")
            exp_abs_relu = torch.relu(torch.maximum(torch.abs(x0), torch.abs(x1)))
            torch.testing.assert_close(out_abs_relu, exp_abs_relu, atol=1e-5, rtol=1e-5)

            torch.cuda.synchronize(rank)
            stats = backend.stats()
            assert stats["nccl_fallback_calls"] == 0, f"Unexpected fallback: {stats}"
            entry_points = {ck["entry_point"] for ck in stats["compiled_kernels"]}
            assert "kcert_async_p2p_exchange_bytes" in entry_points
            assert "kcert_async_allgather_bytes" in entry_points
            assert "kcert_async_alltoall_bytes" in entry_points
            assert all(ck["sync_verified"] is True for ck in stats["compiled_kernels"])
    finally:
        dist.destroy_process_group()


def test_live_2x_a100_async_noncoop_multicta_overlap(tmp_path: Path):
    """Live 2x A100: multi-CTA non-cooperative async_{p2p,allgather,alltoall}_bytes overlapped with GEMM + fused_region_allreduce."""
    _require_cuda_gpus(2)
    if not MULTIGPU_CORE.is_file():
        pytest.skip(f"multigpu_core not found at {MULTIGPU_CORE}")
    import torch.multiprocessing as mp

    port = _find_free_port()
    mp.spawn(
        _worker_async_noncoop_multicta_overlap,
        args=(2, port, str(tmp_path / "cache")),
        nprocs=2,
        join=True,
    )


def _worker_pkb_generic_fusion_e2e(
    rank: int, world_size: int, port: int, cache_dir: str, ref_dir: str
) -> None:
    import importlib.util
    from kcert.generic_fusion import GenericFusionPlan

    os.environ["MASTER_ADDR"] = "127.0.0.1"
    os.environ["MASTER_PORT"] = str(port)
    dist.init_process_group(backend="nccl", rank=rank, world_size=world_size)
    try:
        torch.cuda.set_device(rank)
        dev = torch.device(f"cuda:{rank}")

        def _load_ref(stem: str) -> Any:
            p = Path(ref_dir) / f"{stem}.py"
            spec = importlib.util.spec_from_file_location(f"_pkb_e2e_{stem}", str(p))
            assert spec is not None and spec.loader is not None
            mod = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(mod)
            return mod

        torch.manual_seed(2026 + rank)

        # Build deterministic inputs for each PKB problem
        # #12: AllGather(dim=1) + GEMM
        p12_a = torch.randn(512, 256, dtype=torch.bfloat16, device=dev)
        p12_b = torch.randn(512, 512, dtype=torch.bfloat16, device=dev)

        # #16: GEMM + ReduceScatter (f32 -> Mode 1 TF32 fused!)
        p16_a = torch.randn(512, 256, dtype=torch.float32, device=dev) * 0.1
        p16_b = torch.randn(256, 256, dtype=torch.float32, device=dev) * 0.1

        # #17: RoPE + AllGather (Mode 1 fused_region_allgather:rope in f32!)
        p17_q = torch.randn(2, 64, 8, 64, dtype=torch.float32, device=dev)
        p17_k = torch.randn(2, 64, 8, 64, dtype=torch.float32, device=dev)
        p17_theta = torch.randn(2, 64, 64, dtype=torch.float32, device=dev)
        p17_cos = torch.cos(p17_theta)
        p17_sin = torch.sin(p17_theta)

        # #18: TP RMSNorm
        p18_x = torch.randn(2, 64, 128, dtype=torch.bfloat16, device=dev)
        p18_w = torch.randn(128, dtype=torch.bfloat16, device=dev)

        # #20: Block FP8 Dequant + AllToAll (Mode 1 fused_region_alltoall:fp8_dequant!)
        p20_y = (torch.randn(world_size, 512, dtype=torch.float32, device=dev) * 2.0).to(torch.float8_e4m3fn)
        p20_s = (torch.rand(world_size, 4, dtype=torch.float32, device=dev) + 0.1)

        # #36: Ulysses gather_seq_scatter_heads
        p36_x = torch.randn(2, 64, 8, 64, dtype=torch.bfloat16, device=dev)

        # #38: Ulysses gather_seq_scatter_heads_qkv
        p38_x = torch.randn(2, 64, 3 * 256, dtype=torch.bfloat16, device=dev)

        # #39: Ulysses attention e2e
        p39_h = torch.randn(2, 32, 256, dtype=torch.bfloat16, device=dev)
        p39_wqkv = torch.randn(3 * 256, 256, dtype=torch.bfloat16, device=dev) * 0.05
        p39_wo = torch.randn(256, 256, dtype=torch.bfloat16, device=dev) * 0.05

        # #43: Fused Adam + AllGather (Mode 1 fused_region_allgather:adam!)
        p43_g = torch.randn(4096, dtype=torch.float32, device=dev) * 0.1
        p43_w = torch.randn(4096, dtype=torch.float32, device=dev)
        p43_m = torch.randn(4096, dtype=torch.float32, device=dev) * 0.05
        p43_v = torch.rand(4096, dtype=torch.float32, device=dev) * 0.05 + 1e-4

        # #53: FP8 AllGather params (Mode 1 fused_region_allgather:fp8_dequant!)
        p53_param = torch.randn(4096, dtype=torch.bfloat16, device=dev) * 0.5
        p53_hist = torch.rand(16, dtype=torch.float32, device=dev) + 0.5

        # #54: Ring Attention
        p54_q = torch.randn(2, 64, 4, 64, dtype=torch.bfloat16, device=dev)
        p54_k = torch.randn(2, 64, 4, 64, dtype=torch.bfloat16, device=dev)
        p54_v = torch.randn(2, 64, 4, 64, dtype=torch.bfloat16, device=dev)

        # #71: Hyena Conv1D boundary exchange
        p71_x = torch.randn(2, 64, 256, dtype=torch.float32, device=dev)
        p71_w = torch.randn(64, 1, 9, dtype=torch.float32, device=dev) * 0.1

        problems: list[tuple[str, tuple[Any, ...], dict[str, Any], bool, float, float]] = [
            ("12_allgather_gemm", (p12_a, p12_b), {}, True, 2e-2, 2e-2),
            ("16_gemm_reducescatter", (p16_a, p16_b), {}, True, 2e-2, 2e-2),
            ("17_rope_allgather", (p17_q, p17_k, p17_cos, p17_sin), {}, True, 2e-2, 2e-2),
            ("18_tp_rms_norm", (p18_x, p18_w, 1e-6), {}, False, 2e-2, 2e-2),
            ("20_blocked_fp8_dequantize", (p20_y, p20_s, 128), {}, True, 1e-5, 1e-5),
            ("36_ulysses_gather_seq_scatter_heads", (p36_x, 1, 2), {}, False, 0.0, 0.0),
            ("38_ulysses_gather_seq_scatter_heads_qkv", (p38_x, 1), {}, False, 0.0, 0.0),
            ("39_ulysses_attention_e2e", (p39_h, p39_wqkv, p39_wo), {"num_heads": 4}, False, 2e-2, 2e-2),
            ("43_fused_adam_grad_unshard_allgather", (p43_g, p43_w, p43_m, p43_v, 1e-3, 0.9, 0.999, 1e-8, 5), {}, True, 1e-4, 1e-4),
            ("53_fp8_allgather_params", (p53_param, p53_hist), {}, True, 2e-2, 2e-2),
            ("54_ring_attention", (p54_q, p54_k, p54_v), {}, False, 2e-2, 2e-2),
            ("71_hyena_conv1d_boundary_exchange", (p71_x, p71_w), {}, False, 1e-4, 1e-4),
        ]

        # 1. Compute native PyTorch+NCCL reference outputs
        mods: dict[str, Any] = {}
        refs: dict[str, Any] = {}
        with torch.no_grad():
            for stem, args, kwargs, _expect_fused, _atol, _rtol in problems:
                mod = _load_ref(stem)
                mods[stem] = mod
                try:
                    refs[stem] = mod.solution(*args, **kwargs)
                except Exception:
                    if stem == "20_blocked_fp8_dequantize":
                        # Triton refuses float8_e4m3fn on sm_80; compute exact mathematical reference
                        ly, ls, bs = args
                        x_ref = (
                            ly.reshape(-1).float() * ls.reshape(-1).repeat_interleave(bs)
                        ).view(world_size, *ly.shape[1:])
                        out_ref = torch.empty_like(x_ref)
                        dist.all_to_all_single(out_ref, x_ref)
                        refs[stem] = out_ref
                    else:
                        raise
            torch.cuda.synchronize(rank)

        # Snapshot #43 state before running compiled solution to verify non-mutation
        p43_w_orig = p43_w.clone()
        p43_m_orig = p43_m.clone()
        p43_v_orig = p43_v.clone()

        # 2. Execute all 12 via compile_sharded_function + KCert NVLink IPC backend!
        # Collect outputs & plans inside the context manager so both ranks always exit
        # patch_torch_distributed() cleanly before running assertions.
        kcert_results: dict[str, tuple[Any, Any, int, int, list[Any]]] = {}
        with patch_torch_distributed(cache_dir=cache_dir, transport="nvlink") as backend:
            with torch.no_grad():
                for stem, args, kwargs, _expect_fused, _atol, _rtol in problems:
                    compiled = compile_sharded_function(mods[stem].solution, backend=backend)
                    out0 = compiled(*args, **kwargs)
                    out1 = compiled(*args, **kwargs)
                    torch.cuda.synchronize(rank)
                    plans = [v for v in compiled.plan_cache.values() if isinstance(v, GenericFusionPlan)]
                    kcert_results[stem] = (out0, out1, compiled.cache_misses, compiled.cache_hits, plans)
            stats = backend.stats()

        # 3. Verify numerical equivalence, formal fuse-generic-ir provenance, and zero fallbacks
        for stem, _args, _kwargs, expect_fused, atol, rtol in problems:
            out0, out1, misses, hits, plans = kcert_results[stem]
            assert misses == 1, f"{stem}: expected 1 cache miss, got {misses}"
            assert hits == 1, f"{stem}: expected 1 cache hit, got {hits}"
            if expect_fused:
                assert len(plans) == 1, f"{stem}: expected admitted GenericFusionPlan, got {plans}"
                assert plans[0].admitted is True, f"{stem}: plan not admitted"
                assert plans[0].verified_by == "multigpu_core:fuse-generic-ir", (
                    f"{stem}: unexpected verified_by={plans[0].verified_by}"
                )
            ref_out = refs[stem]
            if isinstance(ref_out, tuple):
                assert isinstance(out0, tuple) and len(out0) == len(ref_out)
                for a_t, b_t, c_t in zip(out0, out1, ref_out):
                    torch.testing.assert_close(a_t, c_t, atol=atol, rtol=rtol)
                    torch.testing.assert_close(b_t, c_t, atol=atol, rtol=rtol)
            else:
                torch.testing.assert_close(out0, ref_out, atol=atol, rtol=rtol)
                torch.testing.assert_close(out1, ref_out, atol=atol, rtol=rtol)

        # Verify #43 did NOT mutate caller tensors when mutate_state=False
        assert torch.equal(p43_w, p43_w_orig), "#43 mutated master_shard!"
        assert torch.equal(p43_m, p43_m_orig), "#43 mutated exp_avg!"
        assert torch.equal(p43_v, p43_v_orig), "#43 mutated exp_avg_sq!"

        assert stats["nccl_fallback_calls"] == 0, f"Unexpected NCCL fallback: {stats}"
        assert stats["kcert_fused_calls"] >= 8, f"Expected >= 8 Mode 1 fused calls (2x each of >=4 problems), got {stats}"
    finally:
        dist.destroy_process_group()


def test_live_2x_a100_compile_sharded_function_pkb_references(tmp_path: Path):
    """Live 2x A100: compile_sharded_function on actual PKB references (#12,#16,#17,#18,#20,#36,#38,#39,#43,#53,#54,#71)."""
    _require_cuda_gpus(2)
    if not MULTIGPU_CORE.is_file():
        pytest.skip(f"multigpu_core not found at {MULTIGPU_CORE}")
    ref_dir = Path(os.environ.get("KCERT_PKB_REFERENCE_DIR", "/tmp/pkb-inspect/reference"))
    if not ref_dir.is_dir():
        pytest.skip(f"PKB reference dir not found at {ref_dir}")
    import torch.multiprocessing as mp

    port = _find_free_port()
    mp.spawn(
        _worker_pkb_generic_fusion_e2e,
        args=(2, port, str(tmp_path / "cache"), str(ref_dir)),
        nprocs=2,
        join=True,
    )


# ---------------------------------------------------------------------------
# Part C: Soundness & Regression Tests (P0-2..P0-6, P1-1..P1-6, P2-1..P2-2)
# ---------------------------------------------------------------------------


def test_p1_5_axis_propagator_hardening():
    """Verify P1-5: matmul upstream coupling, tensor-tensor mul nonlinearity, squeeze/reshape preservation, max/min."""
    # 1. matmul(softmax(x, dim=0), B) must preserve AxisCoupled on dim 0!
    dag_sm_mm = [
        {
            "name": "sm",
            "op": "softmax",
            "inputs": ["x"],
            "input_shapes": [(8, 16)],
            "output_shape": (8, 16),
            "attrs": {"dim": 0},
        },
        {
            "name": "mm_out",
            "op": "mm",
            "inputs": ["sm", "b"],
            "input_shapes": [(8, 16), (16, 32)],
            "output_shape": (8, 32),
            "attrs": {},
        },
    ]
    roles_sm_mm = propagate_aten_axis_roles(dag_sm_mm)
    assert roles_sm_mm["sm"][0].role == AxisRole.COUPLED
    assert roles_sm_mm["mm_out"][0].role == AxisRole.COUPLED
    assert roles_sm_mm["mm_out"][1].role == AxisRole.INDEPENDENT

    # 2. Tensor-tensor x * y downgrades AxisHomomorphic(sum) -> AxisCoupled; scalar x * c preserves it!
    hom_role = (AxisSpec(AxisRole.HOMOMORPHIC, reduce_op="sum"), AxisSpec(AxisRole.INDEPENDENT))
    indep_role = (AxisSpec(AxisRole.INDEPENDENT), AxisSpec(AxisRole.INDEPENDENT))
    out_tt_mul, _ = propagate_op_axis_roles(
        "mul", [(8, 16), (8, 16)], (8, 16), input_roles=[hom_role, indep_role]
    )
    assert out_tt_mul[0].role == AxisRole.COUPLED
    assert out_tt_mul[1].role == AxisRole.INDEPENDENT

    out_sc_mul, _ = propagate_op_axis_roles(
        "mul", [(8, 16)], (8, 16), input_roles=[hom_role]
    )
    assert out_sc_mul[0].role == AxisRole.HOMOMORPHIC
    assert out_sc_mul[0].reduce_op == "sum"

    out_sc_div_rev, _ = propagate_op_axis_roles(
        "div", [(8, 16)], (8, 16), input_roles=[hom_role], attrs={"_scalar_dividend": True}
    )
    assert out_sc_div_rev[0].role == AxisRole.COUPLED

    # 3. Squeezed / reshaped size-1 AxisCoupled dim is never silently lost!
    sq_out, _ = propagate_op_axis_roles(
        "squeeze",
        [(4, 1)],
        (4,),
        input_roles=[(AxisSpec(AxisRole.INDEPENDENT), AxisSpec(AxisRole.COUPLED, reason="reduced"))],
        attrs={"dim": 1},
    )
    assert len(sq_out) == 1 and sq_out[0].role == AxisRole.COUPLED

    rs_out, _ = propagate_op_axis_roles(
        "reshape",
        [(4, 1, 8)],
        (4, 8),
        input_roles=[(AxisSpec(AxisRole.INDEPENDENT), AxisSpec(AxisRole.COUPLED), AxisSpec(AxisRole.INDEPENDENT))],
    )
    assert rs_out[0].role == AxisRole.INDEPENDENT
    assert rs_out[1].role == AxisRole.COUPLED

    # 4. Non-divisible reshape (2, 6) -> (3, 4) with non-independent axis couples both output dims!
    nd_out, _ = propagate_op_axis_roles(
        "reshape",
        [(2, 6)],
        (3, 4),
        input_roles=[(AxisSpec(AxisRole.HOMOMORPHIC, reduce_op="sum"), AxisSpec(AxisRole.INDEPENDENT))],
    )
    assert nd_out[0].role == AxisRole.COUPLED and nd_out[1].role == AxisRole.COUPLED

    # 5. FX graph positional (dim, keepdim) extraction for max/min
    from torch.fx.experimental.proxy_tensor import make_fx

    def _max_keepdim(x: torch.Tensor) -> torch.Tensor:
        return torch.amax(x, 1, True)

    gm_max = make_fx(_max_keepdim, tracing_mode="fake")(torch.randn(4, 8))
    gm_roles = propagate_aten_axis_roles(gm_max)
    amax_node = next(n for n in gm_max.graph.nodes if n.op == "call_function" and "amax" in str(n.target))
    assert gm_roles[amax_node.name][1].role == AxisRole.HOMOMORPHIC
    assert gm_roles[amax_node.name][1].reduce_op == "max"


def test_p1_6_cache_key_types_containers_and_adam_step_bucketing():
    """Verify P1-6: bool vs int separation, recursive List[Tensor] keys, and Adam step=1..10 cache hit."""
    from kcert.generic_fusion import _make_cache_key

    k_true = _make_cache_key(1, (True,), {}, 2)
    k_one = _make_cache_key(1, (1,), {}, 2)
    assert k_true != k_one

    t0 = torch.randn(4, 4)
    k_list = _make_cache_key(1, ([t0, t0],), {"group": None}, 2)
    k_tuple = _make_cache_key(1, ((t0, t0),), {"group": None}, 2)
    assert k_list != k_tuple

    # Adam step=1..10 should produce ONLY 1 cache miss and 9 cache hits!
    def _adam_step_noop(
        grad: torch.Tensor,
        master: torch.Tensor,
        exp_avg: torch.Tensor,
        exp_avg_sq: torch.Tensor,
        lr: float,
        beta1: float,
        beta2: float,
        eps: float,
        step: int,
    ) -> torch.Tensor:
        return master + grad * (lr / float(step))

    compiled = compile_sharded_function(_adam_step_noop, world_size=1)
    g = torch.randn(16)
    w = torch.randn(16)
    m = torch.randn(16)
    v = torch.rand(16) + 1e-4
    with torch.no_grad():
        for step in range(1, 11):
            out = compiled(g, w, m, v, 1e-3, 0.9, 0.999, 1e-8, step)
            assert torch.allclose(out, w + g * (1e-3 / float(step)))
    assert compiled.cache_misses == 1
    assert compiled.cache_hits == 9


def test_p0_4_autograd_gate_after_no_grad_cache_hit():
    """Verify P0-4: caching under torch.no_grad() NEVER strips autograd when later called with requires_grad=True."""
    def _ag_mm(a_local: torch.Tensor, b: torch.Tensor) -> torch.Tensor:
        return torch.mm(a_local, b)

    compiled = compile_sharded_function(_ag_mm, world_size=1)
    a_ng = torch.randn(8, 16)
    b_ng = torch.randn(16, 8)
    with torch.no_grad():
        _ = compiled(a_ng, b_ng)

    a_g = torch.randn(8, 16, requires_grad=True)
    b_g = torch.randn(16, 8, requires_grad=True)
    out = compiled(a_g, b_g)
    assert out.requires_grad is True
    out.sum().backward()
    assert a_g.grad is not None and b_g.grad is not None
    assert torch.allclose(a_g.grad, b_g.sum(dim=1, keepdim=True).T.expand_as(a_g))


def test_p0_5_strict_fx_dag_refusals_and_exact_patterns():
    """Verify P0-5: bias/MAX/AdamW refused, functional Adam mutate_state=False, causal Ulysses & bf16 FP8 preserved."""
    # 1. gemm + bias -> reduce_scatter MUST be refused!
    def _gemm_bias_rs(a: torch.Tensor, b: torch.Tensor, bias: torch.Tensor) -> torch.Tensor:
        ws = dist.get_world_size()
        c = torch.mm(a, b) + bias
        out = torch.empty((a.shape[0] // ws, b.shape[1]), dtype=c.dtype, device=c.device)
        dist.reduce_scatter_tensor(out, c, op=dist.ReduceOp.SUM)
        return out

    with torch.no_grad():
        p_bias = trace_and_plan_generic_fusion(
            _gemm_bias_rs, (torch.randn(128, 64), torch.randn(64, 64), torch.randn(64)), world_size=2
        )
    assert not p_bias.admitted

    # 2. gemm -> reduce_scatter(MAX) MUST be refused!
    def _gemm_rs_max(a: torch.Tensor, b: torch.Tensor) -> torch.Tensor:
        ws = dist.get_world_size()
        c = torch.mm(a, b)
        out = torch.empty((a.shape[0] // ws, b.shape[1]), dtype=c.dtype, device=c.device)
        dist.reduce_scatter_tensor(out, c, op=dist.ReduceOp.MAX)
        return out

    with torch.no_grad():
        p_max = trace_and_plan_generic_fusion(
            _gemm_rs_max, (torch.randn(128, 64), torch.randn(64, 64)), world_size=2
        )
    assert not p_max.admitted

    # 3. AdamW (with weight decay) MUST be refused!
    def _adamw_ag(
        g: torch.Tensor, w: torch.Tensor, m: torch.Tensor, v: torch.Tensor,
        lr: float, beta1: float, beta2: float, eps: float, step: int,
    ) -> torch.Tensor:
        ws = dist.get_world_size()
        m_c, v_c, w_c = m.clone(), v.clone(), w.clone()
        w_c.mul_(1.0 - lr * 0.01)  # weight decay!
        m_c.mul_(beta1).add_(g, alpha=1.0 - beta1)
        v_c.mul_(beta2).addcmul_(g, g, value=1.0 - beta2)
        m_hat = m_c / (1.0 - beta1 ** step)
        v_hat = v_c / (1.0 - beta2 ** step)
        w_c.add_(m_hat.div(v_hat.sqrt().add(eps)).mul(-lr))
        out = torch.empty(ws * g.numel(), dtype=w_c.dtype, device=w_c.device)
        dist.all_gather_into_tensor(out, w_c)
        return out

    g, w, m, v = torch.randn(64), torch.randn(64), torch.randn(64), torch.rand(64) + 1e-4
    with torch.no_grad():
        p_adamw = trace_and_plan_generic_fusion(_adamw_ag, (g, w, m, v, 1e-3, 0.9, 0.999, 1e-8, 3), world_size=2)
    assert not p_adamw.admitted

    # 4. Functional non-mutating Adam (0 clones, 0 in-place ops) -> admitted with mutate_state=False!
    def _func_adam_ag(
        g: torch.Tensor, w: torch.Tensor, m: torch.Tensor, v: torch.Tensor,
        lr: float, beta1: float, beta2: float, eps: float, step: int,
    ) -> torch.Tensor:
        ws = dist.get_world_size()
        m_new = m * beta1 + g * (1.0 - beta1)
        v_new = v * beta2 + (g * g) * (1.0 - beta2)
        m_hat = m_new / (1.0 - beta1 ** step)
        v_hat = v_new / (1.0 - beta2 ** step)
        w_new = w - (m_hat / (v_hat.sqrt() + eps)) * lr
        out = torch.empty(ws * g.numel(), dtype=w_new.dtype, device=w_new.device)
        dist.all_gather_into_tensor(out, w_new)
        return out

    with torch.no_grad():
        p_func_adam = trace_and_plan_generic_fusion(_func_adam_ag, (g, w, m, v, 1e-3, 0.9, 0.999, 1e-8, 3), world_size=2)
    assert p_func_adam.admitted
    assert p_func_adam.params.get("pattern") == "adam_allgather"
    assert p_func_adam.params.get("mutate_state") is False

    # 5. Causal Ulysses SDPA extracts is_causal=True & scale from ATen schema!
    def _causal_ulysses(q: torch.Tensor, k: torch.Tensor, v: torch.Tensor) -> torch.Tensor:
        ws = dist.get_world_size()
        def _a2a_sh(x: torch.Tensor) -> torch.Tensor:
            in_l = [t.contiguous() for t in torch.tensor_split(x, ws, dim=2)]
            out_l = [torch.empty_like(in_l[0]) for _ in range(ws)]
            dist.all_to_all(out_l, in_l)
            return torch.cat(out_l, dim=1).contiguous()
        def _a2a_hs(x: torch.Tensor) -> torch.Tensor:
            in_l = [t.contiguous() for t in torch.tensor_split(x, ws, dim=1)]
            out_l = [torch.empty_like(in_l[0]) for _ in range(ws)]
            dist.all_to_all(out_l, in_l)
            return torch.cat(out_l, dim=2).contiguous()
        qf, kf, vf = _a2a_sh(q), _a2a_sh(k), _a2a_sh(v)
        ao = F.scaled_dot_product_attention(
            qf.transpose(1, 2), kf.transpose(1, 2), vf.transpose(1, 2), is_causal=True, scale=0.125
        ).transpose(1, 2)
        return _a2a_hs(ao)

    q_u = torch.randn(2, 32, 8, 64)
    with torch.no_grad():
        p_ul = trace_and_plan_generic_fusion(_causal_ulysses, (q_u, q_u, q_u), world_size=2)
    assert p_ul.admitted
    assert p_ul.pipe_kind == "FgsUlyssesSDPA"
    assert p_ul.params.get("is_causal") is True
    assert p_ul.params.get("scale") == pytest.approx(0.125)

    # 6. Pure-PyTorch bf16 FP8 dequant -> all_to_all_single captures out_dtype="bfloat16"
    def _bf16_fp8_a2a(local_y: torch.Tensor, local_s: torch.Tensor, block_size: int = 128) -> torch.Tensor:
        x = (local_y.reshape(-1).float() * local_s.reshape(-1).repeat_interleave(block_size)).to(torch.bfloat16).view(local_y.shape)
        out = torch.empty_like(x)
        dist.all_to_all_single(out, x)
        return out

    ly_bf = torch.randn(2, 256).to(torch.float8_e4m3fn)
    ls_bf = torch.rand(2, 2) + 0.1
    with torch.no_grad():
        p_bf8 = trace_and_plan_generic_fusion(_bf16_fp8_a2a, (ly_bf, ls_bf, 128), world_size=2)
    assert p_bf8.admitted
    assert p_bf8.params.get("out_dtype") == "bfloat16"


def test_p2_1_p0_6_p0_3_session_dedup_cli_args_and_ws3_p2p():
    """Verify P2-1 (no duplicate ShardedSession methods), P0-6 (CLI args), and P0-3 (W>=3 self-only P2P logic)."""
    import ast as _ast
    import inspect as _inspect
    from kcert import multigpu_session as ms
    from kcert.dist.collectives import _ranges_disjoint
    from kcert.generic_fusion import _MODE1_SUBCMD_BY_COLLECTIVE

    # P2-1: ShardedSession defines verify_and_fuse_generic and compile_function exactly once
    tree = _ast.parse(_inspect.getsource(ms.ShardedSession))
    method_names = [n.name for n in tree.body[0].body if isinstance(n, _ast.FunctionDef)]
    assert method_names.count("verify_and_fuse_generic") == 1
    assert method_names.count("compile_function") == 1

    # P0-6: No nonexistent fused_region_reducescatter; exact multigpu_cli.ml CLI arg layout
    assert "fused_region_reducescatter" not in _MODE1_SUBCMD_BY_COLLECTIVE.values()
    caps = frozenset({"fused_region_allgather", "fused_region_alltoall", "fused_region_allreduce"})
    st_ag = ms.PlannedStage(
        id="s0", kind="fused", op="fused_region_allgather",
        params={"nbytes": 1024, "blocks": 4, "threads": 256, "dtype": "f32", "region": "relu"},
    )
    assert ms._kernel_args_for_stage(st_ag, world_size=2, capabilities=caps) == [
        "compile", "fused_region_allgather", "2", "1024", "4", "256", "f32", "relu"
    ]
    st_ar = ms.PlannedStage(
        id="s1", kind="fused", op="fused_region_allreduce",
        params={"nelems": 512, "blocks": 4, "threads": 128, "dtype": "f32", "reduce_op": "sum", "fp16_max_abs": 128, "pro_region": "square", "epi_region": "affine"},
    )
    assert ms._kernel_args_for_stage(st_ar, world_size=2, capabilities=caps) == [
        "compile", "fused_region_allreduce", "2", "512", "4", "128", "f32", "sum", "128", "square", "affine"
    ]
    st_rs = ms.PlannedStage(id="s2", kind="fused", op="fused_region_reducescatter", params={"N": 512})
    assert ms._kernel_args_for_stage(st_rs, world_size=2, capabilities=caps) is None

    # P0-3: _ranges_disjoint unit check + verify Case 1 early return is guarded by ws == 2
    assert _ranges_disjoint(100, 16, 116, 16) is True
    assert _ranges_disjoint(100, 16, 115, 16) is False
    assert _ranges_disjoint(100, 0, 100, 16) is True
    from kcert.dist import collectives as _coll_mod
    b_src = _inspect.getsource(_coll_mod.CollectivesMixin.batch_isend_irecv)
    assert "if ws == 2 and not send_entries and not recv_entries:" in b_src


def _worker_soundness_hardening_live(rank: int, world_size: int, port: int, cache_dir: str) -> None:
    from kcert.generic_fusion import GenericFusionStage, execute_mode1_fused_region

    os.environ["MASTER_ADDR"] = "127.0.0.1"
    os.environ["MASTER_PORT"] = str(port)
    dist.init_process_group(backend="gloo", rank=rank, world_size=world_size)
    try:
        torch.cuda.set_device(rank)
        dev = torch.device(f"cuda:{rank}")
        peer = 1 - rank
        with patch_torch_distributed(cache_dir=cache_dir, transport="nvlink") as backend:
            # --- 1. P0-2 & P2-2: 1D & (4, 256) fused_alltoall_fp8_dequant (no OOB!) + bounds checks ---
            y_1d = (torch.arange(512, dtype=torch.float32, device=dev) * 0.01 + float(rank)).to(torch.float8_e4m3fn)
            s_1d = torch.full((4,), 1.5 + 0.5 * rank, dtype=torch.float32, device=dev)
            out_1d = backend.fused_alltoall_fp8_dequant(y_1d, s_1d, block_size=128, out_dtype=torch.float32)
            assert out_1d.shape == (512,)
            # Verify rank 0 and rank 1 chunks match exact mathematical reference
            y0_ref = (torch.arange(512, dtype=torch.float32, device=dev) * 0.01).to(torch.float8_e4m3fn).float() * 1.5
            y1_ref = (torch.arange(512, dtype=torch.float32, device=dev) * 0.01 + 1.0).to(torch.float8_e4m3fn).float() * 2.0
            exp_1d = torch.cat([y0_ref[rank * 256 : (rank + 1) * 256], y1_ref[rank * 256 : (rank + 1) * 256]], dim=0)
            torch.testing.assert_close(out_1d, exp_1d, atol=1e-4, rtol=1e-4)

            y_4r = y_1d.view(4, 128)
            out_4r = backend.fused_alltoall_fp8_dequant(y_4r, s_1d, block_size=128, out_dtype=torch.bfloat16)
            assert out_4r.shape == (4, 128) and out_4r.dtype == torch.bfloat16
            torch.testing.assert_close(out_4r, exp_1d.to(torch.bfloat16).view(4, 128), atol=2e-2, rtol=2e-2)

            with pytest.raises(ValueError):
                backend.fused_alltoall_fp8_dequant(y_1d[:384].view(3, 128), s_1d, block_size=128)
            with pytest.raises(ValueError):
                backend.fused_alltoall_fp8_dequant(y_1d, s_1d[:2], block_size=128)
            with pytest.raises(ValueError):
                backend.fused_alltoall_fp8_dequant(y_1d, s_1d, block_size=0)
            with pytest.raises(ValueError):
                backend.fused_allgather_fp8_dequant(y_1d, s_1d, block_size=0)
            with pytest.raises(ValueError):
                backend.fused_allgather_fp8_dequant(y_1d, s_1d[:2], block_size=128)

            # --- 2. P1-1: 2D (S_local, D) cos/sin supported; odd head_dim & wrong cos shape rejected ---
            q_loc = torch.randn(2, 16, 4, 32, dtype=torch.float32, device=dev)
            k_loc = torch.randn(2, 16, 4, 32, dtype=torch.float32, device=dev)
            theta_2d = torch.linspace(0.0, 1.0, 16 * 32, dtype=torch.float32, device=dev).view(16, 32)
            cos_2d, sin_2d = torch.cos(theta_2d), torch.sin(theta_2d)
            qg_2d, kg_2d = backend.fused_rope_allgather(q_loc, k_loc, cos_2d, sin_2d)
            qg_3d, kg_3d = backend.fused_rope_allgather(q_loc, k_loc, cos_2d.unsqueeze(0).expand(2, 16, 32), sin_2d.unsqueeze(0).expand(2, 16, 32))
            torch.testing.assert_close(qg_2d, qg_3d, atol=1e-5, rtol=1e-5)
            torch.testing.assert_close(kg_2d, kg_3d, atol=1e-5, rtol=1e-5)
            with pytest.raises(ValueError):
                backend.fused_rope_allgather(
                    torch.randn(2, 16, 4, 31, dtype=torch.float32, device=dev),
                    torch.randn(2, 16, 4, 31, dtype=torch.float32, device=dev),
                    torch.randn(16, 31, dtype=torch.float32, device=dev),
                    torch.randn(16, 31, dtype=torch.float32, device=dev),
                )
            with pytest.raises(ValueError):
                backend.fused_rope_allgather(q_loc, k_loc, cos_2d[:8], sin_2d[:8])

            # --- 3. P1-3: FP16 square+sum overflow guard rejects unsafe fp16_max ---
            with pytest.raises(ValueError):
                backend.fused_allreduce_region(
                    torch.ones(64, dtype=torch.float16, device=dev),
                    pro_reg="square",
                    reduce_op="sum",
                )

            # --- 4. P0-3: Aliased send/recv views in W=2 batch_isend_irecv & all_to_all ---
            # 4a. batch_isend_irecv where send and recv alias the SAME buffer!
            aliased_buf = torch.arange(4096, dtype=torch.float32, device=dev) + float(rank * 10000)
            for req in dist.batch_isend_irecv([
                dist.P2POp(dist.isend, aliased_buf, peer),
                dist.P2POp(dist.irecv, aliased_buf, peer),
            ]):
                req.wait()
            exp_aliased = torch.arange(4096, dtype=torch.float32, device=dev) + float(peer * 10000)
            assert torch.equal(aliased_buf, exp_aliased), "Aliased batch_isend_irecv corrupted!"

            # 4b. all_to_all where self_out aliases rem_in AND rem_out aliases rem_in!
            a2a_shared = torch.cat([
                torch.full((2048,), float(rank * 100 + 1), dtype=torch.float32, device=dev),
                torch.full((2048,), float(rank * 100 + 2), dtype=torch.float32, device=dev),
            ])
            in_list = [a2a_shared[:2048], a2a_shared[2048:]]
            # Swap output views so self_out overlaps rem_in (and rem_out overlaps self_in)
            out_list = [a2a_shared[2048:], a2a_shared[:2048]]
            dist.all_to_all(out_list, in_list)
            # out_list[0] receives from rank 0's slice[rank], out_list[1] receives from rank 1's slice[rank]
            assert torch.all(out_list[0] == float(0 * 100 + (rank + 1))).item()
            assert torch.all(out_list[1] == float(1 * 100 + (rank + 1))).item()

            # 4c. In-place all_to_all_single async_op=True with explicit splits (W=2 zero-stall path!)
            a2a_s_buf = torch.arange(4096, dtype=torch.float32, device=dev).view(2, 2048) + float(rank * 50000)
            w_s = dist.all_to_all_single(
                a2a_s_buf, a2a_s_buf, output_split_sizes=[1, 1], input_split_sizes=[1, 1], async_op=True
            )
            w_s.wait()
            exp_s0 = torch.arange(2048, dtype=torch.float32, device=dev) + float(rank * 2048)
            exp_s1 = torch.arange(2048, dtype=torch.float32, device=dev) + float(50000 + rank * 2048)
            assert torch.equal(a2a_s_buf[0], exp_s0)
            assert torch.equal(a2a_s_buf[1], exp_s1)

            # --- 5. P0-4 & #21 List[Tensor] input via compile_sharded_function ---
            def _clip_norm_list(grads: list[torch.Tensor]) -> torch.Tensor:
                acc = sum((g.float().norm() ** 2 for g in grads), torch.tensor(0.0, device=dev))
                dist.all_reduce(acc, op=dist.ReduceOp.SUM)
                return acc.sqrt()

            c_list = compile_sharded_function(_clip_norm_list, backend=backend)
            grads_in = [torch.full((32,), float(rank + 1), device=dev), torch.full((32,), 2.0, device=dev)]
            with torch.no_grad():
                n0 = c_list(grads_in)
                n1 = c_list(grads_in)
            exp_norm = ((32 * (1.0 + 4.0) + 32 * (4.0 + 4.0)) ** 0.5)
            assert abs(float(n0.item()) - exp_norm) < 1e-4
            assert torch.equal(n0, n1)

            # --- 6. P0-5 live: causal Ulysses SDPA & functional Adam non-mutation & bf16 FP8 ---
            def _causal_ulysses(q: torch.Tensor, k: torch.Tensor, v: torch.Tensor) -> torch.Tensor:
                ws = dist.get_world_size()
                def _a2a_sh(x: torch.Tensor) -> torch.Tensor:
                    in_l = [t.contiguous() for t in torch.tensor_split(x, ws, dim=2)]
                    out_l = [torch.empty_like(in_l[0]) for _ in range(ws)]
                    dist.all_to_all(out_l, in_l)
                    return torch.cat(out_l, dim=1).contiguous()
                def _a2a_hs(x: torch.Tensor) -> torch.Tensor:
                    in_l = [t.contiguous() for t in torch.tensor_split(x, ws, dim=1)]
                    out_l = [torch.empty_like(in_l[0]) for _ in range(ws)]
                    dist.all_to_all(out_l, in_l)
                    return torch.cat(out_l, dim=2).contiguous()
                qf, kf, vf = _a2a_sh(q), _a2a_sh(k), _a2a_sh(v)
                ao = F.scaled_dot_product_attention(
                    qf.transpose(1, 2), kf.transpose(1, 2), vf.transpose(1, 2), is_causal=True
                ).transpose(1, 2)
                return _a2a_hs(ao)

            torch.manual_seed(321)
            qf_all = torch.randn(2, 64, 8, 64, dtype=torch.bfloat16, device=dev)
            kf_all = torch.randn(2, 64, 8, 64, dtype=torch.bfloat16, device=dev)
            vf_all = torch.randn(2, 64, 8, 64, dtype=torch.bfloat16, device=dev)
            ql, kl, vl = (
                qf_all[:, rank * 32 : (rank + 1) * 32].contiguous(),
                kf_all[:, rank * 32 : (rank + 1) * 32].contiguous(),
                vf_all[:, rank * 32 : (rank + 1) * 32].contiguous(),
            )
            c_ul = compile_sharded_function(_causal_ulysses, backend=backend, num_chunks=2)
            with torch.no_grad():
                ul_out = c_ul(ql, kl, vl)
            ref_ul_full = F.scaled_dot_product_attention(
                qf_all.transpose(1, 2), kf_all.transpose(1, 2), vf_all.transpose(1, 2), is_causal=True
            ).transpose(1, 2)
            torch.testing.assert_close(ul_out, ref_ul_full[:, rank * 32 : (rank + 1) * 32], atol=2e-2, rtol=2e-2)

            # Functional Adam (0 clones, 0 in-place) must NOT mutate caller tensors!
            def _func_adam(
                g: torch.Tensor, w: torch.Tensor, m: torch.Tensor, v: torch.Tensor,
                lr: float, beta1: float, beta2: float, eps: float, step: int,
            ) -> torch.Tensor:
                ws = dist.get_world_size()
                m_n = m * beta1 + g * (1.0 - beta1)
                v_n = v * beta2 + (g * g) * (1.0 - beta2)
                m_h = m_n / (1.0 - beta1 ** step)
                v_h = v_n / (1.0 - beta2 ** step)
                w_n = w - (m_h / (v_h.sqrt() + eps)) * lr
                out = torch.empty(ws * g.numel(), dtype=w_n.dtype, device=w_n.device)
                dist.all_gather_into_tensor(out, w_n)
                return out

            fg = torch.randn(256, dtype=torch.float32, device=dev) * 0.1
            fw = torch.randn(256, dtype=torch.float32, device=dev)
            fm = torch.randn(256, dtype=torch.float32, device=dev) * 0.05
            fv = torch.rand(256, dtype=torch.float32, device=dev) * 0.05 + 1e-4
            fw_0, fm_0, fv_0 = fw.clone(), fm.clone(), fv.clone()
            c_fa = compile_sharded_function(_func_adam, backend=backend)
            with torch.no_grad():
                fa_out = c_fa(fg, fw, fm, fv, 1e-3, 0.9, 0.999, 1e-8, 3)
                ref_fa = _func_adam(fg, fw_0, fm_0, fv_0, 1e-3, 0.9, 0.999, 1e-8, 3)
            torch.testing.assert_close(fa_out, ref_fa, atol=1e-4, rtol=1e-4)
            assert torch.equal(fw, fw_0) and torch.equal(fm, fm_0) and torch.equal(fv, fv_0)

            # --- 7. P0-6: execute_mode1_fused_region elemwise affine & relu ---
            x_el = torch.arange(-32, 32, dtype=torch.float32, device=dev) + float(rank * 10)
            st_aff = GenericFusionStage(
                id="m1_aff", kind="FgsProducerPipe", op="all_gather_into_tensor",
                params={"collective": "all_gather_into_tensor", "region": "affine", "scale": 2.0, "bias": -3.0, "blocks": 2, "threads": 128},
            )
            out_aff = execute_mode1_fused_region(backend, st_aff, [x_el])
            assert out_aff is not None and out_aff.shape == (128,)
            exp_aff = torch.cat([
                (torch.arange(-32, 32, dtype=torch.float32, device=dev) * 2.0 - 3.0),
                ((torch.arange(-32, 32, dtype=torch.float32, device=dev) + 10.0) * 2.0 - 3.0),
            ])
            torch.testing.assert_close(out_aff, exp_aff, atol=1e-5, rtol=1e-5)

            st_relu = GenericFusionStage(
                id="m1_relu", kind="FgsProducerPipe", op="all_gather_into_tensor",
                region_kind=RegionComputeKind.UNARY_RELU,
                params={"collective": "all_gather_into_tensor", "blocks": 2, "threads": 128},
            )
            out_relu = execute_mode1_fused_region(backend, st_relu, [x_el])
            assert out_relu is not None
            exp_relu = torch.cat([
                torch.relu(torch.arange(-32, 32, dtype=torch.float32, device=dev)),
                torch.relu(torch.arange(-32, 32, dtype=torch.float32, device=dev) + 10.0),
            ])
            torch.testing.assert_close(out_relu, exp_relu, atol=1e-5, rtol=1e-5)

            # --- 8. Round-2 P0-B live: ulysses(q, q, q) then ulysses(q2, k2, v2) ---
            def _ulysses_pos_scale(
                q: torch.Tensor, k: torch.Tensor, v: torch.Tensor, scale: float
            ) -> torch.Tensor:
                ws = dist.get_world_size()
                def _a2a_sh(x: torch.Tensor) -> torch.Tensor:
                    in_l = [t.contiguous() for t in torch.tensor_split(x, ws, dim=2)]
                    out_l = [torch.empty_like(in_l[0]) for _ in range(ws)]
                    dist.all_to_all(out_l, in_l)
                    return torch.cat(out_l, dim=1).contiguous()
                def _a2a_hs(x: torch.Tensor) -> torch.Tensor:
                    in_l = [t.contiguous() for t in torch.tensor_split(x, ws, dim=1)]
                    out_l = [torch.empty_like(in_l[0]) for _ in range(ws)]
                    dist.all_to_all(out_l, in_l)
                    return torch.cat(out_l, dim=2).contiguous()
                qf, kf, vf = _a2a_sh(q), _a2a_sh(k), _a2a_sh(v)
                ao = F.scaled_dot_product_attention(
                    qf.transpose(1, 2), kf.transpose(1, 2), vf.transpose(1, 2), scale=scale
                ).transpose(1, 2)
                return _a2a_hs(ao)

            c_ul_sc = compile_sharded_function(_ulysses_pos_scale, backend=backend, num_chunks=2)
            with torch.no_grad():
                # First call repeats the same tensor object (P0-B) with scale=0.125 (P1-A)
                out_same = c_ul_sc(ql, ql, ql, 0.125)
                ref_same_full = F.scaled_dot_product_attention(
                    qf_all.transpose(1, 2), qf_all.transpose(1, 2), qf_all.transpose(1, 2), scale=0.125
                ).transpose(1, 2)
                torch.testing.assert_close(
                    out_same, ref_same_full[:, rank * 32 : (rank + 1) * 32], atol=2e-2, rtol=2e-2
                )
                # Second call uses distinct (ql, kl, vl) with same scale -> must NOT alias q onto k/v!
                out_dist = c_ul_sc(ql, kl, vl, 0.125)
                ref_dist_full = F.scaled_dot_product_attention(
                    qf_all.transpose(1, 2), kf_all.transpose(1, 2), vf_all.transpose(1, 2), scale=0.125
                ).transpose(1, 2)
                torch.testing.assert_close(
                    out_dist, ref_dist_full[:, rank * 32 : (rank + 1) * 32], atol=2e-2, rtol=2e-2
                )
                # Third call changes positional float scale to 0.5 -> must NOT reuse stale 0.125!
                out_sc2 = c_ul_sc(ql, kl, vl, 0.5)
                ref_sc2_full = F.scaled_dot_product_attention(
                    qf_all.transpose(1, 2), kf_all.transpose(1, 2), vf_all.transpose(1, 2), scale=0.5
                ).transpose(1, 2)
                torch.testing.assert_close(
                    out_sc2, ref_sc2_full[:, rank * 32 : (rank + 1) * 32], atol=2e-2, rtol=2e-2
                )

            # --- 9. Round-2 P1-B live: overlapping self-copy buf[:-1] -> buf[1:] in batch_isend_irecv ---
            ov_buf = torch.arange(1024, dtype=torch.float32, device=dev) + float(rank * 5000)
            ov_exp = ov_buf.clone()
            ov_exp[1:] = ov_buf[:-1].clone()
            for req in dist.batch_isend_irecv([
                dist.P2POp(dist.isend, ov_buf[:-1], rank),
                dist.P2POp(dist.irecv, ov_buf[1:], rank),
            ]):
                req.wait()
            assert torch.equal(ov_buf, ov_exp), "Case 1 overlapping self-copy buf[:-1] -> buf[1:] corrupted!"

            # --- 10. Round-2 P2-B live: float8_e5m2 & bfloat16 rejected by FP8 helpers ---
            if hasattr(torch, "float8_e5m2"):
                y_e5m2 = torch.randn(2, 256, device=dev).to(torch.float8_e5m2)
                with pytest.raises(ValueError, match="Unsupported FP8 input dtype"):
                    backend.fused_alltoall_fp8_dequant(y_e5m2, s_1d, block_size=128)
                with pytest.raises(ValueError, match="Unsupported FP8 input dtype"):
                    backend.fused_allgather_fp8_dequant(y_e5m2, s_1d, block_size=128)
            y_bf16 = torch.randn(2, 256, dtype=torch.bfloat16, device=dev)
            with pytest.raises(ValueError, match="Unsupported FP8 input dtype"):
                backend.fused_alltoall_fp8_dequant(y_bf16, s_1d, block_size=128)
            with pytest.raises(ValueError, match="Unsupported FP8 input dtype"):
                backend.fused_allgather_fp8_dequant(y_bf16, s_1d, block_size=128)

            # --- 11. PR #30 adversarial review live regressions (P0-1..P0-3, P1-1, P1-4, P1-5, P1-7) ---
            # P0-1 live: 2D Adam + AllGather preserves exact 2D shape (ws * M, N)
            def _adam_2d_ag(
                g: torch.Tensor, w: torch.Tensor, m: torch.Tensor, v: torch.Tensor,
                lr: float, beta1: float, beta2: float, eps: float, step: int,
            ) -> torch.Tensor:
                ws = dist.get_world_size()
                m_n = m * beta1 + g * (1.0 - beta1)
                v_n = v * beta2 + (g * g) * (1.0 - beta2)
                m_h = m_n / (1.0 - beta1 ** step)
                v_h = v_n / (1.0 - beta2 ** step)
                w_n = w - (m_h / (v_h.sqrt() + eps)) * lr
                out = torch.empty((ws * w_n.shape[0], w_n.shape[1]), dtype=w_n.dtype, device=w_n.device)
                dist.all_gather_into_tensor(out, w_n.contiguous())
                return out

            g2d = torch.randn(32, 16, dtype=torch.float32, device=dev) * 0.1
            w2d = torch.randn(32, 16, dtype=torch.float32, device=dev)
            m2d = torch.randn(32, 16, dtype=torch.float32, device=dev) * 0.05
            v2d = torch.rand(32, 16, dtype=torch.float32, device=dev) * 0.05 + 1e-4
            c_adam2d = compile_sharded_function(_adam_2d_ag, backend=backend)
            with torch.no_grad():
                # P1-4 live: first call with float64 falls back without poisoning _permanent_path_b
                out_f64 = c_adam2d(g2d.double(), w2d.double(), m2d.double(), v2d.double(), 1e-3, 0.9, 0.999, 1e-8, 3)
                ref_f64 = _adam_2d_ag(g2d.double(), w2d.double(), m2d.double(), v2d.double(), 1e-3, 0.9, 0.999, 1e-8, 3)
                assert out_f64.shape == (64, 16) and out_f64.dtype == torch.float64
                torch.testing.assert_close(out_f64, ref_f64, atol=1e-6, rtol=1e-6)
                assert c_adam2d._permanent_path_b is False
                fused_before = backend.stats()["kcert_fused_calls"]
                # Second call with float32 MUST trace & fuse and preserve 2D shape (64, 16)!
                out_f32 = c_adam2d(g2d, w2d, m2d, v2d, 1e-3, 0.9, 0.999, 1e-8, 3)
                ref_f32 = _adam_2d_ag(g2d, w2d, m2d, v2d, 1e-3, 0.9, 0.999, 1e-8, 3)
                assert out_f32.shape == (64, 16) and out_f32.dtype == torch.float32
                torch.testing.assert_close(out_f32, ref_f32, atol=1e-4, rtol=1e-4)
                assert backend.stats()["kcert_fused_calls"] == fused_before + 1

            # P0-2 live: uint8 * scale -> all_to_all_single MUST NOT FP8-bit-decode!
            def _u8_scale_a2a(x_u8: torch.Tensor, scale: torch.Tensor, block_size: int = 128) -> torch.Tensor:
                x = (x_u8.reshape(-1).to(torch.float32) * scale.reshape(-1).repeat_interleave(block_size)).view(x_u8.shape)
                out = torch.empty_like(x)
                dist.all_to_all_single(out, x)
                return out

            u8_in = torch.randint(0, 200, (2, 256), dtype=torch.uint8, device=dev)
            u8_sc = torch.full((2, 2), 0.25, dtype=torch.float32, device=dev)
            c_u8 = compile_sharded_function(_u8_scale_a2a, backend=backend)
            with torch.no_grad():
                u8_out = c_u8(u8_in, u8_sc, 128)
                u8_ref = _u8_scale_a2a(u8_in, u8_sc, 128)
            torch.testing.assert_close(u8_out, u8_ref, atol=1e-5, rtol=1e-5)

            # P0-3 live: inverse RoPE [x[..., D//2:], -x[..., :D//2]] falls back cleanly
            def _inv_rope_ag(q: torch.Tensor, k: torch.Tensor, c: torch.Tensor, s: torch.Tensor) -> tuple[torch.Tensor, torch.Tensor]:
                def _inv_rot(x: torch.Tensor) -> torch.Tensor:
                    hd = x.shape[-1] // 2
                    return torch.cat((x[..., hd:], -x[..., :hd]), dim=-1)
                qe = (q * c.unsqueeze(2)) + (_inv_rot(q) * s.unsqueeze(2))
                ke = (k * c.unsqueeze(2)) + (_inv_rot(k) * s.unsqueeze(2))
                ws = dist.get_world_size()
                ql_l = [torch.empty_like(qe) for _ in range(ws)]
                kl_l = [torch.empty_like(ke) for _ in range(ws)]
                dist.all_gather(ql_l, qe.contiguous())
                dist.all_gather(kl_l, ke.contiguous())
                return torch.cat(ql_l, dim=1), torch.cat(kl_l, dim=1)

            c_inv_rope = compile_sharded_function(_inv_rope_ag, backend=backend)
            with torch.no_grad():
                iq_o, ik_o = c_inv_rope(q_loc, k_loc, cos_2d.unsqueeze(0).expand(2, 16, 32), sin_2d.unsqueeze(0).expand(2, 16, 32))
                iq_r, ik_r = _inv_rope_ag(q_loc, k_loc, cos_2d.unsqueeze(0).expand(2, 16, 32), sin_2d.unsqueeze(0).expand(2, 16, 32))
            torch.testing.assert_close(iq_o, iq_r, atol=1e-5, rtol=1e-5)
            torch.testing.assert_close(ik_o, ik_r, atol=1e-5, rtol=1e-5)

            # P1-5 live: RoPE with broadcast (B, 1, 1, D) cos/sin falls back cleanly without ValueError
            def _bcast_rope_ag(q: torch.Tensor, k: torch.Tensor, c: torch.Tensor, s: torch.Tensor) -> tuple[torch.Tensor, torch.Tensor]:
                def _rot(x: torch.Tensor) -> torch.Tensor:
                    hd = x.shape[-1] // 2
                    return torch.cat((-x[..., hd:], x[..., :hd]), dim=-1)
                qe = (q * c) + (_rot(q) * s)
                ke = (k * c) + (_rot(k) * s)
                ws = dist.get_world_size()
                ql_l = [torch.empty_like(qe) for _ in range(ws)]
                kl_l = [torch.empty_like(ke) for _ in range(ws)]
                dist.all_gather(ql_l, qe.contiguous())
                dist.all_gather(kl_l, ke.contiguous())
                return torch.cat(ql_l, dim=1), torch.cat(kl_l, dim=1)

            cos_b11d = torch.cos(torch.randn(2, 1, 1, 32, dtype=torch.float32, device=dev))
            sin_b11d = torch.sin(torch.randn(2, 1, 1, 32, dtype=torch.float32, device=dev))
            c_brope = compile_sharded_function(_bcast_rope_ag, backend=backend)
            with torch.no_grad():
                bq_o, bk_o = c_brope(q_loc, k_loc, cos_b11d, sin_b11d)
                bq_r, bk_r = _bcast_rope_ag(q_loc, k_loc, cos_b11d, sin_b11d)
            torch.testing.assert_close(bq_o, bq_r, atol=1e-5, rtol=1e-5)
            torch.testing.assert_close(bk_o, bk_r, atol=1e-5, rtol=1e-5)

            # P1-1 live: head-first [B, H, S, D] Ulysses with S == H == 8 falls back cleanly
            def _head_first_ulysses(q: torch.Tensor, k: torch.Tensor, v: torch.Tensor) -> torch.Tensor:
                ws = dist.get_world_size()
                def _a2a_hs(x: torch.Tensor) -> torch.Tensor:
                    in_l = [t.contiguous() for t in torch.tensor_split(x, ws, dim=1)]
                    out_l = [torch.empty_like(in_l[0]) for _ in range(ws)]
                    dist.all_to_all(out_l, in_l)
                    return torch.cat(out_l, dim=2).contiguous()
                def _a2a_sh(x: torch.Tensor) -> torch.Tensor:
                    in_l = [t.contiguous() for t in torch.tensor_split(x, ws, dim=2)]
                    out_l = [torch.empty_like(in_l[0]) for _ in range(ws)]
                    dist.all_to_all(out_l, in_l)
                    return torch.cat(out_l, dim=1).contiguous()
                qf, kf, vf = _a2a_hs(q), _a2a_hs(k), _a2a_hs(v)
                ao = F.scaled_dot_product_attention(qf, kf, vf)
                return _a2a_sh(ao)

            q_hf = torch.randn(2, 8, 8, 32, dtype=torch.float32, device=dev)
            k_hf = torch.randn(2, 8, 8, 32, dtype=torch.float32, device=dev)
            v_hf = torch.randn(2, 8, 8, 32, dtype=torch.float32, device=dev)
            c_hf = compile_sharded_function(_head_first_ulysses, backend=backend)
            with torch.no_grad():
                hf_o = c_hf(q_hf, k_hf, v_hf)
                hf_r = _head_first_ulysses(q_hf, k_hf, v_hf)
            torch.testing.assert_close(hf_o, hf_r, atol=1e-5, rtol=1e-5)

            torch.cuda.synchronize(rank)
            assert backend.stats()["nccl_fallback_calls"] == 0

            # Phase 9: float64 reduce_scatter(async_op=True) is now certified!
            cert_f64 = backend.stats()["kcert_certified_calls"]
            fb_f64 = backend.stats()["nccl_fallback_calls"]
            rs_in_f64 = [
                torch.full((16,), float(rank + 1), dtype=torch.float64, device=dev),
                torch.full((16,), float((rank + 1) * 10), dtype=torch.float64, device=dev),
            ]
            rs_out_f64 = torch.empty((16,), dtype=torch.float64, device=dev)
            w_rs_f64 = dist.reduce_scatter(rs_out_f64, rs_in_f64, op=dist.ReduceOp.SUM, async_op=True)
            if w_rs_f64 is not None:
                w_rs_f64.wait()
            torch.cuda.synchronize(rank)
            exp_rs_f64 = torch.full((16,), 3.0 if rank == 0 else 30.0, dtype=torch.float64, device=dev)
            assert torch.equal(rs_out_f64, exp_rs_f64)
            assert backend.stats()["kcert_certified_calls"] == cert_f64 + 1
            assert backend.stats()["nccl_fallback_calls"] == fb_f64

            # P1-7 live: reduce_scatter(int8, async_op=True) pre-validates BEFORE comm_stream
            # and falls back cleanly WITHOUT falsely recording kcert_certified_calls!
            cert_before = backend.stats()["kcert_certified_calls"]
            fb_before = backend.stats()["nccl_fallback_calls"]
            rs_in_i8 = [
                torch.full((16,), rank + 1, dtype=torch.int8, device=dev),
                torch.full((16,), (rank + 1) * 10, dtype=torch.int8, device=dev),
            ]
            rs_out_i8 = torch.empty((16,), dtype=torch.int8, device=dev)
            w_rs = dist.reduce_scatter(rs_out_i8, rs_in_i8, op=dist.ReduceOp.SUM, async_op=True)
            if w_rs is not None:
                w_rs.wait()
            torch.cuda.synchronize(rank)
            exp_rs_i8 = torch.full((16,), 3 if rank == 0 else 30, dtype=torch.int8, device=dev)
            assert torch.equal(rs_out_i8, exp_rs_i8)
            assert backend.stats()["kcert_certified_calls"] == cert_before
            assert backend.stats()["nccl_fallback_calls"] == fb_before + 1
    finally:
        dist.destroy_process_group()


def test_round2_signoff_p0_p1_p2_regressions():
    """Unit regressions for Round-2 items: P0-A, P0-B, P1-A, P1-C, P2-A, P2-B."""
    from kcert.generic_fusion import _make_cache_key, _try_plan_triton_fp8_alltoall

    # --- P0-A: Container arg ([t0, t1], t2, t3) must NOT shift ph_to_slot -> refuse to Path B ---
    def _container_gemm_rs(pair: list[torch.Tensor], b: torch.Tensor) -> torch.Tensor:
        ws = dist.get_world_size()
        c = torch.mm(pair[0], b)
        out = torch.empty((pair[0].shape[0] // ws, b.shape[1]), dtype=c.dtype, device=c.device)
        dist.reduce_scatter_tensor(out, c, op=dist.ReduceOp.SUM)
        return out

    with torch.no_grad():
        p_cont = trace_and_plan_generic_fusion(
            _container_gemm_rs,
            ([torch.randn(128, 64), torch.randn(128, 64)], torch.randn(64, 64)),
            world_size=2,
        )
    assert not p_cont.admitted, "P0-A: container argument function must cleanly fall back to Path B"

    # --- P0-B: Identical tensor passed repeatedly (ulysses(q, q, q)) must get distinct arg_slots ---
    def _ulysses_3arg(q: torch.Tensor, k: torch.Tensor, v: torch.Tensor) -> torch.Tensor:
        ws = dist.get_world_size()
        def _a2a_sh(x: torch.Tensor) -> torch.Tensor:
            in_l = [t.contiguous() for t in torch.tensor_split(x, ws, dim=2)]
            out_l = [torch.empty_like(in_l[0]) for _ in range(ws)]
            dist.all_to_all(out_l, in_l)
            return torch.cat(out_l, dim=1).contiguous()
        def _a2a_hs(x: torch.Tensor) -> torch.Tensor:
            in_l = [t.contiguous() for t in torch.tensor_split(x, ws, dim=1)]
            out_l = [torch.empty_like(in_l[0]) for _ in range(ws)]
            dist.all_to_all(out_l, in_l)
            return torch.cat(out_l, dim=2).contiguous()
        qf, kf, vf = _a2a_sh(q), _a2a_sh(k), _a2a_sh(v)
        ao = F.scaled_dot_product_attention(
            qf.transpose(1, 2), kf.transpose(1, 2), vf.transpose(1, 2)
        ).transpose(1, 2)
        return _a2a_hs(ao)

    q_same = torch.randn(2, 16, 8, 32)
    with torch.no_grad():
        p_same = trace_and_plan_generic_fusion(_ulysses_3arg, (q_same, q_same, q_same), world_size=2)
    assert p_same.admitted and p_same.pipe_kind == "FgsUlyssesSDPA"
    assert p_same.params.get("arg_slots") == {"q": 0, "k": 1, "v": 2}

    # If the function body itself ignores k, v and reuses q three times, it MUST be refused!
    def _ulysses_body_reuses_q(q: torch.Tensor, k: torch.Tensor, v: torch.Tensor) -> torch.Tensor:
        return _ulysses_3arg(q, q, q)

    with torch.no_grad():
        p_bad_body = trace_and_plan_generic_fusion(
            _ulysses_body_reuses_q,
            (torch.randn(2, 16, 8, 32), torch.randn(2, 16, 8, 32), torch.randn(2, 16, 8, 32)),
            world_size=2,
        )
    assert not p_bad_body.admitted

    # --- P1-A: Exact float cache keys prevent stale scale reuse ---
    assert _make_cache_key(1, (q_same, q_same, q_same, 0.125), {}, 2) != _make_cache_key(
        1, (q_same, q_same, q_same, 0.5), {}, 2
    )

    def _ulysses_scale_arg(q: torch.Tensor, k: torch.Tensor, v: torch.Tensor, scale: float) -> torch.Tensor:
        ws = dist.get_world_size()
        def _a2a_sh(x: torch.Tensor) -> torch.Tensor:
            in_l = [t.contiguous() for t in torch.tensor_split(x, ws, dim=2)]
            out_l = [torch.empty_like(in_l[0]) for _ in range(ws)]
            dist.all_to_all(out_l, in_l)
            return torch.cat(out_l, dim=1).contiguous()
        def _a2a_hs(x: torch.Tensor) -> torch.Tensor:
            in_l = [t.contiguous() for t in torch.tensor_split(x, ws, dim=1)]
            out_l = [torch.empty_like(in_l[0]) for _ in range(ws)]
            dist.all_to_all(out_l, in_l)
            return torch.cat(out_l, dim=2).contiguous()
        qf, kf, vf = _a2a_sh(q), _a2a_sh(k), _a2a_sh(v)
        ao = F.scaled_dot_product_attention(
            qf.transpose(1, 2), kf.transpose(1, 2), vf.transpose(1, 2), scale=scale
        ).transpose(1, 2)
        return _a2a_hs(ao)

    with torch.no_grad():
        p_s1 = trace_and_plan_generic_fusion(_ulysses_scale_arg, (q_same, q_same, q_same, 0.125), world_size=2)
        p_s2 = trace_and_plan_generic_fusion(_ulysses_scale_arg, (q_same, q_same, q_same, 0.5), world_size=2)
    assert p_s1.admitted and p_s1.params.get("scale") == pytest.approx(0.125)
    assert p_s2.admitted and p_s2.params.get("scale") == pytest.approx(0.5)

    # --- P1-C (part 1): Post-collective slice & shape-changing reshape MUST be refused ---
    def _gemm_rs_sliced(a: torch.Tensor, b: torch.Tensor) -> torch.Tensor:
        ws = dist.get_world_size()
        c = torch.mm(a, b)
        out = torch.empty((a.shape[0] // ws, b.shape[1]), dtype=c.dtype, device=c.device)
        dist.reduce_scatter_tensor(out, c, op=dist.ReduceOp.SUM)
        return out[:10]

    def _gemm_rs_reshaped(a: torch.Tensor, b: torch.Tensor) -> torch.Tensor:
        ws = dist.get_world_size()
        c = torch.mm(a, b)
        out = torch.empty((a.shape[0] // ws, b.shape[1]), dtype=c.dtype, device=c.device)
        dist.reduce_scatter_tensor(out, c, op=dist.ReduceOp.SUM)
        return out.reshape(-1)

    with torch.no_grad():
        p_sl = trace_and_plan_generic_fusion(_gemm_rs_sliced, (torch.randn(128, 64), torch.randn(64, 64)), world_size=2)
        p_rs = trace_and_plan_generic_fusion(_gemm_rs_reshaped, (torch.randn(128, 64), torch.randn(64, 64)), world_size=2)
    assert not p_sl.admitted, "P1-C: post-collective slice out[:10] must be refused"
    assert not p_rs.admitted, "P1-C: post-collective shape-changing reshape must be refused"

    # --- P1-C (part 2): Adam gradient ASCENT (+ lr * ...) MUST be refused ---
    def _adam_ascent_ag(
        g: torch.Tensor, w: torch.Tensor, m: torch.Tensor, v: torch.Tensor,
        lr: float, beta1: float, beta2: float, eps: float, step: int,
    ) -> torch.Tensor:
        ws = dist.get_world_size()
        m_new = m * beta1 + g * (1.0 - beta1)
        v_new = v * beta2 + (g * g) * (1.0 - beta2)
        m_hat = m_new / (1.0 - beta1 ** step)
        v_hat = v_new / (1.0 - beta2 ** step)
        w_new = w + lr * m_hat / (v_hat.sqrt() + eps)  # gradient ASCENT!
        out = torch.empty(ws * g.numel(), dtype=w_new.dtype, device=w_new.device)
        dist.all_gather_into_tensor(out, w_new)
        return out

    def _adam_ascent_inplace_ag(
        g: torch.Tensor, w: torch.Tensor, m: torch.Tensor, v: torch.Tensor,
        lr: float, beta1: float, beta2: float, eps: float, step: int,
    ) -> torch.Tensor:
        ws = dist.get_world_size()
        m_c, v_c, w_c = m.clone(), v.clone(), w.clone()
        m_c.mul_(beta1).add_(g, alpha=1.0 - beta1)
        v_c.mul_(beta2).addcmul_(g, g, value=1.0 - beta2)
        m_hat = m_c / (1.0 - beta1 ** step)
        v_hat = v_c / (1.0 - beta2 ** step)
        w_c.add_(m_hat.div(v_hat.sqrt().add(eps)).mul(lr))  # positive +lr!
        out = torch.empty(ws * g.numel(), dtype=w_c.dtype, device=w_c.device)
        dist.all_gather_into_tensor(out, w_c)
        return out

    g, w, m, v = torch.randn(64), torch.randn(64), torch.randn(64), torch.rand(64) + 1e-4
    with torch.no_grad():
        p_asc1 = trace_and_plan_generic_fusion(_adam_ascent_ag, (g, w, m, v, 1e-3, 0.9, 0.999, 1e-8, 3), world_size=2)
        p_asc2 = trace_and_plan_generic_fusion(_adam_ascent_inplace_ag, (g, w, m, v, 1e-3, 0.9, 0.999, 1e-8, 3), world_size=2)
    assert not p_asc1.admitted, "P1-C: Adam gradient ascent (+ lr * ...) must be refused"
    assert not p_asc2.admitted, "P1-C: In-place Adam ascent (.mul(+lr)) must be refused"

    # --- P2-A: No stale fused_region_reducescatter string in multigpu_cli.ml ---
    cli_src = (ROOT / "src" / "extract" / "multigpu" / "multigpu_cli.ml").read_text(encoding="utf-8")
    assert '"fused_region_reducescatter"' not in cli_src

    # --- P2-B: Triton AST intake must fail closed when dtype= is a dynamic variable ---
    def _triton_fp8_dynamic_dtype(
        local_y: torch.Tensor, local_s: torch.Tensor, block_size: int = 128, out_dtype: Any = torch.bfloat16
    ) -> torch.Tensor:
        world_size = dist.get_world_size()
        num_elements = local_y.numel()
        y_flat = local_y.view(-1)
        s_flat = local_s.view(-1)
        x_flat = torch.empty(num_elements, device=local_y.device, dtype=out_dtype)
        if num_elements > 0:
            grid = (num_elements // block_size,)
            fp8_dequant_kernel[grid](y_flat, s_flat, x_flat, num_elements, BLOCK_SIZE=block_size)  # noqa: F821
        x = x_flat.view(world_size, *local_y.shape[1:])
        out = torch.empty_like(x)
        dist.all_to_all_single(out, x)
        return out

    ly_u8 = torch.zeros(2, 256, dtype=torch.uint8)
    ls_f32 = torch.ones(4, dtype=torch.float32)
    assert _try_plan_triton_fp8_alltoall(_triton_fp8_dynamic_dtype, (ly_u8, ls_f32, 128), {}, world_size=2) is None


def test_live_2x_a100_soundness_hardening_regressions(tmp_path: Path):
    """Live 2x A100 regressions for P0-2, P0-3, P0-4, P0-5, P0-6, P1-1, P1-3, P2-2 and PR #30 review fixes."""
    _require_cuda_gpus(2)
    if not MULTIGPU_CORE.is_file():
        pytest.skip(f"multigpu_core not found at {MULTIGPU_CORE}")
    import torch.multiprocessing as mp

    port = _find_free_port()
    mp.spawn(
        _worker_soundness_hardening_live,
        args=(2, port, str(tmp_path / "cache")),
        nprocs=2,
        join=True,
    )


def test_pr30_adversarial_review_fixes_unit():
    """Unit regressions covering all 14 PR #30 adversarial review findings (P0-1..P0-3, P1-1..P1-7, P2-1..P2-4)."""
    import subprocess
    from kcert import generic_fusion as gf
    from kcert.dist.backend import KCertDistributedBackend

    # --- P0-1 & P2-3: fused_adam_allgather shape & step>=1 validation (ws=1) ---
    b_ws1 = KCertDistributedBackend(core_path=MULTIGPU_CORE)
    g2 = torch.randn(4, 8)
    w2 = torch.randn(4, 8)
    m2 = torch.randn(4, 8)
    v2 = torch.rand(4, 8) + 1e-4
    out_ws1 = b_ws1.fused_adam_allgather(g2, w2, m2, v2, 1e-3, 0.9, 0.999, 1e-8, 3)
    assert out_ws1.shape == (4, 8), f"P0-1: expected (4, 8), got {out_ws1.shape}"
    with pytest.raises(ValueError, match="step >= 1"):
        b_ws1.fused_adam_allgather(g2, w2, m2, v2, 1e-3, 0.9, 0.999, 1e-8, 0)
    with pytest.raises(ValueError, match="step >= 1"):
        b_ws1.fused_adam_allgather(g2, w2, m2, v2, 1e-3, 0.9, 0.999, 1e-8, -2)
    with pytest.raises(ValueError, match="matching tensor shapes"):
        b_ws1.fused_adam_allgather(g2.reshape(-1), w2, m2, v2, 1e-3, 0.9, 0.999, 1e-8, 1)
    with pytest.raises(ValueError, match="matching tensor shapes"):
        b_ws1.fused_adam_allgather(g2, w2, m2[:2], v2, 1e-3, 0.9, 0.999, 1e-8, 1)

    # --- P0-2: Pure-PyTorch fp8_dequant_alltoall rejects uint8 and wrong broadcast axes ---
    assert detect_mode1_region_kind(["_to_copy", "mul"], dtypes=["uint8", "float32"]) is None

    def _u8_scale_a2a(local_y: torch.Tensor, local_s: torch.Tensor, block_size: int = 128) -> torch.Tensor:
        x = (local_y.reshape(-1).to(torch.float32) * local_s.reshape(-1).repeat_interleave(block_size)).view(local_y.shape)
        out = torch.empty_like(x)
        dist.all_to_all_single(out, x)
        return out

    with torch.no_grad():
        p_u8 = trace_and_plan_generic_fusion(
            _u8_scale_a2a, (torch.randint(0, 200, (2, 256), dtype=torch.uint8), torch.rand(2, 2)), world_size=2
        )
    assert not p_u8.admitted, "P0-2: raw uint8->float must NEVER be admitted as FP8 E4M3FN"

    def _fp8_bad_bcast_a2a(local_y: torch.Tensor, local_s: torch.Tensor, block_size: int = 128) -> torch.Tensor:
        # Wrong axis broadcast: broadcasts s (2, 2) across dim=1 of (2, 128, 2) instead of flat blocks of 128!
        x = (local_y.reshape(2, 128, 2).float() * local_s.unsqueeze(1)).reshape(local_y.shape)
        out = torch.empty_like(x)
        dist.all_to_all_single(out, x)
        return out

    def _fp8_good_bcast_a2a(local_y: torch.Tensor, local_s: torch.Tensor, block_size: int = 128) -> torch.Tensor:
        x = (local_y.reshape(-1, block_size).float() * local_s.reshape(-1, 1)).reshape(local_y.shape)
        out = torch.empty_like(x)
        dist.all_to_all_single(out, x)
        return out

    ly_fp8 = torch.randn(2, 256).to(torch.float8_e4m3fn)
    ls_fp8 = torch.rand(2, 2) + 0.1
    with torch.no_grad():
        p_bad_bc = trace_and_plan_generic_fusion(_fp8_bad_bcast_a2a, (ly_fp8, ls_fp8, 128), world_size=2)
        p_good_bc = trace_and_plan_generic_fusion(_fp8_good_bcast_a2a, (ly_fp8, ls_fp8, 128), world_size=2)
    assert not p_bad_bc.admitted, "P0-2: wrong broadcast axis in FP8 dequant must be refused"
    assert p_good_bc.admitted and p_good_bc.params.get("pattern") == "fp8_dequant_alltoall"

    # --- P0-3 & P1-5: RoPE rotate_half layout/sign & cos/sin broadcast shape ---
    def _mk_rope_fn(rot_fn: Any) -> Any:
        def _fn(q: torch.Tensor, k: torch.Tensor, cos: torch.Tensor, sin: torch.Tensor) -> tuple[torch.Tensor, torch.Tensor]:
            c = cos.unsqueeze(2) if cos.dim() == 3 else cos
            s = sin.unsqueeze(2) if sin.dim() == 3 else sin
            qe = (q * c) + (rot_fn(q) * s)
            ke = (k * c) + (rot_fn(k) * s)
            ws = dist.get_world_size()
            ql = [torch.empty_like(qe) for _ in range(ws)]
            kl = [torch.empty_like(ke) for _ in range(ws)]
            dist.all_gather(ql, qe.contiguous())
            dist.all_gather(kl, ke.contiguous())
            return torch.cat(ql, dim=1), torch.cat(kl, dim=1)
        return _fn

    q_r = torch.randn(2, 16, 4, 32)
    k_r = torch.randn(2, 16, 4, 32)
    cos_3d = torch.cos(torch.randn(2, 16, 32))
    sin_3d = torch.sin(torch.randn(2, 16, 32))

    # Inverse RoPE: [x2, -x1] -> REFUSED!
    inv_rope = _mk_rope_fn(lambda x: torch.cat((x[..., x.shape[-1] // 2 :], -x[..., : x.shape[-1] // 2]), dim=-1))
    # Unswapped RoPE: [-x1, x2] -> REFUSED!
    unswapped_rope = _mk_rope_fn(lambda x: torch.cat((-x[..., : x.shape[-1] // 2], x[..., x.shape[-1] // 2 :]), dim=-1))
    # Interleaved RoPE: 0::2 / 1::2 -> REFUSED!
    interleaved_rope = _mk_rope_fn(lambda x: torch.cat((-x[..., 1::2], x[..., 0::2]), dim=-1))
    # Valid half-split RoPE with slice & with chunk -> ADMITTED!
    valid_slice_rope = _mk_rope_fn(lambda x: torch.cat((-x[..., x.shape[-1] // 2 :], x[..., : x.shape[-1] // 2]), dim=-1))
    valid_chunk_rope = _mk_rope_fn(lambda x: torch.cat((-x.chunk(2, dim=-1)[1], x.chunk(2, dim=-1)[0]), dim=-1))

    with torch.no_grad():
        assert not trace_and_plan_generic_fusion(inv_rope, (q_r, k_r, cos_3d, sin_3d), world_size=2).admitted
        assert not trace_and_plan_generic_fusion(unswapped_rope, (q_r, k_r, cos_3d, sin_3d), world_size=2).admitted
        assert not trace_and_plan_generic_fusion(interleaved_rope, (q_r, k_r, cos_3d, sin_3d), world_size=2).admitted
        assert trace_and_plan_generic_fusion(valid_slice_rope, (q_r, k_r, cos_3d, sin_3d), world_size=2).admitted
        assert trace_and_plan_generic_fusion(valid_chunk_rope, (q_r, k_r, cos_3d, sin_3d), world_size=2).admitted
        # P1-5: (B, 1, 1, D) cos/sin when S_local > 1 MUST be refused cleanly to Path B!
        cos_b11d = torch.cos(torch.randn(2, 1, 1, 32))
        sin_b11d = torch.sin(torch.randn(2, 1, 1, 32))
        assert not trace_and_plan_generic_fusion(valid_slice_rope, (q_r, k_r, cos_b11d, sin_b11d), world_size=2).admitted
        # (1, S_local, 1, D) cos/sin IS supported by _normalize_rope_cs -> ADMITTED!
        cos_1s1d = torch.cos(torch.randn(1, 16, 1, 32))
        sin_1s1d = torch.sin(torch.randn(1, 16, 1, 32))
        assert trace_and_plan_generic_fusion(valid_slice_rope, (q_r, k_r, cos_1s1d, sin_1s1d), world_size=2).admitted

    # --- P1-1: Ulysses SDPA head-first [B, H, S, D] refused (even when S == H!) ---
    def _head_first_ul(q: torch.Tensor, k: torch.Tensor, v: torch.Tensor) -> torch.Tensor:
        ws = dist.get_world_size()
        def _a2a_hs(x: torch.Tensor) -> torch.Tensor:
            in_l = [t.contiguous() for t in torch.tensor_split(x, ws, dim=1)]
            out_l = [torch.empty_like(in_l[0]) for _ in range(ws)]
            dist.all_to_all(out_l, in_l)
            return torch.cat(out_l, dim=2).contiguous()
        def _a2a_sh(x: torch.Tensor) -> torch.Tensor:
            in_l = [t.contiguous() for t in torch.tensor_split(x, ws, dim=2)]
            out_l = [torch.empty_like(in_l[0]) for _ in range(ws)]
            dist.all_to_all(out_l, in_l)
            return torch.cat(out_l, dim=1).contiguous()
        qf, kf, vf = _a2a_hs(q), _a2a_hs(k), _a2a_hs(v)
        ao = F.scaled_dot_product_attention(qf, kf, vf)
        return _a2a_sh(ao)

    def _seq_first_ul(q: torch.Tensor, k: torch.Tensor, v: torch.Tensor) -> torch.Tensor:
        ws = dist.get_world_size()
        def _a2a_sh(x: torch.Tensor) -> torch.Tensor:
            in_l = [t.contiguous() for t in torch.tensor_split(x, ws, dim=2)]
            out_l = [torch.empty_like(in_l[0]) for _ in range(ws)]
            dist.all_to_all(out_l, in_l)
            return torch.cat(out_l, dim=1).contiguous()
        def _a2a_hs(x: torch.Tensor) -> torch.Tensor:
            in_l = [t.contiguous() for t in torch.tensor_split(x, ws, dim=1)]
            out_l = [torch.empty_like(in_l[0]) for _ in range(ws)]
            dist.all_to_all(out_l, in_l)
            return torch.cat(out_l, dim=2).contiguous()
        qf, kf, vf = _a2a_sh(q), _a2a_sh(k), _a2a_sh(v)
        ao = F.scaled_dot_product_attention(qf.transpose(1, 2), kf.transpose(1, 2), vf.transpose(1, 2)).transpose(1, 2)
        return _a2a_hs(ao)

    q_ne = torch.randn(2, 8, 16, 32)
    q_eq = torch.randn(2, 8, 8, 32)
    with torch.no_grad():
        assert not trace_and_plan_generic_fusion(_head_first_ul, (q_ne, q_ne, q_ne), world_size=2).admitted
        assert not trace_and_plan_generic_fusion(_head_first_ul, (q_eq, q_eq, q_eq), world_size=2).admitted
        assert trace_and_plan_generic_fusion(_seq_first_ul, (q_eq, q_eq, q_eq), world_size=2).admitted

    # --- P1-2: allgather_dim0_gemm & allgather_k_gemm reject inter-stage slice/reversed cat ---
    def _ag0_sliced_mm(a: torch.Tensor, b: torch.Tensor) -> torch.Tensor:
        ws = dist.get_world_size()
        full = torch.empty((ws * a.shape[0], a.shape[1]), dtype=a.dtype, device=a.device)
        dist.all_gather_into_tensor(full, a)
        return torch.mm(full[: a.shape[0]], b)

    def _ag0_reversed_mm(a: torch.Tensor, b: torch.Tensor) -> torch.Tensor:
        ws = dist.get_world_size()
        glist = [torch.empty_like(a) for _ in range(ws)]
        dist.all_gather(glist, a)
        full = torch.cat(list(reversed(glist)), dim=0)
        return torch.mm(full, b)

    def _ag1_reversed_mm(a: torch.Tensor, b: torch.Tensor) -> torch.Tensor:
        ws = dist.get_world_size()
        glist = [torch.empty_like(a) for _ in range(ws)]
        dist.all_gather(glist, a)
        full = torch.cat(list(reversed(glist)), dim=1)
        return torch.mm(full, b)

    def _ag1_at_sliced_mm(a: torch.Tensor, b: torch.Tensor) -> torch.Tensor:
        ws = dist.get_world_size()
        m_dim, k_loc = a.shape
        at = a.transpose(0, 1).contiguous()
        buf = at.new_empty((ws, k_loc, m_dim))
        dist.all_gather_into_tensor(buf, at)
        ag_t = buf.reshape(ws * k_loc, m_dim)[:, : m_dim // 2]
        return torch.matmul(b.transpose(0, 1), ag_t).transpose(0, 1)

    with torch.no_grad():
        assert not trace_and_plan_generic_fusion(_ag0_sliced_mm, (torch.randn(16, 32), torch.randn(32, 64)), world_size=2).admitted
        assert not trace_and_plan_generic_fusion(_ag0_reversed_mm, (torch.randn(16, 32), torch.randn(32, 64)), world_size=2).admitted
        assert not trace_and_plan_generic_fusion(_ag1_reversed_mm, (torch.randn(512, 256), torch.randn(512, 512)), world_size=2).admitted
        assert not trace_and_plan_generic_fusion(_ag1_at_sliced_mm, (torch.randn(512, 256), torch.randn(512, 512)), world_size=2).admitted

    # --- P1-3: Non-default ProcessGroup refused during FX tracing ---
    custom_pg = object()

    def _ag_custom_pg_closure(a: torch.Tensor, b: torch.Tensor) -> torch.Tensor:
        ws = dist.get_world_size(group=custom_pg)
        out = torch.empty((ws * a.shape[0], a.shape[1]), dtype=a.dtype, device=a.device)
        dist.all_gather_into_tensor(out, a, group=custom_pg)
        return torch.mm(out, b)

    def _ag_custom_pg_kw(a: torch.Tensor, b: torch.Tensor, group: Any = None) -> torch.Tensor:
        ws = dist.get_world_size(group=group)
        out = torch.empty((ws * a.shape[0], a.shape[1]), dtype=a.dtype, device=a.device)
        dist.all_gather_into_tensor(out, a, group=group)
        return torch.mm(out, b)

    with torch.no_grad():
        p_pg_bad = trace_and_plan_generic_fusion(_ag_custom_pg_closure, (torch.randn(16, 32), torch.randn(32, 64)), world_size=2)
        p_pg_pos = trace_and_plan_generic_fusion(_ag_custom_pg_kw, (torch.randn(16, 32), torch.randn(32, 64), custom_pg), world_size=2)
        p_pg_ok = trace_and_plan_generic_fusion(_ag_custom_pg_kw, (torch.randn(16, 32), torch.randn(32, 64)), {"group": custom_pg}, world_size=2)
    assert not p_pg_bad.admitted and p_pg_bad.refusal_reason == "non_default_process_group"
    assert not p_pg_pos.admitted and p_pg_pos.refusal_reason == "non_default_process_group"
    assert p_pg_ok.admitted

    # --- P1-4: _permanent_path_b NOT poisoned on shape/dtype refusals ---
    def _adam_f32_only(
        g: torch.Tensor, w: torch.Tensor, m: torch.Tensor, v: torch.Tensor,
        lr: float, beta1: float, beta2: float, eps: float, step: int,
    ) -> torch.Tensor:
        ws = dist.get_world_size()
        m_n = m * beta1 + g * (1.0 - beta1)
        v_n = v * beta2 + (g * g) * (1.0 - beta2)
        m_h = m_n / (1.0 - beta1 ** step)
        v_h = v_n / (1.0 - beta2 ** step)
        w_n = w - (m_h / (v_h.sqrt() + eps)) * lr
        out = torch.empty(ws * g.numel(), dtype=w_n.dtype, device=w_n.device)
        dist.all_gather_into_tensor(out, w_n)
        return out

    # Trace directly via CompiledShardedFunction with ws=1? No, test with ws=2 using plan_cache check on _fn fallback:
    # First call with float64 fails admission -> must NOT set _permanent_path_b!
    def _simple_ag_mm_dtype(a: torch.Tensor, b: torch.Tensor) -> torch.Tensor:
        if a.dtype == torch.float64:
            return torch.mm(a, b)  # no collective on float64 -> no_collectives_in_traced_graph!
        ws = dist.get_world_size()
        out = torch.empty((ws * a.shape[0], a.shape[1]), dtype=a.dtype, device=a.device)
        dist.all_gather_into_tensor(out, a)
        return torch.mm(out, b)

    c_rec = compile_sharded_function(_simple_ag_mm_dtype, world_size=2)
    with torch.no_grad():
        _ = c_rec(torch.randn(8, 16, dtype=torch.float64), torch.randn(16, 8, dtype=torch.float64))
    assert c_rec._permanent_path_b is False, "P1-4: dtype-dependent refusal must NOT latch _permanent_path_b"
    assert len(c_rec._fallback_keys) == 1

    # --- P1-6: Adam bias-correction, eps outside sqrt, no positional scalar guessing ---
    def _adam_no_bc(
        g: torch.Tensor, w: torch.Tensor, m: torch.Tensor, v: torch.Tensor,
        lr: float, beta1: float, beta2: float, eps: float, step: int,
    ) -> torch.Tensor:
        ws = dist.get_world_size()
        m_n = m * beta1 + g * (1.0 - beta1)
        v_n = v * beta2 + (g * g) * (1.0 - beta2)
        w_n = w - (m_n / (v_n.sqrt() + eps)) * lr
        out = torch.empty(ws * g.numel(), dtype=w_n.dtype, device=w_n.device)
        dist.all_gather_into_tensor(out, w_n)
        return out

    def _adam_eps_inside_sqrt(
        g: torch.Tensor, w: torch.Tensor, m: torch.Tensor, v: torch.Tensor,
        lr: float, beta1: float, beta2: float, eps: float, step: int,
    ) -> torch.Tensor:
        ws = dist.get_world_size()
        m_n = m * beta1 + g * (1.0 - beta1)
        v_n = v * beta2 + (g * g) * (1.0 - beta2)
        m_h = m_n / (1.0 - beta1 ** step)
        v_h = v_n / (1.0 - beta2 ** step)
        w_n = w - (m_h / (v_h + eps).sqrt()) * lr
        out = torch.empty(ws * g.numel(), dtype=w_n.dtype, device=w_n.device)
        dist.all_gather_into_tensor(out, w_n)
        return out

    def _adam_reordered_scalars(
        g: torch.Tensor, w: torch.Tensor, m: torch.Tensor, v: torch.Tensor,
        a: float, b: float, c: float, d: float, e: int,
    ) -> torch.Tensor:
        ws = dist.get_world_size()
        m_n = m * b + g * (1.0 - b)
        v_n = v * c + (g * g) * (1.0 - c)
        m_h = m_n / (1.0 - b ** e)
        v_h = v_n / (1.0 - c ** e)
        w_n = w - (m_h / (v_h.sqrt() + d)) * a
        out = torch.empty(ws * g.numel(), dtype=w_n.dtype, device=w_n.device)
        dist.all_gather_into_tensor(out, w_n)
        return out

    g1, w1, m1, v1 = torch.randn(64), torch.randn(64), torch.randn(64), torch.rand(64) + 1e-4
    with torch.no_grad():
        assert not trace_and_plan_generic_fusion(_adam_no_bc, (g1, w1, m1, v1, 1e-3, 0.9, 0.999, 1e-8, 3), world_size=2).admitted
        assert not trace_and_plan_generic_fusion(_adam_eps_inside_sqrt, (g1, w1, m1, v1, 1e-3, 0.9, 0.999, 1e-8, 3), world_size=2).admitted
        assert not trace_and_plan_generic_fusion(_adam_reordered_scalars, (g1, w1, m1, v1, 1e-3, 0.9, 0.999, 1e-8, 3), world_size=2).admitted
        assert trace_and_plan_generic_fusion(_adam_f32_only, (g1, w1, m1, v1, 1e-3, 0.9, 0.999, 1e-8, 3), world_size=2).admitted

    # --- P2-1 & P2-2: multigpu_core fuse-generic-ir checks ---
    if MULTIGPU_CORE.is_file():
        def _run_fgir(payload: dict[str, Any]) -> dict[str, Any]:
            proc = subprocess.run(
                [str(MULTIGPU_CORE), "fuse-generic-ir"],
                input=json.dumps(payload).encode("utf-8"),
                capture_output=True,
                check=True,
            )
            return json.loads(proc.stdout.decode("utf-8"))

        # P2-1: CollReduceScatter + AxisHomomorphic(sum) MUST NOT fuse!
        rs_hom = _run_fgir(
            {
                "world_size": 2,
                "stages": [
                    {"id": "c0", "kind": "GsCompute", "op": "mm", "axis_roles": ["AxisIndependent", {"role": "AxisHomomorphic", "reduce_op": "sum"}]},
                    {"id": "d1", "kind": "GsCollective", "op": "reduce_scatter_tensor", "fusion_dim": 1, "reduce_op": "sum"},
                ],
            }
        )
        assert all(s["kind"] != "FgsProducerPipe" for s in rs_hom["stages"]), f"P2-1: ReduceScatter+AxisHomomorphic must not fuse: {rs_hom}"

        # P2-2a: RcUnaryAct(Square) in params preserves exact region_kind (NOT RcUnaryAct(ReLU)!)
        sq_ir = _run_fgir(
            {
                "world_size": 2,
                "stages": [
                    {"id": "c0", "kind": "GsCompute", "op": "square", "axis_roles": ["AxisIndependent"], "params": {"region": "square"}},
                    {"id": "d1", "kind": "GsCollective", "op": "all_gather_into_tensor", "fusion_dim": 0, "reduce_op": "sum"},
                ],
            }
        )
        assert len(sq_ir["stages"]) == 1 and sq_ir["stages"][0]["region_kind"] == "RcUnaryAct(Square)", f"P2-2: {sq_ir}"

        # P2-2b: dual_stream_plan missing covers_all_ranks or num_syncs fails closed!
        dso_missing_cov = _run_fgir(
            {
                "world_size": 2,
                "dual_stream_plan": {
                    "num_slots": 2,
                    "num_banks": 2,
                    "chunks": [
                        {"local_slot": 0, "sym_bank": 0, "epoch_base": 0, "num_syncs": 1, "comp_stream": 10, "comm_stream": 20, "has_ready_event": True, "has_done_event": True},
                    ],
                },
                "stages": [],
            }
        )
        assert dso_missing_cov["pipeline_ok"] is False, f"P2-2: missing covers_all_ranks must fail closed: {dso_missing_cov}"

        dso_missing_syncs = _run_fgir(
            {
                "world_size": 2,
                "dual_stream_plan": {
                    "num_slots": 2,
                    "num_banks": 2,
                    "chunks": [
                        {"local_slot": 0, "sym_bank": 0, "epoch_base": 0, "covers_all_ranks": True, "comp_stream": 10, "comm_stream": 20, "has_ready_event": True, "has_done_event": True},
                    ],
                },
                "stages": [],
            }
        )
        assert dso_missing_syncs["pipeline_ok"] is False, f"P2-2: missing num_syncs must fail closed: {dso_missing_syncs}"

    # --- P2-4: Dead _all_rank_consensus_digest removed & docstring updated ---
    assert not hasattr(gf, "_all_rank_consensus_digest")
    assert "all-rank 63-bit plan hash consensus" not in (gf.__doc__ or "")
    assert "local multi-rank fake-tensor trace equivalence" in (gf.__doc__ or "")
