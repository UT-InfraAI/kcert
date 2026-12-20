"""Unit and live 2x A100 NV12 tests for KCert's multi-GPU compiler & distributed runtime.

Covers:
1. ``kcert.multigpu_intake``: AST classification, strict Path A fusion preconditions
   (positive #16 Gemm+RS, positive dim=0 AllGather+Gemm, negative #12 dim=1 refusal,
   negative #11 transposed refusal, #45 ReduceScatter+RMSNorm ``inv_w_scale``),
   and optional full-corpus dry-run via ``KCERT_PKB_REFERENCE_DIR``.
2. ``kcert.multigpu_session``: ``ShardedSession.from_pipeline`` -> ``verify_and_fuse()``
   -> ``compile()`` -> ``receipt()`` provenance accounting & Path B linkage.
3. ``kcert.distributed``: Live 2-process (1-GPU-per-process) 2x A100 NV12 tests for
   ``patch_torch_distributed()`` across ``all_reduce`` (f32/bf16/f16/N=1),
   ``all_gather_into_tensor`` (f32/bf16), ``all_to_all_single`` (variable & 0-size
   splits), ``broadcast``/``scatter``/``gather``/``reduce``, ``reduce_scatter_tensor``,
   fused #16 ``gemm_reduce_scatter_tf32``, ``ws == 1`` subgroup no-op, ``N == 0``
   empty tensor no-op, ``async_op=True``, and ``distributed.nn.functional`` autograd.
"""
from __future__ import annotations

import os
from pathlib import Path
import socket
import sys
from typing import Any

import pytest

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from kcert.distributed import (
    KCertDistributedBackend,
    default_multigpu_core_path,
    patch_torch_distributed,
)
from kcert.multigpu_intake import (
    analyze_source,
    classify_directory,
)
from kcert.multigpu_session import (
    RECEIPT_SCHEMA,
    ShardedSession,
)
from runtime.backend.multigpu_build import verify_multigpu_receipt
from runtime.launch.multigpu import load_cuda_driver, query_device_count

MULTIGPU_CORE = default_multigpu_core_path()


def _require_cuda_gpus(min_gpus: int = 2) -> None:
    try:
        cuda = load_cuda_driver()
        count = query_device_count(cuda)
    except (OSError, RuntimeError) as exc:
        pytest.skip(f"CUDA driver unavailable: {exc}")
    if count < min_gpus:
        pytest.skip(f"Need >= {min_gpus} GPUs for live multi-GPU test, found {count}")


def _find_free_port() -> int:
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as sock:
        sock.bind(("127.0.0.1", 0))
        return int(sock.getsockname()[1])


# ---------------------------------------------------------------------------
# 1. Unit tests: kcert/multigpu_intake.py
# ---------------------------------------------------------------------------


def test_intake_positive_gemm_reducescatter_fusion():
    src = """
import torch
import torch.distributed as dist

@torch.no_grad()
def solution(A_local: torch.Tensor, B_local: torch.Tensor) -> torch.Tensor:
    world_size = dist.get_world_size()
    M, _ = A_local.shape
    _, N = B_local.shape
    C_partial = torch.matmul(A_local.contiguous(), B_local.contiguous())
    C_local = torch.empty((M // world_size, N), dtype=C_partial.dtype, device=C_partial.device)
    dist.reduce_scatter_tensor(C_local, C_partial, op=dist.ReduceOp.SUM)
    return C_local
"""
    prog = analyze_source(src, name="gemm_reducescatter.py")
    assert prog.classification == "path_a_fused"
    assert len(prog.fusions) == 1
    assert prog.fusions[0].kind == "FsFusedGemmRS"
    assert prog.fusions[0].params["reduce_op"] == "SUM"
    assert prog.fusion_refusals == ()


def test_intake_negative_allgather_gemm_dim1_refusal():
    src = """
import torch
import torch.distributed as dist

@torch.no_grad()
def solution(A_local: torch.Tensor, B: torch.Tensor) -> torch.Tensor:
    world_size = dist.get_world_size()
    A_gathered = [torch.empty_like(A_local) for _ in range(world_size)]
    dist.all_gather(A_gathered, A_local)
    A_global = torch.cat(A_gathered, dim=1)
    return torch.matmul(A_global, B)
"""
    prog = analyze_source(src, name="allgather_gemm_dim1.py")
    assert prog.classification == "path_a_collective"
    assert prog.fusions == ()
    assert len(prog.fusion_refusals) == 1
    assert prog.fusion_refusals[0].candidate_kind == "FsFusedAllGatherGemm"
    assert "dim=1" in prog.fusion_refusals[0].reason


def test_intake_positive_allgather_gemm_dim0_and_transposed_refusal():
    pos_src = """
import torch
import torch.distributed as dist

def solution(A_shard: torch.Tensor, B: torch.Tensor) -> torch.Tensor:
    world_size = dist.get_world_size()
    shards = [torch.empty_like(A_shard) for _ in range(world_size)]
    dist.all_gather(shards, A_shard)
    A_full = torch.cat(shards, dim=0)
    return torch.matmul(A_full, B)
"""
    pos_prog = analyze_source(pos_src, name="allgather_gemm_dim0.py")
    assert pos_prog.classification == "path_a_fused"
    assert len(pos_prog.fusions) == 1
    assert pos_prog.fusions[0].kind == "FsFusedAllGatherGemm"
    assert pos_prog.fusions[0].params["cat_dim"] == 0

    neg_transposed = """
import torch
import torch.distributed as dist

def solution(A_local: torch.Tensor, B: torch.Tensor) -> torch.Tensor:
    world_size = dist.get_world_size()
    M, K_local = A_local.shape
    A_local_t = A_local.transpose(0, 1).contiguous()
    A_t_buf = A_local_t.new_empty((world_size, K_local, M))
    dist.all_gather_into_tensor(A_t_buf, A_local_t)
    A_global_t = A_t_buf.reshape(world_size * K_local, M)
    C_t = torch.matmul(B.transpose(0, 1), A_global_t)
    return C_t.transpose(0, 1)
"""
    neg_prog = analyze_source(neg_transposed, name="allgather_gemm_AT.py")
    assert neg_prog.fusions == ()
    assert any(r.candidate_kind == "FsFusedAllGatherGemm" for r in neg_prog.fusion_refusals)


def test_intake_reducescatter_rmsnorm_inv_w_scale_and_no_scale():
    src_scaled = """
import torch
import torch.distributed as dist

def solution(rs_input_1d: torch.Tensor, gamma: torch.Tensor, eps: float) -> torch.Tensor:
    world_size = dist.get_world_size()
    chunk = rs_input_1d.numel() // world_size
    hidden = gamma.numel()
    rows = chunk // hidden
    out_flat = torch.empty(chunk, dtype=rs_input_1d.dtype, device=rs_input_1d.device)
    dist.reduce_scatter_tensor(out_flat, rs_input_1d.contiguous(), op=dist.ReduceOp.SUM)
    out_flat.div_(world_size)
    x = out_flat.view(rows, hidden).float()
    rms = torch.rsqrt(x.pow(2).mean(dim=-1, keepdim=True).add(eps))
    return (x * rms * gamma.float()).to(dtype=rs_input_1d.dtype)
"""
    p_scaled = analyze_source(src_scaled, name="rs_rmsnorm_scaled.py")
    assert p_scaled.classification == "path_a_fused"
    assert len(p_scaled.fusions) == 1
    assert p_scaled.fusions[0].kind == "FsFusedReduceScatterRMSNorm"
    assert p_scaled.fusions[0].params["inv_w_scale"] is True

    src_unscaled = src_scaled.replace("    out_flat.div_(world_size)\n", "")
    p_unscaled = analyze_source(src_unscaled, name="rs_rmsnorm_unscaled.py")
    assert p_unscaled.classification == "path_a_fused"
    assert p_unscaled.fusions[0].kind == "FsFusedReduceScatterRMSNorm"
    assert p_unscaled.fusions[0].params["inv_w_scale"] is False


def test_intake_gemm_allreduce_rmsnorm_fusion():
    src = """
import torch
import torch.distributed as dist

def solution(A: torch.Tensor, B: torch.Tensor, gamma: torch.Tensor, eps: float) -> torch.Tensor:
    C = torch.matmul(A, B)
    dist.all_reduce(C, op=dist.ReduceOp.SUM)
    rms = torch.rsqrt(C.pow(2).mean(dim=-1, keepdim=True) + eps)
    return C * rms * gamma
"""
    prog = analyze_source(src, name="gemm_ar_rmsnorm.py")
    assert prog.classification == "path_a_fused"
    assert len(prog.fusions) == 1
    assert prog.fusions[0].kind == "FsFusedGemmAllReduceRMSNorm"


def test_intake_m6_refusals_inv_w_inplace_bmm_and_no_dup_stages():
    # 1. FsFusedGemmAllReduceRMSNorm MUST refuse inv_w_scale (div_(world_size))
    src_ar_invw = """
import torch
import torch.distributed as dist

def solution(A: torch.Tensor, B: torch.Tensor, gamma: torch.Tensor, eps: float) -> torch.Tensor:
    world_size = dist.get_world_size()
    C = torch.matmul(A, B)
    dist.all_reduce(C, op=dist.ReduceOp.SUM)
    C.div_(world_size)
    rms = torch.rsqrt(C.pow(2).mean(dim=-1, keepdim=True) + eps)
    return C * rms * gamma
"""
    p_ar_invw = analyze_source(src_ar_invw, name="gemm_ar_invw_rmsnorm.py")
    assert p_ar_invw.fusions == ()
    assert p_ar_invw.classification == "path_a_collective"
    assert any(
        r.candidate_kind == "FsFusedGemmAllReduceRMSNorm" and "inv_w_scale" in r.reason
        for r in p_ar_invw.fusion_refusals
    )

    # 2. Intervening in-place mutation C.add_(bias) between matmul and reduce_scatter MUST refuse fusion
    src_inplace = """
import torch
import torch.distributed as dist

def solution(A: torch.Tensor, B: torch.Tensor, bias: torch.Tensor) -> torch.Tensor:
    world_size = dist.get_world_size()
    C = torch.matmul(A, B)
    C.add_(bias)
    out = torch.empty((C.shape[0] // world_size, C.shape[1]), dtype=C.dtype, device=C.device)
    dist.reduce_scatter_tensor(out, C, op=dist.ReduceOp.SUM)
    return out
"""
    p_inplace = analyze_source(src_inplace, name="gemm_add_rs.py")
    assert p_inplace.fusions == ()
    assert p_inplace.classification == "path_a_collective"
    assert any(
        r.candidate_kind == "FsFusedGemmRS" and "add_" in r.reason
        for r in p_inplace.fusion_refusals
    )

    # 3. 3D torch.bmm MUST NOT match 2D FsFusedGemmRS
    src_bmm = """
import torch
import torch.distributed as dist

def solution(A: torch.Tensor, B: torch.Tensor) -> torch.Tensor:
    world_size = dist.get_world_size()
    C = torch.bmm(A, B)
    out = torch.empty((C.shape[0] // world_size, C.shape[1], C.shape[2]), dtype=C.dtype, device=C.device)
    dist.reduce_scatter_tensor(out, C, op=dist.ReduceOp.SUM)
    return out
"""
    p_bmm = analyze_source(src_bmm, name="bmm_rs.py")
    assert p_bmm.fusions == ()
    assert p_bmm.classification == "path_a_collective"

    # 4. Dynamic loop containing fusable pattern MUST classify as path_b_dynamic_collective
    #    with NO duplicate fused stage in prog.stages
    src_loop = """
import torch
import torch.distributed as dist

def solution(A: torch.Tensor, B: torch.Tensor) -> torch.Tensor:
    world_size = dist.get_world_size()
    for _ in range(2):
        C = torch.matmul(A, B)
        out = torch.empty((C.shape[0] // world_size, C.shape[1]), dtype=C.dtype, device=C.device)
        dist.reduce_scatter_tensor(out, C, op=dist.ReduceOp.SUM)
    return out
"""
    p_loop = analyze_source(src_loop, name="loop_gemm_rs.py")
    assert p_loop.classification == "path_b_dynamic_collective"
    assert all(s.kind != "fused" for s in p_loop.stages)
    assert len(p_loop.stages) == 1


def test_c5_sharded_session_from_source_fuses_pkb16_via_rocq():
    if not MULTIGPU_CORE.is_file():
        pytest.skip(f"multigpu_core not found at {MULTIGPU_CORE}")
    pkb_16_source = """
import torch
import torch.distributed as dist

@torch.no_grad()
def solution(A_local: torch.Tensor, B_local: torch.Tensor) -> torch.Tensor:
    world_size = dist.get_world_size()
    M, _ = A_local.shape
    _, N = B_local.shape
    C_partial = torch.matmul(A_local.contiguous(), B_local.contiguous())
    C_local = torch.empty((M // world_size, N), dtype=C_partial.dtype, device=C_partial.device)
    dist.reduce_scatter_tensor(C_local, C_partial, op=dist.ReduceOp.SUM)
    return C_local
"""
    sess = ShardedSession.from_source(
        pkb_16_source,
        name="16_gemm_reducescatter.py",
        target="a100@v0",
        world_size=2,
    )
    plan = sess.verify_and_fuse()
    assert plan.verified_by == "multigpu_core:compile-pipeline"
    assert len(plan.fused_stages) == 1
    assert plan.fused_stages[0].op == "FsFusedGemmRS"
    assert plan.unfused_stages == ()


def test_intake_dynamic_path_b_and_host_object_classification():
    p2p_src = """
import torch
import torch.distributed as dist

def solution(x: torch.Tensor, group=None):
    for step in range(4):
        ops = [dist.P2POp(dist.isend, x, 1, group=group)]
        reqs = dist.batch_isend_irecv(ops)
        for r in reqs:
            r.wait()
    return x
"""
    p2p = analyze_source(p2p_src, name="ring_p2p.py")
    assert p2p.classification == "path_b_dynamic_collective"
    assert p2p.uses_p2p is True
    assert "collective_in_loop" in p2p.dynamic_reasons
    assert "p2p_isend_irecv" in p2p.dynamic_reasons

    nn_src = """
import torch
import torch.distributed.nn.functional as distF

def solution(x: torch.Tensor):
    return distF.all_reduce(x)
"""
    nn_prog = analyze_source(nn_src, name="nn_func.py")
    assert nn_prog.classification == "path_b_dynamic_collective"
    assert nn_prog.uses_nn_functional is True
    assert nn_prog.uses_autograd is True

    host_obj_src = """
import torch
import torch.distributed as dist

def solution(x: torch.Tensor):
    objs = [None, None]
    dist.all_gather_object(objs, int(x.numel()))
    dist.all_reduce(x)
    return x
"""
    ho_prog = analyze_source(host_obj_src, name="host_obj.py")
    assert ho_prog.classification == "host_object_or_unsupported"
    assert len(ho_prog.host_object_calls) == 1
    assert ho_prog.host_object_calls[0].startswith("all_gather_object@L")


def test_intake_optional_pkb_corpus_zero_crashes():
    ref_dir = os.environ.get("KCERT_PKB_REFERENCE_DIR")
    if not ref_dir or not Path(ref_dir).is_dir():
        pytest.skip("Set KCERT_PKB_REFERENCE_DIR to run full PKB corpus intake dry-run")
    summary = classify_directory(ref_dir)
    assert summary["total"] == 87
    by_name = {p.name: p for p in summary["programs"]}
    assert by_name["16_gemm_reducescatter.py"].classification == "path_a_fused"
    assert by_name["16_gemm_reducescatter.py"].fusions[0].kind == "FsFusedGemmRS"
    assert by_name["45_reducescatter_fused_rmsnorm.py"].classification == "path_a_fused"
    assert by_name["45_reducescatter_fused_rmsnorm.py"].fusions[0].params["inv_w_scale"] is True
    assert by_name["12_allgather_gemm.py"].fusions == ()
    assert any(r.candidate_kind == "FsFusedAllGatherGemm" for r in by_name["12_allgather_gemm.py"].fusion_refusals)


# ---------------------------------------------------------------------------
# 2. Unit tests: kcert/multigpu_session.py (ShardedSession & Receipts)
# ---------------------------------------------------------------------------


def test_sharded_session_verify_fuse_compile_and_receipt(tmp_path: Path):
    if not MULTIGPU_CORE.is_file():
        pytest.skip(f"multigpu_core not found at {MULTIGPU_CORE}")

    # Case A: Fusable Gemm + ReduceScatter pipeline
    spec_fused = {
        "name": "tp_gemm_rs_pipeline",
        "stages": [
            {"id": "s0_mm", "kind": "compute", "op": "matmul", "params": {"M": 256, "N": 256, "K": 128, "BM": 64, "BN": 64, "blocks": 16}},
            {"id": "s1_rs", "kind": "collective", "op": "reduce_scatter_tensor", "params": {"reduce_op": "SUM"}},
        ],
    }
    sess = ShardedSession.from_pipeline(spec_fused, target="a100@v0", world_size=2, cache_dir=tmp_path / "cache")
    plan = sess.verify_and_fuse()
    assert len(plan.fused_stages) == 1
    assert plan.fused_stages[0].op == "FsFusedGemmRS"
    assert plan.unfused_stages == ()

    compiled = sess.compile(destination=tmp_path / "build_fused", disassemble=True)
    assert len(compiled) == 1
    assert compiled[0].assurance_level == "fused_certified"
    assert compiled[0].protocol_verified is True
    assert compiled[0].sass_has_sys_ops is True
    assert compiled[0].cubin_sha256 is not None and len(compiled[0].cubin_sha256) == 64

    rec = sess.receipt()
    assert rec["schema"] == RECEIPT_SCHEMA
    assert rec["overall_assurance"] == "fully_certified"
    assert len(rec["receipt_sha256"]) == 64

    # Case B: Non-fusable AllGather(cat_dim=1) + Matmul -> explicit refusal + hybrid receipt
    spec_refused = {
        "name": "refused_dim1_ag_gemm",
        "stages": [
            {"id": "s0_ag", "kind": "collective", "op": "all_gather", "params": {"cat_dim": 1, "N": 1024, "blocks": 4, "threads": 128}},
            {"id": "s1_mm", "kind": "compute", "op": "matmul", "params": {}},
        ],
    }
    sess_b = ShardedSession.from_pipeline(spec_refused, target="a100@v0", world_size=2)
    plan_b = sess_b.verify_and_fuse()
    assert plan_b.fused_stages == ()
    assert len(plan_b.fusion_refusals) == 1
    assert "cat_dim=1" in plan_b.fusion_refusals[0]["reason"]

    compiled_b = sess_b.compile(destination=tmp_path / "build_refused", disassemble=False)
    assert [c.assurance_level for c in compiled_b] == ["collective_certified", "external_compute"]
    rec_b = sess_b.receipt()
    assert rec_b["overall_assurance"] == "hybrid_certified"
    assert rec_b["assurance_counts"] == {"collective_certified": 1, "external_compute": 1}


# ---------------------------------------------------------------------------
# 3. Live 2x A100 NV12 multi-process workers for kcert/distributed.py
# ---------------------------------------------------------------------------


def _worker_all_reduce_16x(rank: int, world_size: int, port: int, cache_dir: str) -> None:
    import torch
    import torch.distributed as dist

    os.environ["MASTER_ADDR"] = "127.0.0.1"
    os.environ["MASTER_PORT"] = str(port)
    dist.init_process_group(backend="gloo", rank=rank, world_size=world_size)
    try:
        torch.cuda.set_device(rank)
        dev = torch.device(f"cuda:{rank}")
        with patch_torch_distributed(cache_dir=cache_dir) as backend:
            # 16 back-to-back FP32 all_reduce calls (zero host sync in loop!)
            n_f32 = 4096
            f32_tensors = []
            for k in range(16):
                gen = torch.Generator(device="cpu").manual_seed(1000 + 37 * k + 11 * rank)
                t = (torch.randn((n_f32,), generator=gen, dtype=torch.float32) * 2.0).to(dev)
                dist.all_reduce(t, op=dist.ReduceOp.SUM)
                f32_tensors.append(t)

            # 16 back-to-back BF16 all_reduce calls
            n_bf16 = 4096
            bf16_tensors = []
            for k in range(16):
                gen = torch.Generator(device="cpu").manual_seed(2000 + 41 * k + 13 * rank)
                t = (torch.randn((n_bf16,), generator=gen, dtype=torch.bfloat16)).to(dev)
                dist.all_reduce(t, op=dist.ReduceOp.SUM)
                bf16_tensors.append(t)

            # 16 back-to-back FP16 all_reduce calls
            n_f16 = 4096
            f16_tensors = []
            for k in range(16):
                gen = torch.Generator(device="cpu").manual_seed(3000 + 43 * k + 17 * rank)
                t = (torch.randn((n_f16,), generator=gen, dtype=torch.float16)).to(dev)
                dist.all_reduce(t, op=dist.ReduceOp.SUM)
                f16_tensors.append(t)

            # Edge cases: N = 1 scalar & N = 7 unaligned FP32
            scalar = torch.tensor([float(rank + 3)], dtype=torch.float32, device=dev)
            dist.all_reduce(scalar, op=dist.ReduceOp.SUM)

            odd = torch.arange(7, dtype=torch.float32, device=dev) + float(rank * 10)
            dist.all_reduce(odd, op=dist.ReduceOp.SUM)

            torch.cuda.synchronize(rank)

            # Verify FP32 bit-exactness across all 16 calls
            for k in range(16):
                g0 = torch.Generator(device="cpu").manual_seed(1000 + 37 * k)
                g1 = torch.Generator(device="cpu").manual_seed(1000 + 37 * k + 11)
                ref = (torch.randn((n_f32,), generator=g0) * 2.0) + (torch.randn((n_f32,), generator=g1) * 2.0)
                assert torch.equal(f32_tensors[k].cpu().view(torch.int32), ref.view(torch.int32)), (
                    f"rank {rank} f32 step {k} mismatch"
                )

            # Verify BF16 accuracy
            for k in range(16):
                g0 = torch.Generator(device="cpu").manual_seed(2000 + 41 * k)
                g1 = torch.Generator(device="cpu").manual_seed(2000 + 41 * k + 13)
                ref = (torch.randn((n_bf16,), generator=g0, dtype=torch.bfloat16).float()
                       + torch.randn((n_bf16,), generator=g1, dtype=torch.bfloat16).float())
                err = (bf16_tensors[k].cpu().float() - ref).abs().max().item()
                assert err <= 0.05, f"rank {rank} bf16 step {k} err={err}"

            # Verify FP16 accuracy
            for k in range(16):
                g0 = torch.Generator(device="cpu").manual_seed(3000 + 43 * k)
                g1 = torch.Generator(device="cpu").manual_seed(3000 + 43 * k + 17)
                ref = (torch.randn((n_f16,), generator=g0, dtype=torch.float16).float()
                       + torch.randn((n_f16,), generator=g1, dtype=torch.float16).float())
                err = (f16_tensors[k].cpu().float() - ref).abs().max().item()
                assert err <= 0.02, f"rank {rank} f16 step {k} err={err}"

            assert float(scalar.cpu().item()) == 7.0
            expected_odd = torch.arange(7, dtype=torch.float32) * 2.0 + 10.0
            assert torch.equal(odd.cpu(), expected_odd)

            stats = backend.stats()
            assert stats["nccl_fallback_calls"] == 0, f"Unexpected fallback: {stats}"
            assert stats["kcert_certified_calls"] == 50, f"Unexpected stats: {stats}"
            # M2: f16 sum reduction provenance explicitly records fp16_sum_precondition_max_abs
            f16_cks = [
                ck for ck in stats["compiled_kernels"]
                if "f16" in ck["kernel_args"] or "twoshot_allreduce_f16" in ck["kernel_args"]
            ]
            assert f16_cks, f"Expected compiled f16 kernel entry in {stats['compiled_kernels']}"
            assert all(ck.get("fp16_sum_precondition_max_abs") == backend.fp16_max_abs_sum for ck in f16_cks)
    finally:
        dist.destroy_process_group()


def test_live_2x_a100_distributed_all_reduce_16x_f32_bf16_f16(tmp_path: Path):
    _require_cuda_gpus(2)
    if not MULTIGPU_CORE.is_file():
        pytest.skip(f"multigpu_core not found at {MULTIGPU_CORE}")
    import torch.multiprocessing as mp

    port = _find_free_port()
    mp.spawn(
        _worker_all_reduce_16x,
        args=(2, port, str(tmp_path / "cache")),
        nprocs=2,
        join=True,
    )


def _worker_all_gather_16x(rank: int, world_size: int, port: int, cache_dir: str) -> None:
    import torch
    import torch.distributed as dist

    os.environ["MASTER_ADDR"] = "127.0.0.1"
    os.environ["MASTER_PORT"] = str(port)
    dist.init_process_group(backend="gloo", rank=rank, world_size=world_size)
    try:
        torch.cuda.set_device(rank)
        dev = torch.device(f"cuda:{rank}")
        with patch_torch_distributed(cache_dir=cache_dir) as backend:
            shard_n = 2048
            f32_outs = []
            for k in range(16):
                gen = torch.Generator(device="cpu").manual_seed(4000 + 29 * k + 7 * rank)
                inp = torch.randn((shard_n,), generator=gen, dtype=torch.float32).to(dev)
                out = torch.empty((world_size, shard_n), dtype=torch.float32, device=dev)
                dist.all_gather_into_tensor(out, inp)
                f32_outs.append(out)

            bf16_outs = []
            for k in range(16):
                gen = torch.Generator(device="cpu").manual_seed(5000 + 31 * k + 19 * rank)
                inp = torch.randn((shard_n,), generator=gen, dtype=torch.bfloat16).to(dev)
                out = torch.empty((world_size, shard_n), dtype=torch.bfloat16, device=dev)
                dist.all_gather_into_tensor(out, inp)
                bf16_outs.append(out)

            # List-form dist.all_gather with odd unaligned size (3 int32s = 12 bytes)
            odd_in = torch.tensor([rank * 100 + 1, rank * 100 + 2, rank * 100 + 3], dtype=torch.int32, device=dev)
            odd_list = [torch.empty_like(odd_in) for _ in range(world_size)]
            dist.all_gather(odd_list, odd_in)

            torch.cuda.synchronize(rank)

            for k in range(16):
                g0 = torch.Generator(device="cpu").manual_seed(4000 + 29 * k)
                g1 = torch.Generator(device="cpu").manual_seed(4000 + 29 * k + 7)
                ref = torch.stack([torch.randn((shard_n,), generator=g0), torch.randn((shard_n,), generator=g1)], dim=0)
                assert torch.equal(f32_outs[k].cpu().view(torch.int32), ref.view(torch.int32))

            for k in range(16):
                g0 = torch.Generator(device="cpu").manual_seed(5000 + 31 * k)
                g1 = torch.Generator(device="cpu").manual_seed(5000 + 31 * k + 19)
                ref = torch.stack([
                    torch.randn((shard_n,), generator=g0, dtype=torch.bfloat16),
                    torch.randn((shard_n,), generator=g1, dtype=torch.bfloat16),
                ], dim=0)
                assert torch.equal(bf16_outs[k].cpu().view(torch.int16), ref.view(torch.int16))

            assert odd_list[0].cpu().tolist() == [1, 2, 3]
            assert odd_list[1].cpu().tolist() == [101, 102, 103]

            stats = backend.stats()
            assert stats["nccl_fallback_calls"] == 0, f"Unexpected fallback: {stats}"
            assert stats["kcert_certified_calls"] == 33, f"Unexpected stats: {stats}"
    finally:
        dist.destroy_process_group()


def test_live_2x_a100_distributed_all_gather_16x_f32_bf16(tmp_path: Path):
    _require_cuda_gpus(2)
    if not MULTIGPU_CORE.is_file():
        pytest.skip(f"multigpu_core not found at {MULTIGPU_CORE}")
    import torch.multiprocessing as mp

    port = _find_free_port()
    mp.spawn(
        _worker_all_gather_16x,
        args=(2, port, str(tmp_path / "cache")),
        nprocs=2,
        join=True,
    )


def _worker_alltoall_and_collectives(rank: int, world_size: int, port: int, cache_dir: str) -> None:
    import torch
    import torch.distributed as dist

    os.environ["MASTER_ADDR"] = "127.0.0.1"
    os.environ["MASTER_PORT"] = str(port)
    dist.init_process_group(backend="gloo", rank=rank, world_size=world_size)
    try:
        torch.cuda.set_device(rank)
        dev = torch.device(f"cuda:{rank}")
        with patch_torch_distributed(cache_dir=cache_dir) as backend:
            # 1. Variable split_sizes including a 0-size split (16B-aligned rows: hidden=8 f32 = 32B)
            # Rank 0 sends [3 rows to r0, 0 rows to r1]; Rank 1 sends [1 row to r0, 2 rows to r1]
            # So Rank 0 receives [3 from r0, 1 from r1] (4 rows); Rank 1 receives [0 from r0, 2 from r1] (2 rows)
            hidden = 8
            if rank == 0:
                in_splits = [3, 0]
                out_splits = [3, 1]
                inp = torch.arange(3 * hidden, dtype=torch.float32, device=dev).view(3, hidden) + 10.0
                out = torch.empty((4, hidden), dtype=torch.float32, device=dev)
            else:
                in_splits = [1, 2]
                out_splits = [0, 2]
                inp = torch.arange(3 * hidden, dtype=torch.float32, device=dev).view(3, hidden) + 200.0
                out = torch.empty((2, hidden), dtype=torch.float32, device=dev)

            dist.all_to_all_single(out, inp, output_split_sizes=out_splits, input_split_sizes=in_splits)

            # 2. Unaligned variable split_sizes (1 f32 = 4B per row, with a 0-size split)
            if rank == 0:
                u_in = torch.tensor([1.0, 2.0, 3.0], dtype=torch.float32, device=dev)
                u_out = torch.empty((2,), dtype=torch.float32, device=dev)
                dist.all_to_all_single(u_out, u_in, output_split_sizes=[2, 0], input_split_sizes=[2, 1])
            else:
                u_in = torch.tensor([99.0], dtype=torch.float32, device=dev)
                u_out = torch.empty((2,), dtype=torch.float32, device=dev)
                dist.all_to_all_single(u_out, u_in, output_split_sizes=[1, 1], input_split_sizes=[0, 1])

            # 3. Broadcast from src=1
            bcast_t = torch.full((64,), 77.5 if rank == 1 else -1.0, dtype=torch.float32, device=dev)
            dist.broadcast(bcast_t, src=1)

            # 4. Scatter from src=0
            sc_out = torch.empty((32,), dtype=torch.float32, device=dev)
            sc_list = (
                [torch.full((32,), 11.0, device=dev), torch.full((32,), 22.0, device=dev)]
                if rank == 0
                else None
            )
            dist.scatter(sc_out, scatter_list=sc_list, src=0)

            # 5. Gather to dst=1
            g_in = torch.full((32,), float(rank + 5), dtype=torch.float32, device=dev)
            g_list = [torch.empty((32,), dtype=torch.float32, device=dev) for _ in range(world_size)] if rank == 1 else None
            dist.gather(g_in, gather_list=g_list, dst=1)

            # 6. Reduce to dst=0
            red_t = torch.full((64,), float(rank + 2), dtype=torch.float32, device=dev)
            dist.reduce(red_t, dst=0, op=dist.ReduceOp.SUM)

            torch.cuda.synchronize(rank)

            # Check variable all_to_all_single (aligned + 0 split)
            if rank == 0:
                exp_r0 = torch.cat([
                    torch.arange(3 * hidden, dtype=torch.float32).view(3, hidden) + 10.0,
                    torch.arange(1 * hidden, dtype=torch.float32).view(1, hidden) + 200.0,
                ], dim=0)
                assert torch.equal(out.cpu(), exp_r0)
                assert u_out.cpu().tolist() == [1.0, 2.0]
            else:
                exp_r1 = torch.arange(1 * hidden, 3 * hidden, dtype=torch.float32).view(2, hidden) + 200.0
                assert torch.equal(out.cpu(), exp_r1)
                assert u_out.cpu().tolist() == [3.0, 99.0]

            assert torch.all(bcast_t.cpu() == 77.5).item()
            assert torch.all(sc_out.cpu() == (11.0 if rank == 0 else 22.0)).item()
            if rank == 1:
                assert torch.all(g_list[0].cpu() == 5.0).item()
                assert torch.all(g_list[1].cpu() == 6.0).item()
            if rank == 0:
                assert torch.all(red_t.cpu() == 5.0).item()

            stats = backend.stats()
            assert stats["nccl_fallback_calls"] == 0, f"Unexpected fallback: {stats}"
            assert stats["kcert_certified_calls"] == 6, f"Unexpected stats: {stats}"
    finally:
        dist.destroy_process_group()


def test_live_2x_a100_distributed_all_to_all_single_variable_splits(tmp_path: Path):
    _require_cuda_gpus(2)
    if not MULTIGPU_CORE.is_file():
        pytest.skip(f"multigpu_core not found at {MULTIGPU_CORE}")
    import torch.multiprocessing as mp

    port = _find_free_port()
    mp.spawn(
        _worker_alltoall_and_collectives,
        args=(2, port, str(tmp_path / "cache")),
        nprocs=2,
        join=True,
    )


def _worker_reduce_scatter_and_fused_16(rank: int, world_size: int, port: int, cache_dir: str) -> None:
    import torch
    import torch.distributed as dist

    os.environ["MASTER_ADDR"] = "127.0.0.1"
    os.environ["MASTER_PORT"] = str(port)
    dist.init_process_group(backend="gloo", rank=rank, world_size=world_size)
    try:
        torch.cuda.set_device(rank)
        dev = torch.device(f"cuda:{rank}")

        spec = {
            "name": "16_gemm_reducescatter_live",
            "stages": [
                {"id": "mm", "kind": "compute", "op": "matmul", "params": {"M": 256, "N": 256, "K": 128}},
                {"id": "rs", "kind": "collective", "op": "reduce_scatter_tensor", "params": {"reduce_op": "SUM"}},
            ],
        }
        sess = ShardedSession.from_pipeline(spec, target="a100@v0", world_size=world_size, cache_dir=cache_dir)
        plan = sess.verify_and_fuse()
        assert plan.fused_stages[0].op == "FsFusedGemmRS"

        try:
            with sess.patch_torch_distributed() as backend:
                # 1. Dynamic dist.reduce_scatter_tensor (f32 + bf16)
                gen = torch.Generator(device="cpu").manual_seed(6000 + 17 * rank)
                rs_in_f32 = torch.randn((256, 32), generator=gen, dtype=torch.float32).to(dev)
                rs_out_f32 = torch.empty((128, 32), dtype=torch.float32, device=dev)
                dist.reduce_scatter_tensor(rs_out_f32, rs_in_f32, op=dist.ReduceOp.SUM)

                rs_in_bf16 = rs_in_f32.to(torch.bfloat16)
                rs_out_bf16 = torch.empty((128, 32), dtype=torch.bfloat16, device=dev)
                dist.reduce_scatter_tensor(rs_out_bf16, rs_in_bf16, op=dist.ReduceOp.SUM)

                # 2. Fused #16 GEMM + ReduceScatter (TF32)
                m, n, k = 256, 256, 128
                ga = torch.Generator(device="cpu").manual_seed(7000 + 13 * rank)
                gb = torch.Generator(device="cpu").manual_seed(7500 + 19 * rank)
                a_local = (torch.randn((m, k), generator=ga, dtype=torch.float32) * 0.25).to(dev)
                b_local = (torch.randn((k, n), generator=gb, dtype=torch.float32) * 0.25).to(dev)
                fused_out = backend.gemm_reduce_scatter_tf32(a_local, b_local, bm=64, bn=64, blocks=16)

                torch.cuda.synchronize(rank)

                # Verify reduce_scatter_tensor f32 bit-exact
                g0 = torch.Generator(device="cpu").manual_seed(6000)
                g1 = torch.Generator(device="cpu").manual_seed(6017)
                rs_sum = torch.randn((256, 32), generator=g0) + torch.randn((256, 32), generator=g1)
                expected_rs = rs_sum[rank * 128 : (rank + 1) * 128]
                assert torch.equal(rs_out_f32.cpu().view(torch.int32), expected_rs.view(torch.int32))
                assert (rs_out_bf16.cpu().float() - expected_rs).abs().max().item() <= 0.05

                # Verify fused #16 GEMM + RS against FP64 reference
                a0 = torch.randn((m, k), generator=torch.Generator(device="cpu").manual_seed(7000)) * 0.25
                a1 = torch.randn((m, k), generator=torch.Generator(device="cpu").manual_seed(7013)) * 0.25
                b0 = torch.randn((k, n), generator=torch.Generator(device="cpu").manual_seed(7500)) * 0.25
                b1 = torch.randn((k, n), generator=torch.Generator(device="cpu").manual_seed(7519)) * 0.25
                ref_full = a0.double() @ b0.double() + a1.double() @ b1.double()
                ref_shard = ref_full[rank * (m // 2) : (rank + 1) * (m // 2)].float()
                max_err = (fused_out.cpu() - ref_shard).abs().max().item()
                assert max_err < 1e-2, f"rank {rank} fused GEMM+RS max_err={max_err}"

                rec = sess.receipt()
                rt = rec["runtime_stats"]
                assert rt is not None
                assert rt["nccl_fallback_calls"] == 0
                assert rt["kcert_certified_calls"] == 2
                assert rt["kcert_fused_calls"] == 1
        finally:
            sess.close(barrier=True)
    finally:
        dist.destroy_process_group()


def test_live_2x_a100_distributed_reduce_scatter_and_fused_gemm_rs_16(tmp_path: Path):
    _require_cuda_gpus(2)
    if not MULTIGPU_CORE.is_file():
        pytest.skip(f"multigpu_core not found at {MULTIGPU_CORE}")
    import torch.multiprocessing as mp

    port = _find_free_port()
    mp.spawn(
        _worker_reduce_scatter_and_fused_16,
        args=(2, port, str(tmp_path / "cache")),
        nprocs=2,
        join=True,
    )


def _worker_edge_cases_ws1_empty_async_autograd(
    rank: int, world_size: int, port: int, cache_dir: str
) -> None:
    import torch
    import torch.distributed as dist
    import torch.distributed.nn.functional as distF

    os.environ["MASTER_ADDR"] = "127.0.0.1"
    os.environ["MASTER_PORT"] = str(port)
    dist.init_process_group(backend="gloo", rank=rank, world_size=world_size)
    try:
        torch.cuda.set_device(rank)
        dev = torch.device(f"cuda:{rank}")

        # Create ws == 1 singleton subgroups (both ranks must call new_group in order!)
        sg0 = dist.new_group(ranks=[0])
        sg1 = dist.new_group(ranks=[1])
        my_sg = sg0 if rank == 0 else sg1

        with patch_torch_distributed(cache_dir=cache_dir) as backend:
            # 1. ws == 1 subgroup no-op (all_reduce + all_gather_into_tensor)
            t_sg = torch.tensor([1.0, 2.0, 3.0, 4.0], dtype=torch.float32, device=dev) * (rank + 1)
            dist.all_reduce(t_sg, group=my_sg)
            ag_out_sg = torch.empty_like(t_sg)
            dist.all_gather_into_tensor(ag_out_sg, t_sg, group=my_sg)
            assert id(my_sg) not in backend._pools  # zero IPC pool allocated for ws=1!

            # 2. N == 0 empty tensor no-op
            empty_t = torch.empty((0,), dtype=torch.float32, device=dev)
            dist.all_reduce(empty_t)
            dist.all_gather_into_tensor(empty_t, empty_t)

            # 3. async_op=True returns _KCertWork with .wait() / .is_completed() / .synchronize()
            async_t = torch.full((256,), float(rank + 1), dtype=torch.float32, device=dev)
            work = dist.all_reduce(async_t, op=dist.ReduceOp.SUM, async_op=True)
            assert work is not None
            assert work.wait() is True
            work.synchronize()
            assert work.is_completed() is True

            # 4. torch.distributed.nn.functional.all_reduce preserves autograd forward & backward
            x = torch.full((64,), float(rank + 2), dtype=torch.float32, device=dev, requires_grad=True)
            y = distF.all_reduce(x)
            loss = (y * float(rank + 1)).sum()
            loss.backward()

            torch.cuda.synchronize(rank)

            assert torch.all(t_sg.cpu() == torch.tensor([1.0, 2.0, 3.0, 4.0]) * (rank + 1)).item()
            assert torch.equal(ag_out_sg.cpu(), t_sg.cpu())
            assert torch.all(async_t.cpu() == 3.0).item()
            assert torch.all(y.detach().cpu() == 5.0).item()
            # Backward grad: d(loss)/dy_r = (rank+1), all_reduced across ranks -> 1 + 2 = 3.0!
            assert x.grad is not None
            assert torch.all(x.grad.cpu() == 3.0).item()

            stats = backend.stats()
            assert stats["nccl_fallback_calls"] == 0, f"Unexpected fallback: {stats}"
            assert stats["local_noop_calls"] == 4, f"Unexpected noops: {stats}"
            # 1 async all_reduce + 1 distF forward all_reduce + 1 distF backward all_reduce = 3
            assert stats["kcert_certified_calls"] == 3, f"Unexpected certified: {stats}"
    finally:
        dist.destroy_process_group()


def test_live_2x_a100_distributed_edge_cases_ws1_empty_async_autograd(tmp_path: Path):
    _require_cuda_gpus(2)
    if not MULTIGPU_CORE.is_file():
        pytest.skip(f"multigpu_core not found at {MULTIGPU_CORE}")
    import torch.multiprocessing as mp

    port = _find_free_port()
    mp.spawn(
        _worker_edge_cases_ws1_empty_async_autograd,
        args=(2, port, str(tmp_path / "cache")),
        nprocs=2,
        join=True,
    )


def _worker_phase7_regressions_c1_c2_m4_m5(
    rank: int, world_size: int, port: int, cache_dir: str
) -> None:
    import json
    import torch
    import torch.distributed as dist
    import torch.distributed.nn.functional as distF

    os.environ["MASTER_ADDR"] = "127.0.0.1"
    os.environ["MASTER_PORT"] = str(port)
    dist.init_process_group(backend="gloo", rank=rank, world_size=world_size)
    try:
        torch.cuda.set_device(rank)
        dev = torch.device(f"cuda:{rank}")
        with patch_torch_distributed(cache_dir=cache_dir) as backend:
            # --- C1a: batch_isend_irecv with 2 ops per peer (bidirectional) ---
            peer = 1 - rank
            s_a = torch.arange(16, dtype=torch.float32, device=dev) + float(rank * 100)
            s_b = torch.arange(24, dtype=torch.float32, device=dev) + float(rank * 100 + 50)
            r_a = torch.empty(16, dtype=torch.float32, device=dev)
            r_b = torch.empty(24, dtype=torch.float32, device=dev)
            reqs = dist.batch_isend_irecv([
                dist.P2POp(dist.isend, s_a, peer),
                dist.P2POp(dist.isend, s_b, peer),
                dist.P2POp(dist.irecv, r_a, peer),
                dist.P2POp(dist.irecv, r_b, peer),
            ])
            for req in reqs:
                req.wait()

            # --- C1b: batch_isend_irecv asymmetric send/recv (rank 0 -> rank 1 only) ---
            asym_buf = torch.arange(128, dtype=torch.float32, device=dev) * 2.0 + 7.0
            if rank == 0:
                reqs_asym = dist.batch_isend_irecv([dist.P2POp(dist.isend, asym_buf, 1)])
            else:
                asym_recv = torch.empty(128, dtype=torch.float32, device=dev)
                reqs_asym = dist.batch_isend_irecv([dist.P2POp(dist.irecv, asym_recv, 0)])
            for req in reqs_asym:
                req.wait()

            # --- C1c: batch_isend_irecv self-send + peer-send (rank 0 sends to 0 AND 1; rank 1 only recvs from 0) ---
            if rank == 0:
                self_s = torch.tensor([11.0, 22.0, 33.0, 44.0], dtype=torch.float32, device=dev)
                self_r = torch.empty(4, dtype=torch.float32, device=dev)
                peer_s = torch.tensor([55.0, 66.0, 77.0, 88.0], dtype=torch.float32, device=dev)
                reqs_self = dist.batch_isend_irecv([
                    dist.P2POp(dist.isend, self_s, 0),
                    dist.P2POp(dist.irecv, self_r, 0),
                    dist.P2POp(dist.isend, peer_s, 1),
                ])
            else:
                peer_r = torch.empty(4, dtype=torch.float32, device=dev)
                reqs_self = dist.batch_isend_irecv([
                    dist.P2POp(dist.irecv, peer_r, 0),
                ])
            for req in reqs_self:
                req.wait()

            # --- C2: Misaligned user slice buf[1:] (data_ptr() % 16 == 4) ---
            raw_bcast = torch.arange(65, dtype=torch.float32, device=dev) + float(rank * 500)
            slice_bcast = raw_bcast[1:]
            assert int(slice_bcast.data_ptr()) % 16 == 4
            dist.broadcast(slice_bcast, src=0)

            raw_ag = torch.arange(33, dtype=torch.float32, device=dev) + float(rank * 200)
            slice_ag = raw_ag[1:]
            assert int(slice_ag.data_ptr()) % 16 == 4
            ag_out = torch.empty((world_size, 32), dtype=torch.float32, device=dev)
            dist.all_gather_into_tensor(ag_out, slice_ag)

            raw_a2a = torch.arange(33, dtype=torch.float32, device=dev) + float(rank * 300)
            slice_a2a = raw_a2a[1:]
            assert int(slice_a2a.data_ptr()) % 16 == 4
            a2a_out = torch.empty((32,), dtype=torch.float32, device=dev)
            dist.all_to_all_single(a2a_out, slice_a2a)

            # --- M5: dist.nn.functional.all_gather returns list & handles None in grad_outputs ---
            x_ag = torch.full((16,), float(rank + 1), dtype=torch.float32, device=dev, requires_grad=True)
            gathered = distF.all_gather(x_ag)
            assert isinstance(gathered, list), f"Expected list, got {type(gathered)}"
            assert len(gathered) == world_size
            # Only consume gathered[0] so grad_outputs[1] is None during backward!
            loss_ag = (gathered[0] * 3.0).sum()
            loss_ag.backward()

            torch.cuda.synchronize(rank)

            # Verify C1a
            exp_a = torch.arange(16, dtype=torch.float32) + float(peer * 100)
            exp_b = torch.arange(24, dtype=torch.float32) + float(peer * 100 + 50)
            assert torch.equal(r_a.cpu(), exp_a)
            assert torch.equal(r_b.cpu(), exp_b)
            # Verify C1b
            if rank == 1:
                assert torch.equal(asym_recv.cpu(), torch.arange(128, dtype=torch.float32) * 2.0 + 7.0)
            # Verify C1c
            if rank == 0:
                assert self_r.cpu().tolist() == [11.0, 22.0, 33.0, 44.0]
            else:
                assert peer_r.cpu().tolist() == [55.0, 66.0, 77.0, 88.0]

            # Verify C2
            exp_bcast = torch.arange(1, 65, dtype=torch.float32)
            assert torch.equal(slice_bcast.cpu(), exp_bcast)
            exp_ag = torch.stack([
                torch.arange(1, 33, dtype=torch.float32),
                torch.arange(1, 33, dtype=torch.float32) + 200.0,
            ], dim=0)
            assert torch.equal(ag_out.cpu(), exp_ag)
            if rank == 0:
                exp_a2a = torch.cat([
                    torch.arange(1, 17, dtype=torch.float32),
                    torch.arange(1, 17, dtype=torch.float32) + 300.0,
                ], dim=0)
            else:
                exp_a2a = torch.cat([
                    torch.arange(17, 33, dtype=torch.float32),
                    torch.arange(17, 33, dtype=torch.float32) + 300.0,
                ], dim=0)
            assert torch.equal(a2a_out.cpu(), exp_a2a)

            # Verify M5
            assert x_ag.grad is not None
            expected_grad = 6.0 if rank == 0 else 0.0
            assert torch.all(x_ag.grad.cpu() == expected_grad).item(), (
                f"rank {rank} expected grad {expected_grad}, got {x_ag.grad.cpu()}"
            )

            stats = backend.stats()
            assert stats["nccl_fallback_calls"] == 0, f"Unexpected fallback: {stats}"
            assert stats["kcert_certified_calls"] >= 8, f"Unexpected certified count: {stats}"

            # --- M4: Verify every cached build.json passes verify_multigpu_receipt ---
            if rank == 0:
                build_files = sorted(Path(cache_dir).rglob("build.json"))
                assert len(build_files) >= 4, f"Expected >= 4 cached build.json files, found {len(build_files)}"
                for bp in build_files:
                    verify_multigpu_receipt(bp)
                    meta_p = bp.parent / "cache_meta.json"
                    assert meta_p.is_file(), f"Missing cache_meta.json next to {bp}"
                    meta = json.loads(meta_p.read_text(encoding="utf-8"))
                    assert meta.get("sync_verified") is True
    finally:
        dist.destroy_process_group()


def test_live_2x_a100_phase7_regressions_c1_c2_m4_m5(tmp_path: Path):
    _require_cuda_gpus(2)
    if not MULTIGPU_CORE.is_file():
        pytest.skip(f"multigpu_core not found at {MULTIGPU_CORE}")
    import torch.multiprocessing as mp

    port = _find_free_port()
    mp.spawn(
        _worker_phase7_regressions_c1_c2_m4_m5,
        args=(2, port, str(tmp_path / "cache")),
        nprocs=2,
        join=True,
    )


def _worker_varlen_a2a_and_vectorized_reduce(
    rank: int, world_size: int, port: int, cache_dir: str
) -> None:
    import torch
    import torch.distributed as dist

    os.environ["MASTER_ADDR"] = "127.0.0.1"
    os.environ["MASTER_PORT"] = str(port)
    dist.init_process_group(backend="gloo", rank=rank, world_size=world_size)
    try:
        torch.cuda.set_device(rank)
        dev = torch.device(f"cuda:{rank}")
        with patch_torch_distributed(cache_dir=cache_dir) as backend:
            assert "alltoall_varlen_bytes" in backend.capabilities
            assert backend._use_fastlaunch is True

            # ----------------------------------------------------------
            # 1. alltoall_varlen_bytes: 16 back-to-back variable-split calls
            #    covering zero-size splits, misaligned splits, and unaligned buf[1:]
            # ----------------------------------------------------------
            # Each entry: (r0_in_splits, r1_in_splits, dtype, unaligned_slice)
            varlen_cases: list[tuple[list[int], list[int], Any, bool]] = [
                ([3, 5], [7, 2], torch.uint8, False),          # misaligned odd bytes
                ([0, 11], [13, 0], torch.uint8, False),        # zero-size splits
                ([0, 0], [0, 9], torch.uint8, False),          # rank 0 completely empty
                ([17, 3], [5, 19], torch.bfloat16, False),     # odd bf16 counts
                ([64, 32], [16, 48], torch.float32, True),     # unaligned user ptr buf[1:]
                ([7, 0], [3, 11], torch.float32, True),        # unaligned ptr + zero split
                ([1, 2], [3, 4], torch.uint8, True),           # 1-byte unaligned ptr
                ([128, 256], [64, 512], torch.bfloat16, False),
            ]
            # Repeat to 16 back-to-back calls (no host sync inside loop!)
            all_16_cases = varlen_cases * 2
            varlen_outputs: list[tuple[Any, Any]] = []
            for k, (s0, s1, dt, use_unaligned) in enumerate(all_16_cases):
                in_sp = s0 if rank == 0 else s1
                out_sp = [s0[rank], s1[rank]]
                n_in = sum(in_sp)
                n_out = sum(out_sp)

                # Deterministic rank-tagged input pattern
                base_vals = (torch.arange(n_in, dtype=torch.int64) + 1 + 100 * rank + 1000 * k)
                if dt == torch.uint8:
                    in_data = (base_vals % 251).to(torch.uint8).to(dev)
                elif dt == torch.bfloat16:
                    in_data = ((base_vals % 97).to(torch.float32) * 0.25).to(torch.bfloat16).to(dev)
                else:
                    in_data = ((base_vals % 199).to(torch.float32) * 0.5).to(dev)

                if use_unaligned and n_in > 0:
                    raw_in = torch.empty((n_in + 1,), dtype=dt, device=dev)
                    raw_in[1:].copy_(in_data)
                    inp = raw_in[1:]
                    assert int(inp.data_ptr()) % 16 != 0
                else:
                    inp = in_data

                if use_unaligned and n_out > 0:
                    raw_out = torch.empty((n_out + 1,), dtype=dt, device=dev)
                    out = raw_out[1:]
                    assert int(out.data_ptr()) % 16 != 0
                else:
                    out = torch.empty((n_out,), dtype=dt, device=dev)

                dist.all_to_all_single(out, inp, output_split_sizes=out_sp, input_split_sizes=in_sp)

                # Build CPU reference
                b0 = torch.arange(sum(s0), dtype=torch.int64) + 1 + 1000 * k
                b1 = torch.arange(sum(s1), dtype=torch.int64) + 1 + 100 + 1000 * k
                if dt == torch.uint8:
                    r0_full = (b0 % 251).to(torch.uint8)
                    r1_full = (b1 % 251).to(torch.uint8)
                elif dt == torch.bfloat16:
                    r0_full = ((b0 % 97).to(torch.float32) * 0.25).to(torch.bfloat16)
                    r1_full = ((b1 % 97).to(torch.float32) * 0.25).to(torch.bfloat16)
                else:
                    r0_full = (b0 % 199).to(torch.float32) * 0.5
                    r1_full = (b1 % 199).to(torch.float32) * 0.5
                p0 = r0_full[: s0[0]] if rank == 0 else r0_full[s0[0] :]
                p1 = r1_full[: s1[0]] if rank == 0 else r1_full[s1[0] :]
                expected = torch.cat([p0, p1], dim=0)
                varlen_outputs.append((out, expected))

            # Also test list-form dist.all_to_all (hits single-shot varlen path)
            a2a_in_list = [
                torch.full((12 + 4 * rank,), float(10 * rank + p + 1), dtype=torch.bfloat16, device=dev)
                for p in range(world_size)
            ]
            a2a_out_list = [
                torch.empty((12 + 4 * p,), dtype=torch.bfloat16, device=dev)
                for p in range(world_size)
            ]
            dist.all_to_all(a2a_out_list, a2a_in_list)

            # ----------------------------------------------------------
            # 2. Vectorized reducescatter_typed (f32 & bf16, aligned 1048576 + unaligned 7)
            # ----------------------------------------------------------
            n_big = 1048576
            shard_big = n_big // world_size

            g_rs_f32 = torch.Generator(device="cpu").manual_seed(8100 + 31 * rank)
            rs_in_f32 = torch.randn((n_big,), generator=g_rs_f32, dtype=torch.float32).to(dev)
            rs_out_f32 = torch.empty((shard_big,), dtype=torch.float32, device=dev)
            dist.reduce_scatter_tensor(rs_out_f32, rs_in_f32, op=dist.ReduceOp.SUM)

            g_rs_bf16 = torch.Generator(device="cpu").manual_seed(8200 + 37 * rank)
            rs_in_bf16 = torch.randn((n_big,), generator=g_rs_bf16, dtype=torch.bfloat16).to(dev)
            rs_out_bf16 = torch.empty((shard_big,), dtype=torch.bfloat16, device=dev)
            dist.reduce_scatter_tensor(rs_out_bf16, rs_in_bf16, op=dist.ReduceOp.SUM)

            # Unaligned shard size 7 (total 14) + unaligned user pointers buf[1:]
            rs_in_7_f32 = (torch.arange(14, dtype=torch.float32, device=dev) + float(rank * 100))
            rs_out_7_f32 = torch.empty((7,), dtype=torch.float32, device=dev)
            dist.reduce_scatter_tensor(rs_out_7_f32, rs_in_7_f32, op=dist.ReduceOp.SUM)

            rs_in_7_bf16 = rs_in_7_f32.to(torch.bfloat16)
            rs_out_7_bf16 = torch.empty((7,), dtype=torch.bfloat16, device=dev)
            dist.reduce_scatter_tensor(rs_out_7_bf16, rs_in_7_bf16, op=dist.ReduceOp.SUM)

            raw_rs_u = torch.arange(17, dtype=torch.float32, device=dev) + float(rank * 50)
            raw_rs_o = torch.empty((9,), dtype=torch.float32, device=dev)
            dist.reduce_scatter_tensor(raw_rs_o[1:], raw_rs_u[1:], op=dist.ReduceOp.SUM)

            # ----------------------------------------------------------
            # 3. Vectorized reduce_typed (f32 & bf16, aligned 1048576 + unaligned 7, in-place)
            # ----------------------------------------------------------
            g_rd_f32 = torch.Generator(device="cpu").manual_seed(8300 + 41 * rank)
            rd_f32_init = torch.randn((n_big,), generator=g_rd_f32, dtype=torch.float32)
            rd_f32 = rd_f32_init.to(dev)
            dist.reduce(rd_f32, dst=0, op=dist.ReduceOp.SUM)

            g_rd_bf16 = torch.Generator(device="cpu").manual_seed(8400 + 43 * rank)
            rd_bf16_init = torch.randn((n_big,), generator=g_rd_bf16, dtype=torch.bfloat16)
            rd_bf16 = rd_bf16_init.to(dev)
            dist.reduce(rd_bf16, dst=1, op=dist.ReduceOp.SUM)

            rd_7_f32 = torch.arange(7, dtype=torch.float32, device=dev) + float(rank * 20)
            dist.reduce(rd_7_f32, dst=0, op=dist.ReduceOp.SUM)

            rd_7_bf16 = (torch.arange(7, dtype=torch.float32, device=dev) + float(rank * 20)).to(torch.bfloat16)
            dist.reduce(rd_7_bf16, dst=1, op=dist.ReduceOp.SUM)

            raw_rd_u = torch.arange(17, dtype=torch.float32, device=dev) + float(rank * 30)
            dist.reduce(raw_rd_u[1:], dst=0, op=dist.ReduceOp.SUM)

            torch.cuda.synchronize(rank)

            # Verify all 16 varlen all_to_all_single calls
            for idx, (out_gpu, exp_cpu) in enumerate(varlen_outputs):
                assert torch.equal(out_gpu.cpu(), exp_cpu), (
                    f"rank {rank} varlen step {idx} mismatch: got {out_gpu.cpu()[:8]}, expected {exp_cpu[:8]}"
                )

            # Verify list-form all_to_all
            for p in range(world_size):
                exp_val = float(10 * p + rank + 1)
                assert torch.all(a2a_out_list[p].cpu() == exp_val).item()

            # Verify reducescatter_typed aligned 1048576 (f32 bit-exact, bf16 tol)
            rs_ref_f32 = (
                torch.randn((n_big,), generator=torch.Generator(device="cpu").manual_seed(8100))
                + torch.randn((n_big,), generator=torch.Generator(device="cpu").manual_seed(8131))
            )[rank * shard_big : (rank + 1) * shard_big]
            assert torch.equal(rs_out_f32.cpu().view(torch.int32), rs_ref_f32.view(torch.int32))

            rs_ref_bf16 = (
                torch.randn((n_big,), generator=torch.Generator(device="cpu").manual_seed(8200), dtype=torch.bfloat16).float()
                + torch.randn((n_big,), generator=torch.Generator(device="cpu").manual_seed(8237), dtype=torch.bfloat16).float()
            )[rank * shard_big : (rank + 1) * shard_big]
            assert (rs_out_bf16.cpu().float() - rs_ref_bf16).abs().max().item() <= 0.05

            # Verify reducescatter_typed unaligned N=14 (shard=7) & unaligned ptr
            exp_rs_7 = (torch.arange(14, dtype=torch.float32) * 2.0 + 100.0)[rank * 7 : (rank + 1) * 7]
            assert torch.equal(rs_out_7_f32.cpu(), exp_rs_7)
            assert (rs_out_7_bf16.cpu().float() - exp_rs_7).abs().max().item() <= 1.0
            exp_rs_u = (torch.arange(1, 17, dtype=torch.float32) * 2.0 + 50.0)[rank * 8 : (rank + 1) * 8]
            assert torch.equal(raw_rs_o[1:].cpu(), exp_rs_u)

            # Verify reduce_typed aligned 1048576 (root gets sum; non-root untouched!)
            rd_ref_f32 = (
                torch.randn((n_big,), generator=torch.Generator(device="cpu").manual_seed(8300))
                + torch.randn((n_big,), generator=torch.Generator(device="cpu").manual_seed(8341))
            )
            if rank == 0:
                assert torch.equal(rd_f32.cpu().view(torch.int32), rd_ref_f32.view(torch.int32))
            else:
                assert torch.equal(rd_f32.cpu().view(torch.int32), rd_f32_init.view(torch.int32))

            rd_ref_bf16 = (
                torch.randn((n_big,), generator=torch.Generator(device="cpu").manual_seed(8400), dtype=torch.bfloat16).float()
                + torch.randn((n_big,), generator=torch.Generator(device="cpu").manual_seed(8443), dtype=torch.bfloat16).float()
            )
            if rank == 1:
                assert (rd_bf16.cpu().float() - rd_ref_bf16).abs().max().item() <= 0.05
            else:
                assert torch.equal(rd_bf16.cpu().view(torch.int16), rd_bf16_init.view(torch.int16))

            # Verify reduce_typed unaligned N=7 & unaligned ptr
            exp_rd_7 = torch.arange(7, dtype=torch.float32) * 2.0 + 20.0
            if rank == 0:
                assert torch.equal(rd_7_f32.cpu(), exp_rd_7)
                assert torch.equal(raw_rd_u[1:].cpu(), torch.arange(1, 17, dtype=torch.float32) * 2.0 + 30.0)
            else:
                assert torch.equal(rd_7_bf16.cpu().float(), exp_rd_7)

            # Verify pool adaptive cap, varlen banks, and honest provenance
            pool = next(iter(backend._pools.values()))
            assert pool.a2a_cap_bytes >= 8 * 1024 * 1024
            assert pool._varlen_stg_banks is not None
            assert pool._varlen_meta_banks is not None

            stats = backend.stats()
            assert stats["nccl_fallback_calls"] == 0, f"Unexpected fallback: {stats}"
            assert stats["kcert_certified_calls"] == 27, f"Unexpected stats: {stats}"
            subcmds = {ck["kernel_args"][1] for ck in stats["compiled_kernels"] if len(ck["kernel_args"]) >= 2}
            assert "alltoall_varlen_bytes" in subcmds
            assert "reducescatter_typed" in subcmds
            assert "reduce_typed" in subcmds
            assert all(ck["sync_verified"] is True for ck in stats["compiled_kernels"])
    finally:
        dist.destroy_process_group()


def test_live_2x_a100_varlen_a2a_and_vectorized_reduce(tmp_path: Path):
    _require_cuda_gpus(2)
    if not MULTIGPU_CORE.is_file():
        pytest.skip(f"multigpu_core not found at {MULTIGPU_CORE}")
    import torch.multiprocessing as mp

    port = _find_free_port()
    mp.spawn(
        _worker_varlen_a2a_and_vectorized_reduce,
        args=(2, port, str(tmp_path / "cache")),
        nprocs=2,
        join=True,
    )


def _worker_host_stream_bank_reuse_multi_stream(
    rank: int, world_size: int, port: int, cache_dir: str
) -> None:
    import torch
    import torch.distributed as dist

    os.environ["MASTER_ADDR"] = "127.0.0.1"
    os.environ["MASTER_PORT"] = str(port)
    dist.init_process_group(backend="gloo", rank=rank, world_size=world_size)
    try:
        torch.cuda.set_device(rank)
        dev = torch.device(f"cuda:{rank}")
        s1 = torch.cuda.Stream(device=dev)
        s2 = torch.cuda.Stream(device=dev)
        assert int(s1.cuda_stream) != int(s2.cuda_stream)

        with patch_torch_distributed(cache_dir=cache_dir, transport="nvlink") as backend:
            # Phase A: Steady-state same-stream launches on s1 -> ZERO stream bridges!
            n_ar = 4096
            same_stream_outs = []
            with torch.cuda.stream(s1):
                for k in range(6):
                    gen = torch.Generator(device="cpu").manual_seed(9100 + 13 * k + 5 * rank)
                    t = torch.randn((n_ar,), generator=gen, dtype=torch.float32).to(dev)
                    dist.all_reduce(t, op=dist.ReduceOp.SUM)
                    same_stream_outs.append(t)

            pool = next(iter(backend._pools.values()))
            assert pool.stream_bridge_count == 0, (
                f"Expected 0 stream bridges on steady-state same stream, got {pool.stream_bridge_count}"
            )

            # Phase B: Alternate collectives across s1 and s2 (zero CPU host sync in loop!)
            ar_outs = []
            ag_outs = []
            a2a_outs = []
            for k in range(8):
                cur_s = s2 if (k % 2 == 0) else s1
                with torch.cuda.stream(cur_s):
                    # 1. all_reduce on cur_s
                    g_ar = torch.Generator(device="cpu").manual_seed(9200 + 29 * k + 11 * rank)
                    t_ar = torch.randn((n_ar,), generator=g_ar, dtype=torch.float32).to(dev)
                    dist.all_reduce(t_ar, op=dist.ReduceOp.SUM)
                    ar_outs.append(t_ar)

                    # 2. all_gather_into_tensor on the OTHER stream (forces switch within iter!)
                other_s = s1 if (k % 2 == 0) else s2
                with torch.cuda.stream(other_s):
                    g_ag = torch.Generator(device="cpu").manual_seed(9300 + 31 * k + 7 * rank)
                    inp_ag = torch.randn((1024,), generator=g_ag, dtype=torch.float32).to(dev)
                    out_ag = torch.empty((world_size, 1024), dtype=torch.float32, device=dev)
                    dist.all_gather_into_tensor(out_ag, inp_ag)
                    ag_outs.append(out_ag)

                    # 3. all_to_all_single on cur_s (switches back!)
                with torch.cuda.stream(cur_s):
                    inp_a2a = (
                        torch.arange(world_size * 512, dtype=torch.float32, device=dev)
                        + float(1000 * rank + 10 * k)
                    )
                    out_a2a = torch.empty_like(inp_a2a)
                    dist.all_to_all_single(out_a2a, inp_a2a)
                    a2a_outs.append(out_a2a)

            torch.cuda.synchronize(rank)

            # Verify Phase A exact outputs
            for k in range(6):
                g0 = torch.Generator(device="cpu").manual_seed(9100 + 13 * k)
                g1 = torch.Generator(device="cpu").manual_seed(9100 + 13 * k + 5)
                ref = torch.randn((n_ar,), generator=g0) + torch.randn((n_ar,), generator=g1)
                assert torch.equal(same_stream_outs[k].cpu().view(torch.int32), ref.view(torch.int32))

            # Verify Phase B exact outputs across all 8 multi-stream iterations
            for k in range(8):
                g0 = torch.Generator(device="cpu").manual_seed(9200 + 29 * k)
                g1 = torch.Generator(device="cpu").manual_seed(9200 + 29 * k + 11)
                ref_ar = torch.randn((n_ar,), generator=g0) + torch.randn((n_ar,), generator=g1)
                assert torch.equal(ar_outs[k].cpu().view(torch.int32), ref_ar.view(torch.int32)), (
                    f"rank {rank} multi-stream all_reduce iter {k} mismatch"
                )

                ga0 = torch.Generator(device="cpu").manual_seed(9300 + 31 * k)
                ga1 = torch.Generator(device="cpu").manual_seed(9300 + 31 * k + 7)
                ref_ag = torch.stack([torch.randn((1024,), generator=ga0), torch.randn((1024,), generator=ga1)], dim=0)
                assert torch.equal(ag_outs[k].cpu().view(torch.int32), ref_ag.view(torch.int32)), (
                    f"rank {rank} multi-stream all_gather iter {k} mismatch"
                )

                base0 = torch.arange(world_size * 512, dtype=torch.float32) + float(10 * k)
                base1 = torch.arange(world_size * 512, dtype=torch.float32) + float(1000 + 10 * k)
                exp_a2a = torch.cat(
                    [base0[rank * 512 : (rank + 1) * 512], base1[rank * 512 : (rank + 1) * 512]],
                    dim=0,
                )
                assert torch.equal(a2a_outs[k].cpu(), exp_a2a), (
                    f"rank {rank} multi-stream all_to_all iter {k} mismatch"
                )

            # Verify HostStreamBankReuse stream-switch bridge counter fired on switches!
            assert pool.stream_bridge_count >= 16, (
                f"Expected >= 16 stream-switch bridges across alternating s1/s2 launches, "
                f"got {pool.stream_bridge_count}"
            )
            stats = backend.stats()
            assert stats["nccl_fallback_calls"] == 0, f"Unexpected fallback: {stats}"
            assert stats["kcert_certified_calls"] == 6 + 24, f"Unexpected stats: {stats}"
    finally:
        dist.destroy_process_group()


def test_live_2x_a100_host_stream_bank_reuse_multi_stream(tmp_path: Path):
    """Live 2x A100 test verifying HostStreamBankReuse cudaEvent bridge across two streams."""
    _require_cuda_gpus(2)
    if not MULTIGPU_CORE.is_file():
        pytest.skip(f"multigpu_core not found at {MULTIGPU_CORE}")
    import torch.multiprocessing as mp

    port = _find_free_port()
    mp.spawn(
        _worker_host_stream_bank_reuse_multi_stream,
        args=(2, port, str(tmp_path / "cache")),
        nprocs=2,
        join=True,
    )


def test_distributed_transport_auto_selection_and_ibgda_dispatch(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Unit tests for transport='auto'|'nvlink'|'ibgda', multi-node auto-fallback to _IbgdaPool,
    certified IBGDA dispatch (all_gather, all_reduce, all_to_all), FP16 overflow guard, and
    honest 'ibgda_unsupported_op:<op>' fallback accounting."""
    import ctypes
    import torch
    import torch.distributed as dist
    from kcert import distributed as kdist
    from runtime.launch.multigpu import MultiGpuPlanRejected
    from runtime.launch.multigpu_ibgda import MultiGpuIbgdaProcessContext

    # 1. Transport validation & KCERT_MULTIGPU_TRANSPORT env default
    monkeypatch.delenv("KCERT_MULTIGPU_TRANSPORT", raising=False)
    assert KCertDistributedBackend(cache_dir=tmp_path / "c0").transport == "auto"
    monkeypatch.setenv("KCERT_MULTIGPU_TRANSPORT", "ibgda")
    assert KCertDistributedBackend(cache_dir=tmp_path / "c1").transport == "ibgda"
    assert KCertDistributedBackend(cache_dir=tmp_path / "c2", transport="nvlink").transport == "nvlink"
    with pytest.raises(ValueError, match="invalid transport"):
        KCertDistributedBackend(cache_dir=tmp_path / "c3", transport="rdma_invalid")
    monkeypatch.delenv("KCERT_MULTIGPU_TRANSPORT", raising=False)

    # Mock IBGDA runtime infrastructure
    class _FakeEvent:
        def record(self, _stream: Any) -> None:
            pass

    class _FakeStream:
        def __init__(self, sid: int) -> None:
            self.cuda_stream = sid
            self.waits = 0

        def wait_event(self, _ev: Any) -> None:
            self.waits += 1

    class _MockHostLib:
        def __init__(self) -> None:
            self._ptr = 0x100000

        def malloc(self, nbytes: int) -> int:
            p = self._ptr
            self._ptr += ((nbytes + 255) // 256) * 256
            return p

        def free(self, _ptr: int) -> None:
            pass

        def module_init(self, _mod: Any) -> None:
            pass

        def module_finalize(self, _mod: Any) -> None:
            pass

        def barrier_all(self) -> None:
            pass

        def barrier_all_on_stream(self, _st: Any) -> None:
            pass

        def my_pe(self) -> int:
            return 0

        def n_pes(self) -> int:
            return 2

    class _MockCuda:
        def __init__(self) -> None:
            self.d2d_copies: list[tuple[int, int, int]] = []
            self.launches: list[tuple[int, tuple[int, ...]]] = []
            self._next_mod = 0xA000
            self._next_fn = 0xB000

        def cuMemsetD8Async(self, _ptr: int, _val: int, _n: int, _st: Any) -> int:
            return 0

        def cuMemsetD32Async(self, _ptr: int, _val: int, _n: int, _st: Any) -> int:
            return 0

        def cuStreamSynchronize(self, _st: Any) -> int:
            return 0

        def cuMemcpyDtoDAsync_v2(self, dst: int, src: int, nbytes: int, _st: Any) -> int:
            self.d2d_copies.append((int(dst), int(src), int(nbytes)))
            return 0

        def cuModuleLoadData(self, mod_out: Any, _raw: Any) -> int:
            self._next_mod += 1
            mod_out._obj.value = self._next_mod
            return 0

        def cuModuleGetFunction(self, fn_out: Any, _mod: Any, _name: bytes) -> int:
            self._next_fn += 1
            fn_out._obj.value = self._next_fn
            return 0

        def cuModuleUnload(self, _mod: Any) -> int:
            return 0

        def cuLaunchKernel(
            self,
            fn: Any,
            _gx: int,
            _gy: int,
            _gz: int,
            _bx: int,
            _by: int,
            _bz: int,
            _smem: int,
            _st: Any,
            params: Any,
            _ex: Any,
        ) -> int:
            vals = (
                ctypes.c_uint64.from_address(params[0]).value,
                ctypes.c_uint64.from_address(params[1]).value,
                ctypes.c_uint64.from_address(params[2]).value,
                ctypes.c_uint64.from_address(params[3]).value,
                ctypes.c_int64.from_address(params[4]).value,
                ctypes.c_int32.from_address(params[5]).value,
                ctypes.c_int32.from_address(params[6]).value,
                ctypes.c_int64.from_address(params[7]).value,
            )
            self.launches.append((int(fn.value), vals))
            return 0

    class _FakeCudaTensor:
        """Minimal CUDA-like tensor double so unit test runs even without a live PG."""

        def __init__(self, shape: tuple[int, ...], dtype: Any, ptr: int, dev_idx: int = 0) -> None:
            self.shape = tuple(shape)
            self.dtype = dtype
            self._ptr = int(ptr)
            self.is_cuda = True
            self.device = type("_Dev", (), {"index": dev_idx})()

        def numel(self) -> int:
            n = 1
            for d in self.shape:
                n *= d
            return n

        def dim(self) -> int:
            return len(self.shape)

        def element_size(self) -> int:
            return int(torch.empty((), dtype=self.dtype).element_size())

        def is_contiguous(self) -> bool:
            return True

        def contiguous(self) -> Any:
            return self

        def data_ptr(self) -> int:
            return self._ptr

    mock_cuda = _MockCuda()
    mock_host = _MockHostLib()

    def _make_mock_pool(pg: Any, rk: int, ws: int, device_id: int) -> kdist._IbgdaPool:
        ctx = MultiGpuIbgdaProcessContext(
            rank=rk,
            world_size=ws,
            device_id=device_id,
            group=pg,
            sm="sm_90a",
            cuda=mock_cuda,
            host_lib=mock_host,
            bootstrap=False,
            event_factory=_FakeEvent,
        )
        return kdist._IbgdaPool(
            group=pg,
            rank=rk,
            world_size=ws,
            device_id=device_id,
            ctx=ctx,
            event_factory=_FakeEvent,
        )

    # 2. transport="auto" selects _IbgdaPool when multi-node OR when NVLink IPC fails
    backend_auto = KCertDistributedBackend(cache_dir=tmp_path / "auto_cache", transport="auto")
    monkeypatch.setattr(kdist, "is_ibgda_available", lambda: True)
    monkeypatch.setattr(backend_auto, "_all_ranks_same_node", lambda _pg, _ws: False)
    monkeypatch.setattr(backend_auto, "_create_ibgda_pool", _make_mock_pool)
    pool_multi_node = backend_auto._get_pool_resolved(None, 0, 2, (0, 1), 0)
    assert isinstance(pool_multi_node, kdist._IbgdaPool)
    backend_auto.close(barrier=False)

    backend_p2p_fail = KCertDistributedBackend(cache_dir=tmp_path / "p2p_cache", transport="auto")
    monkeypatch.setattr(backend_p2p_fail, "_all_ranks_same_node", lambda _pg, _ws: True)

    def _reject_nvlink(*_a: Any, **_kw: Any) -> Any:
        raise MultiGpuPlanRejected("no intra-node P2P")

    monkeypatch.setattr(kdist, "_SymmetricStagingPool", _reject_nvlink)
    monkeypatch.setattr(backend_p2p_fail, "_create_ibgda_pool", _make_mock_pool)
    pool_p2p_fb = backend_p2p_fail._get_pool_resolved(None, 0, 2, (0, 1), 0)
    assert isinstance(pool_p2p_fb, kdist._IbgdaPool)
    backend_p2p_fail.close(barrier=False)

    # 3. End-to-end IBGDA dispatch + stream-switch guard + honest fallback accounting
    compiled_keys: list[str] = []

    def _fake_load_or_compile(
        kernel_key: str,
        entry_point: str,
        cli_args: Any,
        sm: str,
        cache_dir: Any,
        multigpu_core: Any = None,
        verify: bool = True,
        **_kw: Any,
    ) -> tuple[bytes, dict[str, Any]]:
        assert verify is True
        compiled_keys.append(kernel_key)
        cubin = f"\x7fELF_MOCK_{kernel_key}_{sm}".encode("utf-8")
        return cubin, {"ok": True, "kernel_key": kernel_key, "entry_point": entry_point, "sm": sm}

    monkeypatch.setattr(kdist, "load_or_compile_ibgda_cubin", _fake_load_or_compile)

    backend = KCertDistributedBackend(cache_dir=tmp_path / "ibgda_cache", transport="ibgda")
    monkeypatch.setattr(backend, "_resolve_group", lambda _g: ("fake_pg", 0, 2, (0, 1)))
    monkeypatch.setattr(backend, "_create_ibgda_pool", _make_mock_pool)

    # Alternate fake streams to verify HostStreamBankReuseGuard fires inside _IbgdaPool:
    # Launch 0 (bank 0, S1) -> 0
    # Launch 1 (bank 1, S2) -> switch #1 (pool S1->S2)
    # Launch 2 (bank 0, S1) -> switch #2 (pool S2->S1)
    # Launch 3 (bank 1, S1) -> switch #3 (bank 1 was last on S2 -> bank bridge!)
    # Launch 4 (bank 0, S1) -> steady state (0 new switches!)
    streams = [_FakeStream(101), _FakeStream(202), _FakeStream(101), _FakeStream(101), _FakeStream(101)]
    stream_idx = {"i": 0}

    def _next_stream(_dev: int) -> tuple[Any, int]:
        s = streams[min(stream_idx["i"], len(streams) - 1)]
        stream_idx["i"] += 1
        return s, s.cuda_stream

    monkeypatch.setattr(backend, "_current_cuda_stream", _next_stream)

    # Intercept fallback calls so we don't need a real NCCL/Gloo PG
    fallback_invoked: list[str] = []
    for name in ("broadcast", "reduce", "scatter", "gather", "reduce_scatter_tensor", "reduce_scatter", "batch_isend_irecv", "all_to_all_single"):
        monkeypatch.setitem(
            kdist._ORIG_DIST_FUNCS,
            name,
            lambda *a, _n=name, **kw: fallback_invoked.append(_n),
        )

    # Certified all_gather_into_tensor (stream 101, bank 0, epoch 1)
    ag_in = _FakeCudaTensor((256,), torch.float32, 0x500000)
    ag_out = _FakeCudaTensor((2, 256), torch.float32, 0x600000)
    backend.all_gather_into_tensor(ag_out, ag_in)

    # Certified all_reduce f16 sum (stream 202 -> switch #1, bank 1, epoch 2)
    ar_f16 = _FakeCudaTensor((512,), torch.float16, 0x700000)
    backend.all_reduce(ar_f16, op=dist.ReduceOp.SUM)

    # Certified all_reduce bf16 max (stream 101 -> switch #2, bank 0, epoch 3)
    ar_bf16 = _FakeCudaTensor((512,), torch.bfloat16, 0x710000)
    backend.all_reduce(ar_bf16, op=dist.ReduceOp.MAX)

    # Certified equal-split all_to_all_single (stream 101, bank 1 -> bank-1 reuse bridge #3, epoch 4)
    a2a_in = _FakeCudaTensor((2, 128), torch.float32, 0x800000)
    a2a_out = _FakeCudaTensor((2, 128), torch.float32, 0x900000)
    backend.all_to_all_single(a2a_out, a2a_in)

    pool = backend._pools[(0, 1)]
    assert isinstance(pool, kdist._IbgdaPool)
    assert pool.stream_bridge_count == 3

    # 5th launch: bank 0 on S1 (both pool & bank 0 already on S1 -> ZERO new bridge + cached kernel hit!)
    backend.all_gather_into_tensor(ag_out, ag_in)
    assert pool.stream_bridge_count == 3

    # Verify exact 5 IBGDA launches with monotonic epochs 1..5, 2-bank ping-pong, and D2D copies
    assert len(mock_cuda.launches) == 5
    assert [vals[7] for _, vals in mock_cuda.launches] == [1, 2, 3, 4, 5]
    assert [vals[4] for _, vals in mock_cuda.launches] == [1024, 512, 512, 512, 1024]
    assert len(mock_cuda.d2d_copies) == 5
    # Bank 0 != Bank 1 for sym_stg, and Launch 4 reuses Bank 0 from Launch 0
    assert mock_cuda.launches[0][1][0] != mock_cuda.launches[1][1][0]
    assert mock_cuda.launches[4][1][0] == mock_cuda.launches[0][1][0]
    assert compiled_keys == [
        "kcert_ibgda_allgather_bytes",
        "kcert_ibgda_allreduce_f16_sum",
        "kcert_ibgda_allreduce_bf16_max",
        "kcert_ibgda_alltoall_bytes",
    ]

    # Verify FP16 overflow guard rejects invalid fp16_max_abs_sum > 65504
    bad_fp16_backend = KCertDistributedBackend(
        cache_dir=tmp_path / "fp16_bad", transport="ibgda", fp16_max_abs_sum=70000
    )
    monkeypatch.setattr(bad_fp16_backend, "_resolve_group", lambda _g: ("fake_pg", 0, 2, (0, 1)))
    monkeypatch.setattr(bad_fp16_backend, "_create_ibgda_pool", _make_mock_pool)
    with pytest.raises(ValueError, match="FP16 sum overflow guard"):
        bad_fp16_backend.all_reduce(ar_f16, op=dist.ReduceOp.SUM)
    bad_fp16_backend.close(barrier=False)

    # Phase 9: reduce_scatter_tensor is now certified when emit-ibgda-reducescatter is exposed!
    has_ibgda_rs = "emit-ibgda-reducescatter" in backend.capabilities
    if has_ibgda_rs:
        backend.reduce_scatter_tensor(ag_in, ag_out, op=dist.ReduceOp.SUM)
        assert "kcert_ibgda_reducescatter_f32_sum" in compiled_keys
        assert len(mock_cuda.launches) == 6
        assert mock_cuda.launches[5][1][7] == 6

    # Verify unsupported IBGDA ops fall back honestly with explicit ibgda_unsupported_op:<op>
    backend.broadcast(ag_in, src=0)
    backend.reduce(ag_in, dst=0, op=dist.ReduceOp.SUM)
    backend.scatter(ag_in, scatter_list=[ag_in, ag_in], src=0)
    backend.gather(ag_in, gather_list=[ag_in, ag_in], dst=0)
    backend.all_to_all_single(a2a_out, a2a_in, output_split_sizes=[1, 1], input_split_sizes=[1, 1])

    # Also verify legacy capability-gating fallback when emit-ibgda-reducescatter / p2p are absent
    saved_caps = backend._capabilities
    backend._capabilities = saved_caps - {"emit-ibgda-reducescatter", "emit-ibgda-p2p-exchange-bytes"}
    try:
        backend.reduce_scatter_tensor(ag_in, ag_out, op=dist.ReduceOp.SUM)
        backend.reduce_scatter(ag_in, [ag_in, ag_in], op=dist.ReduceOp.SUM)
        backend.batch_isend_irecv([object()])
    finally:
        backend._capabilities = saved_caps

    st = backend.stats()
    assert st["kcert_certified_calls"] == (6 if has_ibgda_rs else 5)
    assert st["nccl_fallback_calls"] == 8
    for expected_reason in (
        "broadcast:ibgda_unsupported_op:broadcast",
        "reduce:ibgda_unsupported_op:reduce",
        "scatter:ibgda_unsupported_op:scatter",
        "gather:ibgda_unsupported_op:gather",
        "reduce_scatter_tensor:ibgda_unsupported_op:reduce_scatter_tensor",
        "reduce_scatter:ibgda_unsupported_op:reduce_scatter",
        "all_to_all_single:ibgda_unsupported_op:all_to_all_single_varlen",
        "batch_isend_irecv:ibgda_unsupported_op:batch_isend_irecv",
    ):
        assert st["fallback_reasons"].get(expected_reason) == 1, f"Missing {expected_reason} in {st['fallback_reasons']}"

    f16_entries = [ck for ck in st["compiled_kernels"] if ck["entry_point"] == "kcert_ibgda_allreduce_f16_sum"]
    assert len(f16_entries) == 1
    assert f16_entries[0]["sync_verified"] is True
    assert f16_entries[0]["transport"] == "ibgda"
    assert f16_entries[0]["fp16_sum_precondition_max_abs"] == backend.fp16_max_abs_sum
    backend.close(barrier=False)


# ---------------------------------------------------------------------------
# 4. PR #26 Review Regression Tests (P0-1, P0-2, P0-3, P1-3, P2-6)
# ---------------------------------------------------------------------------


def _worker_p0_1_noncontiguous_keepalive(
    rank: int, world_size: int, port: int, cache_dir: str
) -> None:
    import torch
    import torch.distributed as dist

    os.environ["MASTER_ADDR"] = "127.0.0.1"
    os.environ["MASTER_PORT"] = str(port)
    dist.init_process_group(backend="gloo", rank=rank, world_size=world_size)
    try:
        torch.cuda.set_device(rank)
        dev = torch.device(f"cuda:{rank}")
        with patch_torch_distributed(cache_dir=cache_dir, transport="nvlink") as backend:
            # Transposed non-contiguous inputs (is_contiguous() == False)
            # 1. all_gather_into_tensor with transposed input & transposed output
            ag_src_base = (
                torch.arange(64 * 32, dtype=torch.float32, device=dev).view(32, 64)
                + float(rank * 10000)
            )
            ag_src = ag_src_base.t()
            assert not ag_src.is_contiguous()
            ag_out = torch.empty((world_size, 64, 32), dtype=torch.float32, device=dev)
            dist.all_gather_into_tensor(ag_out, ag_src)

            # 2. all_gather (list form -> hits _aligned16_src_ptr!) with transposed input
            agl_list = [torch.empty((64, 32), dtype=torch.float32, device=dev) for _ in range(world_size)]
            dist.all_gather(agl_list, ag_src)

            # 3. reduce_scatter_tensor with transposed input (formerly UAF on input.contiguous().view(-1).data_ptr())
            rs_src_base = (
                torch.arange(128 * 32, dtype=torch.float32, device=dev).view(32, 128)
                + float(rank * 5000)
            )
            rs_src = rs_src_base.t()
            assert not rs_src.is_contiguous()
            rs_out = torch.empty((64, 32), dtype=torch.float32, device=dev)
            dist.reduce_scatter_tensor(rs_out, rs_src, op=dist.ReduceOp.SUM)

            # 4. broadcast with transposed src & transposed dst (hits _aligned16_src_ptr on root!)
            bc_base = (
                torch.arange(48 * 24, dtype=torch.float32, device=dev).view(24, 48)
                + float(rank * 7000 + 13)
            )
            bc_t = bc_base.t()
            assert not bc_t.is_contiguous()
            dist.broadcast(bc_t, src=0)

            # 5. gather with transposed input (hits _aligned16_src_ptr!)
            g_src_base = (
                torch.arange(32 * 16, dtype=torch.float32, device=dev).view(16, 32)
                + float(rank * 3000)
            )
            g_src = g_src_base.t()
            assert not g_src.is_contiguous()
            g_list = (
                [torch.empty((32, 16), dtype=torch.float32, device=dev) for _ in range(world_size)]
                if rank == 1
                else None
            )
            dist.gather(g_src, gather_list=g_list, dst=1)

            # 6. all_to_all_single varlen with transposed input (hits _aligned16_src_ptr!)
            if rank == 0:
                in_sp, out_sp = [5, 3], [5, 2]
                a2a_src = (
                    torch.arange(8 * 16, dtype=torch.float32, device=dev).view(16, 8) + 100.0
                ).t()
                a2a_out = torch.empty((7, 16), dtype=torch.float32, device=dev)
            else:
                in_sp, out_sp = [2, 6], [3, 6]
                a2a_src = (
                    torch.arange(8 * 16, dtype=torch.float32, device=dev).view(16, 8) + 900.0
                ).t()
                a2a_out = torch.empty((9, 16), dtype=torch.float32, device=dev)
            assert not a2a_src.is_contiguous()
            dist.all_to_all_single(a2a_out, a2a_src, output_split_sizes=out_sp, input_split_sizes=in_sp)

            torch.cuda.synchronize(rank)

            # Verify exact outputs (zero UAF corruption!)
            ag_exp0 = torch.arange(64 * 32, dtype=torch.float32).view(32, 64).t()
            ag_exp1 = (torch.arange(64 * 32, dtype=torch.float32).view(32, 64) + 10000.0).t()
            assert torch.equal(ag_out[0].cpu(), ag_exp0)
            assert torch.equal(ag_out[1].cpu(), ag_exp1)
            assert torch.equal(agl_list[0].cpu(), ag_exp0)
            assert torch.equal(agl_list[1].cpu(), ag_exp1)

            rs_full = (
                torch.arange(128 * 32, dtype=torch.float32).view(32, 128).t()
                + (torch.arange(128 * 32, dtype=torch.float32).view(32, 128) + 5000.0).t()
            )
            assert torch.equal(rs_out.cpu(), rs_full[rank * 64 : (rank + 1) * 64])

            bc_exp = (torch.arange(48 * 24, dtype=torch.float32).view(24, 48) + 13.0).t()
            assert torch.equal(bc_t.cpu(), bc_exp)

            if rank == 1:
                g_exp0 = torch.arange(32 * 16, dtype=torch.float32).view(16, 32).t()
                g_exp1 = (torch.arange(32 * 16, dtype=torch.float32).view(16, 32) + 3000.0).t()
                assert torch.equal(g_list[0].cpu(), g_exp0)
                assert torch.equal(g_list[1].cpu(), g_exp1)

            a2a_r0 = (torch.arange(8 * 16, dtype=torch.float32).view(16, 8) + 100.0).t().contiguous()
            a2a_r1 = (torch.arange(8 * 16, dtype=torch.float32).view(16, 8) + 900.0).t().contiguous()
            if rank == 0:
                assert torch.equal(a2a_out.cpu(), torch.cat([a2a_r0[:5], a2a_r1[:2]], dim=0))
            else:
                assert torch.equal(a2a_out.cpu(), torch.cat([a2a_r0[5:], a2a_r1[2:]], dim=0))

            stats = backend.stats()
            assert stats["nccl_fallback_calls"] == 0, f"Unexpected fallback: {stats}"
            assert stats["kcert_certified_calls"] == 6, f"Unexpected stats: {stats}"
    finally:
        dist.destroy_process_group()


def test_live_2x_a100_p0_1_noncontiguous_transposed_keepalive(tmp_path: Path):
    """P0-1 live 2x A100 regression: non-contiguous x.t() across collectives has zero UAF."""
    _require_cuda_gpus(2)
    if not MULTIGPU_CORE.is_file():
        pytest.skip(f"multigpu_core not found at {MULTIGPU_CORE}")
    import torch.multiprocessing as mp

    port = _find_free_port()
    mp.spawn(
        _worker_p0_1_noncontiguous_keepalive,
        args=(2, port, str(tmp_path / "cache")),
        nprocs=2,
        join=True,
    )


def _worker_p0_2_skewed_varlen_consensus(
    rank: int, world_size: int, port: int, cache_dir: str
) -> None:
    import torch
    import torch.distributed as dist

    os.environ["MASTER_ADDR"] = "127.0.0.1"
    os.environ["MASTER_PORT"] = str(port)
    dist.init_process_group(backend="gloo", rank=rank, world_size=world_size)
    try:
        torch.cuda.set_device(rank)
        dev = torch.device(f"cuda:{rank}")
        with patch_torch_distributed(cache_dir=cache_dir, transport="nvlink") as backend:
            # Warmup call so the NVLink IPC pool is initialized, then shrink a2a_cap_bytes
            # to 256 bytes so Rank 0 fits <= cap while Rank 1 exceeds > cap!
            warm = torch.ones((16,), dtype=torch.float32, device=dev)
            dist.all_reduce(warm)
            pool = next(iter(backend._pools.values()))
            pool.a2a_cap_bytes = 256

            # Case 1: skewed all_to_all_single
            # Row = 8 float32 = 32 bytes.
            # Rank 0 sends [2 rows to r0, 5 rows to r1] -> in=224B <= 256, out=[2, 1]=96B <= 256 (fits_local=True!)
            # Rank 1 sends [1 row to r0, 8 rows to r1] -> in=288B > 256, out=[5, 8]=416B > 256 (fits_local=False!)
            hidden = 8
            if rank == 0:
                in_sp, out_sp = [2, 5], [2, 1]
                inp = torch.arange(7 * hidden, dtype=torch.float32, device=dev).view(7, hidden) + 10.0
                out = torch.empty((3, hidden), dtype=torch.float32, device=dev)
            else:
                in_sp, out_sp = [1, 8], [5, 8]
                inp = torch.arange(9 * hidden, dtype=torch.float32, device=dev).view(9, hidden) + 500.0
                out = torch.empty((13, hidden), dtype=torch.float32, device=dev)

            dist.all_to_all_single(out, inp, output_split_sizes=out_sp, input_split_sizes=in_sp)

            # Case 2: skewed list-form all_to_all where Rank 0 fits <= 256B and Rank 1 exceeds > 256B
            if rank == 0:
                a2a_in = [
                    torch.full((16,), 1.0, dtype=torch.float32, device=dev),   # 64B -> r0
                    torch.full((40,), 2.0, dtype=torch.float32, device=dev),   # 160B -> r1 (total_in=224B <= 256)
                ]
                a2a_out = [
                    torch.empty((16,), dtype=torch.float32, device=dev),       # 64B <- r0
                    torch.empty((16,), dtype=torch.float32, device=dev),       # 64B <- r1 (total_out=128B <= 256)
                ]
            else:
                a2a_in = [
                    torch.full((16,), 3.0, dtype=torch.float32, device=dev),   # 64B -> r0
                    torch.full((64,), 4.0, dtype=torch.float32, device=dev),   # 256B -> r1 (total_in=320B > 256)
                ]
                a2a_out = [
                    torch.empty((40,), dtype=torch.float32, device=dev),       # 160B <- r0
                    torch.empty((64,), dtype=torch.float32, device=dev),       # 256B <- r1 (total_out=416B > 256)
                ]

            dist.all_to_all(a2a_out, a2a_in)

            torch.cuda.synchronize(rank)

            r0_cpu = torch.arange(7 * hidden, dtype=torch.float32).view(7, hidden) + 10.0
            r1_cpu = torch.arange(9 * hidden, dtype=torch.float32).view(9, hidden) + 500.0
            if rank == 0:
                assert torch.equal(out.cpu(), torch.cat([r0_cpu[:2], r1_cpu[:1]], dim=0))
                assert torch.all(a2a_out[0].cpu() == 1.0).item()
                assert torch.all(a2a_out[1].cpu() == 3.0).item()
            else:
                assert torch.equal(out.cpu(), torch.cat([r0_cpu[2:], r1_cpu[1:]], dim=0))
                assert torch.all(a2a_out[0].cpu() == 2.0).item()
                assert torch.all(a2a_out[1].cpu() == 4.0).item()

            # Both ranks must have taken windowed alltoall_bytes (never allocated varlen banks!)
            assert pool._varlen_stg_banks is None
            stats = backend.stats()
            assert stats["nccl_fallback_calls"] == 0, f"Unexpected fallback: {stats}"
            assert stats["kcert_certified_calls"] == 3, f"Unexpected stats: {stats}"
    finally:
        dist.destroy_process_group()


def test_live_2x_a100_p0_2_skewed_varlen_alltoall_no_deadlock(tmp_path: Path):
    """P0-2 live 2x A100 regression: Rank 0 <= a2a_cap_bytes, Rank 1 > cap never deadlocks."""
    _require_cuda_gpus(2)
    if not MULTIGPU_CORE.is_file():
        pytest.skip(f"multigpu_core not found at {MULTIGPU_CORE}")
    import torch.multiprocessing as mp

    port = _find_free_port()
    mp.spawn(
        _worker_p0_2_skewed_varlen_consensus,
        args=(2, port, str(tmp_path / "cache")),
        nprocs=2,
        join=True,
    )


def test_p0_3_ibgda_noncontiguous_copy_before_record_bank_and_scratch_bridge(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """P0-3 unit test: post_launch_copy runs strictly BEFORE pool.record_bank, and
    _IbgdaPool.get_local_scratch_u8 bridges cross-stream transitions."""
    import torch
    from kcert import distributed as kdist
    from runtime.launch.multigpu_ibgda import MultiGpuIbgdaProcessContext

    events: list[str] = []

    class _FakeEvent:
        def record(self, _stream: Any) -> None:
            events.append("event_record")

    class _FakeStream:
        def __init__(self, sid: int) -> None:
            self.cuda_stream = sid
            self.waits = 0

        def wait_event(self, _ev: Any) -> None:
            self.waits += 1
            events.append(f"wait_event:{self.cuda_stream}")

    class _MockHostLib:
        def __init__(self) -> None:
            self._ptr = 0x200000

        def malloc(self, nbytes: int) -> int:
            p = self._ptr
            self._ptr += ((nbytes + 255) // 256) * 256
            return p

        def free(self, _ptr: int) -> None:
            pass

        def module_init(self, _mod: Any) -> None:
            pass

        def module_finalize(self, _mod: Any) -> None:
            pass

        def barrier_all(self) -> None:
            pass

        def barrier_all_on_stream(self, _st: Any) -> None:
            pass

        def my_pe(self) -> int:
            return 0

        def n_pes(self) -> int:
            return 2

    class _MockCuda:
        def __init__(self) -> None:
            self._next_mod = 0xC000
            self._next_fn = 0xD000

        def cuMemsetD8Async(self, *_a: Any) -> int:
            return 0

        def cuMemsetD32Async(self, *_a: Any) -> int:
            return 0

        def cuStreamSynchronize(self, *_a: Any) -> int:
            return 0

        def cuMemcpyDtoDAsync_v2(self, *_a: Any) -> int:
            return 0

        def cuModuleLoadData(self, mod_out: Any, _raw: Any) -> int:
            self._next_mod += 1
            mod_out._obj.value = self._next_mod
            return 0

        def cuModuleGetFunction(self, fn_out: Any, _mod: Any, _name: bytes) -> int:
            self._next_fn += 1
            fn_out._obj.value = self._next_fn
            return 0

        def cuModuleUnload(self, _mod: Any) -> int:
            return 0

        def cuLaunchKernel(self, *_a: Any) -> int:
            events.append("launch_ibgda")
            return 0

    class _MockU8Buf:
        def __init__(self, nbytes: int, ptr: int, *, contiguous: bool) -> None:
            self._n = nbytes
            self._ptr = ptr
            self._contig = contiguous
            self.device = "cpu"

        def is_contiguous(self) -> bool:
            return self._contig

        def contiguous(self) -> Any:
            return self

        def data_ptr(self) -> int:
            return self._ptr

        def __getitem__(self, _sl: Any) -> Any:
            return self

        def copy_(self, _src: Any, non_blocking: bool = False) -> Any:
            assert non_blocking is True
            events.append("post_launch_copy")
            return self

    ctx = MultiGpuIbgdaProcessContext(
        rank=0,
        world_size=2,
        device_id=0,
        group=None,
        sm="sm_90a",
        cuda=_MockCuda(),
        host_lib=_MockHostLib(),
        bootstrap=False,
        event_factory=_FakeEvent,
    )
    pool = kdist._IbgdaPool(
        group=None,
        rank=0,
        world_size=2,
        device_id=0,
        ctx=ctx,
        event_factory=_FakeEvent,
    )
    orig_record_bank = pool.record_bank

    def _traced_record_bank(stream: Any, bidx: int) -> Any:
        events.append("record_bank")
        return orig_record_bank(stream, bidx)

    monkeypatch.setattr(pool, "record_bank", _traced_record_bank)
    scratch_buf = _MockU8Buf(4096, 0x990000, contiguous=True)
    monkeypatch.setattr(pool, "_alloc_local_scratch_u8", lambda _n: scratch_buf)
    monkeypatch.setattr(
        kdist,
        "load_or_compile_ibgda_cubin",
        lambda kernel_key, entry_point, cli_args, sm, cache_dir, **_kw: (
            f"\x7fELF_{kernel_key}".encode("utf-8"),
            {"ok": True},
        ),
    )

    backend = KCertDistributedBackend(cache_dir=tmp_path / "p0_3_cache", transport="ibgda")
    s1, s2 = _FakeStream(101), _FakeStream(202)
    active = {"s": s1}
    monkeypatch.setattr(backend, "_current_cuda_stream", lambda _d: (active["s"], active["s"].cuda_stream))

    src_u8 = _MockU8Buf(64, 0x550000, contiguous=True)
    dst_noncontig = _MockU8Buf(128, 0x660000, contiguous=False)
    backend._exec_ibgda_allgather_bytes(pool, src_u8, dst_noncontig, 64)

    # Launch 1 on S1: launch_ibgda -> post_launch_copy -> record_bank (STRICT order!)
    idx_launch = events.index("launch_ibgda")
    idx_copy = events.index("post_launch_copy")
    idx_record = events.index("record_bank")
    assert idx_launch < idx_copy < idx_record, f"Bad ordering: {events}"

    # Switch to S2 and call get_local_scratch_u8 -> must bridge S1 -> S2 BEFORE reuse!
    events.clear()
    active["s"] = s2
    _ = pool.get_local_scratch_u8(128, stream=s2)
    assert s2.waits == 1, f"Expected stream-switch wait_event on S2, got {s2.waits}"
    assert "wait_event:202" in events

    pool.close(barrier=False)
    backend.close(barrier=False)


def test_p1_3_ibgda_fp16_exact_rocq_overflow_guard(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """P1-3 unit test: exact Rocq inequality 2048 * max_abs < (2048 - (W - 1)) * 65504 - 1."""
    import torch
    import torch.distributed as dist
    from kcert import distributed as kdist
    from runtime.launch.multigpu_ibgda import MultiGpuIbgdaProcessContext

    class _FakeEvent:
        def record(self, _s: Any) -> None:
            pass

    class _FakeStream:
        cuda_stream = 777

        def wait_event(self, _e: Any) -> None:
            pass

    class _MockHostLib:
        def __init__(self, ws: int) -> None:
            self._ptr = 0x300000
            self._ws = ws

        def malloc(self, n: int) -> int:
            p = self._ptr
            self._ptr += ((n + 255) // 256) * 256
            return p

        def free(self, _p: int) -> None:
            pass

        def module_init(self, _m: Any) -> None:
            pass

        def module_finalize(self, _m: Any) -> None:
            pass

        def barrier_all(self) -> None:
            pass

        def barrier_all_on_stream(self, _s: Any) -> None:
            pass

        def my_pe(self) -> int:
            return 0

        def n_pes(self) -> int:
            return self._ws

    class _MockCuda:
        def __init__(self) -> None:
            self._m = 1
            self._f = 1

        def cuMemsetD8Async(self, *_a: Any) -> int:
            return 0

        def cuMemsetD32Async(self, *_a: Any) -> int:
            return 0

        def cuStreamSynchronize(self, *_a: Any) -> int:
            return 0

        def cuMemcpyDtoDAsync_v2(self, *_a: Any) -> int:
            return 0

        def cuModuleLoadData(self, m: Any, _r: Any) -> int:
            self._m += 1
            m._obj.value = self._m
            return 0

        def cuModuleGetFunction(self, f: Any, _m: Any, _n: bytes) -> int:
            self._f += 1
            f._obj.value = self._f
            return 0

        def cuModuleUnload(self, _m: Any) -> int:
            return 0

        def cuLaunchKernel(self, *_a: Any) -> int:
            return 0

    class _FakeF16Tensor:
        dtype = torch.float16
        is_cuda = True
        shape = (64,)
        device = type("_D", (), {"index": 0})()

        def numel(self) -> int:
            return 64

        def element_size(self) -> int:
            return 2

        def is_contiguous(self) -> bool:
            return True

        def contiguous(self) -> Any:
            return self

        def data_ptr(self) -> int:
            return 0x440000

    monkeypatch.setattr(
        kdist,
        "load_or_compile_ibgda_cubin",
        lambda kernel_key, entry_point, cli_args, sm, cache_dir, **_kw: (
            f"\x7fELF_{kernel_key}".encode("utf-8"),
            {"ok": True},
        ),
    )

    def _run_case(ws: int, max_abs: int) -> None:
        ctx = MultiGpuIbgdaProcessContext(
            rank=0, world_size=ws, device_id=0, group=None, sm="sm_90a",
            cuda=_MockCuda(), host_lib=_MockHostLib(ws), bootstrap=False, event_factory=_FakeEvent,
        )
        pool = kdist._IbgdaPool(
            group=None, rank=0, world_size=ws, device_id=0, ctx=ctx, event_factory=_FakeEvent,
        )
        b = KCertDistributedBackend(
            cache_dir=tmp_path / f"p1_3_{ws}_{max_abs}",
            transport="ibgda",
            fp16_max_abs_sum=max_abs,
        )
        monkeypatch.setattr(b, "_resolve_group", lambda _g: ("pg", 0, ws, tuple(range(ws))))
        monkeypatch.setattr(b, "_create_ibgda_pool", lambda *_a: pool)
        monkeypatch.setattr(b, "_current_cuda_stream", lambda _d: (_FakeStream(), 777))
        try:
            b.all_reduce(_FakeF16Tensor(), op=dist.ReduceOp.SUM)
        finally:
            b.close(barrier=False)

    # For W=2: (2048 - 1) * 65504 - 1 = 134086687; 2048 * 65472 = 134086656 < 134086687 < 2048 * 65473 = 134088704
    for bad in (0, -1, 65473, 65504):
        with pytest.raises(ValueError, match="FP16 sum overflow guard"):
            _run_case(2, bad)
    for good in (1, 65471, 65472):
        _run_case(2, good)

    # For W=8: (2048 - 7) * 65504 - 1 = 133693663; 2048 * 65280 = 133693440 < 133693663 < 2048 * 65281 = 133695488
    with pytest.raises(ValueError, match="FP16 sum overflow guard"):
        _run_case(8, 65281)
    _run_case(8, 65280)


def test_p2_6_chunked_collectives_count_one_logical_call(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """P2-6 unit test: recursive chunked collectives increment kcert_certified_calls by 1."""
    import torch
    import torch.distributed as dist

    class _FakeCudaFlat:
        def __init__(self, n: int, dtype: Any, ptr: int = 0x1000000) -> None:
            self._n = n
            self.dtype = dtype
            self.shape = (n,)
            self._ptr = ptr
            self.is_cuda = True
            self.device = type("_D", (), {"index": 0})()

        def numel(self) -> int:
            return self._n

        def element_size(self) -> int:
            return int(torch.empty((), dtype=self.dtype).element_size())

        def is_contiguous(self) -> bool:
            return True

        def contiguous(self) -> Any:
            return self

        def reshape(self, *shape: Any) -> Any:
            return self

        def view(self, *args: Any) -> Any:
            if len(args) == 1 and args[0] == torch.uint8:
                return _FakeCudaFlat(self._n * self.element_size(), torch.uint8, self._ptr)
            return self

        def data_ptr(self) -> int:
            return self._ptr

        def __getitem__(self, sl: Any) -> Any:
            if isinstance(sl, slice):
                start = sl.start or 0
                stop = sl.stop if sl.stop is not None else self._n
                return _FakeCudaFlat(max(0, stop - start), self.dtype, self._ptr + start * self.element_size())
            return self

    class _FakeAlloc:
        def __init__(self, ptr: int) -> None:
            self.local_ptr = ptr
            self.peer_table_ptr = ptr

    class _FakePair:
        def __init__(self) -> None:
            self.stg_allocs = (_FakeAlloc(0x2000), _FakeAlloc(0x3000))
            self.out_allocs = (_FakeAlloc(0x4000), _FakeAlloc(0x5000))
            self.combined_tables = (_FakeCudaFlat(8, torch.int64, 0x6000), _FakeCudaFlat(8, torch.int64, 0x7000))

    class _FakePool:
        rank = 0
        world_size = 2
        device_id = 0

        def get_bank_pair(self, _b: int) -> tuple[Any, int]:
            return _FakePair(), 0

        def get_stg_bank_pair(self, _b: int) -> tuple[Any, int]:
            return _FakePair(), 0

        def acquire_signal_epoch(self, **_kw: Any) -> tuple[Any, Any, int]:
            return _FakeAlloc(0x8000), object(), 0

        def get_local_scratch_u8(self, _b: int) -> Any:
            return _FakeCudaFlat(64, torch.uint8, 0x9000)

    backend = KCertDistributedBackend(cache_dir=tmp_path / "p2_6_cache", transport="nvlink")
    backend._capabilities = frozenset({"allreduce_typed", "broadcast_bytes", "reduce_typed", "reducescatter_typed"})
    pool = _FakePool()
    monkeypatch.setattr(backend, "_resolve_group", lambda _g: ("pg", 0, 2, (0, 1)))
    monkeypatch.setattr(backend, "_get_pool_resolved", lambda *_a: pool)
    monkeypatch.setattr(backend, "_get_hot_kernel", lambda *_a, **_kw: (object(), object(), 1, 2))

    launch_counts = {"n": 0}

    def _count_launch(*_a: Any, **_kw: Any) -> None:
        launch_counts["n"] += 1

    monkeypatch.setattr(backend, "_fast_launch_5", _count_launch)
    monkeypatch.setattr(backend, "_fast_launch_6", _count_launch)

    # 1. Chunked all_reduce: 9M f32 elems (36 MiB) -> 5 <=8 MiB chunks, MUST count as 1 logical call!
    backend.all_reduce(_FakeCudaFlat(9 * 1024 * 1024, torch.float32), op=dist.ReduceOp.SUM)
    assert launch_counts["n"] == 5
    assert backend.stats()["kcert_certified_calls"] == 1

    # 2. Chunked broadcast: 20 MiB -> 3 chunks (8M + 8M + 4M), MUST count as +1 logical call!
    launch_counts["n"] = 0
    backend.broadcast(_FakeCudaFlat(20 * 1024 * 1024, torch.uint8), src=0)
    assert launch_counts["n"] == 3
    assert backend.stats()["kcert_certified_calls"] == 2

    # 3. Chunked reduce: 9M f32 elems (36 MiB, ws=2 -> 1M elems/chunk) -> 9 <=8 MiB chunks, MUST count as +1 logical call!
    launch_counts["n"] = 0
    backend.reduce(_FakeCudaFlat(9 * 1024 * 1024, torch.float32), dst=0, op=dist.ReduceOp.SUM)
    assert launch_counts["n"] == 9
    assert backend.stats()["kcert_certified_calls"] == 3

    # 4. Chunked reduce_scatter_tensor: 9M f32 elems (36 MiB) -> 5 <=8 MiB chunks, MUST count as +1 logical call!
    launch_counts["n"] = 0
    rs_in = _FakeCudaFlat(9 * 1024 * 1024, torch.float32, ptr=0x2000000)
    rs_out = _FakeCudaFlat(9 * 1024 * 1024 // 2, torch.float32, ptr=0x8000000)
    # 2D view helper for chunked reduce_scatter_tensor: input.contiguous().view(ws, out_elems)
    class _Fake2DView:
        def __init__(self, ws: int, cols: int) -> None:
            self._ws = ws
            self._cols = cols

        def __getitem__(self, key: Any) -> Any:
            _, col_sl = key
            sz = (col_sl.stop - col_sl.start)
            return _FakeCudaFlat(self._ws * sz, torch.float32, ptr=0x2000000 + col_sl.start * 4)

    orig_view = rs_in.view

    def _rs_view(*args: Any) -> Any:
        if len(args) == 2:
            return _Fake2DView(int(args[0]), int(args[1]))
        return orig_view(*args)

    rs_in.view = _rs_view  # type: ignore[method-assign]
    backend.reduce_scatter_tensor(rs_out, rs_in, op=dist.ReduceOp.SUM)
    assert launch_counts["n"] == 5
    assert backend.stats()["kcert_certified_calls"] == 4
    assert backend.stats()["ops_by_kind"] == {
        "all_reduce": 1,
        "broadcast": 1,
        "reduce": 1,
        "reduce_scatter_tensor": 1,
    }
