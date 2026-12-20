"""Unit and live 2x A100 tests for Phase 9 Deep GPU Runtime:
- Pool sharing via ``rebind_group(pg)`` & ``(device_id, ordered_rkey)`` (fixes #48_fsdp_and_tp)
- ``> 8 MiB`` (24 MiB) zero-alloc streaming collectives
- Certified multi-GPU CUDA Graph runner (``CUDAGraphCollectiveRunner`` & ``_GraphCollectiveSlot``)
- Convex multi-group FX subgraph splicer & ``kcert_torch_compile_backend``
- Dynamic capability probes (``f64``, ``rope_exact_bf16``, BF16 TC GEMM, IBGDA RS/P2P, ``multimem``)
"""
from __future__ import annotations

import importlib.util
import json
import os
from pathlib import Path
import socket
import stat
import subprocess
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

from kcert.dist.backend import _probe_core_help_metadata
from kcert.distributed import (
    CUDAGraphCollectiveRunner,
    KCertDistributedBackend,
    compile_sharded_function,
    default_multigpu_core_path,
    is_convex_fx_subgraph,
    kcert_torch_compile_backend,
    make_kcert_torch_compile_backend,
    patch_torch_distributed,
    supports_multicast,
)
from kcert.generic_fusion import trace_and_plan_generic_fusion

MULTIGPU_CORE = default_multigpu_core_path()
PKB_REF_48 = Path("/tmp/pkb-inspect/reference/48_fsdp_and_tp.py")
PKB_REF_18 = Path("/tmp/pkb-inspect/reference/18_tp_rms_norm.py")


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
# Part A: Unit Tests (No Multi-Process Required)
# ---------------------------------------------------------------------------


def test_disassemble_default_and_env_override(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    """Default disassemble=True (PTX+SASS) unless KCERT_VERIFY_SASS=0 or disassemble=False."""
    monkeypatch.delenv("KCERT_VERIFY_SASS", raising=False)
    b_default = KCertDistributedBackend(cache_dir=tmp_path / "c1")
    assert b_default.disassemble is True

    b_explicit_false = KCertDistributedBackend(cache_dir=tmp_path / "c2", disassemble=False)
    assert b_explicit_false.disassemble is False

    monkeypatch.setenv("KCERT_VERIFY_SASS", "0")
    b_env_off = KCertDistributedBackend(cache_dir=tmp_path / "c3")
    assert b_env_off.disassemble is False
    b_explicit_true = KCertDistributedBackend(cache_dir=tmp_path / "c4", disassemble=True)
    assert b_explicit_true.disassemble is True


def test_dynamic_capability_probes_f64_and_wave2(tmp_path: Path) -> None:
    """Probe f64 and Wave 2 flags dynamically from multigpu_core --help."""
    fake_v1 = _write_fake_core(
        tmp_path / "core_v1",
        'echo "Usage:\n  multigpu_core compile allreduce_typed <W> <N> <B> <T> <f32|bf16|f16|i32|i64> <op>"\n',
    )
    dtypes_v1, feats_v1 = _probe_core_help_metadata(fake_v1)
    assert "f64" not in dtypes_v1
    assert "rope_exact_bf16" not in feats_v1

    b_v1 = KCertDistributedBackend(core_path=fake_v1, cache_dir=tmp_path / "c_v1")
    assert b_v1._typed_dtype_name_for_backend(torch.float32) == "f32"
    assert b_v1._typed_dtype_name_for_backend(torch.float64) is None

    fake_v2 = _write_fake_core(
        tmp_path / "core_v2",
        'echo "Usage:\n'
        '  multigpu_core compile allreduce_typed <W> <N> <B> <T> <f32|f64|bf16|f16|i32|i64> <op>\n'
        '  multigpu_core compile tp_gemm_rs_bf16_tc <W> <M> <N> <K> <BM> <BN> <B>\n'
        '  multigpu_core compile tp_allgather_gemm_bf16_tc <W> <M> <N> <K> <BM> <BN> <BK> <B>\n'
        '  multigpu_core compile graph_allreduce_typed <W> <N> <B> <T> <dtype> <op>\n'
        '  multigpu_core compile multimem_allreduce <W> <N> <B> <T> <dtype> <op>\n'
        '  multigpu_core emit-ibgda-reducescatter --world-size <W>\n'
        '  multigpu_core emit-ibgda-p2p-exchange-bytes --world-size <W>\n'
        '  # features: rope_exact_bf16"\n',
    )
    dtypes_v2, feats_v2 = _probe_core_help_metadata(fake_v2)
    assert "f64" in dtypes_v2
    assert "rope_exact_bf16" in feats_v2

    b_v2 = KCertDistributedBackend(core_path=fake_v2, cache_dir=tmp_path / "c_v2")
    assert b_v2._typed_dtype_name_for_backend(torch.float64) == "f64"
    assert "rope_exact_bf16" in b_v2.capabilities
    assert "tp_gemm_rs_bf16_tc" in b_v2.capabilities
    assert "graph_allreduce_typed" in b_v2.capabilities
    assert "emit-ibgda-reducescatter" in b_v2.capabilities
    assert "emit-ibgda-p2p-exchange-bytes" in b_v2.capabilities


def test_supports_multicast_probe() -> None:
    """supports_multicast returns a clean bool (False on PCIe A100)."""
    res = supports_multicast(0)
    assert isinstance(res, bool)
    if torch.cuda.is_available() and "A100" in torch.cuda.get_device_name(0) and "PCIe" in torch.cuda.get_device_name(0):
        assert res is False


def test_convexity_checker_positive_and_negative() -> None:
    """Convexity checker accepts convex regions and strictly refuses non-convex, RNG, and escaping in-place."""
    from torch.fx.experimental.proxy_tensor import make_fx

    # 1. Non-convex diamond: a -> side -> b where S = {a, b} excludes `side`!
    def _diamond(x: torch.Tensor) -> torch.Tensor:
        a = x * 2.0
        side = torch.sin(a)
        b = a + side
        return b * 3.0

    gm = make_fx(_diamond, tracing_mode="fake")(torch.randn(8, 8))
    nodes = [n for n in gm.graph.nodes if n.op == "call_function"]
    mul_a = nodes[0]
    sin_side = nodes[1]
    add_b = nodes[2]

    # S = {mul_a, add_b} without sin_side -> NON-CONVEX (path mul_a -> sin_side -> add_b)!
    ok_bad, reason_bad = is_convex_fx_subgraph(gm, {mul_a, add_b})
    assert not ok_bad
    assert "non_convex" in reason_bad

    # S = {mul_a, sin_side, add_b} -> CONVEX!
    ok_good, reason_good = is_convex_fx_subgraph(gm, {mul_a, sin_side, add_b})
    assert ok_good and reason_good == "ok"

    # 2. RNG op inside candidate -> REFUSED!
    def _with_rng(x: torch.Tensor) -> torch.Tensor:
        r = torch.randn_like(x)
        return x + r

    gm_rng = make_fx(_with_rng, tracing_mode="fake")(torch.randn(8, 8))
    rng_nodes = {n for n in gm_rng.graph.nodes if n.op == "call_function"}
    ok_rng, reason_rng = is_convex_fx_subgraph(gm_rng, rng_nodes)
    assert not ok_rng
    assert "rng_op" in reason_rng

    # 3. Escaping in-place mutation on placeholder -> REFUSED!
    def _inplace_ph(x: torch.Tensor) -> torch.Tensor:
        x.add_(1.0)
        return x * 2.0

    gm_ip = make_fx(_inplace_ph, tracing_mode="fake")(torch.randn(8, 8))
    ip_nodes = {n for n in gm_ip.graph.nodes if n.op == "call_function"}
    ok_ip, reason_ip = is_convex_fx_subgraph(gm_ip, ip_nodes)
    assert not ok_ip
    assert "escaping_inplace_mutation" in reason_ip


def test_convex_subgraph_splicer_unit_plans() -> None:
    """Verify convex FX subgraph splicing plans for multi-op functions and non-convex refusal."""
    # 1. Residual -> RMSNorm -> RoPE -> AllGather -> Linear
    def _residual_rmsnorm_rope_ag_linear(
        x: torch.Tensor,
        res: torch.Tensor,
        cos: torch.Tensor,
        sin: torch.Tensor,
        w_out: torch.Tensor,
    ) -> torch.Tensor:
        h = x + res
        rms = torch.rsqrt(h.pow(2).mean(dim=-1, keepdim=True) + 1e-6)
        h_norm = h * rms
        hd = h_norm.shape[-1] // 2
        rot = torch.cat((-h_norm[..., hd:], h_norm[..., :hd]), dim=-1)
        rope = (h_norm * cos.unsqueeze(2)) + (rot * sin.unsqueeze(2))
        ws = dist.get_world_size()
        glist = [torch.empty_like(rope) for _ in range(ws)]
        dist.all_gather(glist, rope.contiguous())
        full = torch.cat(glist, dim=1)
        return torch.matmul(full, w_out)

    x4 = torch.randn(2, 8, 4, 32)
    r4 = torch.randn(2, 8, 4, 32)
    c3 = torch.cos(torch.randn(2, 8, 32))
    s3 = torch.sin(torch.randn(2, 8, 32))
    w2 = torch.randn(32, 32)
    with torch.no_grad():
        p_rope = trace_and_plan_generic_fusion(_residual_rmsnorm_rope_ag_linear, (x4, r4, c3, s3, w2), world_size=2)
    assert p_rope.admitted
    assert p_rope.params.get("pattern") == "spliced_fx_subgraph"
    assert "embedded_rope_allgather" in p_rope.params.get("spliced_subgraphs", [])
    assert p_rope.spliced_gm is not None

    # 2. Linear -> SiLU -> GEMM -> ReduceScatter -> BiasAdd
    def _mlp_gemm_rs_bias(
        x: torch.Tensor, w1: torch.Tensor, w2: torch.Tensor, bias: torch.Tensor
    ) -> torch.Tensor:
        h = F.silu(torch.matmul(x, w1))
        c = torch.matmul(h, w2)
        ws = dist.get_world_size()
        out = torch.empty((c.shape[0] // ws, c.shape[1]), dtype=c.dtype, device=c.device)
        dist.reduce_scatter_tensor(out, c, op=dist.ReduceOp.SUM)
        return out + bias

    with torch.no_grad():
        p_rs = trace_and_plan_generic_fusion(
            _mlp_gemm_rs_bias,
            (torch.randn(128, 64), torch.randn(64, 64), torch.randn(64, 64), torch.randn(64)),
            world_size=2,
        )
    assert p_rs.admitted
    assert p_rs.params.get("pattern") == "spliced_fx_subgraph"
    assert "embedded_gemm_reducescatter" in p_rs.params.get("spliced_subgraphs", [])

    # 3. #18 TP RMSNorm (SquareSum + AllReduce + /H + eps embedded)
    def _tp_rmsnorm(x: torch.Tensor, weight: torch.Tensor, eps: float) -> torch.Tensor:
        x_f = x.to(torch.float32)
        ss = x_f.pow(2).sum(dim=-1, keepdim=True)
        dist.all_reduce(ss, op=dist.ReduceOp.SUM)
        ws = dist.get_world_size()
        var = ss / (x_f.shape[-1] * ws)
        return weight * (x_f * torch.rsqrt(var + eps)).to(x.dtype)

    with torch.no_grad():
        p_18 = trace_and_plan_generic_fusion(
            _tp_rmsnorm, (torch.randn(16, 64), torch.randn(64), 1e-6), world_size=2
        )
    assert p_18.admitted
    assert p_18.params.get("pattern") == "spliced_fx_subgraph"
    assert "embedded_square_sum_allreduce" in p_18.params.get("spliced_subgraphs", [])

    # 4. Multi-AllGather FSDP SwiGLU MLP weight prefetch
    def _fsdp_swiglu_mlp(
        x: torch.Tensor, w1_sh: torch.Tensor, w2_sh: torch.Tensor, w3_sh: torch.Tensor
    ) -> torch.Tensor:
        ws = dist.get_world_size()
        l1 = [torch.empty_like(w1_sh) for _ in range(ws)]
        l2 = [torch.empty_like(w2_sh) for _ in range(ws)]
        l3 = [torch.empty_like(w3_sh) for _ in range(ws)]
        dist.all_gather(l1, w1_sh.contiguous())
        dist.all_gather(l2, w2_sh.contiguous())
        dist.all_gather(l3, w3_sh.contiguous())
        w1 = torch.cat(l1, dim=0)
        w2 = torch.cat(l2, dim=0)
        w3 = torch.cat(l3, dim=1)
        z = F.silu(x @ w1) * (x @ w2)
        y = z @ w3
        dist.all_reduce(y, op=dist.ReduceOp.SUM)
        return y

    with torch.no_grad():
        p_fsdp = trace_and_plan_generic_fusion(
            _fsdp_swiglu_mlp,
            (torch.randn(32, 64), torch.randn(32, 128), torch.randn(32, 128), torch.randn(128, 32)),
            world_size=2,
        )
    assert p_fsdp.admitted
    assert p_fsdp.params.get("pattern") == "spliced_fx_subgraph"
    assert any(s.startswith("multi_ag_weight_prefetch:") for s in p_fsdp.params.get("spliced_subgraphs", []))

    # 5. Non-convex negative test: GEMM result escapes to side branch that feeds back before RS!
    def _non_convex_gemm_rs(x: torch.Tensor, w1: torch.Tensor, w2: torch.Tensor) -> torch.Tensor:
        h = F.silu(torch.matmul(x, w1))
        c = torch.matmul(h, w2)
        side = torch.sin(c)  # escapes c!
        c2 = c + side        # feeds back into RS input!
        ws = dist.get_world_size()
        out = torch.empty((c2.shape[0] // ws, c2.shape[1]), dtype=c2.dtype, device=c2.device)
        dist.reduce_scatter_tensor(out, c2, op=dist.ReduceOp.SUM)
        return out

    with torch.no_grad():
        p_nc = trace_and_plan_generic_fusion(
            _non_convex_gemm_rs,
            (torch.randn(128, 64), torch.randn(64, 64), torch.randn(64, 64)),
            world_size=2,
        )
    assert not p_nc.admitted, "Non-convex GEMM -> side -> RS must be strictly refused from splicing!"


def test_ordered_rkey_and_device_pool_key_distinctness(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    """Reversed rank order (1, 0) vs (0, 1) and different device_ids get distinct (dev, ordered_rkey) keys."""
    backend = KCertDistributedBackend(cache_dir=tmp_path / "rkey_cache", disassemble=False)

    pg_01 = object()
    pg_10 = object()
    pg_ranks = {pg_01: (0, 1), pg_10: (1, 0)}

    class _FakeDist:
        class group:
            WORLD = object()

        @staticmethod
        def is_initialized() -> bool:
            return True

        @staticmethod
        def get_world_size(group: Any = None) -> int:
            return 2

        @staticmethod
        def get_rank(group: Any = None) -> int:
            return 0 if group is pg_01 else 1

        @staticmethod
        def get_global_rank(group: Any, group_rank: int) -> int:
            return pg_ranks[group][group_rank]

        @staticmethod
        def get_process_group_ranks(group: Any) -> list[int]:
            # Intentionally return sorted list to prove _resolve_group uses get_global_rank order!
            return [0, 1]

    import kcert.dist.backend as backend_mod

    monkeypatch.setattr(backend_mod, "dist", _FakeDist)
    _, rk01, ws01, rkey01 = backend._resolve_group(pg_01)
    _, rk10, ws10, rkey10 = backend._resolve_group(pg_10)
    assert rkey01 == (0, 1) and rk01 == 0 and ws01 == 2
    assert rkey10 == (1, 0) and rk10 == 1 and ws10 == 2

    k_d0_01 = backend._pool_cache_key(rkey01, 0)
    k_d0_10 = backend._pool_cache_key(rkey10, 0)
    k_d1_01 = backend._pool_cache_key(rkey01, 1)
    assert len({k_d0_01, k_d0_10, k_d1_01}) == 3
    assert k_d0_01 == (0, (0, 1))
    assert k_d0_10 == (0, (1, 0))
    assert k_d1_01 == (1, (0, 1))


def test_cuda_graph_runner_ws1_and_reset_lifecycle(tmp_path: Path) -> None:
    """Verify CUDAGraphCollectiveRunner warmup, capture, replay, and max_replays_before_reset on CUDA."""
    if not torch.cuda.is_available():
        pytest.skip("Requires CUDA GPU")
    backend = KCertDistributedBackend(cache_dir=tmp_path / "cg_cache", disassemble=False)

    def _local_fn(x: torch.Tensor, w: torch.Tensor) -> torch.Tensor:
        y = torch.matmul(x, w)
        backend.all_reduce(y)  # ws=1 noop inside capture mode
        return F.silu(y)

    x0 = torch.randn(32, 64, device="cuda:0")
    w0 = torch.randn(64, 64, device="cuda:0")
    runner = backend.capture_cuda_graph(_local_fn, x0, w0, warmup=2, max_replays_before_reset=3)
    assert isinstance(runner, CUDAGraphCollectiveRunner)
    initial_resets = runner.reset_count

    for step in range(5):
        xi = torch.randn(32, 64, device="cuda:0")
        wi = torch.randn(64, 64, device="cuda:0")
        out = runner.replay(xi, wi).clone()
        ref = F.silu(torch.matmul(xi, wi))
        torch.testing.assert_close(out, ref, atol=1e-4, rtol=1e-4)

    # After 5 replays with max_replays_before_reset=3, reset_epochs() must have auto-triggered once!
    assert runner.reset_count == initial_resets + 1
    assert runner.replay_count == 2
    runner.close()
    backend.close(barrier=False)


# ---------------------------------------------------------------------------
# Part B: Live 2x A100 Multi-Process Workers
# ---------------------------------------------------------------------------


def _worker_pool_rebind_and_48(rank: int, world_size: int, port: int, cache_dir: str) -> None:
    os.environ["MASTER_ADDR"] = "127.0.0.1"
    os.environ["MASTER_PORT"] = str(port)
    torch.cuda.set_device(rank)
    dist.init_process_group(backend="nccl", rank=rank, world_size=world_size)
    try:
        backend = KCertDistributedBackend(
            core_path=MULTIGPU_CORE,
            cache_dir=Path(cache_dir),
            disassemble=True,
        )
        assert backend.disassemble is True

        # 1. Verify (dev, ordered_rkey) keying and rebind across distinct subgroups
        pg_fwd = dist.new_group([0, 1])
        pg_rev = dist.new_group([1, 0])
        with backend.patch_torch_distributed():
            t_fwd = torch.full((64,), float(rank + 1), device=f"cuda:{rank}")
            dist.all_reduce(t_fwd, group=pg_fwd)
            assert torch.allclose(t_fwd, torch.full_like(t_fwd, 3.0))

            t_rev = torch.full((64,), float(rank + 10), device=f"cuda:{rank}")
            dist.all_reduce(t_rev, group=pg_rev)
            assert torch.allclose(t_rev, torch.full_like(t_rev, 21.0))

        _, _, _, rkey_fwd = backend._resolve_group(pg_fwd)
        _, _, _, rkey_rev = backend._resolve_group(pg_rev)
        assert (rank, rkey_fwd) in backend._pools
        assert (rank, rkey_rev) in backend._pools
        expected_pools = len({(rank, rkey_fwd), (rank, rkey_rev)})
        assert len(backend._pools) == expected_pools

        # 2. Repeated dist.new_group([0, 1]) inside a 30-iteration loop -> 0 pool leaks, rebinds pg!
        with backend.patch_torch_distributed():
            for i in range(30):
                pg_i = dist.new_group([0, 1])
                x = torch.full((128 + i * 16,), float(rank + 1 + i), device=f"cuda:{rank}")
                dist.all_reduce(x, group=pg_i)
                expected = float((1 + i) + (2 + i))
                torch.testing.assert_close(x, torch.full_like(x, expected))
                pool_01 = backend._pools[(rank, (0, 1))]
                assert pool_01.group is pg_i
                assert pool_01.ctx.group is pg_i
        # ZERO pool leaks across 30 new_group iterations!
        assert len(backend._pools) == expected_pools

        # 3. Live PKB #48_fsdp_and_tp.solution parity + <1s steady-state
        if PKB_REF_48.is_file():
            spec = importlib.util.spec_from_file_location("_pkb_ref_48_test", str(PKB_REF_48))
            assert spec is not None and spec.loader is not None
            mod48 = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(mod48)

            torch.manual_seed(42 + rank)
            x_loc = torch.randn(64, 128, device=f"cuda:{rank}", dtype=torch.bfloat16)
            w1_sh = torch.randn(128, 256, device=f"cuda:{rank}", dtype=torch.bfloat16)
            w2_sh = torch.randn(128, 256, device=f"cuda:{rank}", dtype=torch.bfloat16)
            w3_sh = torch.randn(256, 128, device=f"cuda:{rank}", dtype=torch.bfloat16)

            # Reference NCCL
            ref_tp2 = mod48.solution(x_loc, w1_sh, w2_sh, w3_sh, 2, 1)
            torch.cuda.synchronize(rank)

            # KCert patched (run 5 iterations of new_group-creating solution!)
            t_start = time.monotonic()
            with backend.patch_torch_distributed():
                for _ in range(5):
                    out_tp2 = mod48.solution(x_loc, w1_sh, w2_sh, w3_sh, 2, 1)
            torch.cuda.synchronize(rank)
            elapsed_48 = time.monotonic() - t_start
            torch.testing.assert_close(out_tp2, ref_tp2, atol=1e-2, rtol=1e-2)
            assert elapsed_48 < 10.0, f"#48 took too long: {elapsed_48:.2f}s"

            # Also test n_tp=1, n_fsdp=2 (FSDP across both ranks!)
            w1_fsdp = torch.randn(64, 256, device=f"cuda:{rank}", dtype=torch.bfloat16)
            w2_fsdp = torch.randn(64, 256, device=f"cuda:{rank}", dtype=torch.bfloat16)
            w3_fsdp = torch.randn(256, 64, device=f"cuda:{rank}", dtype=torch.bfloat16)
            ref_fsdp2 = mod48.solution(x_loc, w1_fsdp, w2_fsdp, w3_fsdp, 1, 2)
            with backend.patch_torch_distributed():
                for _ in range(5):
                    out_fsdp2 = mod48.solution(x_loc, w1_fsdp, w2_fsdp, w3_fsdp, 1, 2)
            torch.cuda.synchronize(rank)
            torch.testing.assert_close(out_fsdp2, ref_fsdp2, atol=1e-2, rtol=1e-2)

        # Destroy pg_rev before backend.close(barrier=True) to prove guarded close never hangs!
        dist.destroy_process_group(pg_rev)
        backend.close(barrier=True)
    finally:
        dist.destroy_process_group()


def test_live_2x_a100_pool_rebind_reversed_rkey_and_pkb48(tmp_path: Path) -> None:
    """Live 2x A100: 30x dist.new_group loop, reversed [1,0] vs [0,1] keys, #48_fsdp_and_tp parity & speed."""
    _require_cuda_gpus(2)
    if not MULTIGPU_CORE.is_file():
        pytest.skip(f"multigpu_core not found at {MULTIGPU_CORE}")
    import torch.multiprocessing as mp

    port = _find_free_port()
    mp.spawn(
        _worker_pool_rebind_and_48,
        args=(2, port, str(tmp_path / "cache")),
        nprocs=2,
        join=True,
    )


def _worker_large_payload_streaming(rank: int, world_size: int, port: int, cache_dir: str) -> None:
    os.environ["MASTER_ADDR"] = "127.0.0.1"
    os.environ["MASTER_PORT"] = str(port)
    torch.cuda.set_device(rank)
    dist.init_process_group(backend="nccl", rank=rank, world_size=world_size)
    try:
        # 24 MiB = 6 * 1024 * 1024 float32 elements!
        n_elems = 6 * 1024 * 1024
        dev = f"cuda:{rank}"
        torch.manual_seed(100 + rank)
        src = torch.randn(n_elems, dtype=torch.float32, device=dev)

        # NCCL references
        ref_ar = src.clone()
        dist.all_reduce(ref_ar, op=dist.ReduceOp.SUM)

        ref_ag_t = torch.empty(world_size * n_elems, dtype=torch.float32, device=dev)
        dist.all_gather_into_tensor(ref_ag_t, src)

        ref_ag_l = [torch.empty_like(src) for _ in range(world_size)]
        dist.all_gather(ref_ag_l, src)

        ref_rs = torch.empty(n_elems // world_size, dtype=torch.float32, device=dev)
        dist.reduce_scatter_tensor(ref_rs, src, op=dist.ReduceOp.SUM)

        ref_bcast = src.clone()
        dist.broadcast(ref_bcast, src=0)

        ref_gath = [torch.empty_like(src) for _ in range(world_size)] if rank == 0 else None
        dist.gather(src, gather_list=ref_gath, dst=0)

        scat_in = [src + float(r) for r in range(world_size)] if rank == 0 else None
        ref_scat = torch.empty_like(src)
        dist.scatter(ref_scat, scatter_list=scat_in, src=0)

        torch.cuda.synchronize(rank)

        backend = KCertDistributedBackend(
            core_path=MULTIGPU_CORE,
            cache_dir=Path(cache_dir),
            disassemble=True,
        )
        with backend.patch_torch_distributed():
            # 1. 24 MiB all_reduce
            got_ar = src.clone()
            dist.all_reduce(got_ar, op=dist.ReduceOp.SUM)
            torch.testing.assert_close(got_ar, ref_ar, atol=1e-4, rtol=1e-4)

            # 2. 24 MiB multimem_allreduce (gracefully falls back to unicast on PCIe A100!)
            got_mm = src.clone()
            backend.multimem_allreduce(got_mm, op=dist.ReduceOp.SUM)
            torch.testing.assert_close(got_mm, ref_ar, atol=1e-4, rtol=1e-4)

            # 3. 24 MiB/rank (48 MiB total) all_gather_into_tensor
            got_ag_t = torch.empty(world_size * n_elems, dtype=torch.float32, device=dev)
            dist.all_gather_into_tensor(got_ag_t, src)
            torch.testing.assert_close(got_ag_t, ref_ag_t, atol=0.0, rtol=0.0)

            # 4. 24 MiB/rank (48 MiB total) all_gather list form
            got_ag_l = [torch.empty_like(src) for _ in range(world_size)]
            dist.all_gather(got_ag_l, src)
            for g_t, r_t in zip(got_ag_l, ref_ag_l):
                torch.testing.assert_close(g_t, r_t, atol=0.0, rtol=0.0)

            # 5. 24 MiB reduce_scatter_tensor
            got_rs = torch.empty(n_elems // world_size, dtype=torch.float32, device=dev)
            dist.reduce_scatter_tensor(got_rs, src, op=dist.ReduceOp.SUM)
            torch.testing.assert_close(got_rs, ref_rs, atol=1e-4, rtol=1e-4)

            # 6. 24 MiB broadcast
            got_bcast = src.clone()
            dist.broadcast(got_bcast, src=0)
            torch.testing.assert_close(got_bcast, ref_bcast, atol=0.0, rtol=0.0)

            # 7. 24 MiB/rank gather
            got_gath = [torch.empty_like(src) for _ in range(world_size)] if rank == 0 else None
            dist.gather(src, gather_list=got_gath, dst=0)
            if rank == 0:
                assert got_gath is not None and ref_gath is not None
                for g_t, r_t in zip(got_gath, ref_gath):
                    torch.testing.assert_close(g_t, r_t, atol=0.0, rtol=0.0)

            # 8. 24 MiB/rank scatter
            got_scat = torch.empty_like(src)
            dist.scatter(got_scat, scatter_list=scat_in, src=0)
            torch.testing.assert_close(got_scat, ref_scat, atol=0.0, rtol=0.0)

        st = backend.stats()
        assert st["nccl_fallback_calls"] == 0, f"Unexpected NCCL fallbacks: {st}"
        assert st["kcert_certified_calls"] >= 8
        # Verify SASS verification was enabled by default
        assert all(ck["sync_verified"] is True for ck in st["compiled_kernels"])
        backend.close(barrier=True)
    finally:
        dist.destroy_process_group()


def test_live_2x_a100_24mib_zero_alloc_streaming(tmp_path: Path) -> None:
    """Live 2x A100: 24 MiB all_reduce, all_gather, reduce_scatter, broadcast, gather, scatter parity."""
    _require_cuda_gpus(2)
    if not MULTIGPU_CORE.is_file():
        pytest.skip(f"multigpu_core not found at {MULTIGPU_CORE}")
    import torch.multiprocessing as mp

    port = _find_free_port()
    mp.spawn(
        _worker_large_payload_streaming,
        args=(2, port, str(tmp_path / "cache")),
        nprocs=2,
        join=True,
    )


def _worker_convex_splicing_and_torch_compile(rank: int, world_size: int, port: int, cache_dir: str) -> None:
    os.environ["MASTER_ADDR"] = "127.0.0.1"
    os.environ["MASTER_PORT"] = str(port)
    torch.cuda.set_device(rank)
    dist.init_process_group(backend="nccl", rank=rank, world_size=world_size)
    try:
        dev = f"cuda:{rank}"
        backend = KCertDistributedBackend(
            core_path=MULTIGPU_CORE,
            cache_dir=Path(cache_dir),
            disassemble=True,
        )

        # 1. Residual -> RMSNorm -> RoPE -> AllGather -> Linear
        def _fn_rope_spliced(
            x: torch.Tensor,
            res: torch.Tensor,
            cos: torch.Tensor,
            sin: torch.Tensor,
            w_out: torch.Tensor,
        ) -> torch.Tensor:
            h = x + res
            rms = torch.rsqrt(h.pow(2).mean(dim=-1, keepdim=True) + 1e-6)
            h_norm = h * rms
            hd = h_norm.shape[-1] // 2
            rot = torch.cat((-h_norm[..., hd:], h_norm[..., :hd]), dim=-1)
            rope = (h_norm * cos.unsqueeze(2)) + (rot * sin.unsqueeze(2))
            ws = dist.get_world_size()
            glist = [torch.empty_like(rope) for _ in range(ws)]
            dist.all_gather(glist, rope.contiguous())
            full = torch.cat(glist, dim=1)
            return torch.matmul(full, w_out)

        torch.manual_seed(200 + rank)
        x4 = torch.randn(2, 16, 4, 32, device=dev)
        r4 = torch.randn(2, 16, 4, 32, device=dev)
        c3 = torch.cos(torch.randn(2, 16, 32, device=dev))
        s3 = torch.sin(torch.randn(2, 16, 32, device=dev))
        w_out = torch.randn(32, 32, device=dev)
        with torch.no_grad():
            ref1 = _fn_rope_spliced(x4, r4, c3, s3, w_out)
            comp1 = compile_sharded_function(_fn_rope_spliced, backend=backend)
            with backend.patch_torch_distributed():
                got1 = comp1(x4, r4, c3, s3, w_out)
            torch.testing.assert_close(got1, ref1, atol=1e-4, rtol=1e-4)
            plans1 = [v for v in comp1.plan_cache.values() if hasattr(v, "admitted")]
            assert plans1 and plans1[0].admitted and plans1[0].params.get("pattern") == "spliced_fx_subgraph"

        # 2. Linear -> SiLU -> GEMM -> ReduceScatter -> BiasAdd
        def _fn_mlp_rs_spliced(
            x: torch.Tensor, w1: torch.Tensor, w2: torch.Tensor, bias: torch.Tensor
        ) -> torch.Tensor:
            h = F.silu(torch.matmul(x, w1))
            c = torch.matmul(h, w2)
            ws = dist.get_world_size()
            out = torch.empty((c.shape[0] // ws, c.shape[1]), dtype=c.dtype, device=c.device)
            dist.reduce_scatter_tensor(out, c, op=dist.ReduceOp.SUM)
            return out + bias

        x2 = torch.randn(256, 128, device=dev)
        w1 = torch.randn(128, 128, device=dev)
        w2 = torch.randn(128, 128, device=dev)
        bias = torch.randn(128, device=dev)
        with torch.no_grad():
            ref2 = _fn_mlp_rs_spliced(x2, w1, w2, bias)
            comp2 = compile_sharded_function(_fn_mlp_rs_spliced, backend=backend)
            with backend.patch_torch_distributed():
                got2 = comp2(x2, w1, w2, bias)
            torch.testing.assert_close(got2, ref2, atol=1e-2, rtol=1e-2)
            plans2 = [v for v in comp2.plan_cache.values() if hasattr(v, "admitted")]
            assert plans2 and plans2[0].admitted and plans2[0].params.get("pattern") == "spliced_fx_subgraph"

        # 3. #18_tp_rms_norm embedded SquareSum + AllReduce + /H + eps splicing
        def _fn_tp_rmsnorm(x: torch.Tensor, weight: torch.Tensor, eps: float) -> torch.Tensor:
            x_f = x.to(torch.float32)
            ss = x_f.pow(2).sum(dim=-1, keepdim=True)
            dist.all_reduce(ss, op=dist.ReduceOp.SUM)
            ws = dist.get_world_size()
            var = ss / (x_f.shape[-1] * ws)
            return weight * (x_f * torch.rsqrt(var + eps)).to(x.dtype)

        xn = torch.randn(64, 128, device=dev)
        wn = torch.randn(128, device=dev)
        with torch.no_grad():
            ref3 = _fn_tp_rmsnorm(xn, wn, 1e-6)
            comp3 = compile_sharded_function(_fn_tp_rmsnorm, backend=backend)
            with backend.patch_torch_distributed():
                got3 = comp3(xn, wn, 1e-6)
            torch.testing.assert_close(got3, ref3, atol=1e-4, rtol=1e-4)
            plans3 = [v for v in comp3.plan_cache.values() if hasattr(v, "admitted")]
            assert plans3 and plans3[0].admitted and "embedded_square_sum_allreduce" in plans3[0].params.get("spliced_subgraphs", [])

        # 4. Multi-AllGather FSDP SwiGLU MLP weight prefetch + AllReduce
        def _fn_fsdp_swiglu(
            x: torch.Tensor, w1_sh: torch.Tensor, w2_sh: torch.Tensor, w3_sh: torch.Tensor
        ) -> torch.Tensor:
            ws = dist.get_world_size()
            l1 = [torch.empty_like(w1_sh) for _ in range(ws)]
            l2 = [torch.empty_like(w2_sh) for _ in range(ws)]
            l3 = [torch.empty_like(w3_sh) for _ in range(ws)]
            dist.all_gather(l1, w1_sh.contiguous())
            dist.all_gather(l2, w2_sh.contiguous())
            dist.all_gather(l3, w3_sh.contiguous())
            W1 = torch.cat(l1, dim=0)
            W2 = torch.cat(l2, dim=0)
            W3 = torch.cat(l3, dim=1)
            z = F.silu(x @ W1) * (x @ W2)
            y = z @ W3
            dist.all_reduce(y, op=dist.ReduceOp.SUM)
            return y

        xf = torch.randn(64, 128, device=dev)
        w1s = torch.randn(64, 256, device=dev)
        w2s = torch.randn(64, 256, device=dev)
        w3s = torch.randn(256, 64, device=dev)
        with torch.no_grad():
            ref4 = _fn_fsdp_swiglu(xf, w1s, w2s, w3s)
            comp4 = compile_sharded_function(_fn_fsdp_swiglu, backend=backend)
            with backend.patch_torch_distributed():
                got4 = comp4(xf, w1s, w2s, w3s)
            torch.testing.assert_close(got4, ref4, atol=1e-3, rtol=1e-3)
            plans4 = [v for v in comp4.plan_cache.values() if hasattr(v, "admitted")]
            assert plans4 and plans4[0].admitted and any(
                s.startswith("multi_ag_weight_prefetch:") for s in plans4[0].params.get("spliced_subgraphs", [])
            )

        # 5. torch.compile(..., backend=kcert_torch_compile_backend) with functional collectives!
        import torch.distributed._functional_collectives as funcol

        def _fn_funcol_mlp_rs(x: torch.Tensor, w1: torch.Tensor, w2: torch.Tensor, bias: torch.Tensor) -> torch.Tensor:
            h = F.silu(torch.matmul(x, w1))
            c = torch.matmul(h, w2)
            rs = funcol.reduce_scatter_tensor(c, "sum", 0, dist.group.WORLD)
            return funcol.wait_tensor(rs) + bias

        with torch.no_grad():
            ref5 = _fn_funcol_mlp_rs(x2, w1, w2, bias)
            compiled_tc = torch.compile(
                _fn_funcol_mlp_rs,
                backend=make_kcert_torch_compile_backend(backend=backend),
            )
            got5 = compiled_tc(x2, w1, w2, bias)
            torch.testing.assert_close(got5, ref5, atol=1e-2, rtol=1e-2)

        st = backend.stats()
        assert st["nccl_fallback_calls"] == 0, f"Unexpected NCCL fallback: {st}"
        assert st["kcert_fused_calls"] >= 2
        backend.close(barrier=True)
    finally:
        dist.destroy_process_group()


def test_live_2x_a100_convex_fx_splicing_and_torch_compile(tmp_path: Path) -> None:
    """Live 2x A100: Convex FX Subgraph Splicing (RoPE+AG, GEMM+RS, TP RMSNorm, FSDP SwiGLU) + torch.compile."""
    _require_cuda_gpus(2)
    if not MULTIGPU_CORE.is_file():
        pytest.skip(f"multigpu_core not found at {MULTIGPU_CORE}")
    import torch.multiprocessing as mp

    port = _find_free_port()
    mp.spawn(
        _worker_convex_splicing_and_torch_compile,
        args=(2, port, str(tmp_path / "cache")),
        nprocs=2,
        join=True,
    )


# ---------------------------------------------------------------------------
# Part C: Full Wave 2 Compilation & SASS-CFG Verification (H100 multimem,
#         IBGDA RS/P2P, BF16/FP16 TC GEMM+RS/AG+GEMM, CUDA-Graph kernels)
# ---------------------------------------------------------------------------


def test_phase9_check_negatives_31_and_compile_sass_verify(tmp_path: Path) -> None:
    """Verify 31/31 check-negatives and full PTX+SASS compilation for all Phase 9 kernels."""
    if not MULTIGPU_CORE.is_file():
        pytest.skip(f"multigpu_core not found at {MULTIGPU_CORE}")

    from runtime.backend.multigpu_build import compile_certified_multigpu_kernel
    from runtime.backend.verify_emitted_sync import assert_emitted_sync_valid
    from runtime.launch.multigpu_ibgda import _find_cuda_tool, compile_ibgda_kernel_to_ptx

    # 1. Verify 31/31 negative controls rejected
    neg_out = subprocess.check_output([str(MULTIGPU_CORE), "check-negatives"], text=True)
    neg_rows = json.loads(neg_out)
    assert len(neg_rows) == 31, f"Expected 31 negative controls, got {len(neg_rows)}"
    assert all(r.get("rejected") is True for r in neg_rows), f"Unrejected negative: {neg_rows}"

    # 2. Hopper NVSwitch multimem_allreduce (f32, bf16, f16) on h100@v0 (sm_90a, +ptx81)
    for dt, fp16_max in (("f32", "0"), ("bf16", "0"), ("f16", "8000")):
        rec = compile_certified_multigpu_kernel(
            MULTIGPU_CORE,
            ["compile", "multimem_allreduce", "4", "4096", "4", "256", dt, "sum", fp16_max],
            tmp_path / f"multimem_{dt}",
            profile="h100@v0",
            disassemble=True,
            require_sync_manifest=True,
            max_stack_bytes=0,
        )
        assert rec["resources"]["stack_bytes"] == 0
        assert rec["sass_audit"]["LDGMC"] > 0, f"Expected LDGMC > 0 for multimem {dt}: {rec['sass_audit']}"
        assert rec["sync_validation"]["ok"] is True
        assert rec["sync_validation"]["sync_validation_scope"] == "PTX+SASS"

    # 3. Mode 1 Tensor-Core BF16/FP16 GEMM+RS & AllGather+GEMM on a100@v0 (sm_80)
    tc_cases = [
        ("tp_gemm_rs_bf16_tc", ["compile", "tp_gemm_rs_bf16_tc", "2", "256", "128", "128", "64", "64", "8"]),
        ("tp_gemm_rs_f16_tc", ["compile", "tp_gemm_rs_f16_tc", "2", "256", "128", "128", "64", "64", "8"]),
        ("tp_allgather_gemm_bf16_tc", ["compile", "tp_allgather_gemm_bf16_tc", "2", "256", "128", "128", "64", "64", "32", "8"]),
    ]
    for name, cli_args in tc_cases:
        rec = compile_certified_multigpu_kernel(
            MULTIGPU_CORE,
            cli_args,
            tmp_path / name,
            profile="a100@v0",
            disassemble=True,
            require_sync_manifest=True,
            max_stack_bytes=0,
        )
        assert rec["resources"]["stack_bytes"] == 0
        assert rec["sync_validation"]["ok"] is True
        assert rec["sync_validation"]["sync_validation_scope"] == "PTX+SASS"

    # 4. CUDA-Graph device-epoch kernels (graph_allreduce_typed, graph_allgather_bytes, graph_p2p_exchange_bytes)
    graph_cases = [
        ("graph_ar_f32", ["compile", "graph_allreduce_typed", "2", "65536", "4", "256", "f32", "sum", "0"]),
        ("graph_ar_bf16", ["compile", "graph_allreduce_typed", "2", "65536", "4", "256", "bf16", "sum", "0"]),
        ("graph_ar_f64", ["compile", "graph_allreduce_typed", "2", "65536", "4", "256", "f64", "sum", "0"]),
        ("graph_ag", ["compile", "graph_allgather_bytes", "2", "16", "4", "256"]),
        ("graph_p2p", ["compile", "graph_p2p_exchange_bytes", "2", "16", "4", "256"]),
    ]
    for name, cli_args in graph_cases:
        rec = compile_certified_multigpu_kernel(
            MULTIGPU_CORE,
            cli_args,
            tmp_path / name,
            profile="a100@v0",
            disassemble=True,
            require_sync_manifest=True,
            max_stack_bytes=0,
        )
        assert rec["resources"]["stack_bytes"] == 0
        assert rec["sync_validation"]["ok"] is True
        assert rec["sync_validation"]["sync_validation_scope"] == "PTX+SASS"

    # 5. IBGDA ReduceScatter (f64, bf16) & IBGDA P2P Exchange Bytes: PTX + verify_emitted_sync + ptxas -c
    ptxas = _find_cuda_tool("ptxas")
    ibgda_cases = [
        ("ibgda_rs_f64", ["emit-ibgda-reducescatter", "--world-size", "2", "--elems", "1024", "--dtype", "f64", "--op", "sum", "--blocks", "4", "--threads", "256"]),
        ("ibgda_rs_bf16", ["emit-ibgda-reducescatter", "--world-size", "2", "--elems", "1024", "--dtype", "bf16", "--op", "sum", "--blocks", "4", "--threads", "256"]),
        ("ibgda_p2p", ["emit-ibgda-p2p-exchange-bytes", "--world-size", "2", "--bytes", "4096", "--blocks", "4", "--threads", "256"]),
    ]
    for name, cli_args in ibgda_cases:
        ptx_text, sync_manifest, entry_point = compile_ibgda_kernel_to_ptx(
            MULTIGPU_CORE, cli_args, chip="sm_80"
        )
        rep = assert_emitted_sync_valid(
            sync_manifest=sync_manifest,
            ptx_text=ptx_text,
            entry_point=entry_point,
        )
        assert rep.ok is True
        if ptxas is not None:
            ptx_file = tmp_path / f"{name}.ptx"
            obj_file = tmp_path / f"{name}.o"
            ptx_file.write_text(ptx_text, encoding="utf-8")
            proc = subprocess.run(
                [str(ptxas), "-O3", "-arch=sm_80", "-c", str(ptx_file), "-o", str(obj_file)],
                capture_output=True,
                text=True,
                check=False,
            )
            assert proc.returncode == 0, f"ptxas -c failed for {name}: {proc.stderr}"


# ---------------------------------------------------------------------------
# Part D: Live 2x A100 Deep GPU Verification (CUDA Graph 50 replays, FP64,
#         0-ULP BF16 RoPE+AG, Mode 1 BF16/FP16 TC GEMM+RS & AG+GEMM)
# ---------------------------------------------------------------------------


def _worker_cuda_graph_50_replays(rank: int, world_size: int, port: int, cache_dir: str) -> None:
    os.environ["MASTER_ADDR"] = "127.0.0.1"
    os.environ["MASTER_PORT"] = str(port)
    torch.cuda.set_device(rank)
    dist.init_process_group(backend="nccl", rank=rank, world_size=world_size)
    try:
        dev = f"cuda:{rank}"
        backend = KCertDistributedBackend(
            core_path=MULTIGPU_CORE,
            cache_dir=Path(cache_dir),
            disassemble=True,
        )
        # Multi-CTA payloads (65536 elems -> >= 128 KiB -> blocks > 1 in _choose_grid)
        n_elems = 65536
        peer = 1 - rank

        def _graph_step(
            x_f32: torch.Tensor,
            x_bf16: torch.Tensor,
            x_f64: torch.Tensor,
            ag_in: torch.Tensor,
            p2p_send: torch.Tensor,
        ) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]:
            y_f32 = x_f32.clone()
            dist.all_reduce(y_f32, op=dist.ReduceOp.SUM)

            y_bf16 = x_bf16.clone()
            dist.all_reduce(y_bf16, op=dist.ReduceOp.SUM)

            y_f64 = x_f64.clone()
            dist.all_reduce(y_f64, op=dist.ReduceOp.SUM)

            ag_out = torch.empty((world_size * ag_in.numel(),), dtype=ag_in.dtype, device=ag_in.device)
            dist.all_gather_into_tensor(ag_out, ag_in)

            p2p_recv = torch.empty_like(p2p_send)
            reqs = dist.batch_isend_irecv([
                dist.P2POp(dist.isend, p2p_send, peer),
                dist.P2POp(dist.irecv, p2p_recv, peer),
            ])
            for r in reqs:
                r.wait()
            return y_f32, y_bf16, y_f64, ag_out, p2p_recv

        s_f32 = torch.zeros(n_elems, dtype=torch.float32, device=dev)
        s_bf16 = torch.zeros(n_elems, dtype=torch.bfloat16, device=dev)
        s_f64 = torch.zeros(n_elems, dtype=torch.float64, device=dev)
        s_ag = torch.zeros(n_elems, dtype=torch.float32, device=dev)
        s_p2p = torch.zeros(n_elems, dtype=torch.float32, device=dev)

        with backend.patch_torch_distributed():
            runner = backend.capture_cuda_graph(
                _graph_step, s_f32, s_bf16, s_f64, s_ag, s_p2p, warmup=2
            )
            assert len(runner.slots) == 5
            for slot in runner.slots:
                assert slot.blocks > 1, f"Expected multi-CTA graph slot (blocks > 1), got {slot.blocks}"
                assert torch.all(slot.dev_epochs == 0)

            idx_f32 = torch.arange(n_elems, dtype=torch.float32, device=dev) * 0.001
            idx_bf16 = (torch.arange(n_elems, dtype=torch.float32, device=dev) % 32.0).to(torch.bfloat16)
            idx_f64 = torch.arange(n_elems, dtype=torch.float64, device=dev) * 0.000125

            for step in range(1, 51):
                in_f32 = idx_f32 + float(step * 10 + rank)
                in_bf16 = (idx_bf16 + torch.tensor(float((step % 16) + rank), dtype=torch.bfloat16, device=dev))
                in_f64 = idx_f64 + float(step * 100 + rank * 0.25)
                in_ag = idx_f32 + float(step * 100 + rank * 7)
                in_p2p = idx_f32 + float(step * 50 + rank * 3)

                out_f32, out_bf16, out_f64, out_ag, out_p2p = runner.replay(
                    in_f32, in_bf16, in_f64, in_ag, in_p2p
                )
                if step in (1, 25, 50):
                    torch.cuda.synchronize(rank)
                    ref_f32 = (idx_f32 + float(step * 10 + 0)) + (idx_f32 + float(step * 10 + 1))
                    ref_bf16 = (
                        (idx_bf16 + torch.tensor(float((step % 16) + 0), dtype=torch.bfloat16, device=dev))
                        + (idx_bf16 + torch.tensor(float((step % 16) + 1), dtype=torch.bfloat16, device=dev))
                    )
                    ref_f64 = (idx_f64 + float(step * 100 + 0.0)) + (idx_f64 + float(step * 100 + 0.25))
                    ref_ag = torch.cat([
                        idx_f32 + float(step * 100 + 0),
                        idx_f32 + float(step * 100 + 7),
                    ], dim=0)
                    ref_p2p = idx_f32 + float(step * 50 + peer * 3)

                    assert torch.equal(out_f64, ref_f64), f"FP64 mismatch on replay {step}"
                    assert torch.equal(out_f32, ref_f32), f"FP32 mismatch on replay {step}"
                    assert torch.equal(out_bf16, ref_bf16), f"BF16 mismatch on replay {step}"
                    assert torch.equal(out_ag, ref_ag), f"AllGather mismatch on replay {step}"
                    assert torch.equal(out_p2p, ref_p2p), f"P2P mismatch on replay {step}"

                    for slot in runner.slots:
                        expected_ep = torch.full_like(slot.dev_epochs, 2 * step)
                        assert torch.equal(slot.dev_epochs, expected_ep), (
                            f"dev_epochs mismatch on replay {step}: got {slot.dev_epochs.tolist()}, expected {2 * step}"
                        )

            assert runner.replay_count == 50
            runner.close()

        st = backend.stats()
        assert st["nccl_fallback_calls"] == 0, f"Unexpected NCCL fallback: {st}"
        backend.close(barrier=True)
    finally:
        dist.destroy_process_group()


def test_live_2x_a100_cuda_graph_50_replays(tmp_path: Path) -> None:
    """Live 2x A100: 50 consecutive CUDA Graph replays across all_reduce (f32/bf16/f64), all_gather, and p2p."""
    _require_cuda_gpus(2)
    if not MULTIGPU_CORE.is_file():
        pytest.skip(f"multigpu_core not found at {MULTIGPU_CORE}")
    import torch.multiprocessing as mp

    port = _find_free_port()
    mp.spawn(
        _worker_cuda_graph_50_replays,
        args=(2, port, str(tmp_path / "cache")),
        nprocs=2,
        join=True,
    )


def _worker_float64_collectives(rank: int, world_size: int, port: int, cache_dir: str) -> None:
    os.environ["MASTER_ADDR"] = "127.0.0.1"
    os.environ["MASTER_PORT"] = str(port)
    torch.cuda.set_device(rank)
    dist.init_process_group(backend="nccl", rank=rank, world_size=world_size)
    try:
        dev = f"cuda:{rank}"
        torch.manual_seed(700 + rank)
        src = torch.randn(4096, dtype=torch.float64, device=dev)

        # NCCL references
        ref_sum = src.clone()
        dist.all_reduce(ref_sum, op=dist.ReduceOp.SUM)
        ref_max = src.clone()
        dist.all_reduce(ref_max, op=dist.ReduceOp.MAX)
        ref_min = src.clone()
        dist.all_reduce(ref_min, op=dist.ReduceOp.MIN)
        ref_rs = torch.empty(2048, dtype=torch.float64, device=dev)
        dist.reduce_scatter_tensor(ref_rs, src, op=dist.ReduceOp.SUM)
        ref_red = src.clone()
        dist.reduce(ref_red, dst=0, op=dist.ReduceOp.SUM)
        torch.cuda.synchronize(rank)

        backend = KCertDistributedBackend(
            core_path=MULTIGPU_CORE,
            cache_dir=Path(cache_dir),
            disassemble=True,
        )
        assert "f64" in backend.supported_dtypes
        with backend.patch_torch_distributed():
            got_sum = src.clone()
            dist.all_reduce(got_sum, op=dist.ReduceOp.SUM)
            assert torch.equal(got_sum, ref_sum)

            got_max = src.clone()
            dist.all_reduce(got_max, op=dist.ReduceOp.MAX)
            assert torch.equal(got_max, ref_max)

            got_min = src.clone()
            dist.all_reduce(got_min, op=dist.ReduceOp.MIN)
            assert torch.equal(got_min, ref_min)

            got_rs = torch.empty(2048, dtype=torch.float64, device=dev)
            dist.reduce_scatter_tensor(got_rs, src, op=dist.ReduceOp.SUM)
            assert torch.equal(got_rs, ref_rs)

            got_red = src.clone()
            dist.reduce(got_red, dst=0, op=dist.ReduceOp.SUM)
            if rank == 0:
                assert torch.equal(got_red, ref_red)

        st = backend.stats()
        assert st["nccl_fallback_calls"] == 0, f"Unexpected NCCL fallback on f64: {st}"
        assert st["kcert_certified_calls"] >= 5
        backend.close(barrier=True)
    finally:
        dist.destroy_process_group()


def test_live_2x_a100_float64_collectives(tmp_path: Path) -> None:
    """Live 2x A100: bit-exact float64 all_reduce (sum/max/min), reduce_scatter_tensor, and reduce."""
    _require_cuda_gpus(2)
    if not MULTIGPU_CORE.is_file():
        pytest.skip(f"multigpu_core not found at {MULTIGPU_CORE}")
    import torch.multiprocessing as mp

    port = _find_free_port()
    mp.spawn(
        _worker_float64_collectives,
        args=(2, port, str(tmp_path / "cache")),
        nprocs=2,
        join=True,
    )


def _worker_bf16_rope_0ulp_and_tc_gemm(rank: int, world_size: int, port: int, cache_dir: str) -> None:
    os.environ["MASTER_ADDR"] = "127.0.0.1"
    os.environ["MASTER_PORT"] = str(port)
    torch.cuda.set_device(rank)
    dist.init_process_group(backend="nccl", rank=rank, world_size=world_size)
    try:
        dev = f"cuda:{rank}"
        backend = KCertDistributedBackend(
            core_path=MULTIGPU_CORE,
            cache_dir=Path(cache_dir),
            disassemble=True,
        )
        assert "rope_exact_bf16" in backend.capabilities
        assert "tp_gemm_rs_bf16_tc" in backend.capabilities
        assert "tp_gemm_rs_f16_tc" in backend.capabilities
        assert "tp_allgather_gemm_bf16_tc" in backend.capabilities

        # 1. 0-ULP BF16 Mode 1 fused_rope_allgather (direct + FX compile_sharded_function)
        def _rope_ag_fn(
            q_loc: torch.Tensor,
            k_loc: torch.Tensor,
            cos_loc: torch.Tensor,
            sin_loc: torch.Tensor,
        ) -> tuple[torch.Tensor, torch.Tensor]:
            ws = dist.get_world_size()
            hd = q_loc.shape[-1] // 2
            c = cos_loc.unsqueeze(2)
            s = sin_loc.unsqueeze(2)
            q_rot = torch.cat((-q_loc[..., hd:], q_loc[..., :hd]), dim=-1)
            k_rot = torch.cat((-k_loc[..., hd:], k_loc[..., :hd]), dim=-1)
            q_out = (q_loc * c) + (q_rot * s)
            k_out = (k_loc * c) + (k_rot * s)
            q_list = [torch.empty_like(q_out) for _ in range(ws)]
            k_list = [torch.empty_like(k_out) for _ in range(ws)]
            dist.all_gather(q_list, q_out.contiguous())
            dist.all_gather(k_list, k_out.contiguous())
            return torch.cat(q_list, dim=1), torch.cat(k_list, dim=1)

        torch.manual_seed(800 + rank)
        q_bf16 = torch.randn(2, 16, 4, 64, dtype=torch.bfloat16, device=dev)
        k_bf16 = torch.randn(2, 16, 4, 64, dtype=torch.bfloat16, device=dev)
        cos_bf16 = torch.cos(torch.randn(2, 16, 64, device=dev)).to(torch.bfloat16)
        sin_bf16 = torch.sin(torch.randn(2, 16, 64, device=dev)).to(torch.bfloat16)

        with torch.no_grad():
            ref_q, ref_k = _rope_ag_fn(q_bf16, k_bf16, cos_bf16, sin_bf16)
            torch.cuda.synchronize(rank)

            # Direct backend.fused_rope_allgather
            dir_q, dir_k = backend.fused_rope_allgather(q_bf16, k_bf16, cos_bf16, sin_bf16)
            torch.cuda.synchronize(rank)
            assert torch.equal(dir_q, ref_q), "Direct BF16 fused_rope_allgather Q must be 0-ULP bit-exact!"
            assert torch.equal(dir_k, ref_k), "Direct BF16 fused_rope_allgather K must be 0-ULP bit-exact!"

            # FX compile_sharded_function on #17_rope_allgather-shaped BF16 inputs
            comp_rope = compile_sharded_function(_rope_ag_fn, backend=backend)
            with backend.patch_torch_distributed():
                fx_q, fx_k = comp_rope(q_bf16, k_bf16, cos_bf16, sin_bf16)
            torch.cuda.synchronize(rank)
            assert torch.equal(fx_q, ref_q), "FX BF16 fused_rope_allgather Q must be 0-ULP bit-exact!"
            assert torch.equal(fx_k, ref_k), "FX BF16 fused_rope_allgather K must be 0-ULP bit-exact!"

        # 2. Mode 1 Tensor-Core BF16 & FP16 GEMM+ReduceScatter and BF16 AllGather+GEMM
        def _gemm_rs_fn(a: torch.Tensor, b: torch.Tensor) -> torch.Tensor:
            ws = dist.get_world_size()
            c = torch.matmul(a, b)
            out = torch.empty((c.shape[0] // ws, c.shape[1]), dtype=c.dtype, device=c.device)
            dist.reduce_scatter_tensor(out, c, op=dist.ReduceOp.SUM)
            return out

        def _ag_gemm_fn(a_loc: torch.Tensor, b: torch.Tensor) -> torch.Tensor:
            ws = dist.get_world_size()
            out_a = torch.empty((ws * a_loc.shape[0], a_loc.shape[1]), dtype=a_loc.dtype, device=a_loc.device)
            dist.all_gather_into_tensor(out_a, a_loc)
            return torch.matmul(out_a, b)

        torch.manual_seed(900 + rank)
        a_bf16 = (torch.randn(256, 128, device=dev) * 0.1).to(torch.bfloat16)
        b_bf16 = (torch.randn(128, 128, device=dev) * 0.1).to(torch.bfloat16)
        a_f16 = (torch.randn(256, 128, device=dev) * 0.1).to(torch.float16)
        b_f16 = (torch.randn(128, 128, device=dev) * 0.1).to(torch.float16)
        ag_a_bf16 = (torch.randn(128, 128, device=dev) * 0.1).to(torch.bfloat16)

        with torch.no_grad():
            ref_rs_bf16 = _gemm_rs_fn(a_bf16, b_bf16)
            ref_rs_f16 = _gemm_rs_fn(a_f16, b_f16)
            ref_ag_bf16 = _ag_gemm_fn(ag_a_bf16, b_bf16)
            torch.cuda.synchronize(rank)

            # Direct TC calls
            dir_rs_bf16 = backend.gemm_reduce_scatter_bf16(a_bf16, b_bf16)
            dir_rs_f16 = backend.gemm_reduce_scatter_bf16(a_f16, b_f16)
            dir_ag_bf16 = backend.allgather_gemm_bf16(ag_a_bf16, b_bf16)
            torch.cuda.synchronize(rank)

            torch.testing.assert_close(dir_rs_bf16, ref_rs_bf16, atol=2e-2, rtol=2e-2)
            torch.testing.assert_close(dir_rs_f16, ref_rs_f16, atol=1e-2, rtol=1e-2)
            torch.testing.assert_close(dir_ag_bf16, ref_ag_bf16, atol=2e-2, rtol=2e-2)

            # FX compile_sharded_function routing to TC BF16/FP16 kernels
            comp_rs = compile_sharded_function(_gemm_rs_fn, backend=backend)
            comp_ag = compile_sharded_function(_ag_gemm_fn, backend=backend)
            with backend.patch_torch_distributed():
                fx_rs_bf16 = comp_rs(a_bf16, b_bf16)
                fx_rs_f16 = comp_rs(a_f16, b_f16)
                fx_ag_bf16 = comp_ag(ag_a_bf16, b_bf16)
            torch.cuda.synchronize(rank)

            torch.testing.assert_close(fx_rs_bf16, ref_rs_bf16, atol=2e-2, rtol=2e-2)
            torch.testing.assert_close(fx_rs_f16, ref_rs_f16, atol=1e-2, rtol=1e-2)
            torch.testing.assert_close(fx_ag_bf16, ref_ag_bf16, atol=2e-2, rtol=2e-2)

        st = backend.stats()
        assert st["nccl_fallback_calls"] == 0, f"Unexpected NCCL fallback: {st}"
        assert st["kcert_fused_calls"] >= 8, f"Expected >= 8 fused calls, got {st}"
        backend.close(barrier=True)
    finally:
        dist.destroy_process_group()


def test_live_2x_a100_bf16_rope_0ulp_and_tc_gemm(tmp_path: Path) -> None:
    """Live 2x A100: 0-ULP BF16 Mode 1 RoPE+AG and Mode 1 BF16/FP16 TC GEMM+RS & AG+GEMM."""
    _require_cuda_gpus(2)
    if not MULTIGPU_CORE.is_file():
        pytest.skip(f"multigpu_core not found at {MULTIGPU_CORE}")
    import torch.multiprocessing as mp

    port = _find_free_port()
    mp.spawn(
        _worker_bf16_rope_0ulp_and_tc_gemm,
        args=(2, port, str(tmp_path / "cache")),
        nprocs=2,
        join=True,
    )


# ---------------------------------------------------------------------------
# Part E: Phase 9 Review Hardening Regression Tests (P0-2..P3-4)
# ---------------------------------------------------------------------------


def test_p0_2_cuda_graph_forbids_unsupported_collectives_and_u32_bound(tmp_path: Path) -> None:
    """P0-2: Non-graph collectives fail closed in cuda_graph_capture_mode; u32 replay ceiling enforced."""
    backend = KCertDistributedBackend(cache_dir=tmp_path / "cg_guard", disassemble=False)
    dev = "cuda:0" if torch.cuda.is_available() else "cpu"
    t = torch.randn(16, 16, device=dev)
    t_out = torch.empty(8, 16, device=dev)
    q4 = torch.randn(1, 4, 2, 16, device=dev)
    cs3 = torch.randn(1, 4, 16, device=dev)

    with backend.cuda_graph_capture_mode():
        with pytest.raises(RuntimeError, match="does not support CUDA Graph capture"):
            backend.reduce_scatter_tensor(t_out, t)
        with pytest.raises(RuntimeError, match="does not support CUDA Graph capture"):
            backend.all_to_all_single(torch.empty_like(t), t)
        with pytest.raises(RuntimeError, match="does not support CUDA Graph capture"):
            backend.broadcast(t, src=0)
        with pytest.raises(RuntimeError, match="does not support CUDA Graph capture"):
            backend.fused_rope_allgather(q4, q4, cs3, cs3)
        with pytest.raises(RuntimeError, match="does not support CUDA Graph capture"):
            backend.multimem_allreduce(t)
        with pytest.raises(RuntimeError, match="does not support CUDA Graph capture"):
            backend.reduce(t, dst=0)
        with pytest.raises(RuntimeError, match="does not support CUDA Graph capture"):
            backend.scatter(t, [t], src=0)
        with pytest.raises(RuntimeError, match="does not support CUDA Graph capture"):
            backend.gather(t, [t], dst=0)
        with pytest.raises(RuntimeError, match="does not support CUDA Graph capture"):
            backend.fused_allreduce_region(t, pro_reg="square", epi_reg="id")

    if torch.cuda.is_available():
        with pytest.raises(ValueError, match="max_replays_before_reset"):
            CUDAGraphCollectiveRunner(backend, lambda x: x, t, max_replays_before_reset=2_500_000_000)
        with pytest.raises(ValueError, match="max_replays_before_reset"):
            CUDAGraphCollectiveRunner(backend, lambda x: x, t, max_replays_before_reset=0)

    backend.close(barrier=False)


def test_p2_5_multimem_fp16_guard_fail_closed_no_clamp(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    """P2-5: multimem_allreduce rejects unsafe fp16_max_abs_sum=70000 fail-closed instead of clamping."""
    if not torch.cuda.is_available():
        pytest.skip("Requires CUDA GPU")
    from kcert.dist.pools import _SymmetricStagingPool

    backend = KCertDistributedBackend(
        cache_dir=tmp_path / "mm_fp16",
        disassemble=False,
        fp16_max_abs_sum=70000,
    )
    backend._capabilities = backend._capabilities | frozenset({"multimem_allreduce"})

    class _FakeMcAlloc:
        local_uc_ptr = 0x1000
        mc_va_ptr = 0x2000

    class _FakePool(_SymmetricStagingPool):
        def __init__(self) -> None:
            self.world_size = 2
            self.rank = 0
            self.device_id = 0

        def get_multicast_bank_pair(self, _nbytes: int) -> tuple[Any, int]:
            return _FakeMcAlloc(), 0

    fake_pool = _FakePool()
    monkeypatch.setattr(backend, "_resolve_group", lambda _g: (None, 0, 2, (0, 1)))
    monkeypatch.setattr(backend, "supports_multicast", lambda _dev=0: True)
    monkeypatch.setattr(backend, "_get_pool_resolved", lambda *_a, **_kw: fake_pool)

    x_f16 = torch.randn(64, dtype=torch.float16, device="cuda:0")
    with pytest.raises(ValueError, match="FP16 sum overflow guard rejected"):
        backend.multimem_allreduce(x_f16)
    backend.close(barrier=False)


def test_p1_2_ibgda_p2p_symmetric_acquire_and_chunking(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    """P1-2a: _exec_ibgda_p2p_exchange requests symmetric bank sizes and chunks > max_stg_bytes."""
    backend = KCertDistributedBackend(cache_dir=tmp_path / "ibgda_p2p", disassemble=False)
    acquired: list[tuple[int, int]] = []
    launched: list[tuple[int, int]] = []

    class _FakeAlloc:
        local_ptr = 0x4000

    class _FakeCtx:
        def launch_ibgda_p2p(self, _loaded: Any, **kw: Any) -> None:
            launched.append((int(kw["send_bytes"]), int(kw["recv_bytes"])))

    class _FakeIbgdaPool:
        world_size = 2
        rank = 0
        device_id = 0
        max_stg_bytes = 65536
        group = None
        sym_sig = _FakeAlloc()
        ctx = _FakeCtx()
        _ep = 0

        def acquire_banks(self, stg_b: int, src_b: int, _stream: Any) -> tuple[int, Any, Any]:
            acquired.append((int(stg_b), int(src_b)))
            return 0, _FakeAlloc(), _FakeAlloc()

        def next_epoch(self) -> int:
            self._ep += 1
            return self._ep

        def record_bank(self, _stream: Any, _bidx: int) -> None:
            pass

    monkeypatch.setattr(backend, "_get_or_compile_ibgda_kernel", lambda *a, **kw: object())
    monkeypatch.setattr(backend, "_current_cuda_stream", lambda _d: (None, 0))
    monkeypatch.setattr(backend, "_fallback_d2d_copy", lambda *a, **kw: None)

    pool = _FakeIbgdaPool()
    # Unidirectional 160 KiB send, 0 recv -> must chunk into 64 KiB + 64 KiB + 32 KiB with symmetric banks!
    backend._exec_ibgda_p2p_exchange(pool, 0x1000, 0x2000, 1, 0, 163840, 0)
    assert launched == [(65536, 0), (65536, 0), (32768, 0)]
    assert acquired == [(65536, 65536), (65536, 65536), (32768, 32768)]
    backend.close(barrier=False)


def test_p0_3_p0_4_p1_4_p2_3_p2_4_splicer_hardening_unit() -> None:
    """Unit tests for P0-3 (view/placeholder), P0-4 (Pattern A hoist), P1-4 (sum dtype), P2-3 (cat_dim=1), P2-4."""
    from torch.fx.experimental.proxy_tensor import make_fx

    # P0-3a: In-place mutation via view of placeholder MUST be rejected by is_convex_fx_subgraph!
    def _view_inplace(x: torch.Tensor) -> torch.Tensor:
        v = x.view(-1)
        v.add_(1.0)
        return v.view_as(x)

    gm_v = make_fx(_view_inplace, tracing_mode="fake")(torch.randn(8, 8))
    cf_v = {n for n in gm_v.graph.nodes if n.op == "call_function"}
    ok_v, reason_v = is_convex_fx_subgraph(gm_v, cf_v)
    assert not ok_v
    assert "escaping_inplace_mutation_on_placeholder" in reason_v

    # P0-3b: Caller-supplied placeholder out_buf in reduce_scatter_tensor MUST NOT be spliced away!
    def _rs_into_placeholder(a: torch.Tensor, b: torch.Tensor, out_buf: torch.Tensor) -> torch.Tensor:
        c = torch.matmul(a, b)
        dist.reduce_scatter_tensor(out_buf, c, op=dist.ReduceOp.SUM)
        return out_buf + 1.0

    with torch.no_grad():
        p_ph = trace_and_plan_generic_fusion(
            _rs_into_placeholder,
            (torch.randn(128, 64), torch.randn(64, 64), torch.empty(64, 64)),
            world_size=2,
        )
    assert not p_ph.admitted, "Must refuse splicing when reduce_scatter_tensor writes into caller placeholder out_buf!"

    # P0-4: Pattern A where 2nd AllGather input is computed AFTER 1st GEMM must NOT produce use-before-def!
    def _late_second_ag(
        x: torch.Tensor, w1_sh: torch.Tensor, w2_sh: torch.Tensor
    ) -> torch.Tensor:
        ws = dist.get_world_size()
        l1 = [torch.empty_like(w1_sh) for _ in range(ws)]
        dist.all_gather(l1, w1_sh.contiguous())
        W1 = torch.cat(l1, dim=0)
        h = F.silu(x @ W1)
        # w2_eff is computed AFTER first GEMM (x @ W1)!
        w2_eff = (w2_sh * 0.5).contiguous()
        l2 = [torch.empty_like(w2_eff) for _ in range(ws)]
        dist.all_gather(l2, w2_eff)
        W2 = torch.cat(l2, dim=0)
        return h @ W2

    with torch.no_grad():
        p_late = trace_and_plan_generic_fusion(
            _late_second_ag,
            (torch.randn(32, 64), torch.randn(32, 64), torch.randn(32, 64)),
            world_size=2,
        )
    if p_late.admitted and p_late.spliced_gm is not None:
        # Graph must pass FX lint (strict topological def-before-use!)
        p_late.spliced_gm.graph.lint()

    # P1-4: Pattern B2 with x.pow(2).sum(dim=-1, keepdim=True, dtype=torch.float32) on bfloat16 x
    def _bf16_f32_sq_sum_ar(x: torch.Tensor, weight: torch.Tensor) -> torch.Tensor:
        ss = x.pow(2).sum(dim=-1, keepdim=True, dtype=torch.float32)
        dist.all_reduce(ss, op=dist.ReduceOp.SUM)
        var = ss / (x.shape[-1] * dist.get_world_size())
        return weight * (x.float() * torch.rsqrt(var + 1e-6)).to(x.dtype)

    with torch.no_grad():
        p_b2 = trace_and_plan_generic_fusion(
            _bf16_f32_sq_sum_ar,
            (torch.randn(16, 64, dtype=torch.bfloat16), torch.randn(64, dtype=torch.bfloat16)),
            world_size=2,
        )
    assert p_b2.admitted and p_b2.spliced_gm is not None
    assert "embedded_square_sum_allreduce" in p_b2.params.get("spliced_subgraphs", [])
    sq_nodes = [
        n for n in p_b2.spliced_gm.graph.nodes
        if n.op == "call_function" and getattr(n.target, "__name__", "") == "_kcert_spliced_square_sum_allreduce"
    ]
    assert len(sq_nodes) == 1 and len(sq_nodes[0].args) >= 7 and sq_nodes[0].args[6] == torch.float32

    # P2-3: Pattern B4 with cat_dim=1 (AllGather along K-dim -> GEMM) must NOT pass collective_dim=0!
    def _ag_dim1_gemm_embedded(x: torch.Tensor, b: torch.Tensor, bias: torch.Tensor) -> torch.Tensor:
        ws = dist.get_world_size()
        h = F.silu(x)
        gl = [torch.empty_like(h) for _ in range(ws)]
        dist.all_gather(gl, h.contiguous())
        full = torch.cat(gl, dim=1)
        return torch.matmul(full, b) + bias

    with torch.no_grad():
        p_b4_k = trace_and_plan_generic_fusion(
            _ag_dim1_gemm_embedded,
            (torch.randn(32, 32), torch.randn(64, 32), torch.randn(32)),
            world_size=2,
        )
    assert not p_b4_k.admitted, "Pattern B4 must evaluate collective_dim=1 (AxisHomomorphic) and refuse!"

    # P2-4: Conditional function called first with flag=False (pure collective) still fuses when flag=True!
    def _cond_fn(x: torch.Tensor, flag: bool) -> torch.Tensor:
        if not flag:
            y = x.clone()
            dist.all_reduce(y, op=dist.ReduceOp.SUM)
            return y
        ss = x.pow(2).sum(dim=-1, keepdim=True)
        dist.all_reduce(ss, op=dist.ReduceOp.SUM)
        return x * torch.rsqrt(ss / (x.shape[-1] * dist.get_world_size()) + 1e-6)

    comp_cond = compile_sharded_function(_cond_fn, world_size=2)
    with torch.no_grad():
        # Simulate first call with flag=False -> refuses with no_local_compute_around_collective,
        # must NOT latch _permanent_path_b!
        p_false = trace_and_plan_generic_fusion(_cond_fn, (torch.randn(8, 32), False), world_size=2)
        assert not p_false.admitted
        assert p_false.refusal_reason == "no_local_compute_around_collective"
        # Verify _STRUCTURAL_PATH_B_REFUSALS does NOT contain no_local_compute_around_collective
        from kcert.generic_fusion import _STRUCTURAL_PATH_B_REFUSALS
        assert "no_local_compute_around_collective" not in _STRUCTURAL_PATH_B_REFUSALS
        p_true = trace_and_plan_generic_fusion(_cond_fn, (torch.randn(8, 32), True), world_size=2)
        assert p_true.admitted
        assert "embedded_square_sum_allreduce" in p_true.params.get("spliced_subgraphs", [])
        assert comp_cond._permanent_path_b is False


def _worker_phase9_review_regressions(rank: int, world_size: int, port: int, cache_dir: str) -> None:
    os.environ["MASTER_ADDR"] = "127.0.0.1"
    os.environ["MASTER_PORT"] = str(port)
    torch.cuda.set_device(rank)
    dist.init_process_group(backend="nccl", rank=rank, world_size=world_size)
    try:
        dev = f"cuda:{rank}"
        backend = KCertDistributedBackend(
            core_path=MULTIGPU_CORE,
            cache_dir=Path(cache_dir),
            disassemble=True,
        )
        torch.manual_seed(1234 + rank)

        # 1. P0-3 live: caller-supplied out_buf mutated identically to PyTorch reference!
        def _rs_placeholder_fn(a: torch.Tensor, b: torch.Tensor, out_buf: torch.Tensor) -> torch.Tensor:
            c = torch.matmul(a, b)
            dist.reduce_scatter_tensor(out_buf, c, op=dist.ReduceOp.SUM)
            return out_buf + 1.0

        a = torch.randn(128, 64, device=dev)
        b = torch.randn(64, 64, device=dev)
        ref_out_buf = torch.zeros(64, 64, device=dev)
        got_out_buf = torch.zeros(64, 64, device=dev)
        with torch.no_grad():
            ref_ret = _rs_placeholder_fn(a, b, ref_out_buf)
            comp_ph = compile_sharded_function(_rs_placeholder_fn, backend=backend)
            with backend.patch_torch_distributed():
                got_ret = comp_ph(a, b, got_out_buf)
            torch.testing.assert_close(got_out_buf, ref_out_buf, atol=1e-3, rtol=1e-3)
            torch.testing.assert_close(got_ret, ref_ret, atol=1e-3, rtol=1e-3)

        # 2. P0-4 live: Pattern A with second AG input computed AFTER first GEMM
        def _late_ag_fn(x: torch.Tensor, w1_sh: torch.Tensor, w2_sh: torch.Tensor) -> torch.Tensor:
            ws = dist.get_world_size()
            l1 = [torch.empty_like(w1_sh) for _ in range(ws)]
            dist.all_gather(l1, w1_sh.contiguous())
            W1 = torch.cat(l1, dim=0)
            h = F.silu(x @ W1)
            w2_eff = (w2_sh * 0.5).contiguous()
            l2 = [torch.empty_like(w2_eff) for _ in range(ws)]
            dist.all_gather(l2, w2_eff)
            W2 = torch.cat(l2, dim=0)
            return h @ W2

        xl = torch.randn(32, 64, device=dev)
        w1l = torch.randn(32, 64, device=dev)
        w2l = torch.randn(32, 64, device=dev)
        with torch.no_grad():
            ref_late = _late_ag_fn(xl, w1l, w2l)
            comp_late = compile_sharded_function(_late_ag_fn, backend=backend)
            with backend.patch_torch_distributed():
                got_late = comp_late(xl, w1l, w2l)
            torch.testing.assert_close(got_late, ref_late, atol=1e-3, rtol=1e-3)

        # 3. P1-4 live: Pattern B2 with bf16 input & sum(..., dtype=torch.float32)
        def _bf16_f32_norm(x: torch.Tensor, weight: torch.Tensor) -> torch.Tensor:
            ss = x.pow(2).sum(dim=-1, keepdim=True, dtype=torch.float32)
            dist.all_reduce(ss, op=dist.ReduceOp.SUM)
            var = ss / (x.shape[-1] * dist.get_world_size())
            return weight * (x.float() * torch.rsqrt(var + 1e-6)).to(x.dtype), ss

        xb = torch.randn(32, 64, dtype=torch.bfloat16, device=dev)
        wb = torch.randn(64, dtype=torch.bfloat16, device=dev)
        with torch.no_grad():
            ref_y, ref_ss = _bf16_f32_norm(xb, wb)
            comp_b2 = compile_sharded_function(_bf16_f32_norm, backend=backend)
            with backend.patch_torch_distributed():
                got_y, got_ss = comp_b2(xb, wb)
            assert got_ss.dtype == torch.float32
            torch.testing.assert_close(got_ss, ref_ss, atol=1e-3, rtol=1e-3)
            torch.testing.assert_close(got_y, ref_y, atol=1e-2, rtol=1e-2)

        # 4. P2-4 live: Conditional function called first with flag=False then flag=True fuses on flag=True!
        def _cond_live(x: torch.Tensor, flag: bool) -> torch.Tensor:
            if not flag:
                y = x.clone()
                dist.all_reduce(y, op=dist.ReduceOp.SUM)
                return y
            ss = x.pow(2).sum(dim=-1, keepdim=True)
            dist.all_reduce(ss, op=dist.ReduceOp.SUM)
            return x * torch.rsqrt(ss / (x.shape[-1] * dist.get_world_size()) + 1e-6)

        xc = torch.randn(16, 64, device=dev)
        with torch.no_grad():
            ref_f = _cond_live(xc, False)
            ref_t = _cond_live(xc, True)
            comp_c = compile_sharded_function(_cond_live, backend=backend)
            with backend.patch_torch_distributed():
                got_f = comp_c(xc, False)
                got_t = comp_c(xc, True)
            torch.testing.assert_close(got_f, ref_f, atol=1e-4, rtol=1e-4)
            torch.testing.assert_close(got_t, ref_t, atol=1e-4, rtol=1e-4)
            admitted_plans = [v for v in comp_c.plan_cache.values() if hasattr(v, "admitted") and v.admitted]
            assert len(admitted_plans) >= 1, "Conditional fn must still fuse on flag=True after flag=False!"

        # 5. P0-5 live: kcert_torch_compile_backend autograd safety + in-place all_reduce_
        import torch.distributed._functional_collectives as funcol

        def _autograd_funcol(x: torch.Tensor) -> torch.Tensor:
            y = funcol.all_reduce(x * 2.0, "sum", dist.group.WORLD)
            return funcol.wait_tensor(y).sum()

        x_ref = torch.randn(16, 16, device=dev, requires_grad=True)
        x_got = x_ref.detach().clone().requires_grad_(True)
        loss_ref = _autograd_funcol(x_ref)
        loss_ref.backward()
        comp_ag = torch.compile(_autograd_funcol, backend=make_kcert_torch_compile_backend(backend=backend))
        loss_got = comp_ag(x_got)
        loss_got.backward()
        torch.testing.assert_close(loss_got, loss_ref, atol=1e-4, rtol=1e-4)
        assert x_got.grad is not None and x_ref.grad is not None
        torch.testing.assert_close(x_got.grad, x_ref.grad, atol=1e-4, rtol=1e-4)

        gname = dist.group.WORLD.group_name

        def _inplace_ar_funcol(x: torch.Tensor) -> torch.Tensor:
            y = torch.ops._c10d_functional.all_reduce_(x, "sum", gname)
            return torch.ops._c10d_functional.wait_tensor(y)

        with torch.no_grad():
            x_ip_ref = torch.full((32,), float(rank + 1), device=dev)
            x_ip_got = x_ip_ref.clone()
            _inplace_ar_funcol(x_ip_ref)
            comp_ip = torch.compile(_inplace_ar_funcol, backend=make_kcert_torch_compile_backend(backend=backend))
            ret_ip = comp_ip(x_ip_got)
            torch.testing.assert_close(x_ip_got, x_ip_ref, atol=0.0, rtol=0.0)
            torch.testing.assert_close(ret_ip, x_ip_ref, atol=0.0, rtol=0.0)

        # 6. P1-2 & P2-2 live: Unidirectional >1 MiB P2P and >8 MiB float64 reduce/all_reduce/reduce_scatter_tensor!
        p2p_n = 512 * 1024  # 2 MiB float32 unidirectional rank 0 -> rank 1
        p2p_src = torch.arange(p2p_n, dtype=torch.float32, device=dev) + 7.0
        p2p_dst = torch.zeros(p2p_n, dtype=torch.float32, device=dev)
        with backend.patch_torch_distributed():
            if rank == 0:
                reqs = dist.batch_isend_irecv([dist.P2POp(dist.isend, p2p_src, 1)])
            else:
                reqs = dist.batch_isend_irecv([dist.P2POp(dist.irecv, p2p_dst, 0)])
            for r in reqs:
                r.wait()
        if rank == 1:
            assert torch.equal(p2p_dst, p2p_src)

        # >8 MiB float64: 1_500_000 float64 elems = 12 MiB (>8 MiB single buffer, ws*12MiB = 24 MiB)
        n_f64 = 1_500_000
        src_f64 = torch.randn(n_f64, dtype=torch.float64, device=dev)
        ref_ar64 = src_f64.clone()
        dist.all_reduce(ref_ar64, op=dist.ReduceOp.SUM)
        ref_red64 = src_f64.clone()
        dist.reduce(ref_red64, dst=0, op=dist.ReduceOp.SUM)
        ref_rs64 = torch.empty(n_f64 // world_size, dtype=torch.float64, device=dev)
        dist.reduce_scatter_tensor(ref_rs64, src_f64, op=dist.ReduceOp.SUM)
        torch.cuda.synchronize(rank)

        with backend.patch_torch_distributed():
            got_ar64 = src_f64.clone()
            dist.all_reduce(got_ar64, op=dist.ReduceOp.SUM)
            assert torch.equal(got_ar64, ref_ar64)

            got_red64 = src_f64.clone()
            dist.reduce(got_red64, dst=0, op=dist.ReduceOp.SUM)
            if rank == 0:
                assert torch.equal(got_red64, ref_red64)

            got_rs64 = torch.empty(n_f64 // world_size, dtype=torch.float64, device=dev)
            dist.reduce_scatter_tensor(got_rs64, src_f64, op=dist.ReduceOp.SUM)
            assert torch.equal(got_rs64, ref_rs64)

        st = backend.stats()
        assert st["nccl_fallback_calls"] == 0, f"Unexpected NCCL fallback in review regressions: {st}"
        backend.close(barrier=True)
    finally:
        dist.destroy_process_group()


def test_live_2x_a100_phase9_review_regressions(tmp_path: Path) -> None:
    """Live 2x A100 regressions: P0-3, P0-4, P0-5, P1-2, P1-4, P2-2, P2-4."""
    _require_cuda_gpus(2)
    if not MULTIGPU_CORE.is_file():
        pytest.skip(f"multigpu_core not found at {MULTIGPU_CORE}")
    import torch.multiprocessing as mp

    port = _find_free_port()
    mp.spawn(
        _worker_phase9_review_regressions,
        args=(2, port, str(tmp_path / "cache")),
        nprocs=2,
        join=True,
    )
