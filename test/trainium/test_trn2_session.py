#!/usr/bin/env python3
"""End-to-end KCert Session(..., target="trn2@v0") and NKI ISA simulator tests.

Verifies KCert's unified ``lower_tile`` / ``"tile.compile"`` pipeline on Trainium2 (``trn2@v0``):
1. Forward compatibility: all 4 ``trn1@v0`` anchor workloads (GEMM, RMSNorm, Softmax,
   3-stage Fused Online SDPA) run unchanged on ``Session(..., target="trn2@v0")``, pass
   ``lifecycle_manifest`` verification against ``nc_arch="nc_v3"``, and match FP64 NumPy
   in ``NeuronCoreSim(nc_arch="nc_v3")``.
2. ``TileSchedule(spmd_lnc2=True, ...)`` (2-core SPMD with ``nl.program_id(0)`` +
   ``nisa.core_barrier``) end-to-end on even & odd M shapes in ``NeuronCoreSim(nc_arch="nc_v3", lnc=2)``.
3. FP8 ``f8E4M3FN`` GEMM with ``TileSchedule(fp8_double_row=True, ...)`` (OCP ``nl.float8_e4m3fn`` +
   ``perf_mode=nisa.matmul_perf_mode.double_row``) end-to-end in ``NeuronCoreSim(nc_arch="nc_v3")``.
4. Fail-closed negative controls:
   - ``trn1@v0`` rejects ``spmd_lnc2=True`` and ``fp8_double_row=True``;
   - ``a100@v0`` and ``h100@v0`` reject ``tile.compile``;
   - ``allowed_policies=("exact",)`` rejects systolic LNC=2 and FP8 GEMMs;
   - legacy ``trn.*`` families and CUDA/Hopper emitters are rejected on ``trn2@v0``;
   - ``validate_nki_source(..., nc_arch="nc_v2")`` rejects ``core_barrier`` and SBUF offsets
     above 196,608 B while ``nc_arch="nc_v3"`` accepts them.
"""
from __future__ import annotations

from pathlib import Path
import sys
import tempfile
from typing import Any
import numpy as np
import pytest

ROOT = Path(__file__).resolve().parents[2]
for _p in (ROOT, ROOT / "test" / "tile", ROOT / "test" / "trainium"):
    if str(_p) not in sys.path:
        sys.path.insert(0, str(_p))

from kcert import Session, TileSchedule, lower_tile  # noqa: E402
from kcert.diagnostics import Rejected  # noqa: E402
from kcert.hopper import emit_hopper_wgmma  # noqa: E402
from runtime.backend.neuron_nki import (  # noqa: E402
    NkiValidationError,
    validate_nki_source,
)
import nki_isa_sim as sim  # noqa: E402
import scf_workloads as sw  # noqa: E402
from test_trn1_session import (  # noqa: E402
    NKI_BOUNDED_THEOREM,
    TILE_POLICIES,
    _assert_nki_stage_receipt,
    _load_nki_kernel_in_sim,
)


# ---------------------------------------------------------------------------
# 1. Forward Compatibility: All 4 trn1@v0 Anchor Workloads Unchanged on trn2@v0
# ---------------------------------------------------------------------------

def test_trn1_bf16_gemm_unchanged_on_trn2() -> None:
    m, n, k = 150, 190, 140
    mlir, contract = sw.make_gemm_program(m, n, k, in_dtype="bf16", out_dtype="f32")
    s = Session(mlir, contract, target="trn2@v0", allowed_policies=TILE_POLICIES)
    s2 = lower_tile(s, "gemm", schedule=TileSchedule(psum_banks=8), symbol="trn2_fwd_gemm")
    with tempfile.TemporaryDirectory() as tmp:
        receipt = s2.build(tmp)
        nki_src = _assert_nki_stage_receipt(
            receipt.stages[0], expected_symbol="trn2_fwd_gemm", nc_arch="nc_v3"
        )

    rng = np.random.default_rng(201)
    a = rng.standard_normal((m, k), dtype=np.float32) * 0.25
    b = rng.standard_normal((k, n), dtype=np.float32) * 0.25
    with sim.NeuronCoreSim(nc_arch="nc_v3").activate():
        fn = _load_nki_kernel_in_sim(nki_src, "trn2_fwd_gemm")
        got = sim.to_numpy_fp32(
            fn(sim.as_hbm_tensor(a, sim.nl.bfloat16), sim.as_hbm_tensor(b, sim.nl.bfloat16))
        )

    ref = sim.round_to_bf16_fp32(a).astype(np.float64) @ sim.round_to_bf16_fp32(b).astype(np.float64)
    assert not np.any(np.isnan(got))
    assert float(np.max(np.abs(got.astype(np.float64) - ref))) < 1e-3


def test_trn1_rmsnorm_unchanged_on_trn2() -> None:
    m, n = 96, 200
    mlir, contract = sw.make_rmsnorm_program(m, n, eps=1e-6, in_dtype="f32", out_dtype="f32")
    s = Session(mlir, contract, target="trn2@v0", allowed_policies=TILE_POLICIES)
    s2 = lower_tile(s, "rmsnorm", symbol="trn2_fwd_rms")
    with tempfile.TemporaryDirectory() as tmp:
        receipt = s2.build(tmp)
        nki_src = _assert_nki_stage_receipt(
            receipt.stages[0], expected_symbol="trn2_fwd_rms", nc_arch="nc_v3"
        )

    rng = np.random.default_rng(202)
    x = rng.standard_normal((m, n), dtype=np.float32) * 0.5
    w = rng.uniform(0.5, 1.5, size=(1, n)).astype(np.float32)
    with sim.NeuronCoreSim(nc_arch="nc_v3", enforce_lut_domains=True).activate():
        fn = _load_nki_kernel_in_sim(nki_src, "trn2_fwd_rms")
        got = sim.to_numpy_fp32(
            fn(sim.as_hbm_tensor(x, sim.nl.float32), sim.as_hbm_tensor(w, sim.nl.float32))
        )

    x64 = x.astype(np.float64)
    ref = x64 / np.sqrt(np.mean(x64 * x64, axis=1, keepdims=True) + 1e-6) * w.astype(np.float64)
    assert not np.any(np.isnan(got))
    assert float(np.max(np.abs(got.astype(np.float64) - ref))) < 1e-4


def test_trn1_online_softmax_unchanged_on_trn2() -> None:
    m, n = 80, 160
    mlir, contract = sw.make_softmax_program(m, n, in_dtype="f32", out_dtype="f32")
    s = Session(mlir, contract, target="trn2@v0", allowed_policies=TILE_POLICIES)
    s2 = lower_tile(s, "softmax", symbol="trn2_fwd_softmax")
    with tempfile.TemporaryDirectory() as tmp:
        receipt = s2.build(tmp)
        nki_src = _assert_nki_stage_receipt(
            receipt.stages[0], expected_symbol="trn2_fwd_softmax", nc_arch="nc_v3"
        )

    rng = np.random.default_rng(203)
    x = rng.standard_normal((m, n), dtype=np.float32) * 2.0
    with sim.NeuronCoreSim(nc_arch="nc_v3").activate():
        fn = _load_nki_kernel_in_sim(nki_src, "trn2_fwd_softmax")
        got = sim.to_numpy_fp32(fn(sim.as_hbm_tensor(x, sim.nl.float32)))

    x64 = x.astype(np.float64)
    e = np.exp(x64 - np.max(x64, axis=1, keepdims=True))
    ref = e / np.sum(e, axis=1, keepdims=True)
    assert not np.any(np.isnan(got))
    assert float(np.max(np.abs(got.astype(np.float64) - ref))) < 1e-4


def test_trn1_fused_online_sdpa_unchanged_on_trn2() -> None:
    m, n, d = 64, 140, 64
    scale = 0.125
    mlir, contract = sw.make_sdpa_pipeline(
        1, 1, 1, m, n, d, causal=False, scale=scale, in_dtype="bf16", out_dtype="f32"
    )
    s = Session(mlir, contract, target="trn2@v0", allowed_policies=TILE_POLICIES)
    s2 = lower_tile(s, ["bmm_qk", "softmax", "bmm_pv"], symbol="trn2_fwd_sdpa")
    with tempfile.TemporaryDirectory() as tmp:
        receipt = s2.build(tmp)
        nki_src = _assert_nki_stage_receipt(
            receipt.stages[0], expected_symbol="trn2_fwd_sdpa", nc_arch="nc_v3"
        )

    rng = np.random.default_rng(204)
    q = rng.standard_normal((m, d), dtype=np.float32) * 0.4
    k_mat = rng.standard_normal((n, d), dtype=np.float32) * 0.4
    v = rng.standard_normal((n, d), dtype=np.float32) * 0.4
    with sim.NeuronCoreSim(nc_arch="nc_v3").activate():
        fn = _load_nki_kernel_in_sim(nki_src, "trn2_fwd_sdpa")
        got = sim.to_numpy_fp32(
            fn(
                sim.as_hbm_tensor(q, sim.nl.bfloat16),
                sim.as_hbm_tensor(k_mat, sim.nl.bfloat16),
                sim.as_hbm_tensor(v, sim.nl.bfloat16),
            )
        )

    q64 = sim.round_to_bf16_fp32(q).astype(np.float64)
    k64 = sim.round_to_bf16_fp32(k_mat).astype(np.float64)
    v64 = sim.round_to_bf16_fp32(v).astype(np.float64)
    scores = (q64 @ k64.T) * scale
    p = np.exp(scores - np.max(scores, axis=1, keepdims=True))
    p = p / np.sum(p, axis=1, keepdims=True)
    ref = sim.round_to_bf16_fp32(p.astype(np.float32)).astype(np.float64) @ v64
    assert not np.any(np.isnan(got))
    assert float(np.max(np.abs(got.astype(np.float64) - ref))) < 1e-2


# ---------------------------------------------------------------------------
# 2. trn2@v0 LNC=2 Dual-Core SPMD BF16 GEMM + nisa.core_barrier
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("m,n,k", [(256, 256, 128), (193, 190, 150)])
def test_trn2_lnc2_bf16_gemm_end_to_end(m: int, n: int, k: int) -> None:
    sym = f"trn2_lnc2_gemm_{m}x{n}x{k}"
    mlir, contract = sw.make_gemm_program(m, n, k, in_dtype="bf16", out_dtype="f32")
    s = Session(mlir, contract, target="trn2@v0", allowed_policies=TILE_POLICIES)
    s2 = lower_tile(
        s,
        "gemm",
        schedule=TileSchedule(spmd_lnc2=True, psum_banks=8, double_buffer=True),
        symbol=sym,
    )
    with tempfile.TemporaryDirectory() as tmp:
        receipt = s2.build(tmp)
        st = receipt.stages[0]
        nki_src = _assert_nki_stage_receipt(
            st, expected_symbol=sym, expected_theorem=NKI_BOUNDED_THEOREM, nc_arch="nc_v3"
        )
        assert "core_barrier" in st["validation"]["nisa_ops"]
        assert st["lifecycle_manifest"]["lnc_cores"] == 2

    assert "nl.program_id(0)" in nki_src
    assert "nisa.core_barrier(" in nki_src

    rng = np.random.default_rng(300 + m)
    a = rng.standard_normal((m, k), dtype=np.float32) * 0.25
    b = rng.standard_normal((k, n), dtype=np.float32) * 0.25
    core_sim = sim.NeuronCoreSim(nc_arch="nc_v3", lnc=2)
    with core_sim.activate():
        fn = _load_nki_kernel_in_sim(nki_src, sym)
        got = sim.to_numpy_fp32(
            fn(sim.as_hbm_tensor(a, sim.nl.bfloat16), sim.as_hbm_tensor(b, sim.nl.bfloat16))
        )

    assert core_sim.core_barrier_count == 2
    ref = sim.round_to_bf16_fp32(a).astype(np.float64) @ sim.round_to_bf16_fp32(b).astype(np.float64)
    assert not np.any(np.isnan(got))
    assert float(np.max(np.abs(got.astype(np.float64) - ref))) < 1e-3


# ---------------------------------------------------------------------------
# 3. trn2@v0 OCP float8_e4m3fn double_row GEMM
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("m,n,k", [(128, 256, 256), (96, 180, 200), (64, 128, 96)])
def test_trn2_fp8_double_row_gemm_end_to_end(m: int, n: int, k: int) -> None:
    sym = f"trn2_fp8_dr_{m}x{n}x{k}"
    mlir, contract = sw.make_gemm_program(m, n, k, in_dtype="f8E4M3FN", out_dtype="f32")
    s = Session(mlir, contract, target="trn2@v0", allowed_policies=TILE_POLICIES)
    s2 = lower_tile(
        s,
        "gemm",
        schedule=TileSchedule(fp8_double_row=True, psum_banks=8, double_buffer=True),
        symbol=sym,
    )
    with tempfile.TemporaryDirectory() as tmp:
        receipt = s2.build(tmp)
        nki_src = _assert_nki_stage_receipt(
            receipt.stages[0], expected_symbol=sym, expected_theorem=NKI_BOUNDED_THEOREM, nc_arch="nc_v3"
        )

    assert "nl.float8_e4m3fn" in nki_src
    assert "perf_mode=nisa.matmul_perf_mode.double_row" in nki_src

    rng = np.random.default_rng(400 + k)
    a = rng.uniform(-2.0, 2.0, size=(m, k)).astype(np.float32)
    b = rng.uniform(-2.0, 2.0, size=(k, n)).astype(np.float32)
    with sim.NeuronCoreSim(nc_arch="nc_v3").activate():
        fn = _load_nki_kernel_in_sim(nki_src, sym)
        got = sim.to_numpy_fp32(
            fn(
                sim.as_hbm_tensor(a, sim.nl.float8_e4m3fn),
                sim.as_hbm_tensor(b, sim.nl.float8_e4m3fn),
            )
        )

    ref = sim.round_to_fp8_e4m3fn_fp32(a).astype(np.float64) @ sim.round_to_fp8_e4m3fn_fp32(b).astype(np.float64)
    assert not np.any(np.isnan(got))
    assert float(np.max(np.abs(got.astype(np.float64) - ref))) < 5e-2


# ---------------------------------------------------------------------------
# 4. Fail-Closed Negative Controls
# ---------------------------------------------------------------------------

def test_trn1_rejects_trn2_only_schedules() -> None:
    mlir, contract = sw.make_gemm_program(128, 128, 128, in_dtype="bf16", out_dtype="f32")
    s = Session(mlir, contract, target="trn1@v0", allowed_policies=TILE_POLICIES)
    with pytest.raises(Rejected):
        lower_tile(s, "gemm", schedule=TileSchedule(spmd_lnc2=True), symbol="bad_lnc2_on_trn1")
    with pytest.raises(Rejected):
        lower_tile(s, "gemm", schedule=TileSchedule(fp8_double_row=True), symbol="bad_fp8_on_trn1")


@pytest.mark.parametrize("cuda_target", ["a100@v0", "h100@v0"])
def test_cuda_targets_reject_tile_compile_schedules(cuda_target: str) -> None:
    mlir, contract = sw.make_gemm_program(64, 64, 64, in_dtype="bf16", out_dtype="f32")
    s = Session(mlir, contract, target=cuda_target, allowed_policies=TILE_POLICIES)
    with pytest.raises(Rejected):
        lower_tile(s, "gemm", symbol="cuda_rej")
    with pytest.raises(Rejected):
        lower_tile(s, "gemm", schedule=TileSchedule(spmd_lnc2=True), symbol="cuda_rej_lnc2")


def test_trn2_rejects_missing_policy_legacy_families_and_cuda_emitters() -> None:
    mlir, contract = sw.make_gemm_program(64, 64, 64, in_dtype="bf16", out_dtype="f32")
    s_exact = Session(mlir, contract, target="trn2@v0", allowed_policies=("exact",))
    with pytest.raises(Rejected):
        lower_tile(s_exact, "gemm", schedule=TileSchedule(spmd_lnc2=True), symbol="pol_rej_lnc2")
    with pytest.raises(Rejected):
        lower_tile(s_exact, "gemm", policy="exact", symbol="pol_rej_exact")

    s_full = Session(mlir, contract, target="trn2@v0", allowed_policies=TILE_POLICIES)
    with pytest.raises(Rejected) as exc_leg:
        s_full.lower_subgraph("trn.lnc2_bf16_gemm", m=64, n=64, k=64)
    assert exc_leg.value.code == "unknown_subgraph_family"

    with pytest.raises(Rejected):
        emit_hopper_wgmma("fp16-ss", 64, 16, 16, target="trn2@v0", symbol="bad_wgmma")


def test_validator_ncv2_vs_ncv3_rules() -> None:
    sbuf_224k_src = """import nki
import nki.language as nl
import nki.isa as nisa

@nki.jit
def big_sbuf_kernel(x_hbm):
    # Offset 200000 B fits in 229,376 B (nc_v3) but exceeds 196,608 B (nc_v2)
    t = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 200000))
    nisa.memset(t, value=0.0)
"""
    with pytest.raises(NkiValidationError):
        validate_nki_source(sbuf_224k_src, nc_arch="nc_v2")
    val = validate_nki_source(sbuf_224k_src, nc_arch="nc_v3")
    assert val["nc_arch"] == "nc_v3"

    barrier_src = """import nki
import nki.language as nl
import nki.isa as nisa

@nki.jit
def barrier_kernel():
    t = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 0))
    nisa.core_barrier(data=t, cores=(0, 1))
"""
    with pytest.raises(NkiValidationError):
        validate_nki_source(barrier_src, nc_arch="nc_v2")
    validate_nki_source(barrier_src, nc_arch="nc_v3")
