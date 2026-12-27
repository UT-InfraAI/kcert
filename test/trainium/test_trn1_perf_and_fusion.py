#!/usr/bin/env python3
"""End-to-end Trainium performance schedules, BF16 output, and multi-stage fusion tests.

Migrated to KCert's unified ``scf.for -> ScratchpadTileIR`` compiler via ``lower_tile``:
- 2x2 superblock SBUF double-buffered BF16 GEMM (f32 and bf16 output)
- BF16 output on RMSNorm and Online Softmax
- Wide-KV (512-wide) 3-stage Fused Online SDPA (f32 and bf16 output)
- Multi-stage fused ``[add, rmsnorm, gemm]`` (aligned + ragged, f32 and bf16 output)
- Multi-stage fused ``[bmm, softmax]`` (aligned + ragged + multi-tile, f32 and bf16 output)
- ``trn2@v0`` BF16 output regressions (``spmd_lnc2=True`` and ``fp8_double_row=True``)
- Fail-closed negative controls (``policy="exact"`` on contractions, wrong target,
  legacy family names, bogus ``scf.for`` body).
"""
from __future__ import annotations

from pathlib import Path
import sys
import tempfile
import numpy as np
import pytest

ROOT = Path(__file__).resolve().parents[2]
for _p in (ROOT, ROOT / "test" / "tile", ROOT / "test" / "trainium"):
    if str(_p) not in sys.path:
        sys.path.insert(0, str(_p))

from kcert import Session, TileSchedule, lower_tile  # noqa: E402
from kcert.diagnostics import Rejected  # noqa: E402
import nki_isa_sim as sim  # noqa: E402
import scf_workloads as sw  # noqa: E402
from test_trn1_session import (  # noqa: E402
    TILE_POLICIES,
    _assert_nki_stage_receipt,
    _bogus_gemm_mlir,
    _load_nki_kernel_in_sim,
)


# ---------------------------------------------------------------------------
# 1. 2x2 Superblock Double-Buffered BF16 GEMM (f32 and bf16 output)
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("out_dtype", ["f32", "bf16"])
def test_trn1_bf16_gemm_2x2_pingpong(out_dtype: str) -> None:
    m, n, k = 256, 1024, 256
    mlir, contract = sw.make_gemm_program(m, n, k, in_dtype="bf16", out_dtype=out_dtype)
    s = Session(mlir, contract, target="trn1@v0", device="trn1:0", allowed_policies=TILE_POLICIES)
    s2 = lower_tile(
        s,
        "gemm",
        schedule=TileSchedule(superblock_m=2, superblock_n=2, double_buffer=True, psum_banks=8),
        symbol="kcert_gemm_2x2_pp",
    )

    with tempfile.TemporaryDirectory() as tmp:
        receipt = s2.build(Path(tmp))
        code = _assert_nki_stage_receipt(receipt.stages[0], expected_symbol="kcert_gemm_2x2_pp")
        assert "psum_00" in code and "psum_11" in code
        if out_dtype == "bf16":
            assert "dtype=nl.bfloat16, buffer=nl.shared_hbm" in code
        else:
            assert "dtype=nl.float32, buffer=nl.shared_hbm" in code

    rng = np.random.default_rng(101)
    a_np = rng.uniform(-1.0, 1.0, size=(m, k)).astype(np.float32)
    b_np = rng.uniform(-1.0, 1.0, size=(k, n)).astype(np.float32)
    kernel = _load_nki_kernel_in_sim(code, "kcert_gemm_2x2_pp")

    core = sim.NeuronCoreSim(nc_arch="nc_v2")
    with core.activate():
        out_hbm = kernel(
            sim.as_hbm_tensor(a_np, sim.nl.bfloat16),
            sim.as_hbm_tensor(b_np, sim.nl.bfloat16),
        )
        assert out_hbm.dtype is (sim.nl.bfloat16 if out_dtype == "bf16" else sim.nl.float32)
        got = sim.to_numpy_fp32(out_hbm)

    ref = (
        sim.round_to_bf16_fp32(a_np).astype(np.float64)
        @ sim.round_to_bf16_fp32(b_np).astype(np.float64)
    )
    assert not np.any(np.isnan(got))
    if out_dtype == "bf16":
        assert np.all(np.abs(got.astype(np.float64) - ref) <= (1.0 / 128.0) * np.abs(ref) + 1e-3)
    else:
        assert float(np.max(np.abs(got.astype(np.float64) - ref))) < 1e-3


# ---------------------------------------------------------------------------
# 2. BF16 Output on RMSNorm and Online Softmax
# ---------------------------------------------------------------------------

def test_trn1_rmsnorm_bf16_io() -> None:
    m, n = 130, 140
    mlir, contract = sw.make_rmsnorm_program(m, n, eps=1e-6, in_dtype="f32", out_dtype="bf16")
    s = Session(mlir, contract, target="trn1@v0", device="trn1:0", allowed_policies=TILE_POLICIES)
    s2 = lower_tile(s, "rmsnorm", symbol="kcert_rms_bf16")
    with tempfile.TemporaryDirectory() as tmp:
        receipt = s2.build(Path(tmp))
        code = _assert_nki_stage_receipt(receipt.stages[0], expected_symbol="kcert_rms_bf16")
        assert "dtype=nl.bfloat16, buffer=nl.shared_hbm" in code

    rng = np.random.default_rng(102)
    x_np = rng.uniform(-2.0, 2.0, size=(m, n)).astype(np.float32)
    w_np = rng.uniform(0.5, 1.5, size=(1, n)).astype(np.float32)
    kernel = _load_nki_kernel_in_sim(code, "kcert_rms_bf16")

    core = sim.NeuronCoreSim(nc_arch="nc_v2", enforce_lut_domains=True)
    with core.activate():
        out_hbm = kernel(
            sim.as_hbm_tensor(x_np, sim.nl.float32),
            sim.as_hbm_tensor(w_np, sim.nl.float32),
        )
        assert out_hbm.dtype is sim.nl.bfloat16
        got = sim.to_numpy_fp32(out_hbm)

    x64 = x_np.astype(np.float64)
    ref = x64 / np.sqrt(np.mean(x64 * x64, axis=1, keepdims=True) + 1e-6) * w_np.astype(np.float64)
    assert not np.any(np.isnan(got))
    assert float(np.max(np.abs(got.astype(np.float64) - ref))) < 3e-2


def test_trn1_online_softmax_bf16_io() -> None:
    m, n = 70, 200
    mlir, contract = sw.make_softmax_program(m, n, in_dtype="f32", out_dtype="bf16")
    s = Session(mlir, contract, target="trn1@v0", device="trn1:0", allowed_policies=TILE_POLICIES)
    s2 = lower_tile(s, "softmax", symbol="kcert_sm_bf16")
    with tempfile.TemporaryDirectory() as tmp:
        receipt = s2.build(Path(tmp))
        code = _assert_nki_stage_receipt(receipt.stages[0], expected_symbol="kcert_sm_bf16")
        assert "dtype=nl.bfloat16, buffer=nl.shared_hbm" in code

    rng = np.random.default_rng(103)
    x_np = rng.uniform(-4.0, 4.0, size=(m, n)).astype(np.float32)
    kernel = _load_nki_kernel_in_sim(code, "kcert_sm_bf16")

    core = sim.NeuronCoreSim(nc_arch="nc_v2")
    with core.activate():
        out_hbm = kernel(sim.as_hbm_tensor(x_np, sim.nl.float32))
        assert out_hbm.dtype is sim.nl.bfloat16
        got = sim.to_numpy_fp32(out_hbm)

    x64 = x_np.astype(np.float64)
    ex = np.exp(x64 - np.max(x64, axis=1, keepdims=True))
    ref = ex / np.sum(ex, axis=1, keepdims=True)
    assert not np.any(np.isnan(got))
    assert float(np.max(np.abs(got.astype(np.float64) - ref))) < 1e-2


# ---------------------------------------------------------------------------
# 3. Wide-KV (512-Wide) 3-Stage Fused Online SDPA (512x512x128, f32 & bf16)
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("out_dtype", ["f32", "bf16"])
def test_trn1_sdpa_512_tile(out_dtype: str) -> None:
    m, n, d = 512, 512, 128
    scale = 1.0 / 11.0
    mlir, contract = sw.make_sdpa_pipeline(
        1, 1, 1, m, n, d, causal=False, scale=scale, in_dtype="bf16", out_dtype=out_dtype
    )
    s = Session(mlir, contract, target="trn1@v0", device="trn1:0", allowed_policies=TILE_POLICIES)
    s2 = lower_tile(s, ["bmm_qk", "softmax", "bmm_pv"], symbol="kcert_sdpa_512")

    with tempfile.TemporaryDirectory() as tmp:
        receipt = s2.build(Path(tmp))
        code = _assert_nki_stage_receipt(receipt.stages[0], expected_symbol="kcert_sdpa_512")
        assert "(128, 512)" in code

    rng = np.random.default_rng(104)
    q_np = rng.uniform(-0.8, 0.8, size=(m, d)).astype(np.float32)
    k_np = rng.uniform(-0.8, 0.8, size=(n, d)).astype(np.float32)
    v_np = rng.uniform(-0.8, 0.8, size=(n, d)).astype(np.float32)
    kernel = _load_nki_kernel_in_sim(code, "kcert_sdpa_512")

    core = sim.NeuronCoreSim(nc_arch="nc_v2")
    with core.activate():
        out_hbm = kernel(
            sim.as_hbm_tensor(q_np, sim.nl.bfloat16),
            sim.as_hbm_tensor(k_np, sim.nl.bfloat16),
            sim.as_hbm_tensor(v_np, sim.nl.bfloat16),
        )
        assert out_hbm.dtype is (sim.nl.bfloat16 if out_dtype == "bf16" else sim.nl.float32)
        got = sim.to_numpy_fp32(out_hbm)

    q64 = sim.round_to_bf16_fp32(q_np).astype(np.float64)
    k64 = sim.round_to_bf16_fp32(k_np).astype(np.float64)
    v64 = sim.round_to_bf16_fp32(v_np).astype(np.float64)
    scores = (q64 @ k64.T) * scale
    ex = np.exp(scores - np.max(scores, axis=1, keepdims=True))
    probs = ex / np.sum(ex, axis=1, keepdims=True)
    ref = sim.round_to_bf16_fp32(probs.astype(np.float32)).astype(np.float64) @ v64
    assert not np.any(np.isnan(got))
    assert float(np.max(np.abs(got.astype(np.float64) - ref))) < (2e-2 if out_dtype == "bf16" else 1e-2)


# ---------------------------------------------------------------------------
# 4. Multi-Stage Fused [add, rmsnorm, gemm] (aligned + ragged, f32 & bf16)
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("shape", [(128, 512, 128), (70, 140, 130)])
@pytest.mark.parametrize("out_dtype", ["f32", "bf16"])
def test_trn1_fused_add_rmsnorm_gemm(shape: tuple[int, int, int], out_dtype: str) -> None:
    m, n, k = shape
    mlir, contract = sw.make_rmsnorm_matmul_pipeline(
        m, k, n, has_residual_add=True, eps=1e-6, in_dtype="f32", out_dtype=out_dtype
    )
    s = Session(mlir, contract, target="trn1@v0", device="trn1:0", allowed_policies=TILE_POLICIES)
    assert [st.id for st in s.stages()] == ["add", "rmsnorm", "gemm"]
    s2 = lower_tile(s, ["add", "rmsnorm", "gemm"], symbol="kcert_add_rms_gemm")
    assert len(s2.stages()) == 1

    with tempfile.TemporaryDirectory() as tmp:
        receipt = s2.build(Path(tmp))
        code = _assert_nki_stage_receipt(receipt.stages[0], expected_symbol="kcert_add_rms_gemm")

    rng = np.random.default_rng(105 + m)
    a_np = rng.uniform(-1.0, 1.0, size=(m, k)).astype(np.float32)
    b_np = rng.uniform(-1.0, 1.0, size=(m, k)).astype(np.float32)
    w_rms_np = rng.uniform(0.5, 1.5, size=(1, k)).astype(np.float32)
    w_mat_np = rng.uniform(-0.5, 0.5, size=(k, n)).astype(np.float32)
    kernel = _load_nki_kernel_in_sim(code, "kcert_add_rms_gemm")

    core = sim.NeuronCoreSim(nc_arch="nc_v2", enforce_lut_domains=True)
    with core.activate():
        out_hbm = kernel(
            sim.as_hbm_tensor(a_np, sim.nl.float32),
            sim.as_hbm_tensor(b_np, sim.nl.float32),
            sim.as_hbm_tensor(w_rms_np, sim.nl.float32),
            sim.as_hbm_tensor(w_mat_np, sim.nl.bfloat16),
        )
        assert out_hbm.dtype is (sim.nl.bfloat16 if out_dtype == "bf16" else sim.nl.float32)
        got = sim.to_numpy_fp32(out_hbm)

    h64 = a_np.astype(np.float64) + b_np.astype(np.float64)
    xnorm64 = h64 / np.sqrt(np.mean(h64 * h64, axis=1, keepdims=True) + 1e-6) * w_rms_np.astype(np.float64)
    ref = (
        sim.round_to_bf16_fp32(xnorm64.astype(np.float32)).astype(np.float64)
        @ sim.round_to_bf16_fp32(w_mat_np).astype(np.float64)
    )
    assert not np.any(np.isnan(got))
    if out_dtype == "bf16":
        assert np.all(np.abs(got.astype(np.float64) - ref) <= (1.0 / 128.0) * np.abs(ref) + 2e-2)
    else:
        assert float(np.max(np.abs(got.astype(np.float64) - ref))) < 2e-2


# ---------------------------------------------------------------------------
# 5. Multi-Stage Fused [bmm, softmax] (aligned + ragged + multi-tile)
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("shape", [(2, 128, 512, 64), (2, 70, 200, 64), (2, 70, 600, 64)])
@pytest.mark.parametrize("out_dtype", ["f32", "bf16"])
def test_trn1_fused_bmm_softmax(shape: tuple[int, int, int, int], out_dtype: str) -> None:
    batch, m, n, k = shape
    scale = 0.125
    mlir, contract = sw.make_bmm_softmax_pipeline(
        batch, m, k, n, scale=scale, in_dtype="bf16", out_dtype=out_dtype
    )
    s = Session(mlir, contract, target="trn1@v0", device="trn1:0", allowed_policies=TILE_POLICIES)
    assert [st.id for st in s.stages()] == ["bmm", "softmax"]
    s2 = lower_tile(s, ["bmm", "softmax"], symbol="kcert_bmm_softmax")
    assert len(s2.stages()) == 1

    with tempfile.TemporaryDirectory() as tmp:
        receipt = s2.build(Path(tmp))
        code = _assert_nki_stage_receipt(receipt.stages[0], expected_symbol="kcert_bmm_softmax")

    rng = np.random.default_rng(106 + n)
    q_np = rng.uniform(-0.8, 0.8, size=(batch, m, k)).astype(np.float32)
    k_np = rng.uniform(-0.8, 0.8, size=(batch, k, n)).astype(np.float32)
    kernel = _load_nki_kernel_in_sim(code, "kcert_bmm_softmax")

    core = sim.NeuronCoreSim(nc_arch="nc_v2")
    with core.activate():
        out_hbm = kernel(
            sim.as_hbm_tensor(q_np, sim.nl.bfloat16),
            sim.as_hbm_tensor(k_np, sim.nl.bfloat16),
        )
        assert out_hbm.dtype is (sim.nl.bfloat16 if out_dtype == "bf16" else sim.nl.float32)
        got = sim.to_numpy_fp32(out_hbm)

    q64 = sim.round_to_bf16_fp32(q_np).astype(np.float64)
    k64 = sim.round_to_bf16_fp32(k_np).astype(np.float64)
    scores = np.matmul(q64, k64) * scale
    ex = np.exp(scores - np.max(scores, axis=-1, keepdims=True))
    ref = ex / np.sum(ex, axis=-1, keepdims=True)
    assert not np.any(np.isnan(got))
    assert float(np.max(np.abs(got.astype(np.float64) - ref))) < (1e-2 if out_dtype == "bf16" else 1e-3)


# ---------------------------------------------------------------------------
# 6. Fail-Closed Negative Controls
# ---------------------------------------------------------------------------

def test_trn1_perf_negative_controls() -> None:
    # (a) Explicit policy="exact" is rejected on contractions and fused pipelines
    g_mlir, g_contract = sw.make_gemm_program(128, 128, 128)
    s_gemm = Session(g_mlir, g_contract, target="trn1@v0", device="trn1:0", allowed_policies=TILE_POLICIES)
    with pytest.raises(Rejected):
        lower_tile(s_gemm, "gemm", policy="exact")

    arm_mlir, arm_contract = sw.make_rmsnorm_matmul_pipeline(64, 64, 64, has_residual_add=True)
    s_arm = Session(arm_mlir, arm_contract, target="trn1@v0", device="trn1:0", allowed_policies=TILE_POLICIES)
    with pytest.raises(Rejected):
        lower_tile(s_arm, ["add", "rmsnorm", "gemm"], policy="exact")

    bs_mlir, bs_contract = sw.make_bmm_softmax_pipeline(2, 64, 64, 64)
    s_bmm = Session(bs_mlir, bs_contract, target="trn1@v0", device="trn1:0", allowed_policies=TILE_POLICIES)
    with pytest.raises(Rejected):
        lower_tile(s_bmm, ["bmm", "softmax"], policy="exact")

    # (b) CUDA targets reject multi-stage tile.compile fusion
    s_bad_cuda = Session(arm_mlir, arm_contract, target="a100@v0", device="cuda:0", allowed_policies=TILE_POLICIES)
    with pytest.raises(Rejected):
        lower_tile(s_bad_cuda, ["add", "rmsnorm", "gemm"])

    # (c) Legacy fused family names rejected as unknown
    with pytest.raises(Rejected) as exc_arm:
        s_arm.lower_subgraph("trn.add_rmsnorm_gemm", stages=["add"], m=64, n=64, k=64)
    assert exc_arm.value.code == "unknown_subgraph_family"
    with pytest.raises(Rejected) as exc_bs:
        s_bmm.lower_subgraph("trn.bmm_softmax", stages=["bmm"], batch=2, m=64, n=64, k=64)
    assert exc_bs.value.code == "unknown_subgraph_family"

    # (d) Bogus scf.for body rejected by Rocq binder
    bogus_mlir, bogus_contract = _bogus_gemm_mlir(64, 64, 64)
    s_bogus = Session(bogus_mlir, bogus_contract, target="trn1@v0", device="trn1:0", allowed_policies=TILE_POLICIES)
    with pytest.raises(Rejected):
        lower_tile(s_bogus, "bogus")


# ---------------------------------------------------------------------------
# 7. trn2@v0 BF16 Output Regression Tests (LNC=2 GEMM and FP8 double_row GEMM)
# ---------------------------------------------------------------------------

def test_trn2_lnc2_and_fp8_bf16_out_regression() -> None:
    # (a) LNC=2 GEMM with out_dtype="bf16"
    m, n, k = 256, 256, 128
    mlir_lnc2, contract_lnc2 = sw.make_gemm_program(m, n, k, in_dtype="bf16", out_dtype="bf16")
    s_lnc2 = Session(mlir_lnc2, contract_lnc2, target="trn2@v0", device="trn2:0", allowed_policies=TILE_POLICIES)
    s_lnc2_low = lower_tile(
        s_lnc2,
        "gemm",
        schedule=TileSchedule(spmd_lnc2=True, psum_banks=8),
        symbol="kcert_lnc2_bf16_out",
    )
    with tempfile.TemporaryDirectory() as tmp:
        receipt = s_lnc2_low.build(Path(tmp))
        code = _assert_nki_stage_receipt(
            receipt.stages[0], expected_symbol="kcert_lnc2_bf16_out", nc_arch="nc_v3"
        )
        assert "dtype=nl.bfloat16, buffer=nl.shared_hbm" in code

    rng = np.random.default_rng(201)
    a_np = rng.uniform(-1.0, 1.0, size=(m, k)).astype(np.float32)
    b_np = rng.uniform(-1.0, 1.0, size=(k, n)).astype(np.float32)
    lnc2_kernel = _load_nki_kernel_in_sim(code, "kcert_lnc2_bf16_out")
    core_lnc2 = sim.NeuronCoreSim(nc_arch="nc_v3", lnc=2)
    with core_lnc2.activate():
        out_hbm = lnc2_kernel(
            sim.as_hbm_tensor(a_np, sim.nl.bfloat16),
            sim.as_hbm_tensor(b_np, sim.nl.bfloat16),
        )
        assert out_hbm.dtype is sim.nl.bfloat16
        got = sim.to_numpy_fp32(out_hbm)
    ref = (
        sim.round_to_bf16_fp32(a_np).astype(np.float64)
        @ sim.round_to_bf16_fp32(b_np).astype(np.float64)
    )
    assert not np.any(np.isnan(got))
    assert np.all(np.abs(got.astype(np.float64) - ref) <= (1.0 / 128.0) * np.abs(ref) + 1e-3)

    # (b) FP8 double_row GEMM with out_dtype="bf16"
    m2, n2, k2 = 128, 256, 256
    mlir_fp8, contract_fp8 = sw.make_gemm_program(m2, n2, k2, in_dtype="f8E4M3FN", out_dtype="bf16")
    s_fp8 = Session(mlir_fp8, contract_fp8, target="trn2@v0", device="trn2:0", allowed_policies=TILE_POLICIES)
    s_fp8_low = lower_tile(
        s_fp8,
        "gemm",
        schedule=TileSchedule(fp8_double_row=True, psum_banks=8),
        symbol="kcert_fp8_bf16_out",
    )
    with tempfile.TemporaryDirectory() as tmp:
        receipt = s_fp8_low.build(Path(tmp))
        code2 = _assert_nki_stage_receipt(
            receipt.stages[0], expected_symbol="kcert_fp8_bf16_out", nc_arch="nc_v3"
        )
        assert "dtype=nl.bfloat16, buffer=nl.shared_hbm" in code2

    a2_np = rng.uniform(-1.0, 1.0, size=(m2, k2)).astype(np.float32)
    b2_np = rng.uniform(-1.0, 1.0, size=(k2, n2)).astype(np.float32)
    fp8_kernel = _load_nki_kernel_in_sim(code2, "kcert_fp8_bf16_out")
    core_fp8 = sim.NeuronCoreSim(nc_arch="nc_v3", lnc=1)
    with core_fp8.activate():
        out_hbm2 = fp8_kernel(
            sim.as_hbm_tensor(a2_np, sim.nl.float8_e4m3fn),
            sim.as_hbm_tensor(b2_np, sim.nl.float8_e4m3fn),
        )
        assert out_hbm2.dtype is sim.nl.bfloat16
        got2 = sim.to_numpy_fp32(out_hbm2)
    ref2 = (
        sim.round_to_fp8_e4m3fn_fp32(a2_np).astype(np.float64)
        @ sim.round_to_fp8_e4m3fn_fp32(b2_np).astype(np.float64)
    )
    assert not np.any(np.isnan(got2))
    assert np.all(np.abs(got2.astype(np.float64) - ref2) <= (1.0 / 128.0) * np.abs(ref2) + 1e-2)
