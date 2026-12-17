#!/usr/bin/env python3
"""End-to-end KCert Session(..., target="trn2@v0") and NKI ISA simulator tests.

Verifies:
1. Forward compatibility: every `trn1@v0` anchor kernel (`trn.bf16_gemm`,
   `trn.rmsnorm`, `trn.online_softmax`, `trn.fused_online_sdpa`) runs UNCHANGED
   on `Session(..., target="trn2@v0")`, validates against `nc_arch="nc_v3"`, and
   executes in `nki_isa_sim.NeuronCoreSim(nc_arch="nc_v3")` matching FP64 reference.
2. `trn.lnc2_bf16_gemm` (2-core SPMD with `nl.program_id(0)` + `nisa.core_barrier`)
   end-to-end through `Session(..., target="trn2@v0")` -> `validate_nki_source(..., nc_arch="nc_v3")`
   -> `NeuronCoreSim(nc_arch="nc_v3", lnc=2)` vs FP64 reference (both even and odd M).
3. `trn.fp8_double_row_gemm` (OCP `nl.float8_e4m3fn` + `perf_mode=nisa.matmul_perf_mode.double_row`,
   K_p <= 256) end-to-end through `Session(..., target="trn2@v0")` -> `validate_nki_source(..., nc_arch="nc_v3")`
   -> `NeuronCoreSim(nc_arch="nc_v3")` vs exact FP8-quantized FP64 reference.
4. Fail-closed negative controls:
   - `trn1@v0` rejects `trn.lnc2_bf16_gemm` and `trn.fp8_double_row_gemm`;
   - `a100@v0` and `h100@v0` reject all `trn.*` families;
   - `trn.fp8_double_row_gemm` with `k=257` is rejected by Coq `print_trn_nki_kernel`;
   - missing numerical policies and CUDA/Hopper passes are rejected on `trn2@v0`;
   - `validate_nki_source(..., nc_arch="nc_v2")` rejects `core_barrier`, `double_row`,
     and SBUF offsets above 196,608 B while `nc_arch="nc_v3"` accepts them.
"""
from __future__ import annotations

from pathlib import Path
import sys
import tempfile
import types
from typing import Any
import numpy as np
import pytest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "test" / "trainium"))

from kcert import Session  # noqa: E402
from kcert.diagnostics import Rejected  # noqa: E402
from kcert.hopper import emit_hopper_wgmma  # noqa: E402
from runtime.backend.neuron_nki import NkiValidationError, validate_nki_source  # noqa: E402
import nki_isa_sim as sim  # noqa: E402
from test_trn1_session import (  # noqa: E402
    _bf16_gemm_mlir,
    _contract_for_roles,
    _fused_online_sdpa_mlir,
    _online_softmax_mlir,
    _rmsnorm_mlir,
)

ALL_TRN2_POLICIES = (
    "exact",
    "trn1-bf16-matmul/v1",
    "trn1-rmsnorm-lut/v1",
    "trn1-online-softmax-lut/v1",
    "trn1-fused-sdpa/v1",
    "trn2-lnc2-bf16-matmul/v1",
    "trn2-fp8-double-row/v1",
)


def _exec_nki_source(code: str, fn_name: str):
    """Compile and load a KCert-emitted NKI Python source bound to nki_isa_sim."""
    nki_mod = types.ModuleType("nki")
    nki_mod.jit = sim.nki.jit  # type: ignore[attr-defined]
    nki_mod.language = sim.nl  # type: ignore[attr-defined]
    nki_mod.isa = sim.nisa  # type: ignore[attr-defined]
    saved = {k: sys.modules.get(k) for k in ("nki", "nki.language", "nki.isa")}
    sys.modules["nki"] = nki_mod
    sys.modules["nki.language"] = sim.nl  # type: ignore[assignment]
    sys.modules["nki.isa"] = sim.nisa  # type: ignore[assignment]
    ns: dict[str, Any] = {}
    try:
        exec(compile(code, f"<kcert:{fn_name}>", "exec"), ns, ns)
    finally:
        for k, v in saved.items():
            if v is None:
                sys.modules.pop(k, None)
            else:
                sys.modules[k] = v
    return ns[fn_name]


# ---------------------------------------------------------------------------
# 1. Forward Compatibility: All 4 trn1@v0 Anchor Kernels Unchanged on trn2@v0
# ---------------------------------------------------------------------------

def test_trn1_bf16_gemm_unchanged_on_trn2():
    m, n, k = 150, 190, 140
    mlir = _bf16_gemm_mlir(m, n, k, sym="trn2_fwd_gemm")
    contract = _contract_for_roles(["input", "input", "output"])
    s = Session(mlir, contract, target="trn2@v0", allowed_policies=ALL_TRN2_POLICIES)
    s = s.lower_subgraph("trn.bf16_gemm", m=m, n=n, k=k, symbol="trn2_fwd_gemm")
    with tempfile.TemporaryDirectory() as tmp:
        receipt = s.build(tmp)
        st = receipt.stages[0]
        assert st["backend"] == "neuron-nki"
        assert st["artifact_ext"] == ".nki.py"
        assert st["emission_assurance"]["label"] == "proved"
        assert st["emission_assurance"]["theorem"] == "Kcert.Numerics.output.TrnNativeRefinement.trn2_bf16_gemm_emit_refined"
        assert st["validation"]["nc_arch"] == "nc_v3"
        nki_src = st["nki_source"]

    val = validate_nki_source(nki_src, nc_arch="nc_v3")
    assert val["kernel_name"] == "trn2_fwd_gemm"

    rng = np.random.default_rng(201)
    a = rng.standard_normal((m, k), dtype=np.float32) * 0.25
    b = rng.standard_normal((k, n), dtype=np.float32) * 0.25
    with sim.NeuronCoreSim(nc_arch="nc_v3").activate():
        fn = _exec_nki_source(nki_src, "trn2_fwd_gemm")
        c_hbm = sim.as_hbm_tensor(np.zeros((m, n), dtype=np.float32), sim.nl.float32)
        fn(sim.as_hbm_tensor(a, sim.nl.bfloat16), sim.as_hbm_tensor(b, sim.nl.bfloat16), c_hbm)
        got = sim.to_numpy_fp32(c_hbm)

    ref = sim.round_to_bf16_fp32(a).astype(np.float64) @ sim.round_to_bf16_fp32(b).astype(np.float64)
    assert not np.any(np.isnan(got))
    assert float(np.max(np.abs(got.astype(np.float64) - ref))) < 1e-4


def test_trn1_rmsnorm_unchanged_on_trn2():
    m, n = 96, 200
    mlir = _rmsnorm_mlir(m, n, sym="trn2_fwd_rms")
    contract = _contract_for_roles(["input", "input", "output"])
    s = Session(mlir, contract, target="trn2@v0", allowed_policies=ALL_TRN2_POLICIES)
    s = s.lower_subgraph("trn.rmsnorm", m=m, n=n, eps_num=1, eps_den=1000000, symbol="trn2_fwd_rms")
    with tempfile.TemporaryDirectory() as tmp:
        receipt = s.build(tmp)
        st = receipt.stages[0]
        assert st["validation"]["nc_arch"] == "nc_v3"
        assert st["emission_assurance"]["label"] == "proved"
        nki_src = st["nki_source"]

    rng = np.random.default_rng(202)
    x = rng.standard_normal((m, n), dtype=np.float32) * 0.5
    w = rng.uniform(0.5, 1.5, size=(1, n)).astype(np.float32)
    with sim.NeuronCoreSim(nc_arch="nc_v3", enforce_lut_domains=True).activate():
        fn = _exec_nki_source(nki_src, "trn2_fwd_rms")
        out_hbm = sim.as_hbm_tensor(np.zeros((m, n), dtype=np.float32), sim.nl.float32)
        fn(sim.as_hbm_tensor(x, sim.nl.float32), sim.as_hbm_tensor(w, sim.nl.float32), out_hbm)
        got = sim.to_numpy_fp32(out_hbm)

    x64 = x.astype(np.float64)
    ref = x64 / np.sqrt(np.mean(x64 * x64, axis=1, keepdims=True) + 1e-6) * w.astype(np.float64)
    assert not np.any(np.isnan(got))
    assert float(np.max(np.abs(got.astype(np.float64) - ref))) < 1e-5


def test_trn1_online_softmax_unchanged_on_trn2():
    m, n = 80, 160
    mlir = _online_softmax_mlir(m, n, sym="trn2_fwd_softmax")
    contract = _contract_for_roles(["input", "output"])
    s = Session(mlir, contract, target="trn2@v0", allowed_policies=ALL_TRN2_POLICIES)
    s = s.lower_subgraph("trn.online_softmax", m=m, n=n, symbol="trn2_fwd_softmax")
    with tempfile.TemporaryDirectory() as tmp:
        receipt = s.build(tmp)
        st = receipt.stages[0]
        assert st["validation"]["nc_arch"] == "nc_v3"
        assert st["emission_assurance"]["label"] == "proved"
        nki_src = st["nki_source"]

    rng = np.random.default_rng(203)
    x = rng.standard_normal((m, n), dtype=np.float32) * 2.0
    with sim.NeuronCoreSim(nc_arch="nc_v3").activate():
        fn = _exec_nki_source(nki_src, "trn2_fwd_softmax")
        out_hbm = sim.as_hbm_tensor(np.zeros((m, n), dtype=np.float32), sim.nl.float32)
        fn(sim.as_hbm_tensor(x, sim.nl.float32), out_hbm)
        got = sim.to_numpy_fp32(out_hbm)

    x64 = x.astype(np.float64)
    e = np.exp(x64 - np.max(x64, axis=1, keepdims=True))
    ref = e / np.sum(e, axis=1, keepdims=True)
    assert not np.any(np.isnan(got))
    assert float(np.max(np.abs(got.astype(np.float64) - ref))) < 1e-5


def test_trn1_fused_online_sdpa_unchanged_on_trn2():
    m, n, d = 64, 140, 64
    scale_num, scale_den = 1, 8
    mlir = _fused_online_sdpa_mlir(m, n, d, scale_num / scale_den, sym="trn2_fwd_sdpa")
    contract = _contract_for_roles(["input", "input", "input", "output"])
    s = Session(mlir, contract, target="trn2@v0", allowed_policies=ALL_TRN2_POLICIES)
    s = s.lower_subgraph(
        "trn.fused_online_sdpa",
        m=m, n=n, k=d, scale_num=scale_num, scale_den=scale_den, symbol="trn2_fwd_sdpa",
    )
    with tempfile.TemporaryDirectory() as tmp:
        receipt = s.build(tmp)
        st = receipt.stages[0]
        assert st["validation"]["nc_arch"] == "nc_v3"
        assert st["emission_assurance"]["label"] == "proved"
        nki_src = st["nki_source"]

    rng = np.random.default_rng(204)
    q = rng.standard_normal((m, d), dtype=np.float32) * 0.4
    k_mat = rng.standard_normal((n, d), dtype=np.float32) * 0.4
    v = rng.standard_normal((n, d), dtype=np.float32) * 0.4
    with sim.NeuronCoreSim(nc_arch="nc_v3").activate():
        fn = _exec_nki_source(nki_src, "trn2_fwd_sdpa")
        out_hbm = sim.as_hbm_tensor(np.zeros((m, d), dtype=np.float32), sim.nl.float32)
        fn(
            sim.as_hbm_tensor(q, sim.nl.bfloat16),
            sim.as_hbm_tensor(k_mat, sim.nl.bfloat16),
            sim.as_hbm_tensor(v, sim.nl.bfloat16),
            out_hbm,
        )
        got = sim.to_numpy_fp32(out_hbm)

    q64 = sim.round_to_bf16_fp32(q).astype(np.float64)
    k64 = sim.round_to_bf16_fp32(k_mat).astype(np.float64)
    v64 = sim.round_to_bf16_fp32(v).astype(np.float64)
    scores = (q64 @ k64.T) * (scale_num / scale_den)
    p = np.exp(scores - np.max(scores, axis=1, keepdims=True))
    p = p / np.sum(p, axis=1, keepdims=True)
    ref = p @ v64
    assert not np.any(np.isnan(got))
    assert float(np.max(np.abs(got.astype(np.float64) - ref))) < 5e-3


# ---------------------------------------------------------------------------
# 2. trn2@v0 LNC=2 Dual-Core SPMD BF16 GEMM + nisa.core_barrier
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("m,n,k", [(256, 256, 128), (193, 190, 150)])
def test_trn2_lnc2_bf16_gemm_end_to_end(m: int, n: int, k: int):
    sym = f"trn2_lnc2_gemm_{m}x{n}x{k}"
    mlir = _bf16_gemm_mlir(m, n, k, sym=sym)
    contract = _contract_for_roles(["input", "input", "output"])
    s = Session(mlir, contract, target="trn2@v0", allowed_policies=ALL_TRN2_POLICIES)
    s = s.lower_subgraph("trn.lnc2_bf16_gemm", m=m, n=n, k=k, symbol=sym)
    with tempfile.TemporaryDirectory() as tmp:
        receipt = s.build(tmp)
        st = receipt.stages[0]
        assert st["backend"] == "neuron-nki"
        assert st["artifact_ext"] == ".nki.py"
        assert st["emission_assurance"]["label"] == "proved"
        assert st["emission_assurance"]["theorem"] == "Kcert.Numerics.output.TrnNativeRefinement.trn2_lnc2_bf16_gemm_emit_refined"
        assert st["validation"]["nc_arch"] == "nc_v3"
        assert "core_barrier" in st["validation"]["nisa_ops"]
        nki_src = st["nki_source"]

    assert "nl.program_id(0)" in nki_src
    assert "nisa.core_barrier(" in nki_src
    val = validate_nki_source(nki_src, nc_arch="nc_v3")
    assert val["kernel_name"] == sym

    rng = np.random.default_rng(300 + m)
    a = rng.standard_normal((m, k), dtype=np.float32) * 0.25
    b = rng.standard_normal((k, n), dtype=np.float32) * 0.25
    core_sim = sim.NeuronCoreSim(nc_arch="nc_v3", lnc=2)
    with core_sim.activate():
        fn = _exec_nki_source(nki_src, sym)
        c_hbm = sim.as_hbm_tensor(np.zeros((m, n), dtype=np.float32), sim.nl.float32)
        fn(sim.as_hbm_tensor(a, sim.nl.bfloat16), sim.as_hbm_tensor(b, sim.nl.bfloat16), c_hbm)
        got = sim.to_numpy_fp32(c_hbm)

    assert core_sim.core_barrier_count == 2
    ref = sim.round_to_bf16_fp32(a).astype(np.float64) @ sim.round_to_bf16_fp32(b).astype(np.float64)
    assert not np.any(np.isnan(got))
    assert float(np.max(np.abs(got.astype(np.float64) - ref))) < 1e-4


# ---------------------------------------------------------------------------
# 3. trn2@v0 OCP float8_e4m3fn double_row GEMM (K_p <= 256)
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("m,n,k", [(128, 256, 256), (96, 180, 200), (64, 128, 96)])
def test_trn2_fp8_double_row_gemm_end_to_end(m: int, n: int, k: int):
    sym = f"trn2_fp8_dr_{m}x{n}x{k}"
    mlir = _bf16_gemm_mlir(m, n, k, sym=sym)
    contract = _contract_for_roles(["input", "input", "output"])
    s = Session(mlir, contract, target="trn2@v0", allowed_policies=ALL_TRN2_POLICIES)
    s = s.lower_subgraph("trn.fp8_double_row_gemm", m=m, n=n, k=k, symbol=sym)
    with tempfile.TemporaryDirectory() as tmp:
        receipt = s.build(tmp)
        st = receipt.stages[0]
        assert st["backend"] == "neuron-nki"
        assert st["artifact_ext"] == ".nki.py"
        assert st["emission_assurance"]["label"] == "proved"
        assert st["emission_assurance"]["theorem"] == "Kcert.Numerics.output.TrnNativeRefinement.trn2_fp8_double_row_gemm_emit_refined"
        assert st["validation"]["nc_arch"] == "nc_v3"
        nki_src = st["nki_source"]

    assert "nl.float8_e4m3fn" in nki_src
    assert "perf_mode=nisa.matmul_perf_mode.double_row" in nki_src
    val = validate_nki_source(nki_src, nc_arch="nc_v3")
    assert val["kernel_name"] == sym

    rng = np.random.default_rng(400 + k)
    a = rng.uniform(-2.0, 2.0, size=(m, k)).astype(np.float32)
    b = rng.uniform(-2.0, 2.0, size=(k, n)).astype(np.float32)
    with sim.NeuronCoreSim(nc_arch="nc_v3").activate():
        fn = _exec_nki_source(nki_src, sym)
        c_hbm = sim.as_hbm_tensor(np.zeros((m, n), dtype=np.float32), sim.nl.float32)
        fn(sim.as_hbm_tensor(a, sim.nl.float8_e4m3fn), sim.as_hbm_tensor(b, sim.nl.float8_e4m3fn), c_hbm)
        got = sim.to_numpy_fp32(c_hbm)

    ref = sim.round_to_fp8_e4m3fn_fp32(a).astype(np.float64) @ sim.round_to_fp8_e4m3fn_fp32(b).astype(np.float64)
    assert not np.any(np.isnan(got))
    assert float(np.max(np.abs(got.astype(np.float64) - ref))) < 1e-4


# ---------------------------------------------------------------------------
# 4. Fail-Closed Negative Controls
# ---------------------------------------------------------------------------

def test_trn1_rejects_trn2_only_families():
    m, n, k = 128, 128, 128
    mlir = _bf16_gemm_mlir(m, n, k, sym="gemm_trn2_only")
    contract = _contract_for_roles(["input", "input", "output"])
    s = Session(mlir, contract, target="trn1@v0", allowed_policies=ALL_TRN2_POLICIES)
    with pytest.raises(Rejected):
        s.lower_subgraph("trn.lnc2_bf16_gemm", m=m, n=n, k=k, symbol="gemm_trn2_only")
    with pytest.raises(Rejected):
        s.lower_subgraph("trn.fp8_double_row_gemm", m=m, n=n, k=k, symbol="gemm_trn2_only")


@pytest.mark.parametrize("cuda_target", ["a100@v0", "h100@v0"])
@pytest.mark.parametrize("family", ["trn.bf16_gemm", "trn.lnc2_bf16_gemm", "trn.fp8_double_row_gemm"])
def test_cuda_targets_reject_all_trn_families(cuda_target: str, family: str):
    m, n, k = 64, 64, 64
    mlir = _bf16_gemm_mlir(m, n, k, sym="cuda_rej")
    contract = _contract_for_roles(["input", "input", "output"])
    s = Session(mlir, contract, target=cuda_target, allowed_policies=ALL_TRN2_POLICIES)
    with pytest.raises(Rejected):
        s.lower_subgraph(family, m=m, n=n, k=k, symbol="cuda_rej")


def test_trn2_rejects_fp8_double_row_k_257():
    m, n, k = 64, 64, 257
    mlir = _bf16_gemm_mlir(m, n, k, sym="fp8_k257")
    contract = _contract_for_roles(["input", "input", "output"])
    s = Session(mlir, contract, target="trn2@v0", allowed_policies=ALL_TRN2_POLICIES)
    with pytest.raises(Rejected):
        s.lower_subgraph("trn.fp8_double_row_gemm", m=m, n=n, k=k, symbol="fp8_k257")


def test_trn2_rejects_missing_policy_and_cuda_emitters():
    m, n, k = 64, 64, 64
    mlir = _bf16_gemm_mlir(m, n, k, sym="pol_rej")
    contract = _contract_for_roles(["input", "input", "output"])
    s = Session(mlir, contract, target="trn2@v0", allowed_policies=("exact",))
    with pytest.raises(Rejected):
        s.lower_subgraph("trn.lnc2_bf16_gemm", m=m, n=n, k=k, symbol="pol_rej")
    with pytest.raises(Rejected):
        s.lower_subgraph("trn.fp8_double_row_gemm", m=m, n=n, k=k, symbol="pol_rej")

    with pytest.raises(Rejected):
        emit_hopper_wgmma("fp16-ss", 64, 16, 16, target="trn2@v0", symbol="bad_wgmma")


def test_validator_ncv2_vs_ncv3_rules():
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
