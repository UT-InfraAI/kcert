#!/usr/bin/env python3
"""End-to-end KCert Session(..., target="trn1@v0") and NKI ISA simulator execution tests.

Verifies KCert's unified minimal-TCB ``scf.for -> ScratchpadTileIR -> NkiAtomicPrinter``
compiler through ``lower_tile`` / ``"tile.compile"``:
1. All 4 Trainium anchor workloads (aligned & ragged shapes):
   - GEMM (single-stage ``scf.for`` contraction)
   - RMSNorm (single-stage 2-pass row reduction)
   - Online Softmax (single-stage 2-pass row softmax)
   - 3-stage Fused Online SDPA (``[bmm_qk, softmax, bmm_pv]`` scratchpad fusion)
2. Exact numerical policy (``policy="exact"``) on pure FP32 elementwise DAG:
   verifies ``device_premises == []`` and ``compile_verified_tile_slice_exact_refinement``.
3. Unseen generic kernels with zero workload-specific dispatch:
   - GEMM + bias + ReLU epilogue
   - Elementwise ``tanh(a * x + b)`` DAG
4. Multi-stage Layer-1 exact graph rewrites (``prune_dead`` + ``reorder``) before ``lower_tile``.
5. ``Session.build()`` receipt + independent ``lifecycle_manifest`` translation validation +
   live execution of emitted ``.nki.py`` source inside ``nki_isa_sim.py`` vs FP64 NumPy.
6. Fail-closed negative controls:
   - CUDA targets (``a100@v0``, ``h100@v0``) reject ``tile.compile``;
   - ``trn1@v0`` rejects CUDA/Hopper passes;
   - Legacy ``"trn.bf16_gemm"`` family is rejected as unknown;
   - Legacy ``"trn1-bf16-matmul/v1"`` policy is rejected;
   - Bogus ``scf.for`` (``a[i,k]*a[i,k] + b[k,j]``) is rejected by the Rocq binder;
   - ``policy="exact"`` rejects systolic GEMM; invalid symbols are rejected.
"""
from __future__ import annotations

import math
from pathlib import Path
import sys
import tempfile
import types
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
    validate_nki_source,
    verify_nki_lifecycle_manifest,
)
import nki_isa_sim as sim  # noqa: E402
import scf_workloads as sw  # noqa: E402

TILE_POLICIES = ("exact", "bounded")
NKI_BOUNDED_THEOREM = (
    "Kcert.Numerics.output.TileNativeRefinement.compile_verified_tile_slice_nki_refinement"
)
TILE_EXACT_THEOREM = (
    "Kcert.Numerics.output.TileNativeRefinement.compile_verified_tile_slice_exact_refinement"
)


def _load_nki_kernel_in_sim(code: str, fn_name: str):
    """Execute emitted NKI Beta 2 source against the pure-Python NKI ISA simulator."""
    nki_mod = types.ModuleType("nki")
    nki_mod.jit = sim.nki.jit  # type: ignore[attr-defined]
    nki_lang = types.ModuleType("nki.language")
    for k, v in vars(sim.nl).items():
        setattr(nki_lang, k, v)
    nki_isa = types.ModuleType("nki.isa")
    for k, v in vars(sim.nisa).items():
        setattr(nki_isa, k, v)
    nki_mod.language = nki_lang  # type: ignore[attr-defined]
    nki_mod.isa = nki_isa  # type: ignore[attr-defined]

    saved = {name: sys.modules.get(name) for name in ("nki", "nki.language", "nki.isa")}
    sys.modules["nki"] = nki_mod
    sys.modules["nki.language"] = nki_lang
    sys.modules["nki.isa"] = nki_isa
    ns: dict[str, Any] = {}
    try:
        exec(compile(code, f"<kcert:{fn_name}>", "exec"), ns)
    finally:
        for name, old in saved.items():
            if old is None:
                sys.modules.pop(name, None)
            else:
                sys.modules[name] = old
    return ns[fn_name]


def _assert_nki_stage_receipt(
    st: dict[str, Any],
    *,
    expected_symbol: str,
    expected_policy: str = "bounded",
    expected_theorem: str = NKI_BOUNDED_THEOREM,
    nc_arch: str = "nc_v2",
) -> str:
    assert st["backend"] == "neuron-nki"
    assert st["artifact_ext"] == ".nki.py"
    assert st["policy"] == expected_policy
    expected_label = "proved" if expected_policy == "exact" else "backend-proved"
    assert st["emission_assurance"]["label"] == expected_label
    assert st["emission_assurance"]["theorem"] == expected_theorem
    assert Path(st["artifact"]).is_file()
    assert st["compile_status"] in ("compile_only_host", "compiled")
    assert "lifecycle_manifest" in st
    assert st["validation"]["nc_arch"] == nc_arch
    assert st["validation"]["kernel_name"] == expected_symbol
    assert st["validation"]["manifest_verification"]["verified"] is True

    code = st["nki_source"]
    res = verify_nki_lifecycle_manifest(code, st["lifecycle_manifest"], nc_arch=nc_arch)
    assert res["verified"] is True
    val = validate_nki_source(
        code,
        nc_arch=nc_arch,
        allow_unpinned_sbuf=bool(st["lifecycle_manifest"].get("sbuf_ssa_unpin", False)),
        manifest=st["lifecycle_manifest"],
    )
    assert val["kernel_name"] == expected_symbol
    assert val["manifest_verification"]["verified"] is True
    return code


def _bogus_gemm_mlir(m: int, n: int, k: int) -> tuple[str, dict[str, Any]]:
    """Bogus 3-nested scf.for computing a[i,k]*a[i,k] + b[k,j] (not a contraction)."""
    mk, kn, mn = m * k, k * n, m * n
    mlir = f"""module attributes {{kcert.schema = "kcert.program/v1"}} {{
  func.func @pipeline(%a: memref<{mk}xbf16>, %b: memref<{kn}xbf16>, %c: memref<{mn}xf32>) {{
    func.call @bogus_stage(%a, %b, %c) {{kcert.stage = "bogus"}} : (memref<{mk}xbf16>, memref<{kn}xbf16>, memref<{mn}xf32>) -> ()
    return
  }}
  func.func @bogus_stage(%a: memref<{mk}xbf16>, %b: memref<{kn}xbf16>, %c: memref<{mn}xf32>) {{
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %cm = arith.constant {m} : index
    %cn = arith.constant {n} : index
    %ck = arith.constant {k} : index
    %zero = arith.constant 0.0 : f32
    scf.for %i = %c0 to %cm step %c1 {{
      %row_a = arith.muli %i, %ck : index
      %row_c = arith.muli %i, %cn : index
      scf.for %j = %c0 to %cn step %c1 {{
        %dot = scf.for %p = %c0 to %ck step %c1 iter_args(%acc = %zero) -> (f32) {{
          %ia = arith.addi %row_a, %p : index
          %pn = arith.muli %p, %cn : index
          %ib = arith.addi %pn, %j : index
          %va_raw = memref.load %a[%ia] : memref<{mk}xbf16>
          %va = arith.extf %va_raw : bf16 to f32
          %vb_raw = memref.load %b[%ib] : memref<{kn}xbf16>
          %vb = arith.extf %vb_raw : bf16 to f32
          %sq = arith.mulf %va, %va : f32
          %mix = arith.addf %sq, %vb : f32
          %next = arith.addf %acc, %mix : f32
          scf.yield %next : f32
        }}
        %ic = arith.addi %row_c, %j : index
        memref.store %dot, %c[%ic] : memref<{mn}xf32>
      }}
    }}
    return
  }}
}}
"""
    return mlir, sw.make_program_contract(["input", "input", "output"])


def _multistage_dead_rms_gemm_mlir() -> tuple[str, dict[str, Any]]:
    """Multi-stage pipeline: dead copy stage + independent RMSNorm (128x256) + GEMM (128x128x128)."""
    mlir = """module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(
      %a: memref<16384xbf16>, %b: memref<16384xbf16>, %c: memref<16384xf32>,
      %x: memref<32768xf32>, %w: memref<256xf32>, %y: memref<32768xf32>) {
    %dead = memref.alloc() : memref<16384xbf16>
    func.call @copy_dead(%a, %dead) {kcert.stage = "dead_stage"} : (memref<16384xbf16>, memref<16384xbf16>) -> ()
    func.call @rms_body(%x, %w, %y) {kcert.stage = "stage_rms"} : (memref<32768xf32>, memref<256xf32>, memref<32768xf32>) -> ()
    func.call @gemm_body(%a, %b, %c) {kcert.stage = "stage_gemm"} : (memref<16384xbf16>, memref<16384xbf16>, memref<16384xf32>) -> ()
    return
  }
  func.func @copy_dead(%src: memref<16384xbf16>, %dst: memref<16384xbf16>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %cn = arith.constant 16384 : index
    scf.for %i = %c0 to %cn step %c1 {
      %v = memref.load %src[%i] : memref<16384xbf16>
      memref.store %v, %dst[%i] : memref<16384xbf16>
    }
    return
  }
  func.func @gemm_body(%a: memref<16384xbf16>, %b: memref<16384xbf16>, %c: memref<16384xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c128 = arith.constant 128 : index
    %zero = arith.constant 0.0 : f32
    scf.for %i = %c0 to %c128 step %c1 {
      %row = arith.muli %i, %c128 : index
      scf.for %j = %c0 to %c128 step %c1 {
        %acc = scf.for %p = %c0 to %c128 step %c1 iter_args(%s = %zero) -> (f32) {
          %ia = arith.addi %row, %p : index
          %pk = arith.muli %p, %c128 : index
          %ib = arith.addi %pk, %j : index
          %va_raw = memref.load %a[%ia] : memref<16384xbf16>
          %va = arith.extf %va_raw : bf16 to f32
          %vb_raw = memref.load %b[%ib] : memref<16384xbf16>
          %vb = arith.extf %vb_raw : bf16 to f32
          %pr = arith.mulf %va, %vb : f32
          %nx = arith.addf %s, %pr : f32
          scf.yield %nx : f32
        }
        %ic = arith.addi %row, %j : index
        memref.store %acc, %c[%ic] : memref<16384xf32>
      }
    }
    return
  }
  func.func @rms_body(%x: memref<32768xf32>, %w: memref<256xf32>, %out: memref<32768xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c128 = arith.constant 128 : index
    %c256 = arith.constant 256 : index
    %zero = arith.constant 0.0 : f32
    %one = arith.constant 1.0 : f32
    %inv_n = arith.constant 3.90625e-03 : f32
    %eps = arith.constant 1.0e-06 : f32
    scf.for %i = %c0 to %c128 step %c1 {
      %row = arith.muli %i, %c256 : index
      %ss = scf.for %j = %c0 to %c256 step %c1 iter_args(%s = %zero) -> (f32) {
        %idx = arith.addi %row, %j : index
        %vx = memref.load %x[%idx] : memref<32768xf32>
        %sq = arith.mulf %vx, %vx : f32
        %nx = arith.addf %s, %sq : f32
        scf.yield %nx : f32
      }
      %mean = arith.mulf %ss, %inv_n : f32
      %var = arith.addf %mean, %eps : f32
      %rms = math.sqrt %var : f32
      %inv_rms = arith.divf %one, %rms : f32
      scf.for %j = %c0 to %c256 step %c1 {
        %idx = arith.addi %row, %j : index
        %vx = memref.load %x[%idx] : memref<32768xf32>
        %vw = memref.load %w[%j] : memref<256xf32>
        %sc = arith.mulf %vx, %inv_rms : f32
        %res = arith.mulf %sc, %vw : f32
        memref.store %res, %out[%idx] : memref<32768xf32>
      }
    }
    return
  }
}
"""
    return mlir, sw.make_program_contract(["input", "input", "output", "input", "input", "output"])


# ---------------------------------------------------------------------------
# 1. Anchor Workloads on trn1@v0 (GEMM, RMSNorm, Softmax, 3-Stage Fused SDPA)
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("shape", [(128, 128, 128), (130, 140, 135), (70, 200, 90)])
def test_trn1_session_bf16_gemm_e2e(shape: tuple[int, int, int]) -> None:
    m, n, k = shape
    mlir, contract = sw.make_gemm_program(m, n, k, in_dtype="bf16", out_dtype="f32")
    s = Session(mlir, contract, target="trn1@v0", device="trn1:0", allowed_policies=TILE_POLICIES)
    assert s.target == "trn1@v0"
    s2 = lower_tile(s, "gemm", schedule=TileSchedule(psum_banks=8), symbol="kcert_bf16_gemm")

    with tempfile.TemporaryDirectory() as tmp:
        receipt = s2.build(Path(tmp))
        assert len(receipt.stages) == 1
        code = _assert_nki_stage_receipt(receipt.stages[0], expected_symbol="kcert_bf16_gemm")

    rng = np.random.default_rng(100 + m + n + k)
    a_np = (rng.standard_normal((m, k)) * 0.5).astype(np.float32)
    b_np = (rng.standard_normal((k, n)) * 0.5).astype(np.float32)
    core = sim.NeuronCoreSim(nc_arch="nc_v2")
    with core.activate():
        kernel = _load_nki_kernel_in_sim(code, "kcert_bf16_gemm")
        got = sim.to_numpy_fp32(
            kernel(sim.as_hbm_tensor(a_np, sim.nl.bfloat16), sim.as_hbm_tensor(b_np, sim.nl.bfloat16))
        )

    ref = sim.round_to_bf16_fp32(a_np).astype(np.float64) @ sim.round_to_bf16_fp32(b_np).astype(np.float64)
    assert not np.any(np.isnan(got))
    assert float(np.max(np.abs(got.astype(np.float64) - ref))) < 1e-4


@pytest.mark.parametrize("shape", [(128, 256), (70, 200), (130, 530)])
def test_trn1_session_rmsnorm_e2e(shape: tuple[int, int]) -> None:
    m, n = shape
    mlir, contract = sw.make_rmsnorm_program(m, n, eps=1e-6, in_dtype="f32", out_dtype="f32")
    s = Session(mlir, contract, target="trn1@v0", device="trn1:0", allowed_policies=TILE_POLICIES)
    s2 = lower_tile(s, "rmsnorm", symbol="kcert_rmsnorm")

    with tempfile.TemporaryDirectory() as tmp:
        receipt = s2.build(Path(tmp))
        code = _assert_nki_stage_receipt(receipt.stages[0], expected_symbol="kcert_rmsnorm")

    rng = np.random.default_rng(200 + m + n)
    x_np = rng.standard_normal((m, n)).astype(np.float32)
    w_np = rng.uniform(0.5, 1.5, size=(1, n)).astype(np.float32)
    core = sim.NeuronCoreSim(nc_arch="nc_v2", enforce_lut_domains=True)
    with core.activate():
        kernel = _load_nki_kernel_in_sim(code, "kcert_rmsnorm")
        got = sim.to_numpy_fp32(
            kernel(sim.as_hbm_tensor(x_np, sim.nl.float32), sim.as_hbm_tensor(w_np, sim.nl.float32))
        )

    x64 = x_np.astype(np.float64)
    ref = x64 / np.sqrt(np.mean(x64 * x64, axis=1, keepdims=True) + 1e-6) * w_np.astype(np.float64)
    assert not np.any(np.isnan(got))
    assert float(np.max(np.abs(got.astype(np.float64) - ref))) < 1e-5


@pytest.mark.parametrize("shape", [(128, 256), (70, 200), (130, 140)])
def test_trn1_session_online_softmax_e2e(shape: tuple[int, int]) -> None:
    m, n = shape
    mlir, contract = sw.make_softmax_program(m, n, in_dtype="f32", out_dtype="f32")
    s = Session(mlir, contract, target="trn1@v0", device="trn1:0", allowed_policies=TILE_POLICIES)
    s2 = lower_tile(s, "softmax", symbol="kcert_online_softmax")

    with tempfile.TemporaryDirectory() as tmp:
        receipt = s2.build(Path(tmp))
        code = _assert_nki_stage_receipt(receipt.stages[0], expected_symbol="kcert_online_softmax")

    rng = np.random.default_rng(300 + m + n)
    x_np = (rng.standard_normal((m, n)) * 2.0).astype(np.float32)
    core = sim.NeuronCoreSim(nc_arch="nc_v2")
    with core.activate():
        kernel = _load_nki_kernel_in_sim(code, "kcert_online_softmax")
        got = sim.to_numpy_fp32(kernel(sim.as_hbm_tensor(x_np, sim.nl.float32)))

    x64 = x_np.astype(np.float64)
    x64 = x64 - np.max(x64, axis=1, keepdims=True)
    ref = np.exp(x64) / np.sum(np.exp(x64), axis=1, keepdims=True)
    assert not np.any(np.isnan(got))
    assert float(np.max(np.abs(got.astype(np.float64) - ref))) < 1e-5


@pytest.mark.parametrize("shape", [(128, 128, 64), (70, 140, 64), (130, 140, 48)])
def test_trn1_session_fused_online_sdpa_e2e(shape: tuple[int, int, int]) -> None:
    m, n, d = shape
    scale_f = 1.0 / math.sqrt(float(d))
    mlir, contract = sw.make_sdpa_pipeline(
        1, 1, 1, m, n, d, causal=False, scale=scale_f, in_dtype="bf16", out_dtype="f32"
    )
    s = Session(mlir, contract, target="trn1@v0", device="trn1:0", allowed_policies=TILE_POLICIES)
    assert [st.id for st in s.stages()] == ["bmm_qk", "softmax", "bmm_pv"]
    s2 = lower_tile(s, ["bmm_qk", "softmax", "bmm_pv"], symbol="kcert_fused_sdpa")
    assert len(s2.stages()) == 1

    with tempfile.TemporaryDirectory() as tmp:
        receipt = s2.build(Path(tmp))
        code = _assert_nki_stage_receipt(receipt.stages[0], expected_symbol="kcert_fused_sdpa")

    rng = np.random.default_rng(400 + m + n + d)
    q_np = (rng.standard_normal((m, d)) * 0.5).astype(np.float32)
    k_np = (rng.standard_normal((n, d)) * 0.5).astype(np.float32)
    v_np = (rng.standard_normal((n, d)) * 0.5).astype(np.float32)
    core = sim.NeuronCoreSim(nc_arch="nc_v2")
    with core.activate():
        kernel = _load_nki_kernel_in_sim(code, "kcert_fused_sdpa")
        got = sim.to_numpy_fp32(
            kernel(
                sim.as_hbm_tensor(q_np, sim.nl.bfloat16),
                sim.as_hbm_tensor(k_np, sim.nl.bfloat16),
                sim.as_hbm_tensor(v_np, sim.nl.bfloat16),
            )
        )

    q64 = sim.round_to_bf16_fp32(q_np).astype(np.float64)
    k64 = sim.round_to_bf16_fp32(k_np).astype(np.float64)
    v64 = sim.round_to_bf16_fp32(v_np).astype(np.float64)
    scores = (q64 @ k64.T) * scale_f
    scores -= np.max(scores, axis=1, keepdims=True)
    probs = np.exp(scores) / np.sum(np.exp(scores), axis=1, keepdims=True)
    ref = sim.round_to_bf16_fp32(probs.astype(np.float32)).astype(np.float64) @ v64
    assert not np.any(np.isnan(got))
    assert float(np.max(np.abs(got.astype(np.float64) - ref))) < 5e-3


# ---------------------------------------------------------------------------
# 2. Exact Policy Elementwise & Unseen Generic Workloads
# ---------------------------------------------------------------------------

def test_trn1_session_exact_elementwise_zero_premises() -> None:
    m, n = 64, 128
    mlir, contract = sw.make_generic_elementwise_program(
        m, n, variant="affine_exact", dtype="f32"
    )
    s = Session(mlir, contract, target="trn1@v0", device="trn1:0", allowed_policies=("exact",))
    s2 = lower_tile(s, "elemwise", policy="exact", symbol="kcert_exact_affine")
    assert s2.summary()["device_premises"] == []

    with tempfile.TemporaryDirectory() as tmp:
        receipt = s2.build(Path(tmp))
        code = _assert_nki_stage_receipt(
            receipt.stages[0],
            expected_symbol="kcert_exact_affine",
            expected_policy="exact",
            expected_theorem=TILE_EXACT_THEOREM,
        )

    rng = np.random.default_rng(501)
    a = rng.standard_normal((m, n)).astype(np.float32)
    x = rng.standard_normal((m, n)).astype(np.float32)
    b = rng.standard_normal((m, n)).astype(np.float32)
    core = sim.NeuronCoreSim(nc_arch="nc_v2")
    with core.activate():
        kernel = _load_nki_kernel_in_sim(code, "kcert_exact_affine")
        got = sim.to_numpy_fp32(
            kernel(
                sim.as_hbm_tensor(a, sim.nl.float32),
                sim.as_hbm_tensor(x, sim.nl.float32),
                sim.as_hbm_tensor(b, sim.nl.float32),
            )
        )
    ref = (a * x + b).astype(np.float32)
    assert not np.any(np.isnan(got))
    assert float(np.max(np.abs(got - ref))) == 0.0
    assert np.array_equal(got.view(np.uint32), ref.view(np.uint32))


def test_trn1_session_unseen_gemm_bias_relu_and_axpy_tanh() -> None:
    # (a) Unseen contraction + bias + ReLU epilogue
    m, n, k = 64, 128, 64
    mlir_g, contract_g = sw.make_gemm_epilogue_program(
        m, n, k, has_bias=True, activation="relu", in_dtype="bf16", out_dtype="f32"
    )
    sg = Session(mlir_g, contract_g, target="trn1@v0", device="trn1:0", allowed_policies=TILE_POLICIES)
    sg2 = lower_tile(sg, "gemm_epilogue", symbol="kcert_gemm_bias_relu")

    with tempfile.TemporaryDirectory() as tmp:
        receipt_g = sg2.build(Path(tmp))
        code_g = _assert_nki_stage_receipt(receipt_g.stages[0], expected_symbol="kcert_gemm_bias_relu")

    rng = np.random.default_rng(601)
    a = (rng.standard_normal((m, k)) * 0.25).astype(np.float32)
    b = (rng.standard_normal((k, n)) * 0.25).astype(np.float32)
    bias = (rng.standard_normal((1, n)) * 0.2).astype(np.float32)
    core = sim.NeuronCoreSim(nc_arch="nc_v2")
    with core.activate():
        fn_g = _load_nki_kernel_in_sim(code_g, "kcert_gemm_bias_relu")
        got_g = sim.to_numpy_fp32(
            fn_g(
                sim.as_hbm_tensor(a, sim.nl.bfloat16),
                sim.as_hbm_tensor(b, sim.nl.bfloat16),
                sim.as_hbm_tensor(bias, sim.nl.float32),
            )
        )
    mm = sim.round_to_bf16_fp32(a).astype(np.float64) @ sim.round_to_bf16_fp32(b).astype(np.float64)
    ref_g = np.maximum(mm + bias.astype(np.float64), 0.0)
    assert float(np.max(np.abs(got_g.astype(np.float64) - ref_g))) < 1e-3

    # (b) Unseen generic elementwise tanh(a * x + b)
    mlir_e, contract_e = sw.make_generic_elementwise_program(
        64, 128, variant="tanh_affine", dtype="f32"
    )
    se = Session(mlir_e, contract_e, target="trn1@v0", device="trn1:0", allowed_policies=TILE_POLICIES)
    se2 = lower_tile(se, "elemwise", symbol="kcert_axpy_tanh")

    with tempfile.TemporaryDirectory() as tmp:
        receipt_e = se2.build(Path(tmp))
        code_e = _assert_nki_stage_receipt(receipt_e.stages[0], expected_symbol="kcert_axpy_tanh")

    ea = (rng.standard_normal((64, 128)) * 0.5).astype(np.float32)
    ex = (rng.standard_normal((64, 128)) * 0.5).astype(np.float32)
    eb = (rng.standard_normal((64, 128)) * 0.5).astype(np.float32)
    with core.activate():
        fn_e = _load_nki_kernel_in_sim(code_e, "kcert_axpy_tanh")
        got_e = sim.to_numpy_fp32(
            fn_e(
                sim.as_hbm_tensor(ea, sim.nl.float32),
                sim.as_hbm_tensor(ex, sim.nl.float32),
                sim.as_hbm_tensor(eb, sim.nl.float32),
            )
        )
    ref_e = np.tanh(ea.astype(np.float64) * ex.astype(np.float64) + eb.astype(np.float64))
    assert float(np.max(np.abs(got_e.astype(np.float64) - ref_e))) < 1e-4


# ---------------------------------------------------------------------------
# 3. Multi-Stage Layer-1 Exact Rewrites Before lower_tile
# ---------------------------------------------------------------------------

def test_trn1_multistage_layer1_rewrites_then_lower() -> None:
    """Layer-1 exact graph rewrites (prune_dead + reorder) work cleanly on trn1@v0 before lower_tile."""
    mlir, contract = _multistage_dead_rms_gemm_mlir()
    s = Session(mlir, contract, target="trn1@v0", device="trn1:0", allowed_policies=TILE_POLICIES)
    assert [st.id for st in s.stages()] == ["dead_stage", "stage_rms", "stage_gemm"]

    s_pruned = s.prune_dead(["dead_stage"])
    assert [st.id for st in s_pruned.stages()] == ["stage_rms", "stage_gemm"]
    s_reordered = s_pruned.reorder("stage_rms", "stage_gemm")
    assert [st.id for st in s_reordered.stages()] == ["stage_gemm", "stage_rms"]

    s_low1 = lower_tile(s_reordered, "stage_gemm", symbol="stage_gemm")
    s_low2 = lower_tile(s_low1, "stage_rms", symbol="stage_rms")
    with tempfile.TemporaryDirectory() as tmp:
        receipt = s_low2.build(Path(tmp))
        assert len(receipt.stages) == 2
        assert [st["policy"] for st in receipt.stages] == ["bounded", "bounded"]
        _assert_nki_stage_receipt(receipt.stages[0], expected_symbol="stage_gemm")
        _assert_nki_stage_receipt(receipt.stages[1], expected_symbol="stage_rms")


# ---------------------------------------------------------------------------
# 4. Fail-Closed Negative Controls
# ---------------------------------------------------------------------------

def test_trn1_fail_closed_negative_controls() -> None:
    gemm_mlir, gemm_contract = sw.make_gemm_program(128, 128, 128, in_dtype="bf16", out_dtype="f32")

    # 1. CUDA targets (a100@v0, h100@v0) reject tile.compile
    for cuda_target in ("a100@v0", "h100@v0"):
        s_cuda = Session(
            gemm_mlir, gemm_contract, target=cuda_target, device="cuda:0", allowed_policies=TILE_POLICIES
        )
        with pytest.raises(Rejected):
            lower_tile(s_cuda, "gemm", symbol="bad_cuda_tile")

    # 2. trn1@v0 rejects CUDA/Hopper passes
    s_trn = Session(
        gemm_mlir,
        gemm_contract,
        target="trn1@v0",
        device="trn1:0",
        allowed_policies=TILE_POLICIES + ("a100-tf32-mma/v1", "tf32-rna/v1"),
    )
    with pytest.raises(Rejected):
        s_trn.lower("gemm", "contraction.tf32_wgmma")
    with pytest.raises(Rejected):
        s_trn.lower("gemm", "contraction.tf32_mma_bmm")
    with pytest.raises(Rejected):
        emit_hopper_wgmma("fp16-ss", 64, 16, 16, target="trn1@v0", symbol="bad_wgmma")

    # 3. Legacy trn.bf16_gemm family rejected as unknown_subgraph_family
    with pytest.raises(Rejected) as exc_fam:
        s_trn.lower_subgraph("trn.bf16_gemm", m=128, n=128, k=128)
    assert exc_fam.value.code == "unknown_subgraph_family"

    # 4. Legacy trn1-bf16-matmul/v1 policy rejected by both lower_tile and Session
    with pytest.raises(ValueError, match="Legacy workload-scoped policy"):
        lower_tile(s_trn, "gemm", policy="trn1-bf16-matmul/v1")
    with pytest.raises(Rejected):
        s_trn.lower_subgraph("gemm", "tile.compile", policy="trn1-bf16-matmul/v1")

    # 5. Bogus scf.for (a[i,k]*a[i,k] + b[k,j]) rejected by Rocq binder
    bogus_mlir, bogus_contract = _bogus_gemm_mlir(64, 64, 64)
    s_bogus = Session(
        bogus_mlir, bogus_contract, target="trn1@v0", device="trn1:0", allowed_policies=TILE_POLICIES
    )
    with pytest.raises(Rejected):
        lower_tile(s_bogus, "bogus", symbol="bogus_kernel")

    # 6. policy="exact" rejects systolic GEMM (and allowed_policies=("exact",) rejects bounded GEMM)
    with pytest.raises(Rejected):
        lower_tile(s_trn, "gemm", policy="exact", symbol="exact_gemm_bad")
    s_exact_only = Session(
        gemm_mlir, gemm_contract, target="trn1@v0", device="trn1:0", allowed_policies=("exact",)
    )
    with pytest.raises(Rejected):
        lower_tile(s_exact_only, "gemm", policy="bounded", symbol="bounded_disallowed")

    # 7. Invalid Python/NKI identifier symbol rejected
    with pytest.raises(Rejected):
        lower_tile(s_trn, "gemm", symbol="123_invalid")


def test_trn1_review_negative_controls_c1_c2_c3_c4_h3_h4() -> None:
    """Negative-control and mixed-precision regression tests (PR 5 adversarial review C1..C4, H3, H4)."""
    # C1: [Q@K^T, RMSNorm, Y@V] must NOT be miscompiled into FlashAttention-2 Softmax
    c1_mlir = """module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%q: memref<4096xbf16>, %k: memref<4096xbf16>, %v: memref<4096xbf16>, %out: memref<4096xf32>) {
    %s = memref.alloc() : memref<4096xf32>
    %n = memref.alloc() : memref<4096xf32>
    func.call @qk(%q, %k, %s) {kcert.stage = "qk"} : (memref<4096xbf16>, memref<4096xbf16>, memref<4096xf32>) -> ()
    func.call @rms(%s, %n) {kcert.stage = "rms"} : (memref<4096xf32>, memref<4096xf32>) -> ()
    func.call @pv(%n, %v, %out) {kcert.stage = "pv"} : (memref<4096xf32>, memref<4096xbf16>, memref<4096xf32>) -> ()
    return
  }
  func.func @qk(%a: memref<4096xbf16>, %b: memref<4096xbf16>, %c: memref<4096xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %z = arith.constant 0.0 : f32
    scf.for %i = %c0 to %c64 step %c1 {
      %r = arith.muli %i, %c64 : index
      scf.for %j = %c0 to %c64 step %c1 {
        %jc = arith.muli %j, %c64 : index
        %dot = scf.for %p = %c0 to %c64 step %c1 iter_args(%acc = %z) -> (f32) {
          %ia = arith.addi %r, %p : index
          %ib = arith.addi %jc, %p : index
          %va_r = memref.load %a[%ia] : memref<4096xbf16>
          %va = arith.extf %va_r : bf16 to f32
          %vb_r = memref.load %b[%ib] : memref<4096xbf16>
          %vb = arith.extf %vb_r : bf16 to f32
          %nx = math.fma %va, %vb, %acc : f32
          scf.yield %nx : f32
        }
        %ic = arith.addi %r, %j : index
        memref.store %dot, %c[%ic] : memref<4096xf32>
      }
    }
    return
  }
  func.func @rms(%x: memref<4096xf32>, %out: memref<4096xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %z = arith.constant 0.0 : f32
    %one = arith.constant 1.0 : f32
    %inv = arith.constant 0.015625 : f32
    %eps = arith.constant 1.0e-6 : f32
    scf.for %i = %c0 to %c64 step %c1 {
      %r = arith.muli %i, %c64 : index
      %ss = scf.for %j = %c0 to %c64 step %c1 iter_args(%a = %z) -> (f32) {
        %ix = arith.addi %r, %j : index
        %v = memref.load %x[%ix] : memref<4096xf32>
        %sq = arith.mulf %v, %v : f32
        %na = arith.addf %a, %sq : f32
        scf.yield %na : f32
      }
      %ms = arith.mulf %ss, %inv : f32
      %me = arith.addf %ms, %eps : f32
      %rms_v = math.sqrt %me : f32
      %ir = arith.divf %one, %rms_v : f32
      scf.for %j2 = %c0 to %c64 step %c1 {
        %ix2 = arith.addi %r, %j2 : index
        %v2 = memref.load %x[%ix2] : memref<4096xf32>
        %y = arith.mulf %v2, %ir : f32
        memref.store %y, %out[%ix2] : memref<4096xf32>
      }
    }
    return
  }
  func.func @pv(%a: memref<4096xf32>, %b: memref<4096xbf16>, %c: memref<4096xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %z = arith.constant 0.0 : f32
    scf.for %i = %c0 to %c64 step %c1 {
      %r = arith.muli %i, %c64 : index
      scf.for %j = %c0 to %c64 step %c1 {
        %dot = scf.for %p = %c0 to %c64 step %c1 iter_args(%acc = %z) -> (f32) {
          %ia = arith.addi %r, %p : index
          %pn = arith.muli %p, %c64 : index
          %ib = arith.addi %pn, %j : index
          %va = memref.load %a[%ia] : memref<4096xf32>
          %vb_r = memref.load %b[%ib] : memref<4096xbf16>
          %vb = arith.extf %vb_r : bf16 to f32
          %nx = math.fma %va, %vb, %acc : f32
          scf.yield %nx : f32
        }
        %ic = arith.addi %r, %j : index
        memref.store %dot, %c[%ic] : memref<4096xf32>
      }
    }
    return
  }
}
"""
    c1_contract = sw.make_program_contract(["input", "input", "input", "output"])
    for tgt, dev in (("trn1@v0", "trn1:0"), ("tpu_v5e@v0", "tpu_v5e:0")):
        s_c1 = Session(c1_mlir, c1_contract, target=tgt, device=dev, allowed_policies=TILE_POLICIES)
        with pytest.raises(Rejected):
            lower_tile(s_c1, ["qk", "rms", "pv"], symbol="bad_c1_sdpa")

    # C2: RMSNorm with wrong variance scaling constant (2.0 instead of 1/64) MUST be rejected
    rms_mlir, rms_contract = sw.make_rmsnorm_program(64, 64, eps=1e-6, in_dtype="f32", out_dtype="f32")
    inv_str = sw._fmt_f32(1.0 / 64.0)
    bad_rms_mlir = rms_mlir.replace(f"%inv_n = arith.constant {inv_str} : f32", "%inv_n = arith.constant 2.0 : f32")
    assert bad_rms_mlir != rms_mlir
    s_c2 = Session(bad_rms_mlir, rms_contract, target="trn1@v0", device="trn1:0", allowed_policies=TILE_POLICIES)
    with pytest.raises(Rejected):
        lower_tile(s_c2, "rmsnorm", symbol="bad_c2_rms")

    # C2b: RMSNorm with eps < 1e-6 (1e-12 and 0.0) MUST be rejected fail-closed
    for bad_eps_str in ("1.0e-12", "0.0"):
        eps_str = sw._fmt_f32(1e-6)
        bad_eps_mlir = rms_mlir.replace(f"%eps = arith.constant {eps_str} : f32", f"%eps = arith.constant {bad_eps_str} : f32")
        assert bad_eps_mlir != rms_mlir
        s_eps = Session(bad_eps_mlir, rms_contract, target="trn1@v0", device="trn1:0", allowed_policies=TILE_POLICIES)
        with pytest.raises(Rejected):
            lower_tile(s_eps, "rmsnorm", symbol="bad_eps_rms")

    # C3: Single-stage causal contraction on TRN MUST fail closed (never emit unmasked GEMM)
    sdpa_c_mlir, sdpa_c_contract = sw.make_sdpa_pipeline(
        1, 1, 1, 64, 64, 64, causal=True, scale=0.125, in_dtype="bf16", out_dtype="f32"
    )
    s_c3 = Session(sdpa_c_mlir, sdpa_c_contract, target="trn1@v0", device="trn1:0", allowed_policies=TILE_POLICIES)
    with pytest.raises(Rejected):
        lower_tile(s_c3, "bmm_qk", symbol="bad_c3_causal")

    # C4: Fused [rmsnorm, gemm+bias] MUST fail closed (never drop bias!)
    rms_mm_mlir, rms_mm_contract = sw.make_rmsnorm_matmul_pipeline(
        64, 64, 64, has_residual_add=False, eps=1e-6, in_dtype="bf16", out_dtype="f32"
    )
    # Inject a 1D bias vector into the gemm stage of rmsnorm_matmul
    c4_mlir = """module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<4096xbf16>, %w: memref<4096xbf16>, %bias: memref<64xf32>, %out: memref<4096xf32>) {
    %n = memref.alloc() : memref<4096xf32>
    func.call @rms(%x, %n) {kcert.stage = "rms"} : (memref<4096xbf16>, memref<4096xf32>) -> ()
    func.call @mm(%n, %w, %bias, %out) {kcert.stage = "mm"} : (memref<4096xf32>, memref<4096xbf16>, memref<64xf32>, memref<4096xf32>) -> ()
    return
  }
  func.func @rms(%x: memref<4096xbf16>, %out: memref<4096xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %z = arith.constant 0.0 : f32
    %one = arith.constant 1.0 : f32
    %inv = arith.constant 0.015625 : f32
    %eps = arith.constant 1.0e-6 : f32
    scf.for %i = %c0 to %c64 step %c1 {
      %r = arith.muli %i, %c64 : index
      %ss = scf.for %j = %c0 to %c64 step %c1 iter_args(%a = %z) -> (f32) {
        %ix = arith.addi %r, %j : index
        %vr = memref.load %x[%ix] : memref<4096xbf16>
        %v = arith.extf %vr : bf16 to f32
        %sq = arith.mulf %v, %v : f32
        %na = arith.addf %a, %sq : f32
        scf.yield %na : f32
      }
      %ms = arith.mulf %ss, %inv : f32
      %me = arith.addf %ms, %eps : f32
      %rms_v = math.sqrt %me : f32
      %ir = arith.divf %one, %rms_v : f32
      scf.for %j2 = %c0 to %c64 step %c1 {
        %ix2 = arith.addi %r, %j2 : index
        %vr2 = memref.load %x[%ix2] : memref<4096xbf16>
        %v2 = arith.extf %vr2 : bf16 to f32
        %y = arith.mulf %v2, %ir : f32
        memref.store %y, %out[%ix2] : memref<4096xf32>
      }
    }
    return
  }
  func.func @mm(%a: memref<4096xf32>, %b: memref<4096xbf16>, %bias: memref<64xf32>, %c: memref<4096xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %z = arith.constant 0.0 : f32
    scf.for %i = %c0 to %c64 step %c1 {
      %r = arith.muli %i, %c64 : index
      scf.for %j = %c0 to %c64 step %c1 {
        %dot = scf.for %p = %c0 to %c64 step %c1 iter_args(%acc = %z) -> (f32) {
          %ia = arith.addi %r, %p : index
          %pn = arith.muli %p, %c64 : index
          %ib = arith.addi %pn, %j : index
          %va = memref.load %a[%ia] : memref<4096xf32>
          %vb_r = memref.load %b[%ib] : memref<4096xbf16>
          %vb = arith.extf %vb_r : bf16 to f32
          %nx = math.fma %va, %vb, %acc : f32
          scf.yield %nx : f32
        }
        %bv = memref.load %bias[%j] : memref<64xf32>
        %sum = arith.addf %dot, %bv : f32
        %ic = arith.addi %r, %j : index
        memref.store %sum, %c[%ic] : memref<4096xf32>
      }
    }
    return
  }
}
"""
    c4_contract = sw.make_program_contract(["input", "input", "input", "output"])
    s_c4 = Session(c4_mlir, c4_contract, target="trn1@v0", device="trn1:0", allowed_policies=TILE_POLICIES)
    with pytest.raises(Rejected):
        lower_tile(s_c4, ["rms", "mm"], symbol="bad_c4_bias")

    # H4: policy="exact" with aliased input/output buffers in pipeline MUST fail closed
    h4_mlir = """module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<4096xf32>, %y: memref<4096xf32>) {
    func.call @add(%x, %x, %y) {kcert.stage = "add"} : (memref<4096xf32>, memref<4096xf32>, memref<4096xf32>) -> ()
    return
  }
  func.func @add(%a: memref<4096xf32>, %b: memref<4096xf32>, %c: memref<4096xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    scf.for %i = %c0 to %c64 step %c1 {
      %r = arith.muli %i, %c64 : index
      scf.for %j = %c0 to %c64 step %c1 {
        %ix = arith.addi %r, %j : index
        %va = memref.load %a[%ix] : memref<4096xf32>
        %vb = memref.load %b[%ix] : memref<4096xf32>
        %s = arith.addf %va, %vb : f32
        memref.store %s, %c[%ix] : memref<4096xf32>
      }
    }
    return
  }
}
"""
    h4_contract = sw.make_program_contract(["input", "output"])
    s_h4 = Session(h4_mlir, h4_contract, target="trn1@v0", device="trn1:0", allowed_policies=TILE_POLICIES)
    with pytest.raises(Rejected):
        lower_tile(s_h4, "add", policy="exact", symbol="bad_h4_alias")
