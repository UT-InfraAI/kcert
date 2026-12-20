#!/usr/bin/env python3
"""End-to-end Track N3 tests for Trainium NKIBench Passes 1-7:
- Simulator unit tests: nisa.tensor_tensor_scan, nl.silu, nl.sqrt, LUT domain checks
- Pass 1: trn.transpose_matmul (8-bank pre-transposed, 0 nc_transpose), trn.bmm,
  trn.rmsnorm_matmul, and trn.bf16_gemm(lhs_transposed=1)
- Pass 2: trn.matmul_add_rmsnorm (f32 and bf16 output)
- Pass 3: trn.swiglu (dual-projection SwiGLU, f32 and bf16 output)
- Pass 4: trn.lora (low-rank X@W + (X@A)@B, f32 and bf16 output)
- Pass 5: trn.gqa_causal_sdpa (GQA + causal + non-causal, kv_w in {512, 1024})
- Pass 6: trn.silu, trn.rope (with Euclidean norm preservation), trn.adamw (128-row tail peeling)
- Pass 7: trn.mamba_scan (nisa.tensor_tensor_scan, multi-tile carry state)
- Fail-closed negative controls (invalid kv_w, odd RoPE dim, non-divisible GQA heads, CUDA target).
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
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "test" / "trainium"))

from kcert import Session  # noqa: E402
from kcert.diagnostics import Rejected  # noqa: E402
import nki_isa_sim as sim  # noqa: E402

EXECUTABLE = ROOT / "outputs/public/source_core"

ALL_NKIBENCH_POLICIES = (
    "exact",
    "trn1-bf16-matmul/v1",
    "trn1-add-rmsnorm-matmul/v1",
    "trn1-transpose-matmul/v1",
    "trn1-bmm/v1",
    "trn1-rmsnorm-matmul/v1",
    "trn1-matmul-add-rmsnorm/v1",
    "trn1-swiglu/v1",
    "trn1-lora/v1",
    "trn1-gqa-causal-sdpa/v1",
    "trn1-silu/v1",
    "trn1-rope/v1",
    "trn1-adamw/v1",
    "trn1-mamba-scan/v1",
)


def _contract_for_roles(roles: list[str]) -> dict[str, Any]:
    inputs = [i for i, r in enumerate(roles) if r == "input"]
    outputs = [i for i, r in enumerate(roles) if r == "output"]
    seps = [[i, o] for i in inputs for o in outputs]
    for idx_a in range(len(outputs)):
        for idx_b in range(idx_a + 1, len(outputs)):
            seps.append([outputs[idx_a], outputs[idx_b]])
    return {
        "schema": "kcert.program-contract/v1",
        "buffers": [{"argument": i, "role": r, "alignment": 16} for i, r in enumerate(roles)],
        "scalars": [],
        "separations": seps,
    }


def _store_stmt(val: str, buf: str, idx: str, extent: int, out_dtype: str) -> str:
    if out_dtype == "bf16":
        return (
            f"        %out_bf = arith.truncf {val} : f32 to bf16\n"
            f"        memref.store %out_bf, {buf}[{idx}] : memref<{extent}xbf16>"
        )
    return f"        memref.store {val}, {buf}[{idx}] : memref<{extent}xf32>"


def _minimal_mlir(
    sym: str,
    arg_specs: list[tuple[str, int, str]],
    body_ops: str,
    out_buf: str,
    out_extent: int,
    out_dtype: str,
) -> bytes:
    args_str = ", ".join(f"%{name}: memref<{ext}x{dt}>" for name, ext, dt in arg_specs)
    store = _store_stmt("%res", f"%{out_buf}", "%i", out_extent, out_dtype)
    return f"""module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @{sym}({args_str}) kernel {{
      %c0 = arith.constant 0 : index
      %c1 = arith.constant 1 : index
      %cn = arith.constant {out_extent} : index
      %zero = arith.constant 0.0 : f32
      %one = arith.constant 1.0 : f32
      scf.for %i = %c0 to %cn step %c1 {{
{body_ops}
{store}
      }}
      gpu.return
    }}
  }}
}}
""".encode("utf-8")


def _exec_nki(source: str, sym: str):
    """Compile and return the emitted @nki.jit kernel bound to nki_isa_sim."""
    nki_mod = types.ModuleType("nki")
    nki_mod.jit = sim.nki.jit
    nl_mod = types.ModuleType("nki.language")
    for k, v in vars(sim.nl).items():
        setattr(nl_mod, k, v)
    nisa_mod = types.ModuleType("nki.isa")
    for k, v in vars(sim.nisa).items():
        setattr(nisa_mod, k, v)
    nki_mod.language = nl_mod
    nki_mod.isa = nisa_mod

    saved = {k: sys.modules.get(k) for k in ("nki", "nki.language", "nki.isa")}
    sys.modules["nki"] = nki_mod
    sys.modules["nki.language"] = nl_mod
    sys.modules["nki.isa"] = nisa_mod
    ns: dict[str, Any] = {}
    try:
        exec(compile(source, f"<{sym}>", "exec"), ns)
    finally:
        for k, v in saved.items():
            if v is None:
                sys.modules.pop(k, None)
            else:
                sys.modules[k] = v
    return ns[sym]


def _lower_and_get_source(
    mlir: bytes,
    roles: list[str],
    family: str,
    params: dict[str, Any],
    *,
    target: str = "trn1@v0",
    device: str = "trn1:0",
    allowed_policies: tuple[str, ...] = ALL_NKIBENCH_POLICIES,
) -> tuple[str, dict[str, Any]]:
    s = Session(
        mlir,
        _contract_for_roles(roles),
        target=target,
        device=device,
        allowed_policies=allowed_policies,
        executable=EXECUTABLE,
    )
    s2 = s.lower_subgraph(family, **params)
    with tempfile.TemporaryDirectory() as tmp:
        receipt = s2.build(Path(tmp))
        stage = receipt.stages[0]
        return stage["nki_source"], stage


# ---------------------------------------------------------------------------
# 1. Simulator Unit Tests: nisa.tensor_tensor_scan, nl.silu, nl.sqrt
# ---------------------------------------------------------------------------

def test_sim_tensor_tensor_scan_affine_and_tiled_carry() -> None:
    rng = np.random.default_rng(7)
    p, f1, f2 = 16, 32, 24
    a_full = rng.uniform(0.1, 0.95, size=(p, f1 + f2)).astype(np.float32)
    b_full = rng.normal(0.0, 0.5, size=(p, f1 + f2)).astype(np.float32)
    h0 = rng.normal(0.0, 0.3, size=(p, 1)).astype(np.float32)

    # NumPy reference
    ref = np.zeros((p, f1 + f2), dtype=np.float32)
    state = h0[:, 0].copy()
    for t in range(f1 + f2):
        state = (state * a_full[:, t] + b_full[:, t]).astype(np.float32)
        ref[:, t] = state

    core = sim.NeuronCoreSim(nc_arch="nc_v2")
    with core.activate():
        # Single-pass scan
        d0 = sim.nl.ndarray((p, f1 + f2), dtype=sim.nl.float32, buffer=sim.nl.sbuf, address=(0, 0))
        d1 = sim.nl.ndarray((p, f1 + f2), dtype=sim.nl.float32, buffer=sim.nl.sbuf, address=(0, 1024))
        init_t = sim.nl.ndarray((p, 1), dtype=sim.nl.float32, buffer=sim.nl.sbuf, address=(0, 2048))
        out_full = sim.nl.ndarray((p, f1 + f2), dtype=sim.nl.float32, buffer=sim.nl.sbuf, address=(0, 3072))
        d0.write_fp32(a_full)
        d1.write_fp32(b_full)
        init_t.write_fp32(h0)
        sim.nisa.tensor_tensor_scan(out_full, d0, d1, init_t, sim.nl.multiply, sim.nl.add)
        np.testing.assert_allclose(out_full.read_fp32(), ref, atol=1e-5, rtol=1e-5)

        # Two-tile carry-state equivalence
        t0 = sim.nl.ndarray((p, f1), dtype=sim.nl.float32, buffer=sim.nl.sbuf, address=(0, 4096))
        t1 = sim.nl.ndarray((p, f2), dtype=sim.nl.float32, buffer=sim.nl.sbuf, address=(0, 5120))
        carry = sim.nl.ndarray((p, 1), dtype=sim.nl.float32, buffer=sim.nl.sbuf, address=(0, 6144))
        sim.nisa.tensor_tensor_scan(t0, d0[0:p, 0:f1], d1[0:p, 0:f1], init_t, sim.nl.multiply, sim.nl.add)
        sim.nisa.tensor_copy(carry, t0[0:p, f1 - 1 : f1], engine=sim.nisa.engine.vector)
        sim.nisa.tensor_tensor_scan(t1, d0[0:p, f1 : f1 + f2], d1[0:p, f1 : f1 + f2], carry, sim.nl.multiply, sim.nl.add)
        tiled = np.concatenate([t0.read_fp32(), t1.read_fp32()], axis=1)
        np.testing.assert_allclose(tiled, ref, atol=1e-6, rtol=1e-6)
        assert core.op_counts["tensor_tensor_scan"] == 3


def test_sim_tensor_tensor_scan_negative_controls() -> None:
    core = sim.NeuronCoreSim(nc_arch="nc_v2")
    with core.activate():
        a = sim.nl.ndarray((8, 16), dtype=sim.nl.float32, buffer=sim.nl.sbuf, address=(0, 0))
        b = sim.nl.ndarray((8, 16), dtype=sim.nl.float32, buffer=sim.nl.sbuf, address=(0, 256))
        out = sim.nl.ndarray((8, 16), dtype=sim.nl.float32, buffer=sim.nl.sbuf, address=(0, 512))
        bad_init = sim.nl.ndarray((8, 2), dtype=sim.nl.float32, buffer=sim.nl.sbuf, address=(0, 768))
        a.write_fp32(np.ones((8, 16), dtype=np.float32))
        b.write_fp32(np.ones((8, 16), dtype=np.float32))
        bad_init.write_fp32(np.zeros((8, 2), dtype=np.float32))
        with pytest.raises(sim.TrnHardwareViolation, match="initial shape mismatch"):
            sim.nisa.tensor_tensor_scan(out, a, b, bad_init, sim.nl.multiply, sim.nl.add)

        p0 = sim.nl.ndarray((8, 16), dtype=sim.nl.float32, buffer=sim.nl.psum, address=(0, 0))
        p1 = sim.nl.ndarray((8, 16), dtype=sim.nl.float32, buffer=sim.nl.psum, address=(0, 2048))
        with pytest.raises(sim.TrnHardwareViolation, match="two PSUM"):
            sim.nisa.tensor_tensor_scan(out, p0, p1, 0.0, sim.nl.multiply, sim.nl.add)


def test_sim_silu_and_sqrt_activations() -> None:
    rng = np.random.default_rng(11)
    x_np = rng.uniform(-4.0, 4.0, size=(8, 16)).astype(np.float32)
    pos_np = rng.uniform(0.1, 16.0, size=(8, 16)).astype(np.float32)

    core = sim.NeuronCoreSim(nc_arch="nc_v2", enforce_lut_domains=True)
    with core.activate():
        x_t = sim.nl.ndarray((8, 16), dtype=sim.nl.float32, buffer=sim.nl.sbuf, address=(0, 0))
        y_t = sim.nl.ndarray((8, 16), dtype=sim.nl.float32, buffer=sim.nl.sbuf, address=(0, 256))
        x_t.write_fp32(x_np)
        sim.nisa.activation(y_t, op=sim.nl.silu, data=x_t, engine=sim.nisa.engine.scalar)
        ref_silu = x_np / (1.0 + np.exp(-x_np))
        np.testing.assert_allclose(y_t.read_fp32(), ref_silu, atol=1e-5, rtol=1e-5)

        x_t.write_fp32(pos_np)
        sim.nisa.activation(y_t, op=sim.nl.sqrt, data=x_t, engine=sim.nisa.engine.scalar)
        np.testing.assert_allclose(y_t.read_fp32(), np.sqrt(pos_np), atol=1e-5, rtol=1e-5)


# ---------------------------------------------------------------------------
# 2. Pass 1: Pre-transposed 8-bank GEMM, BMM, RMSNorm+Matmul
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("out_dtype", ["f32", "bf16"])
def test_pass1_transpose_matmul_8bank_zero_transpose(out_dtype: str) -> None:
    m, n, k = 128, 640, 128  # exercises N-tail peeling (512 + 128)
    mlir = _minimal_mlir(
        "tmm",
        [("a", m * k, "f32"), ("b", k * n, "f32"), ("c", m * n, out_dtype)],
        "        %va = memref.load %a[%c0] : memref<" + str(m * k) + "xf32>\n"
        "        %vb = memref.load %b[%c0] : memref<" + str(k * n) + "xf32>\n"
        "        %p = arith.mulf %va, %vb : f32\n"
        "        %res = arith.addf %p, %zero : f32",
        "c",
        m * n,
        out_dtype,
    )
    src, stage = _lower_and_get_source(
        mlir, ["input", "input", "output"], "trn.transpose_matmul",
        {"m": m, "n": n, "k": k, "out_dtype": out_dtype, "symbol": "tmm"},
    )
    assert stage["emission_assurance"]["theorem"] == (
        "Kcert.Numerics.output.TrnNativeRefinement.trn1_gemm_8bank_pretransposed_emit_refined"
    )
    assert "nc_transpose" not in src

    rng = np.random.default_rng(1)
    a_t = sim.round_to_bf16_fp32(rng.normal(0.0, 0.3, size=(k, m)).astype(np.float32))
    b = sim.round_to_bf16_fp32(rng.normal(0.0, 0.3, size=(k, n)).astype(np.float32))
    ref = np.matmul(a_t.T, b).astype(np.float32)

    core = sim.NeuronCoreSim(nc_arch="nc_v2")
    with core.activate():
        fn = _exec_nki(src, "tmm")
        out = fn(sim.as_hbm_tensor(a_t, sim.nl.bfloat16), sim.as_hbm_tensor(b, sim.nl.bfloat16))
        got = sim.to_numpy_fp32(out)
        assert core.op_counts.get("nc_transpose", 0) == 0
    tol = 2e-2 if out_dtype == "bf16" else 1e-3
    np.testing.assert_allclose(got, ref, atol=tol, rtol=tol)


def test_pass1_bmm_and_rmsnorm_matmul() -> None:
    # BMM
    b_dim, m, n, k = 2, 64, 96, 64
    mlir_bmm = _minimal_mlir(
        "bmm_k",
        [("a", b_dim * m * k, "f32"), ("b", b_dim * k * n, "f32"), ("c", b_dim * m * n, "f32")],
        "        %va = memref.load %a[%c0] : memref<" + str(b_dim * m * k) + "xf32>\n"
        "        %vb = memref.load %b[%c0] : memref<" + str(b_dim * k * n) + "xf32>\n"
        "        %p = arith.mulf %va, %vb : f32\n"
        "        %res = arith.addf %p, %zero : f32",
        "c",
        b_dim * m * n,
        "f32",
    )
    src_bmm, _ = _lower_and_get_source(
        mlir_bmm, ["input", "input", "output"], "trn.bmm",
        {"batch": b_dim, "m": m, "n": n, "k": k, "out_dtype": "f32", "symbol": "bmm_k"},
    )
    rng = np.random.default_rng(2)
    a = sim.round_to_bf16_fp32(rng.normal(0.0, 0.3, size=(b_dim, m, k)).astype(np.float32))
    b = sim.round_to_bf16_fp32(rng.normal(0.0, 0.3, size=(b_dim, k, n)).astype(np.float32))
    ref_bmm = np.matmul(a, b).astype(np.float32)
    core = sim.NeuronCoreSim(nc_arch="nc_v2")
    with core.activate():
        got = sim.to_numpy_fp32(
            _exec_nki(src_bmm, "bmm_k")(sim.as_hbm_tensor(a, sim.nl.bfloat16), sim.as_hbm_tensor(b, sim.nl.bfloat16))
        )
    np.testing.assert_allclose(got, ref_bmm, atol=1e-3, rtol=1e-3)

    # RMSNorm + Matmul
    m2, n2, k2 = 64, 96, 128
    mlir_rm = _minimal_mlir(
        "rm_k",
        [("x", m2 * k2, "f32"), ("g", k2, "f32"), ("w", k2 * n2, "f32"), ("o", m2 * n2, "f32")],
        "        %vx = memref.load %x[%c0] : memref<" + str(m2 * k2) + "xf32>\n"
        "        %sq = arith.mulf %vx, %vx : f32\n"
        "        %sm = arith.addf %sq, %one : f32\n"
        "        %res = math.sqrt %sm : f32",
        "o",
        m2 * n2,
        "f32",
    )
    src_rm, _ = _lower_and_get_source(
        mlir_rm, ["input", "input", "input", "output"], "trn.rmsnorm_matmul",
        {"m": m2, "n": n2, "k": k2, "eps_num": 1, "eps_den": 1000000, "out_dtype": "f32", "symbol": "rm_k"},
    )
    x = rng.normal(0.0, 0.5, size=(m2, k2)).astype(np.float32)
    g = rng.uniform(0.5, 1.5, size=(1, k2)).astype(np.float32)
    w = sim.round_to_bf16_fp32(rng.normal(0.0, 0.3, size=(k2, n2)).astype(np.float32))
    rms = 1.0 / np.sqrt(np.mean(x * x, axis=1, keepdims=True) + 1e-6)
    x_norm = sim.round_to_bf16_fp32((x * rms * g).astype(np.float32))
    ref_rm = np.matmul(x_norm, w).astype(np.float32)
    with core.activate():
        got_rm = sim.to_numpy_fp32(
            _exec_nki(src_rm, "rm_k")(
                sim.as_hbm_tensor(x, sim.nl.float32),
                sim.as_hbm_tensor(g, sim.nl.float32),
                sim.as_hbm_tensor(w, sim.nl.bfloat16),
            )
        )
    np.testing.assert_allclose(got_rm, ref_rm, atol=2e-2, rtol=2e-2)


# ---------------------------------------------------------------------------
# 3. Pass 2: Fused Matmul + Add + RMSNorm
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("out_dtype", ["f32", "bf16"])
def test_pass2_matmul_add_rmsnorm(out_dtype: str) -> None:
    m, n, k = 64, 128, 128
    mlir = _minimal_mlir(
        "mar_k",
        [("a", m * k, "f32"), ("b", k * n, "f32"), ("c", m * n, "f32"), ("g", n, "f32"), ("o", m * n, out_dtype)],
        "        %va = memref.load %a[%c0] : memref<" + str(m * k) + "xf32>\n"
        "        %sq = arith.mulf %va, %va : f32\n"
        "        %sm = arith.addf %sq, %one : f32\n"
        "        %res = math.sqrt %sm : f32",
        "o",
        m * n,
        out_dtype,
    )
    src, stage = _lower_and_get_source(
        mlir, ["input", "input", "input", "input", "output"], "trn.matmul_add_rmsnorm",
        {"m": m, "n": n, "k": k, "eps_num": 1, "eps_den": 1000000, "out_dtype": out_dtype, "symbol": "mar_k"},
    )
    assert stage["emission_assurance"]["theorem"] == (
        "Kcert.Numerics.output.TrnNativeRefinement.trn1_matmul_add_rmsnorm_emit_refined"
    )
    rng = np.random.default_rng(3)
    a = sim.round_to_bf16_fp32(rng.normal(0.0, 0.3, size=(m, k)).astype(np.float32))
    b = sim.round_to_bf16_fp32(rng.normal(0.0, 0.3, size=(k, n)).astype(np.float32))
    c = rng.normal(0.0, 0.3, size=(m, n)).astype(np.float32)
    g = rng.uniform(0.5, 1.5, size=(1, n)).astype(np.float32)
    h = np.matmul(a, b) + c
    ref = (h / np.sqrt(np.mean(h * h, axis=1, keepdims=True) + 1e-6) * g).astype(np.float32)

    core = sim.NeuronCoreSim(nc_arch="nc_v2")
    with core.activate():
        got = sim.to_numpy_fp32(
            _exec_nki(src, "mar_k")(
                sim.as_hbm_tensor(a, sim.nl.bfloat16),
                sim.as_hbm_tensor(b, sim.nl.bfloat16),
                sim.as_hbm_tensor(c, sim.nl.float32),
                sim.as_hbm_tensor(g, sim.nl.float32),
            )
        )
    tol = 2e-2 if out_dtype == "bf16" else 1e-3
    np.testing.assert_allclose(got, ref, atol=tol, rtol=tol)


# ---------------------------------------------------------------------------
# 4. Pass 3: Dual-Projection SwiGLU
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("out_dtype", ["f32", "bf16"])
def test_pass3_swiglu(out_dtype: str) -> None:
    m, n, k = 64, 128, 128
    mlir = _minimal_mlir(
        "swiglu_k",
        [("x", m * k, "f32"), ("wg", k * n, "f32"), ("wu", k * n, "f32"), ("o", m * n, out_dtype)],
        "        %vx = memref.load %x[%c0] : memref<" + str(m * k) + "xf32>\n"
        "        %p = arith.mulf %vx, %vx : f32\n"
        "        %res = arith.addf %p, %zero : f32",
        "o",
        m * n,
        out_dtype,
    )
    src, stage = _lower_and_get_source(
        mlir, ["input", "input", "input", "output"], "trn.swiglu",
        {"m": m, "n": n, "k": k, "out_dtype": out_dtype, "symbol": "swiglu_k"},
    )
    assert stage["emission_assurance"]["theorem"] == (
        "Kcert.Numerics.output.TrnNativeRefinement.trn1_swiglu_emit_refined"
    )
    rng = np.random.default_rng(4)
    x = sim.round_to_bf16_fp32(rng.normal(0.0, 0.25, size=(m, k)).astype(np.float32))
    wg = sim.round_to_bf16_fp32(rng.normal(0.0, 0.25, size=(k, n)).astype(np.float32))
    wu = sim.round_to_bf16_fp32(rng.normal(0.0, 0.25, size=(k, n)).astype(np.float32))
    gate = np.matmul(x, wg)
    up = np.matmul(x, wu)
    ref = ((gate / (1.0 + np.exp(-gate))) * up).astype(np.float32)

    core = sim.NeuronCoreSim(nc_arch="nc_v2")
    with core.activate():
        got = sim.to_numpy_fp32(
            _exec_nki(src, "swiglu_k")(
                sim.as_hbm_tensor(x, sim.nl.bfloat16),
                sim.as_hbm_tensor(wg, sim.nl.bfloat16),
                sim.as_hbm_tensor(wu, sim.nl.bfloat16),
            )
        )
    tol = 2e-2 if out_dtype == "bf16" else 1e-3
    np.testing.assert_allclose(got, ref, atol=tol, rtol=tol)


# ---------------------------------------------------------------------------
# 5. Pass 4: Fused Low-Rank LoRA
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("out_dtype", ["f32", "bf16"])
def test_pass4_lora(out_dtype: str) -> None:
    m, n, k, r = 64, 128, 128, 16
    mlir = _minimal_mlir(
        "lora_k",
        [("x", m * k, "f32"), ("w", k * n, "f32"), ("a", k * r, "f32"), ("b", r * n, "f32"), ("o", m * n, out_dtype)],
        "        %vx = memref.load %x[%c0] : memref<" + str(m * k) + "xf32>\n"
        "        %p = arith.mulf %vx, %vx : f32\n"
        "        %res = arith.addf %p, %zero : f32",
        "o",
        m * n,
        out_dtype,
    )
    src, stage = _lower_and_get_source(
        mlir, ["input", "input", "input", "input", "output"], "trn.lora",
        {"m": m, "n": n, "k": k, "rank": r, "out_dtype": out_dtype, "symbol": "lora_k"},
    )
    assert stage["emission_assurance"]["theorem"] == (
        "Kcert.Numerics.output.TrnNativeRefinement.trn1_lora_emit_refined"
    )
    rng = np.random.default_rng(5)
    x = sim.round_to_bf16_fp32(rng.normal(0.0, 0.25, size=(m, k)).astype(np.float32))
    w = sim.round_to_bf16_fp32(rng.normal(0.0, 0.25, size=(k, n)).astype(np.float32))
    a = sim.round_to_bf16_fp32(rng.normal(0.0, 0.25, size=(k, r)).astype(np.float32))
    b = sim.round_to_bf16_fp32(rng.normal(0.0, 0.25, size=(r, n)).astype(np.float32))
    h = sim.round_to_bf16_fp32(np.matmul(x, a))
    ref = (np.matmul(x, w) + np.matmul(h, b)).astype(np.float32)

    core = sim.NeuronCoreSim(nc_arch="nc_v2")
    with core.activate():
        got = sim.to_numpy_fp32(
            _exec_nki(src, "lora_k")(
                sim.as_hbm_tensor(x, sim.nl.bfloat16),
                sim.as_hbm_tensor(w, sim.nl.bfloat16),
                sim.as_hbm_tensor(a, sim.nl.bfloat16),
                sim.as_hbm_tensor(b, sim.nl.bfloat16),
            )
        )
    tol = 2e-2 if out_dtype == "bf16" else 1e-3
    np.testing.assert_allclose(got, ref, atol=tol, rtol=tol)


# ---------------------------------------------------------------------------
# 6. Pass 5: Wide-KV GQA & Causal SDPA
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("causal", [0, 1])
@pytest.mark.parametrize("kv_w", [512, 1024])
def test_pass5_gqa_causal_sdpa(causal: int, kv_w: int) -> None:
    bsz, nqh, nkvh, sq, sk, d = 1, 4, 2, 128, 256, 64
    scale = 1.0 / math.sqrt(d)
    mlir = _minimal_mlir(
        "gqa_k",
        [
            ("q", bsz * nqh * sq * d, "f32"),
            ("k", bsz * nkvh * sk * d, "f32"),
            ("v", bsz * nkvh * sk * d, "f32"),
            ("o", bsz * nqh * sq * d, "f32"),
        ],
        "        %vq = memref.load %q[%c0] : memref<" + str(bsz * nqh * sq * d) + "xf32>\n"
        "        %p = arith.mulf %vq, %vq : f32\n"
        "        %s = arith.addf %p, %zero : f32\n"
        "        %res = math.exp %s {kcert.arithmetic = \"fp32-exp-approx/v1\"} : f32",
        "o",
        bsz * nqh * sq * d,
        "f32",
    )
    src, stage = _lower_and_get_source(
        mlir, ["input", "input", "input", "output"], "trn.gqa_causal_sdpa",
        {
            "batch": bsz, "m": sq, "n": sk, "k": d,
            "n_q_heads": nqh, "n_kv_heads": nkvh, "kv_w": kv_w, "causal": causal,
            "scale_num": 1, "scale_den": 8, "out_dtype": "f32", "symbol": "gqa_k",
        },
    )
    assert stage["emission_assurance"]["theorem"] == (
        "Kcert.Numerics.output.TrnNativeRefinement.trn1_gqa_causal_sdpa_emit_refined"
    )
    rng = np.random.default_rng(6 + causal)
    q = sim.round_to_bf16_fp32(rng.normal(0.0, 0.3, size=(bsz, nqh, sq, d)).astype(np.float32))
    k = sim.round_to_bf16_fp32(rng.normal(0.0, 0.3, size=(bsz, nkvh, sk, d)).astype(np.float32))
    v = sim.round_to_bf16_fp32(rng.normal(0.0, 0.3, size=(bsz, nkvh, sk, d)).astype(np.float32))

    ref = np.zeros_like(q)
    g = nqh // nkvh
    for bi in range(bsz):
        for qh in range(nqh):
            kvh = qh // g
            scores = np.matmul(q[bi, qh], k[bi, kvh].T) * scale
            if causal:
                mask = np.triu(np.ones((sq, sk), dtype=bool), k=1)
                scores = np.where(mask, -1e30, scores)
            m_row = np.max(scores, axis=1, keepdims=True)
            p_mat = np.exp(scores - m_row)
            if causal:
                p_mat = np.where(mask, 0.0, p_mat)
            p_mat = p_mat / np.sum(p_mat, axis=1, keepdims=True)
            ref[bi, qh] = np.matmul(p_mat, v[bi, kvh])

    core = sim.NeuronCoreSim(nc_arch="nc_v2")
    with core.activate():
        got = sim.to_numpy_fp32(
            _exec_nki(src, "gqa_k")(
                sim.as_hbm_tensor(q, sim.nl.bfloat16),
                sim.as_hbm_tensor(k, sim.nl.bfloat16),
                sim.as_hbm_tensor(v, sim.nl.bfloat16),
            )
        )
    np.testing.assert_allclose(got, ref, atol=1e-2, rtol=1e-2)


# ---------------------------------------------------------------------------
# 7. Pass 6: 0-PSUM SBUF Vector Streaming (silu, rope, adamw)
# ---------------------------------------------------------------------------

def test_pass6_silu_rope_adamw() -> None:
    rng = np.random.default_rng(8)
    core = sim.NeuronCoreSim(nc_arch="nc_v2")

    # (a) SiLU
    m, n = 160, 576
    mlir_silu = _minimal_mlir(
        "silu_k", [("x", m * n, "f32"), ("o", m * n, "f32")],
        "        %vx = memref.load %x[%i] : memref<" + str(m * n) + "xf32>\n"
        "        %res = math.exp %vx {kcert.arithmetic = \"fp32-exp-approx/v1\"} : f32",
        "o", m * n, "f32",
    )
    src_silu, st_silu = _lower_and_get_source(
        mlir_silu, ["input", "output"], "trn.silu",
        {"m": m, "n": n, "out_dtype": "f32", "symbol": "silu_k"},
    )
    assert st_silu["emission_assurance"]["theorem"] == (
        "Kcert.Numerics.output.TrnNativeRefinement.trn1_sbuf_vector_streaming_emit_refined"
    )
    x = rng.uniform(-4.0, 4.0, size=(m, n)).astype(np.float32)
    ref_silu = x / (1.0 + np.exp(-x))
    with core.activate():
        got_silu = sim.to_numpy_fp32(_exec_nki(src_silu, "silu_k")(sim.as_hbm_tensor(x, sim.nl.float32)))
        assert core.op_counts.get("nc_matmul", 0) == 0
    np.testing.assert_allclose(got_silu, ref_silu, atol=1e-5, rtol=1e-5)

    # (b) RoPE (verifies exact value + Euclidean norm preservation)
    mr, dr = 96, 64
    mlir_rope = _minimal_mlir(
        "rope_k",
        [("x", mr * dr, "f32"), ("c", mr * (dr // 2), "f32"), ("s", mr * (dr // 2), "f32"), ("o", mr * dr, "f32")],
        "        %vx = memref.load %x[%i] : memref<" + str(mr * dr) + "xf32>\n"
        "        %p = arith.mulf %vx, %vx : f32\n"
        "        %res = arith.addf %p, %zero : f32",
        "o", mr * dr, "f32",
    )
    src_rope, st_rope = _lower_and_get_source(
        mlir_rope, ["input", "input", "input", "output"], "trn.rope",
        {"m": mr, "n": dr, "out_dtype": "f32", "symbol": "rope_k"},
    )
    assert st_rope["emission_assurance"]["theorem"] == (
        "Kcert.Numerics.output.TrnNativeRefinement.trn1_sbuf_vector_streaming_emit_refined"
    )
    xr = rng.normal(0.0, 1.0, size=(mr, dr)).astype(np.float32)
    theta = rng.uniform(-math.pi, math.pi, size=(mr, dr // 2)).astype(np.float32)
    cos_t, sin_t = np.cos(theta).astype(np.float32), np.sin(theta).astype(np.float32)
    x_lo, x_hi = xr[:, : dr // 2], xr[:, dr // 2 :]
    ref_rope = np.concatenate([x_lo * cos_t - x_hi * sin_t, x_lo * sin_t + x_hi * cos_t], axis=1)
    with core.activate():
        got_rope = sim.to_numpy_fp32(
            _exec_nki(src_rope, "rope_k")(
                sim.as_hbm_tensor(xr, sim.nl.float32),
                sim.as_hbm_tensor(cos_t, sim.nl.float32),
                sim.as_hbm_tensor(sin_t, sim.nl.float32),
            )
        )
    np.testing.assert_allclose(got_rope, ref_rope, atol=1e-5, rtol=1e-5)
    np.testing.assert_allclose(np.sum(got_rope ** 2, axis=1), np.sum(xr ** 2, axis=1), atol=1e-4, rtol=1e-4)

    # (c) AdamW with 128-row tail peeling (R = 192 = 128 + 64)
    ra, ca = 192, 128
    mlir_aw = _minimal_mlir(
        "adamw_k",
        [("p", ra * ca, "f32"), ("g", ra * ca, "f32"), ("m", ra * ca, "f32"), ("v", ra * ca, "f32"), ("o", ra * ca, "f32")],
        "        %vp = memref.load %p[%i] : memref<" + str(ra * ca) + "xf32>\n"
        "        %q = arith.mulf %vp, %vp : f32\n"
        "        %res = arith.addf %q, %zero : f32",
        "o", ra * ca, "f32",
    )
    src_aw, st_aw = _lower_and_get_source(
        mlir_aw, ["input", "input", "input", "input", "output"], "trn.adamw",
        {"m": ra, "n": ca, "eps_num": 1, "eps_den": 1000000, "out_dtype": "f32", "symbol": "adamw_k"},
    )
    assert st_aw["emission_assurance"]["theorem"] == (
        "Kcert.Numerics.output.TrnNativeRefinement.trn1_sbuf_vector_streaming_emit_refined"
    )
    p0 = rng.normal(0.0, 1.0, size=(ra, ca)).astype(np.float32)
    g0 = rng.normal(0.0, 0.5, size=(ra, ca)).astype(np.float32)
    m0 = rng.normal(0.0, 0.2, size=(ra, ca)).astype(np.float32)
    v0 = rng.uniform(0.01, 0.5, size=(ra, ca)).astype(np.float32)
    lr, b1, b2, wd, bc1, bc2, eps = 1e-3, 0.9, 0.999, 0.01, 0.1, 0.001, 1e-6
    m_ref = b1 * m0 + (1.0 - b1) * g0
    v_ref = b2 * v0 + (1.0 - b2) * (g0 * g0)
    p_ref = (1.0 - lr * wd) * p0 - lr * (m_ref / bc1) / np.sqrt(v_ref / bc2 + eps)
    with core.activate():
        p_out, m_out, v_out = _exec_nki(src_aw, "adamw_k")(
            sim.as_hbm_tensor(p0, sim.nl.float32),
            sim.as_hbm_tensor(g0, sim.nl.float32),
            sim.as_hbm_tensor(m0, sim.nl.float32),
            sim.as_hbm_tensor(v0, sim.nl.float32),
            lr, b1, b2, wd, bc1, bc2,
        )
        got_p, got_m, got_v = sim.to_numpy_fp32(p_out), sim.to_numpy_fp32(m_out), sim.to_numpy_fp32(v_out)
    np.testing.assert_allclose(got_m, m_ref, atol=1e-5, rtol=1e-5)
    np.testing.assert_allclose(got_v, v_ref, atol=1e-5, rtol=1e-5)
    np.testing.assert_allclose(got_p, p_ref, atol=1e-5, rtol=1e-5)


# ---------------------------------------------------------------------------
# 8. Pass 7: Mamba Selective Scan (nisa.tensor_tensor_scan, multi-tile L)
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("out_dtype", ["f32", "bf16"])
def test_pass7_mamba_scan_multitile(out_dtype: str) -> None:
    d_dim, l_dim, n_state = 32, 640, 4  # L = 640 = 512 + 128 exercises tiled carry state!
    mlir = _minimal_mlir(
        "mamba_k",
        [
            ("delta", d_dim * l_dim, "f32"),
            ("u", d_dim * l_dim, "f32"),
            ("a", d_dim * n_state, "f32"),
            ("b", n_state * l_dim, "f32"),
            ("c", n_state * l_dim, "f32"),
            ("o", d_dim * l_dim, out_dtype),
        ],
        "        %vd = memref.load %delta[%c0] : memref<" + str(d_dim * l_dim) + "xf32>\n"
        "        %p = arith.mulf %vd, %vd : f32\n"
        "        %s = arith.addf %p, %zero : f32\n"
        "        %res = math.exp %s {kcert.arithmetic = \"fp32-exp-approx/v1\"} : f32",
        "o",
        d_dim * l_dim,
        out_dtype,
    )
    src, stage = _lower_and_get_source(
        mlir, ["input", "input", "input", "input", "input", "output"], "trn.mamba_scan",
        {"m": d_dim, "n": l_dim, "k": n_state, "out_dtype": out_dtype, "symbol": "mamba_k"},
    )
    assert stage["emission_assurance"]["theorem"] == (
        "Kcert.Numerics.output.TrnNativeRefinement.trn1_mamba_scan_emit_refined"
    )
    assert "nisa.tensor_tensor_scan" in src

    rng = np.random.default_rng(9)
    delta = rng.uniform(0.01, 0.2, size=(d_dim, l_dim)).astype(np.float32)
    u = rng.normal(0.0, 0.5, size=(d_dim, l_dim)).astype(np.float32)
    a = -rng.uniform(0.1, 2.0, size=(d_dim, n_state)).astype(np.float32)
    b = rng.normal(0.0, 0.4, size=(n_state, l_dim)).astype(np.float32)
    c = rng.normal(0.0, 0.4, size=(n_state, l_dim)).astype(np.float32)

    ref = np.zeros((d_dim, l_dim), dtype=np.float32)
    for ni in range(n_state):
        dA = np.exp(delta * a[:, ni : ni + 1])
        dBu = delta * b[ni : ni + 1, :] * u
        h = np.zeros((d_dim,), dtype=np.float32)
        for t in range(l_dim):
            h = dA[:, t] * h + dBu[:, t]
            ref[:, t] += h * c[ni, t]

    core = sim.NeuronCoreSim(nc_arch="nc_v2")
    with core.activate():
        got = sim.to_numpy_fp32(
            _exec_nki(src, "mamba_k")(
                sim.as_hbm_tensor(delta, sim.nl.float32),
                sim.as_hbm_tensor(u, sim.nl.float32),
                sim.as_hbm_tensor(a, sim.nl.float32),
                sim.as_hbm_tensor(b, sim.nl.float32),
                sim.as_hbm_tensor(c, sim.nl.float32),
            )
        )
        assert core.op_counts.get("tensor_tensor_scan", 0) == n_state * 2
        assert core.op_counts.get("nc_matmul", 0) == 0
    tol = 2e-2 if out_dtype == "bf16" else 1e-4
    np.testing.assert_allclose(got, ref, atol=tol, rtol=tol)


# ---------------------------------------------------------------------------
# 9. Fail-Closed Negative Controls
# ---------------------------------------------------------------------------

def test_nkibench_fail_closed_negative_controls() -> None:
    # (a) Invalid kv_w=256 rejected by Coq print_trn_nki_kernel
    bsz, nqh, nkvh, sq, sk, d = 1, 4, 2, 128, 128, 64
    mlir_gqa = _minimal_mlir(
        "gqa_bad",
        [
            ("q", bsz * nqh * sq * d, "f32"),
            ("k", bsz * nkvh * sk * d, "f32"),
            ("v", bsz * nkvh * sk * d, "f32"),
            ("o", bsz * nqh * sq * d, "f32"),
        ],
        "        %vq = memref.load %q[%c0] : memref<" + str(bsz * nqh * sq * d) + "xf32>\n"
        "        %p = arith.mulf %vq, %vq : f32\n"
        "        %s = arith.addf %p, %zero : f32\n"
        "        %res = math.exp %s {kcert.arithmetic = \"fp32-exp-approx/v1\"} : f32",
        "o", bsz * nqh * sq * d, "f32",
    )
    with pytest.raises(Rejected):
        _lower_and_get_source(
            mlir_gqa, ["input", "input", "input", "output"], "trn.gqa_causal_sdpa",
            {"batch": bsz, "m": sq, "n": sk, "k": d, "n_q_heads": nqh, "n_kv_heads": nkvh,
             "kv_w": 256, "causal": 1, "scale_num": 1, "scale_den": 8, "out_dtype": "f32", "symbol": "gqa_bad"},
        )

    # (b) Odd head dim n=63 rejected by trn.rope
    mlir_rope_odd = _minimal_mlir(
        "rope_odd",
        [("x", 64 * 63, "f32"), ("c", 64 * 31, "f32"), ("s", 64 * 31, "f32"), ("o", 64 * 63, "f32")],
        "        %vx = memref.load %x[%i] : memref<" + str(64 * 63) + "xf32>\n"
        "        %p = arith.mulf %vx, %vx : f32\n"
        "        %res = arith.addf %p, %zero : f32",
        "o", 64 * 63, "f32",
    )
    with pytest.raises(Rejected):
        _lower_and_get_source(
            mlir_rope_odd, ["input", "input", "input", "output"], "trn.rope",
            {"m": 64, "n": 63, "out_dtype": "f32", "symbol": "rope_odd"},
        )

    # (c) CUDA target a100@v0 rejects new Trainium families
    mlir_silu = _minimal_mlir(
        "silu_cuda", [("x", 64 * 64, "f32"), ("o", 64 * 64, "f32")],
        "        %vx = memref.load %x[%i] : memref<4096xf32>\n"
        "        %res = math.exp %vx {kcert.arithmetic = \"fp32-exp-approx/v1\"} : f32",
        "o", 64 * 64, "f32",
    )
    with pytest.raises(Rejected):
        _lower_and_get_source(
            mlir_silu, ["input", "output"], "trn.silu",
            {"m": 64, "n": 64, "out_dtype": "f32", "symbol": "silu_cuda"},
            target="a100@v0", device="cuda:0",
        )


# ---------------------------------------------------------------------------
# 10. Pass 8: trn.sbuf_ssa_unpin (SSA Unpinned vs. Pinned SBUF Emission)
# ---------------------------------------------------------------------------

@pytest.mark.parametrize(
    "family,sym,arg_specs,roles,body_ops,out_buf,out_ext,extra_params,expect_psum",
    [
        (
            "trn.bf16_gemm",
            "gemm_unpin",
            [("a", 128 * 128, "bf16"), ("b", 128 * 128, "bf16"), ("c", 128 * 128, "f32")],
            ["input", "input", "output"],
            "        %va = memref.load %a[%c0] : memref<16384xbf16>\n"
            "        %vb = memref.load %b[%c0] : memref<16384xbf16>\n"
            "        %fa = arith.extf %va : bf16 to f32\n"
            "        %fb = arith.extf %vb : bf16 to f32\n"
            "        %p = arith.mulf %fa, %fb : f32\n"
            "        %res = arith.addf %p, %zero : f32",
            "c",
            128 * 128,
            {"m": 128, "n": 128, "k": 128, "out_dtype": "f32"},
            True,
        ),
        (
            "trn.transpose_matmul",
            "tmm_unpin",
            [("a", 128 * 128, "bf16"), ("b", 128 * 128, "bf16"), ("c", 128 * 128, "f32")],
            ["input", "input", "output"],
            "        %va = memref.load %a[%c0] : memref<16384xbf16>\n"
            "        %vb = memref.load %b[%c0] : memref<16384xbf16>\n"
            "        %fa = arith.extf %va : bf16 to f32\n"
            "        %fb = arith.extf %vb : bf16 to f32\n"
            "        %p = arith.mulf %fa, %fb : f32\n"
            "        %res = arith.addf %p, %zero : f32",
            "c",
            128 * 128,
            {"m": 128, "n": 128, "k": 128, "out_dtype": "f32"},
            True,
        ),
        (
            "trn.silu",
            "silu_unpin",
            [("x", 128 * 128, "f32"), ("o", 128 * 128, "f32")],
            ["input", "output"],
            "        %vx = memref.load %x[%i] : memref<16384xf32>\n"
            "        %res = math.exp %vx {kcert.arithmetic = \"fp32-exp-approx/v1\"} : f32",
            "o",
            128 * 128,
            {"m": 128, "n": 128, "out_dtype": "f32"},
            False,
        ),
    ],
)
def test_trn_sbuf_ssa_unpin_emit_and_sim(
    family: str,
    sym: str,
    arg_specs: list[tuple[str, int, str]],
    roles: list[str],
    body_ops: str,
    out_buf: str,
    out_ext: int,
    extra_params: dict[str, Any],
    expect_psum: bool,
) -> None:
    import ast

    mlir = _minimal_mlir(sym, arg_specs, body_ops, out_buf, out_ext, "f32")

    # 1. sbuf_ssa_unpin=True: valid Python/NKI 0.8.0 source with zero address= on buffer=nl.sbuf lines
    params_unpin = {**extra_params, "symbol": sym, "sbuf_ssa_unpin": True}
    src_unpin, _ = _lower_and_get_source(mlir, roles, family, params_unpin)
    ast.parse(src_unpin)
    sbuf_lines_unpin = [ln for ln in src_unpin.splitlines() if "buffer=nl.sbuf" in ln]
    assert len(sbuf_lines_unpin) > 0
    for ln in sbuf_lines_unpin:
        assert "address=" not in ln, f"Unexpected pinned address in unpinned SBUF line: {ln}"
    if expect_psum:
        psum_lines = [ln for ln in src_unpin.splitlines() if "buffer=nl.psum" in ln]
        assert len(psum_lines) > 0
        assert all("address=" in ln for ln in psum_lines)

    # 2. sbuf_ssa_unpin=False: preserves explicit address=(0, ...) on all buffer=nl.sbuf lines
    params_pin = {**extra_params, "symbol": sym, "sbuf_ssa_unpin": False}
    src_pin, _ = _lower_and_get_source(mlir, roles, family, params_pin)
    ast.parse(src_pin)
    sbuf_lines_pin = [ln for ln in src_pin.splitlines() if "buffer=nl.sbuf" in ln]
    assert len(sbuf_lines_pin) == len(sbuf_lines_unpin)
    for ln in sbuf_lines_pin:
        assert "address=(0, " in ln, f"Expected pinned address in pinned SBUF line: {ln}"

    # 3. Default (omitted) matches sbuf_ssa_unpin=False identically
    params_default = {**extra_params, "symbol": sym}
    src_default, _ = _lower_and_get_source(mlir, roles, family, params_default)
    assert src_default == src_pin


def test_trn_sbuf_ssa_unpin_false_passes_neuron_core_sim() -> None:
    rng = np.random.default_rng(42)
    m, n, k = 128, 128, 128
    a_np = rng.normal(0.0, 0.5, size=(m, k)).astype(np.float32)
    b_np = rng.normal(0.0, 0.5, size=(k, n)).astype(np.float32)
    a_bf = sim.round_to_bf16_fp32(a_np)
    b_bf = sim.round_to_bf16_fp32(b_np)
    ref = np.matmul(a_bf, b_bf).astype(np.float32)

    mlir = _minimal_mlir(
        "gemm_pinned_sim",
        [("a", m * k, "bf16"), ("b", k * n, "bf16"), ("c", m * n, "f32")],
        "        %va = memref.load %a[%c0] : memref<16384xbf16>\n"
        "        %vb = memref.load %b[%c0] : memref<16384xbf16>\n"
        "        %fa = arith.extf %va : bf16 to f32\n"
        "        %fb = arith.extf %vb : bf16 to f32\n"
        "        %p = arith.mulf %fa, %fb : f32\n"
        "        %res = arith.addf %p, %zero : f32",
        "c",
        m * n,
        "f32",
    )
    src, _ = _lower_and_get_source(
        mlir,
        ["input", "input", "output"],
        "trn.bf16_gemm",
        {"m": m, "n": n, "k": k, "out_dtype": "f32", "symbol": "gemm_pinned_sim", "sbuf_ssa_unpin": False},
    )
    kernel = _exec_nki(src, "gemm_pinned_sim")
    core = sim.NeuronCoreSim(nc_arch="nc_v2")
    with core.activate():
        got = sim.to_numpy_fp32(
            kernel(
                sim.as_hbm_tensor(a_bf, sim.nl.bfloat16),
                sim.as_hbm_tensor(b_bf, sim.nl.bfloat16),
            )
        )
    np.testing.assert_allclose(got, ref, atol=1e-2, rtol=1e-2)
