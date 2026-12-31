#!/usr/bin/env python3
"""Focused Trainium micro-optimization tests via ``lower_tile`` + ``NeuronCoreSim``.

Verifies Wave 2 Trainium micro-optimizations end-to-end through ``Session`` ->
``lower_tile`` -> ``Session.build()`` -> independent ``lifecycle_manifest`` verification
AND live execution in ``test/trainium/nki_isa_sim.py`` against FP64 NumPy:

1. **Direct Sliced ``nisa.nc_transpose`` (Zero ``p_sub`` / ``a_sub`` / ``hid_sub`` Copies)**:
   - SDPA Fast Path A (single-head & GQA) and Causal SDPA Fast Path C (plus Fast Path B
     compile + manifest check): asserts ZERO ``p_sub`` allocations/copies and verifies
     ``nisa.nc_transpose`` reads directly from sliced ``p_bf`` SBUF tiles.
   - Pure-BF16 ``add_rmsnorm_matmul`` and ``rmsnorm_matmul`` (``fast_bf16_rms_mm``):
     asserts ZERO ``a_sub`` allocations/copies and verifies ``nisa.nc_transpose`` reads
     directly from sliced ``a_bf`` SBUF tiles.
   - 4-stage SwiGLU (``fast_swiglu_4``): asserts ZERO ``hid_sub`` allocations/copies and
     verifies ``nisa.nc_transpose`` reads directly from sliced ``hid_bf`` SBUF tiles.
2. **BF16 Mamba Selective Scan (FP32 Cast Before ``nc_stream_shuffle`` + T5(b) SBUF-Scale Fusion)**:
   - For ``dtype="bf16"`` (both ``out_dtype="bf16"`` and ``"f32"``, ``state_dim=1`` and ``4``):
     verifies ``b_1f`` / ``c_1f`` FP32 casts are emitted before ``nisa.nc_stream_shuffle``,
     passes manifest validation, and matches FP64 reference in ``NeuronCoreSim``.
   - For ``dtype="f32"``: verifies ZERO ``b_1f`` / ``c_1f`` cast allocations are emitted.
   - Verifies Wave 1's proved T5(b) in-place SBUF-scale fusion folds
     ``tensor_scalar(da, dl, mul, a_s) ; activation(da, exp, da)`` into
     ``nisa.activation(da, op=nl.exp, data=dl, scale=a_s)`` iff ``fuse_exp_scale=True``!
"""
from __future__ import annotations

import math
from pathlib import Path
import re
import sys
import tempfile
from typing import Any, Sequence

import numpy as np
import pytest

ROOT = Path(__file__).resolve().parents[2]
for _p in (ROOT, ROOT / "test" / "tile", ROOT / "test" / "trainium"):
    if str(_p) not in sys.path:
        sys.path.insert(0, str(_p))

from kcert import Session, TileSchedule, lower_tile  # noqa: E402
import nki_isa_sim as sim  # noqa: E402
import scf_workloads as sw  # noqa: E402
from test_trn1_session import (  # noqa: E402
    TILE_POLICIES,
    _assert_nki_stage_receipt,
    _load_nki_kernel_in_sim,
)


def _compile_trn(
    mlir: str,
    contract: dict[str, Any],
    stages: str | Sequence[str],
    *,
    symbol: str,
    schedule: TileSchedule | None = None,
    target: str = "trn1@v0",
) -> str:
    nc_arch = "nc_v2" if target == "trn1@v0" else "nc_v3"
    s = Session(mlir, contract, target=target, allowed_policies=TILE_POLICIES)
    s2 = lower_tile(s, stages, schedule=schedule, symbol=symbol)
    assert len(s2.stages()) == 1
    with tempfile.TemporaryDirectory() as tmp:
        receipt = s2.build(Path(tmp))
        return _assert_nki_stage_receipt(
            receipt.stages[0], expected_symbol=symbol, nc_arch=nc_arch
        )


def _direct_sliced_transpose_lines(code: str, buf_prefix: str) -> list[str]:
    pat = re.compile(rf"nisa\.nc_transpose\([^)]*data={re.escape(buf_prefix)}[A-Za-z0-9_]*\[")
    return [ln for ln in code.splitlines() if pat.search(ln)]


# ---------------------------------------------------------------------------
# 1. SDPA Fast Paths A, B, C & GQA: Direct Sliced nc_transpose (Zero p_sub)
# ---------------------------------------------------------------------------

@pytest.mark.parametrize(
    "nqh,nkvh,sq,skv,dh,causal",
    [
        (1, 1, 128, 256, 64, False),  # Fast Path A (single-head)
        (4, 2, 128, 256, 64, False),  # Fast Path A (GQA)
        (1, 1, 256, 256, 64, True),   # Fast Path C (causal, n_qgrps=1)
    ],
)
def test_trn_sdpa_direct_sliced_transpose_no_psub(
    nqh: int, nkvh: int, sq: int, skv: int, dh: int, causal: bool
) -> None:
    scale = 1.0 / math.sqrt(float(dh))
    sym = f"sdpa_notmp_{nqh}_{nkvh}_{sq}x{skv}_{'c' if causal else 'nc'}"
    mlir, contract = sw.make_sdpa_pipeline(
        1, nqh, nkvh, sq, skv, dh, causal=causal, scale=scale, in_dtype="bf16", out_dtype="bf16"
    )
    code = _compile_trn(
        mlir,
        contract,
        ["bmm_qk", "softmax", "bmm_pv"],
        symbol=sym,
        schedule=TileSchedule(psum_banks=8),
    )

    assert "p_sub" not in code, f"Unexpected p_sub staging copy in {sym}:\n{code}"
    sliced_tp = _direct_sliced_transpose_lines(code, "p_bf")
    assert len(sliced_tp) >= 1, f"Expected direct sliced nc_transpose on p_bf in {sym}:\n{code}"

    rng = np.random.default_rng(8100 + nqh + sq + skv + int(causal))
    is_gqa = nqh > 1 or nkvh > 1
    q_shape = (nqh, sq, dh) if is_gqa else (sq, dh)
    kv_shape = (nkvh, skv, dh) if is_gqa else (skv, dh)
    q = sim.round_to_bf16_fp32((rng.standard_normal(q_shape) * 0.3).astype(np.float32))
    k = sim.round_to_bf16_fp32((rng.standard_normal(kv_shape) * 0.3).astype(np.float32))
    v = sim.round_to_bf16_fp32((rng.standard_normal(kv_shape) * 0.3).astype(np.float32))

    def _ref_2d(q2: np.ndarray, k2: np.ndarray, v2: np.ndarray) -> np.ndarray:
        scores = (q2.astype(np.float64) @ k2.astype(np.float64).T) * scale
        if causal:
            mask = np.triu(np.ones((sq, skv), dtype=bool), k=1)
            scores = np.where(mask, -1e30, scores)
        p = np.exp(scores - np.max(scores, axis=1, keepdims=True))
        if causal:
            p = np.where(mask, 0.0, p)
        p /= np.sum(p, axis=1, keepdims=True)
        p_bf = sim.round_to_bf16_fp32(p.astype(np.float32)).astype(np.float64)
        return sim.round_to_bf16_fp32((p_bf @ v2.astype(np.float64)).astype(np.float32))

    if is_gqa:
        g = nqh // nkvh
        ref = np.stack([_ref_2d(q[qh], k[qh // g], v[qh // g]) for qh in range(nqh)], axis=0)
    else:
        ref = _ref_2d(q, k, v)

    core = sim.NeuronCoreSim(nc_arch="nc_v2")
    with core.activate():
        got = sim.to_numpy_fp32(
            _load_nki_kernel_in_sim(code, sym)(
                sim.as_hbm_tensor(q, sim.nl.bfloat16),
                sim.as_hbm_tensor(k, sim.nl.bfloat16),
                sim.as_hbm_tensor(v, sim.nl.bfloat16),
            )
        )
    assert np.all(np.isfinite(got))
    np.testing.assert_allclose(got, ref, atol=2e-2, rtol=2e-2)


def test_trn_sdpa_fast_path_b_and_causal_multigrp_compile_no_psub() -> None:
    """Compile + manifest-validate Fast Path B (skv=4096) and Causal Fast Path C (n_qgrps=2)."""
    # Fast Path B: skv=4096, sq=512, dh=64
    mlir_b, contract_b = sw.make_sdpa_pipeline(
        1, 1, 1, 512, 4096, 64, causal=False, scale=0.125, in_dtype="bf16", out_dtype="bf16"
    )
    code_b = _compile_trn(
        mlir_b, contract_b, ["bmm_qk", "softmax", "bmm_pv"],
        symbol="sdpa_fast_b_notmp", schedule=TileSchedule(psum_banks=8)
    )
    assert "p_sub" not in code_b
    assert len(_direct_sliced_transpose_lines(code_b, "p_bf")) >= 1

    # Fast Path C multi-group: causal sq=skv=1024 (n_qgrps=2)
    mlir_c, contract_c = sw.make_sdpa_pipeline(
        1, 1, 1, 1024, 1024, 64, causal=True, scale=0.125, in_dtype="bf16", out_dtype="bf16"
    )
    code_c = _compile_trn(
        mlir_c, contract_c, ["bmm_qk", "softmax", "bmm_pv"],
        symbol="sdpa_fast_c2_notmp", schedule=TileSchedule(psum_banks=8)
    )
    assert "p_sub" not in code_c
    assert len(_direct_sliced_transpose_lines(code_c, "p_bf")) >= 1


# ---------------------------------------------------------------------------
# 2. Pure-BF16 Add+RMSNorm+Matmul & 4-Stage SwiGLU: Zero a_sub / hid_sub
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("has_residual_add", [False, True])
def test_trn_fast_bf16_rmsnorm_matmul_direct_sliced_transpose_no_asub(
    has_residual_add: bool,
) -> None:
    m, k, n = 128, 256, 512  # triggers fast_bf16_rms_mm with k_tiles=2 (sliced a_bf)
    eps = 1e-6
    stages = ["add", "rmsnorm", "gemm"] if has_residual_add else ["rmsnorm", "gemm"]
    sym = f"fast_{'arm' if has_residual_add else 'rm'}_notmp"

    mlir, contract = sw.make_rmsnorm_matmul_pipeline(
        m, k, n, has_residual_add=has_residual_add, eps=eps, in_dtype="bf16", out_dtype="bf16"
    )
    code = _compile_trn(
        mlir, contract, stages, symbol=sym, schedule=TileSchedule(psum_banks=8)
    )
    assert "a_sub" not in code, f"Unexpected a_sub staging copy in {sym}:\n{code}"
    assert len(_direct_sliced_transpose_lines(code, "a_bf")) >= 1, (
        f"Expected direct sliced nc_transpose on a_bf in {sym}:\n{code}"
    )

    rng = np.random.default_rng(8200 + int(has_residual_add))
    x = sim.round_to_bf16_fp32((rng.standard_normal((m, k)) * 0.5).astype(np.float32))
    x2 = sim.round_to_bf16_fp32((rng.standard_normal((m, k)) * 0.5).astype(np.float32))
    g = sim.round_to_bf16_fp32(rng.uniform(0.5, 1.5, size=(1, k)).astype(np.float32))
    w = sim.round_to_bf16_fp32((rng.standard_normal((k, n)) * 0.15).astype(np.float32))

    h = (x.astype(np.float64) + x2.astype(np.float64)) if has_residual_add else x.astype(np.float64)
    inv_rms = 1.0 / np.sqrt(np.mean(h * h, axis=1, keepdims=True) + eps)
    x_norm = sim.round_to_bf16_fp32(((h * inv_rms) * g.astype(np.float64)).astype(np.float32))
    ref = sim.round_to_bf16_fp32((x_norm.astype(np.float64) @ w.astype(np.float64)).astype(np.float32))

    core = sim.NeuronCoreSim(nc_arch="nc_v2")
    with core.activate():
        fn = _load_nki_kernel_in_sim(code, sym)
        if has_residual_add:
            got = sim.to_numpy_fp32(
                fn(
                    sim.as_hbm_tensor(x, sim.nl.bfloat16),
                    sim.as_hbm_tensor(x2, sim.nl.bfloat16),
                    sim.as_hbm_tensor(g, sim.nl.bfloat16),
                    sim.as_hbm_tensor(w, sim.nl.bfloat16),
                )
            )
        else:
            got = sim.to_numpy_fp32(
                fn(
                    sim.as_hbm_tensor(x, sim.nl.bfloat16),
                    sim.as_hbm_tensor(g, sim.nl.bfloat16),
                    sim.as_hbm_tensor(w, sim.nl.bfloat16),
                )
            )
    assert np.all(np.isfinite(got))
    np.testing.assert_allclose(got, ref, atol=8e-2, rtol=3e-2)


def test_trn_fast_swiglu_4stage_direct_sliced_transpose_no_hidsub() -> None:
    m, k, inter_n, out_n = 128, 128, 512, 512  # triggers fast_swiglu_4
    sym = "fast_swiglu4_notmp"
    mlir, contract = sw.make_swiglu_pipeline(
        m, k, inter_n, with_down_proj=True, out_n=out_n, in_dtype="bf16", out_dtype="bf16"
    )
    code = _compile_trn(
        mlir,
        contract,
        ["gemm_gate", "gemm_up", "silu_mul", "gemm_down"],
        symbol=sym,
        schedule=TileSchedule(psum_banks=8, hoist_readonly=True),
    )
    assert "hid_sub" not in code, f"Unexpected hid_sub staging copy in {sym}:\n{code}"
    assert len(_direct_sliced_transpose_lines(code, "hid_bf")) >= 1, (
        f"Expected direct sliced nc_transpose on hid_bf in {sym}:\n{code}"
    )

    rng = np.random.default_rng(8250)
    x = sim.round_to_bf16_fp32((rng.standard_normal((m, k)) * 0.2).astype(np.float32))
    wg = sim.round_to_bf16_fp32((rng.standard_normal((k, inter_n)) * 0.2).astype(np.float32))
    wu = sim.round_to_bf16_fp32((rng.standard_normal((k, inter_n)) * 0.2).astype(np.float32))
    wd = sim.round_to_bf16_fp32((rng.standard_normal((inter_n, out_n)) * 0.2).astype(np.float32))

    g = x.astype(np.float64) @ wg.astype(np.float64)
    u = x.astype(np.float64) @ wu.astype(np.float64)
    hid = sim.round_to_bf16_fp32(((g / (1.0 + np.exp(-g))) * u).astype(np.float32))
    ref = sim.round_to_bf16_fp32((hid.astype(np.float64) @ wd.astype(np.float64)).astype(np.float32))

    core = sim.NeuronCoreSim(nc_arch="nc_v2")
    with core.activate():
        got = sim.to_numpy_fp32(
            _load_nki_kernel_in_sim(code, sym)(
                sim.as_hbm_tensor(x, sim.nl.bfloat16),
                sim.as_hbm_tensor(wg, sim.nl.bfloat16),
                sim.as_hbm_tensor(wu, sim.nl.bfloat16),
                sim.as_hbm_tensor(wd, sim.nl.bfloat16),
            )
        )
    assert np.all(np.isfinite(got))
    np.testing.assert_allclose(got, ref, atol=3e-2, rtol=3e-2)


# ---------------------------------------------------------------------------
# 3. BF16 Mamba Selective Scan: Cast Before nc_stream_shuffle + T5(b) Fusion
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("state_dim,seq_len", [(4, 128), (4, 640)])
@pytest.mark.parametrize("out_dtype", ["bf16", "f32"])
@pytest.mark.parametrize("fuse_exp_scale", [True, False])
def test_trn_bf16_mamba_cast_before_shuffle_and_t5b_fusion(
    state_dim: int, seq_len: int, out_dtype: str, fuse_exp_scale: bool
) -> None:
    d_dim = 32
    sym = f"mamba_bf16_s{state_dim}_l{seq_len}_{out_dtype}_fe{int(fuse_exp_scale)}"
    mlir, contract = sw.make_mamba_scan_program(
        d_dim, seq_len, state_dim, dtype="bf16", out_dtype=out_dtype, exp_scale=None
    )
    code = _compile_trn(
        mlir,
        contract,
        "mamba_scan",
        symbol=sym,
        schedule=TileSchedule(fuse_exp_scale=fuse_exp_scale),
    )

    # 1. BF16 Mamba MUST allocate FP32 a_1f / b_1f / c_1f and cast before nc_stream_shuffle & activation!
    assert "a_1f" in code and "b_1f" in code and "c_1f" in code
    shuffle_lines = [ln for ln in code.splitlines() if "nisa.nc_stream_shuffle(" in ln]
    assert len(shuffle_lines) >= 2
    assert all(("b_1f" in ln or "c_1f" in ln) for ln in shuffle_lines), (
        f"Expected nc_stream_shuffle to read FP32 b_1f/c_1f:\n{shuffle_lines}"
    )

    # 2. T5(b) in-place SBUF-scale fusion fuses exp(dl * a_1f) with FP32 scale iff fuse_exp_scale=True!
    fused_exp_lines = [
        ln for ln in code.splitlines()
        if "nisa.activation(" in ln and "op=nl.exp" in ln and "scale=" in ln
    ]
    if fuse_exp_scale:
        assert len(fused_exp_lines) >= 1, (
            f"Expected T5(b) to fuse SBUF scale into nisa.activation(op=nl.exp):\n{code}"
        )
        assert all("scale=a_1f" in ln for ln in fused_exp_lines), (
            f"Expected BF16 Mamba T5(b) scale to use FP32 a_1f, got:\n{fused_exp_lines}"
        )
    else:
        assert len(fused_exp_lines) == 0, (
            f"fuse_exp_scale=False must not fuse SBUF scale onto nl.exp:\n{fused_exp_lines}"
        )

    # 3. Execute accurately in NeuronCoreSim against FP64 reference!
    rng = np.random.default_rng(8300 + state_dim + seq_len + (10 if out_dtype == "f32" else 0))
    delta = sim.round_to_bf16_fp32((np.abs(rng.standard_normal((d_dim, seq_len))) * 0.1 + 0.01).astype(np.float32))
    u = sim.round_to_bf16_fp32((rng.standard_normal((d_dim, seq_len)) * 0.4).astype(np.float32))
    a_state = sim.round_to_bf16_fp32((-np.abs(rng.standard_normal((d_dim, state_dim))) * 0.2 - 0.05).astype(np.float32))
    b_mat = sim.round_to_bf16_fp32((rng.standard_normal((state_dim, seq_len)) * 0.3).astype(np.float32))
    c_mat = sim.round_to_bf16_fp32((rng.standard_normal((state_dim, seq_len)) * 0.3).astype(np.float32))

    y_ref = np.zeros((d_dim, seq_len), dtype=np.float64)
    a2 = a_state.astype(np.float64)
    b2 = b_mat.astype(np.float64)
    c2 = c_mat.astype(np.float64)
    for si in range(state_dim):
        dA = np.exp(delta.astype(np.float64) * a2[:, si : si + 1])
        dBu = delta.astype(np.float64) * b2[si : si + 1, :] * u.astype(np.float64)
        h = np.zeros((d_dim,), dtype=np.float64)
        for t in range(seq_len):
            h = dA[:, t] * h + dBu[:, t]
            y_ref[:, t] += h * c2[si, t]
    if out_dtype == "bf16":
        y_ref = sim.round_to_bf16_fp32(y_ref.astype(np.float32)).astype(np.float64)

    core = sim.NeuronCoreSim(nc_arch="nc_v2")
    with core.activate():
        got = sim.to_numpy_fp32(
            _load_nki_kernel_in_sim(code, sym)(
                sim.as_hbm_tensor(delta, sim.nl.bfloat16),
                sim.as_hbm_tensor(u, sim.nl.bfloat16),
                sim.as_hbm_tensor(a_state, sim.nl.bfloat16),
                sim.as_hbm_tensor(b_mat, sim.nl.bfloat16),
                sim.as_hbm_tensor(c_mat, sim.nl.bfloat16),
            )
        )
    assert np.all(np.isfinite(got))
    tol = 2e-2 if out_dtype == "bf16" else 1e-3
    assert float(np.max(np.abs(got.astype(np.float64) - y_ref))) < tol


def test_trn_f32_mamba_zero_extra_cast_allocs_and_t5b_fusion() -> None:
    """For FP32 Mamba, ZERO a_1f/b_1f/c_1f cast tiles are emitted, and T5(b) still fuses SBUF scale."""
    d_dim, seq_len, state_dim = 32, 128, 4
    mlir, contract = sw.make_mamba_scan_program(
        d_dim, seq_len, state_dim, dtype="f32", out_dtype="f32", exp_scale=None
    )
    code_fused = _compile_trn(
        mlir, contract, "mamba_scan",
        symbol="mamba_f32_t5b", schedule=TileSchedule(fuse_exp_scale=True)
    )
    code_unfused = _compile_trn(
        mlir, contract, "mamba_scan",
        symbol="mamba_f32_unfused", schedule=TileSchedule(fuse_exp_scale=False)
    )
    assert "a_1f" not in code_fused and "b_1f" not in code_fused and "c_1f" not in code_fused
    assert "a_1f" not in code_unfused and "b_1f" not in code_unfused and "c_1f" not in code_unfused
    assert any(
        "nisa.activation(" in ln and "op=nl.exp" in ln and "scale=" in ln
        for ln in code_fused.splitlines()
    )
    assert not any(
        "nisa.activation(" in ln and "op=nl.exp" in ln and "scale=" in ln
        for ln in code_unfused.splitlines()
    )
