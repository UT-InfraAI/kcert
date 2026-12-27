#!/usr/bin/env python3
"""End-to-end Trainium NKIBench 14-task & SBUF SSA-unpin tests via ``lower_tile``.

Verifies all 14 official NKIBench workloads compiled from real sequential ``scf.for``
single-stage and multi-stage ``@pipeline`` programs through KCert's unified
``"tile.compile"`` compiler (zero legacy ``trn.*`` family names):
  - Simulator unit tests: ``nisa.tensor_tensor_scan``, ``nl.silu``, ``nl.sqrt``
  - 1. ``matmul`` (standard BF16 GEMM)
  - 2. ``transpose_matmul`` (pre-transposed LHS, zero ``nc_transpose``)
  - 3. ``bmm`` (3D batched matrix multiplication)
  - 4. ``bmm_softmax`` (2-stage fused ``[bmm, softmax]``)
  - 5. ``add_rmsnorm_matmul`` (3-stage fused ``[add, rmsnorm, gemm]``)
  - 6. ``rmsnorm_matmul`` (2-stage fused ``[rmsnorm, gemm]``)
  - 7. ``matmul_add_rmsnorm`` (3-stage fused ``[gemm, add, rmsnorm]``)
  - 8. ``swiglu`` (3-stage ``[gemm_gate, gemm_up, silu_mul]`` & 4-stage ``+ gemm_down``)
  - 9. ``lora`` (3-stage fused ``[gemm_w, gemm_a, gemm_b_add]``)
  - 10. ``gqa_full`` (3-stage GQA causal & non-causal ``[bmm_qk, softmax, bmm_pv]``)
  - 11. ``rope_single_freq_apply`` (split-half RoPE with Euclidean norm preservation)
  - 12. ``silu`` (0-PSUM SBUF vector streaming)
  - 13. ``adamw`` (3-output 0-PSUM SBUF vector streaming)
  - 14. ``mamba`` (``nisa.tensor_tensor_scan`` with multi-tile carry state)
  - ``TileSchedule(sbuf_ssa_unpin=True)`` vs pinned SBUF emission + manifest verification
  - Fail-closed negative controls.
"""
from __future__ import annotations

import ast
import math
from pathlib import Path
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
from kcert.diagnostics import Rejected  # noqa: E402
import nki_isa_sim as sim  # noqa: E402
import scf_workloads as sw  # noqa: E402
from test_trn1_session import (  # noqa: E402
    NKI_BOUNDED_THEOREM,
    TILE_POLICIES,
    _assert_nki_stage_receipt,
    _load_nki_kernel_in_sim,
)


def _lower_and_get_source(
    mlir: str,
    contract: dict[str, Any],
    stages: str | Sequence[str],
    *,
    symbol: str,
    schedule: TileSchedule | None = None,
    target: str = "trn1@v0",
    device: str = "trn1:0",
    allowed_policies: tuple[str, ...] = TILE_POLICIES,
) -> tuple[str, dict[str, Any]]:
    s = Session(
        mlir,
        contract,
        target=target,
        device=device,
        allowed_policies=allowed_policies,
    )
    s2 = lower_tile(s, stages, schedule=schedule, policy="bounded", symbol=symbol)
    with tempfile.TemporaryDirectory() as tmp:
        receipt = s2.build(Path(tmp))
        stage = receipt.stages[0]
        nc_arch = "nc_v3" if target == "trn2@v0" else "nc_v2"
        src = _assert_nki_stage_receipt(
            stage,
            expected_symbol=symbol,
            expected_theorem=NKI_BOUNDED_THEOREM,
            nc_arch=nc_arch,
        )
        return src, stage


# ---------------------------------------------------------------------------
# 1. Simulator Unit Tests: nisa.tensor_tensor_scan, nl.silu, nl.sqrt
# ---------------------------------------------------------------------------

def test_sim_tensor_tensor_scan_affine_and_tiled_carry() -> None:
    rng = np.random.default_rng(7)
    p, f1, f2 = 16, 32, 24
    a_full = rng.uniform(0.1, 0.95, size=(p, f1 + f2)).astype(np.float32)
    b_full = rng.normal(0.0, 0.5, size=(p, f1 + f2)).astype(np.float32)
    h0 = rng.normal(0.0, 0.3, size=(p, 1)).astype(np.float32)

    ref = np.zeros((p, f1 + f2), dtype=np.float32)
    state = h0[:, 0].copy()
    for t in range(f1 + f2):
        state = (state * a_full[:, t] + b_full[:, t]).astype(np.float32)
        ref[:, t] = state

    core = sim.NeuronCoreSim(nc_arch="nc_v2")
    with core.activate():
        d0 = sim.nl.ndarray((p, f1 + f2), dtype=sim.nl.float32, buffer=sim.nl.sbuf, address=(0, 0))
        d1 = sim.nl.ndarray((p, f1 + f2), dtype=sim.nl.float32, buffer=sim.nl.sbuf, address=(0, 1024))
        init_t = sim.nl.ndarray((p, 1), dtype=sim.nl.float32, buffer=sim.nl.sbuf, address=(0, 2048))
        out_full = sim.nl.ndarray((p, f1 + f2), dtype=sim.nl.float32, buffer=sim.nl.sbuf, address=(0, 3072))
        d0.write_fp32(a_full)
        d1.write_fp32(b_full)
        init_t.write_fp32(h0)
        sim.nisa.tensor_tensor_scan(out_full, d0, d1, init_t, sim.nl.multiply, sim.nl.add)
        np.testing.assert_allclose(out_full.read_fp32(), ref, atol=1e-5, rtol=1e-5)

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
# 2. Tasks 1-6: matmul, transpose_matmul, bmm, bmm_softmax, add_rmsnorm_matmul, rmsnorm_matmul
# ---------------------------------------------------------------------------

def test_nkibench_matmul() -> None:
    m, n, k = 128, 256, 128
    mlir, contract = sw.make_gemm_program(m, n, k, in_dtype="bf16", out_dtype="f32")
    src, _ = _lower_and_get_source(mlir, contract, "gemm", symbol="nkibench_matmul")
    rng = np.random.default_rng(10)
    a = sim.round_to_bf16_fp32(rng.normal(0.0, 0.3, size=(m, k)).astype(np.float32))
    b = sim.round_to_bf16_fp32(rng.normal(0.0, 0.3, size=(k, n)).astype(np.float32))
    ref = np.matmul(a, b).astype(np.float32)
    core = sim.NeuronCoreSim(nc_arch="nc_v2")
    with core.activate():
        got = sim.to_numpy_fp32(
            _load_nki_kernel_in_sim(src, "nkibench_matmul")(
                sim.as_hbm_tensor(a, sim.nl.bfloat16), sim.as_hbm_tensor(b, sim.nl.bfloat16)
            )
        )
    np.testing.assert_allclose(got, ref, atol=1e-3, rtol=1e-3)


@pytest.mark.parametrize("out_dtype", ["f32", "bf16"])
def test_nkibench_transpose_matmul_zero_transpose(out_dtype: str) -> None:
    m, n, k = 128, 640, 128  # exercises N-tail peeling (512 + 128)
    mlir, contract = sw.make_gemm_program(
        m, n, k, in_dtype="bf16", out_dtype=out_dtype, lhs_transposed=True
    )
    src, _ = _lower_and_get_source(mlir, contract, "gemm", symbol="tmm")
    assert "nc_transpose" not in src

    rng = np.random.default_rng(1)
    a_t = sim.round_to_bf16_fp32(rng.normal(0.0, 0.3, size=(k, m)).astype(np.float32))
    b = sim.round_to_bf16_fp32(rng.normal(0.0, 0.3, size=(k, n)).astype(np.float32))
    ref = np.matmul(a_t.T, b).astype(np.float32)

    core = sim.NeuronCoreSim(nc_arch="nc_v2")
    with core.activate():
        fn = _load_nki_kernel_in_sim(src, "tmm")
        out = fn(sim.as_hbm_tensor(a_t, sim.nl.bfloat16), sim.as_hbm_tensor(b, sim.nl.bfloat16))
        got = sim.to_numpy_fp32(out)
        assert core.op_counts.get("nc_transpose", 0) == 0
    tol = 2e-2 if out_dtype == "bf16" else 1e-3
    np.testing.assert_allclose(got, ref, atol=tol, rtol=tol)


def test_nkibench_bmm_bmm_softmax_rmsnorm_matmul_and_add_rmsnorm_matmul() -> None:
    rng = np.random.default_rng(2)
    core = sim.NeuronCoreSim(nc_arch="nc_v2")

    # (a) bmm
    b_dim, m, n, k = 2, 64, 96, 64
    mlir_bmm, contract_bmm = sw.make_bmm_program(b_dim, m, n, k, in_dtype="bf16", out_dtype="f32")
    src_bmm, _ = _lower_and_get_source(mlir_bmm, contract_bmm, "bmm", symbol="bmm_k")
    a = sim.round_to_bf16_fp32(rng.normal(0.0, 0.3, size=(b_dim, m, k)).astype(np.float32))
    b = sim.round_to_bf16_fp32(rng.normal(0.0, 0.3, size=(b_dim, k, n)).astype(np.float32))
    ref_bmm = np.matmul(a, b).astype(np.float32)
    with core.activate():
        got = sim.to_numpy_fp32(
            _load_nki_kernel_in_sim(src_bmm, "bmm_k")(
                sim.as_hbm_tensor(a, sim.nl.bfloat16), sim.as_hbm_tensor(b, sim.nl.bfloat16)
            )
        )
    np.testing.assert_allclose(got, ref_bmm, atol=1e-3, rtol=1e-3)

    # (b) bmm_softmax (2-stage fused [bmm, softmax])
    mlir_bs, contract_bs = sw.make_bmm_softmax_pipeline(2, 64, 32, 64, scale=1.0, in_dtype="bf16", out_dtype="f32")
    src_bs, _ = _lower_and_get_source(mlir_bs, contract_bs, ["bmm", "softmax"], symbol="bs_k")
    qa = sim.round_to_bf16_fp32(rng.normal(0.0, 0.3, size=(2, 64, 32)).astype(np.float32))
    kb = sim.round_to_bf16_fp32(rng.normal(0.0, 0.3, size=(2, 32, 64)).astype(np.float32))
    sc = np.matmul(qa.astype(np.float64), kb.astype(np.float64))
    ex = np.exp(sc - np.max(sc, axis=-1, keepdims=True))
    ref_bs = (ex / np.sum(ex, axis=-1, keepdims=True)).astype(np.float32)
    with core.activate():
        got_bs = sim.to_numpy_fp32(
            _load_nki_kernel_in_sim(src_bs, "bs_k")(
                sim.as_hbm_tensor(qa, sim.nl.bfloat16), sim.as_hbm_tensor(kb, sim.nl.bfloat16)
            )
        )
    np.testing.assert_allclose(got_bs, ref_bs, atol=1e-3, rtol=1e-3)

    # (c) rmsnorm_matmul (2-stage fused [rmsnorm, gemm])
    m2, n2, k2 = 64, 96, 128
    mlir_rm, contract_rm = sw.make_rmsnorm_matmul_pipeline(
        m2, k2, n2, has_residual_add=False, eps=1e-6, in_dtype="f32", out_dtype="f32"
    )
    src_rm, _ = _lower_and_get_source(mlir_rm, contract_rm, ["rmsnorm", "gemm"], symbol="rm_k")
    x = rng.normal(0.0, 0.5, size=(m2, k2)).astype(np.float32)
    g = rng.uniform(0.5, 1.5, size=(1, k2)).astype(np.float32)
    w = sim.round_to_bf16_fp32(rng.normal(0.0, 0.3, size=(k2, n2)).astype(np.float32))
    rms = 1.0 / np.sqrt(np.mean(x * x, axis=1, keepdims=True) + 1e-6)
    x_norm = sim.round_to_bf16_fp32((x * rms * g).astype(np.float32))
    ref_rm = np.matmul(x_norm, w).astype(np.float32)
    with core.activate():
        got_rm = sim.to_numpy_fp32(
            _load_nki_kernel_in_sim(src_rm, "rm_k")(
                sim.as_hbm_tensor(x, sim.nl.float32),
                sim.as_hbm_tensor(g, sim.nl.float32),
                sim.as_hbm_tensor(w, sim.nl.bfloat16),
            )
        )
    np.testing.assert_allclose(got_rm, ref_rm, atol=2e-2, rtol=2e-2)

    # (d) add_rmsnorm_matmul (3-stage fused [add, rmsnorm, gemm])
    mlir_arm, contract_arm = sw.make_rmsnorm_matmul_pipeline(
        m2, k2, n2, has_residual_add=True, eps=1e-6, in_dtype="f32", out_dtype="f32"
    )
    src_arm, _ = _lower_and_get_source(mlir_arm, contract_arm, ["add", "rmsnorm", "gemm"], symbol="arm_k")
    x2 = rng.normal(0.0, 0.5, size=(m2, k2)).astype(np.float32)
    h_add = x + x2
    rms2 = 1.0 / np.sqrt(np.mean(h_add * h_add, axis=1, keepdims=True) + 1e-6)
    ref_arm = np.matmul(sim.round_to_bf16_fp32((h_add * rms2 * g).astype(np.float32)), w).astype(np.float32)
    with core.activate():
        got_arm = sim.to_numpy_fp32(
            _load_nki_kernel_in_sim(src_arm, "arm_k")(
                sim.as_hbm_tensor(x, sim.nl.float32),
                sim.as_hbm_tensor(x2, sim.nl.float32),
                sim.as_hbm_tensor(g, sim.nl.float32),
                sim.as_hbm_tensor(w, sim.nl.bfloat16),
            )
        )
    np.testing.assert_allclose(got_arm, ref_arm, atol=2e-2, rtol=2e-2)


@pytest.mark.parametrize("has_residual_add", [False, True])
@pytest.mark.parametrize("shape", [(64, 128, 96), (128, 256, 128)])
def test_nkibench_rmsnorm_matmul_bf16_inputs(
    has_residual_add: bool,
    shape: tuple[int, int, int],
) -> None:
    """Verify BF16-input rmsnorm_matmul and add_rmsnorm_matmul (in_dtype=bf16, out_dtype=bf16).

    Covers both the ragged general path (64x128x96) and the aligned resident-K fast path
    (128x256x128) across normal and large-magnitude inputs in NeuronCoreSim.
    """
    m, k, n = shape
    stages = ["add", "rmsnorm", "gemm"] if has_residual_add else ["rmsnorm", "gemm"]
    sym = f"{'arm' if has_residual_add else 'rm'}_bf16_{m}x{k}x{n}"
    mlir, contract = sw.make_rmsnorm_matmul_pipeline(
        m, k, n, has_residual_add=has_residual_add, eps=1e-6, in_dtype="bf16", out_dtype="bf16"
    )
    src, _ = _lower_and_get_source(mlir, contract, stages, symbol=sym)

    rng = np.random.default_rng(202612 + m + int(has_residual_add))
    g = sim.round_to_bf16_fp32(rng.uniform(0.5, 1.5, size=(1, k)).astype(np.float32))
    w = sim.round_to_bf16_fp32(rng.normal(0.0, 0.15, size=(k, n)).astype(np.float32))

    core = sim.NeuronCoreSim(nc_arch="nc_v2")
    for input_scale in (0.5, 1e4):
        x = sim.round_to_bf16_fp32((rng.normal(0.0, 1.0, size=(m, k)) * input_scale).astype(np.float32))
        x2 = sim.round_to_bf16_fp32((rng.normal(0.0, 1.0, size=(m, k)) * input_scale).astype(np.float32))

        h = (x.astype(np.float64) + x2.astype(np.float64)) if has_residual_add else x.astype(np.float64)
        inv_rms = 1.0 / np.sqrt(np.mean(h * h, axis=1, keepdims=True) + 1e-6)
        x_norm = sim.round_to_bf16_fp32(((h * inv_rms) * g.astype(np.float64)).astype(np.float32))
        ref = sim.round_to_bf16_fp32(np.matmul(x_norm.astype(np.float64), w.astype(np.float64)).astype(np.float32))

        with core.activate():
            fn = _load_nki_kernel_in_sim(src, sym)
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

        assert np.all(np.isfinite(got)), f"Non-finite output for {sym} at input_scale={input_scale}"
        np.testing.assert_allclose(got, ref, atol=2e-2, rtol=2e-2)


# ---------------------------------------------------------------------------
# 3. Task 7: Fused 3-Stage [gemm, add, rmsnorm]
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("out_dtype", ["f32", "bf16"])
def test_nkibench_matmul_add_rmsnorm(out_dtype: str) -> None:
    m, n, k = 64, 128, 128
    mlir, contract = sw.make_matmul_add_rmsnorm_pipeline(
        m, k, n, eps=1e-6, in_dtype="bf16", out_dtype=out_dtype
    )
    src, _ = _lower_and_get_source(mlir, contract, ["gemm", "add", "rmsnorm"], symbol="mar_k")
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
            _load_nki_kernel_in_sim(src, "mar_k")(
                sim.as_hbm_tensor(a, sim.nl.bfloat16),
                sim.as_hbm_tensor(b, sim.nl.bfloat16),
                sim.as_hbm_tensor(c, sim.nl.float32),
                sim.as_hbm_tensor(g, sim.nl.float32),
            )
        )
    tol = 2e-2 if out_dtype == "bf16" else 1e-3
    np.testing.assert_allclose(got, ref, atol=tol, rtol=tol)


# ---------------------------------------------------------------------------
# 4. Task 8: Fused 3-Stage & 4-Stage SwiGLU
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("out_dtype", ["f32", "bf16"])
def test_nkibench_swiglu_3stage(out_dtype: str) -> None:
    m, n, k = 64, 128, 128
    mlir, contract = sw.make_swiglu_pipeline(
        m, k, n, with_down_proj=False, in_dtype="bf16", out_dtype=out_dtype
    )
    src, _ = _lower_and_get_source(
        mlir, contract, ["gemm_gate", "gemm_up", "silu_mul"], symbol="swiglu_k"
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
            _load_nki_kernel_in_sim(src, "swiglu_k")(
                sim.as_hbm_tensor(x, sim.nl.bfloat16),
                sim.as_hbm_tensor(wg, sim.nl.bfloat16),
                sim.as_hbm_tensor(wu, sim.nl.bfloat16),
            )
        )
    tol = 2e-2 if out_dtype == "bf16" else 1e-3
    np.testing.assert_allclose(got, ref, atol=tol, rtol=tol)


def test_nkibench_swiglu_4stage_with_down_proj() -> None:
    m, k, inter_n, out_n = 64, 64, 128, 64
    mlir, contract = sw.make_swiglu_pipeline(
        m, k, inter_n, with_down_proj=True, out_n=out_n, in_dtype="bf16", out_dtype="f32"
    )
    src, _ = _lower_and_get_source(
        mlir, contract, ["gemm_gate", "gemm_up", "silu_mul", "gemm_down"], symbol="swiglu4_k"
    )
    rng = np.random.default_rng(44)
    x = sim.round_to_bf16_fp32(rng.normal(0.0, 0.25, size=(m, k)).astype(np.float32))
    wg = sim.round_to_bf16_fp32(rng.normal(0.0, 0.25, size=(k, inter_n)).astype(np.float32))
    wu = sim.round_to_bf16_fp32(rng.normal(0.0, 0.25, size=(k, inter_n)).astype(np.float32))
    wd = sim.round_to_bf16_fp32(rng.normal(0.0, 0.25, size=(inter_n, out_n)).astype(np.float32))
    gate = np.matmul(x, wg)
    up = np.matmul(x, wu)
    hid = sim.round_to_bf16_fp32(((gate / (1.0 + np.exp(-gate))) * up).astype(np.float32))
    ref = np.matmul(hid, wd).astype(np.float32)

    core = sim.NeuronCoreSim(nc_arch="nc_v2")
    with core.activate():
        got = sim.to_numpy_fp32(
            _load_nki_kernel_in_sim(src, "swiglu4_k")(
                sim.as_hbm_tensor(x, sim.nl.bfloat16),
                sim.as_hbm_tensor(wg, sim.nl.bfloat16),
                sim.as_hbm_tensor(wu, sim.nl.bfloat16),
                sim.as_hbm_tensor(wd, sim.nl.bfloat16),
            )
        )
    np.testing.assert_allclose(got, ref, atol=1e-2, rtol=1e-2)


# ---------------------------------------------------------------------------
# 5. Task 9: Fused 3-Stage Low-Rank LoRA
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("out_dtype", ["f32", "bf16"])
def test_nkibench_lora(out_dtype: str) -> None:
    m, n, k, r = 64, 128, 128, 16
    mlir, contract = sw.make_lora_pipeline(m, k, n, rank=r, in_dtype="bf16", out_dtype=out_dtype)
    src, _ = _lower_and_get_source(
        mlir, contract, ["gemm_w", "gemm_a", "gemm_b_add"], symbol="lora_k"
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
            _load_nki_kernel_in_sim(src, "lora_k")(
                sim.as_hbm_tensor(x, sim.nl.bfloat16),
                sim.as_hbm_tensor(w, sim.nl.bfloat16),
                sim.as_hbm_tensor(a, sim.nl.bfloat16),
                sim.as_hbm_tensor(b, sim.nl.bfloat16),
            )
        )
    tol = 2e-2 if out_dtype == "bf16" else 1e-2
    np.testing.assert_allclose(got, ref, atol=tol, rtol=tol)


# ---------------------------------------------------------------------------
# 6. Task 10: Fused 3-Stage GQA Causal & Non-Causal SDPA
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("causal", [False, True])
def test_nkibench_gqa_causal_sdpa(causal: bool) -> None:
    nqh, nkvh, sq, sk, d = 4, 2, 128, 256, 64
    scale = 1.0 / math.sqrt(d)
    mlir, contract = sw.make_sdpa_pipeline(
        1, nqh, nkvh, sq, sk, d, causal=causal, scale=scale, in_dtype="bf16", out_dtype="f32"
    )
    src, _ = _lower_and_get_source(
        mlir, contract, ["bmm_qk", "softmax", "bmm_pv"], symbol="gqa_k"
    )
    rng = np.random.default_rng(6 + int(causal))
    q = sim.round_to_bf16_fp32(rng.normal(0.0, 0.3, size=(nqh, sq, d)).astype(np.float32))
    k = sim.round_to_bf16_fp32(rng.normal(0.0, 0.3, size=(nkvh, sk, d)).astype(np.float32))
    v = sim.round_to_bf16_fp32(rng.normal(0.0, 0.3, size=(nkvh, sk, d)).astype(np.float32))

    ref = np.zeros_like(q)
    g = nqh // nkvh
    for qh in range(nqh):
        kvh = qh // g
        scores = np.matmul(q[qh].astype(np.float64), k[kvh].astype(np.float64).T) * scale
        if causal:
            mask = np.triu(np.ones((sq, sk), dtype=bool), k=1)
            scores = np.where(mask, -1e30, scores)
        m_row = np.max(scores, axis=1, keepdims=True)
        p_mat = np.exp(scores - m_row)
        if causal:
            p_mat = np.where(mask, 0.0, p_mat)
        p_mat = p_mat / np.sum(p_mat, axis=1, keepdims=True)
        p_bf = sim.round_to_bf16_fp32(p_mat.astype(np.float32)).astype(np.float64)
        ref[qh] = np.matmul(p_bf, v[kvh].astype(np.float64)).astype(np.float32)

    core = sim.NeuronCoreSim(nc_arch="nc_v2")
    with core.activate():
        got = sim.to_numpy_fp32(
            _load_nki_kernel_in_sim(src, "gqa_k")(
                sim.as_hbm_tensor(q, sim.nl.bfloat16),
                sim.as_hbm_tensor(k, sim.nl.bfloat16),
                sim.as_hbm_tensor(v, sim.nl.bfloat16),
            )
        )
    np.testing.assert_allclose(got, ref, atol=1e-2, rtol=1e-2)


# ---------------------------------------------------------------------------
# 7. Tasks 11-13: 0-PSUM SBUF Vector Streaming (silu, rope, adamw)
# ---------------------------------------------------------------------------

def test_nkibench_silu_rope_adamw() -> None:
    rng = np.random.default_rng(8)
    core = sim.NeuronCoreSim(nc_arch="nc_v2")

    # (a) SiLU
    m, n = 160, 576
    mlir_silu, contract_silu = sw.make_silu_program(m, n, dtype="f32")
    src_silu, _ = _lower_and_get_source(mlir_silu, contract_silu, "silu", symbol="silu_k")
    assert "nl.silu" in src_silu
    x = rng.uniform(-4.0, 4.0, size=(m, n)).astype(np.float32)
    ref_silu = x / (1.0 + np.exp(-x))
    with core.activate():
        got_silu = sim.to_numpy_fp32(
            _load_nki_kernel_in_sim(src_silu, "silu_k")(sim.as_hbm_tensor(x, sim.nl.float32))
        )
        assert core.op_counts.get("nc_matmul", 0) == 0
    np.testing.assert_allclose(got_silu, ref_silu, atol=1e-5, rtol=1e-5)

    # (b) RoPE (exact value + Euclidean norm preservation)
    mr, dr = 96, 64
    mlir_rope, contract_rope = sw.make_rope_program(mr, dr, dtype="f32")
    src_rope, _ = _lower_and_get_source(mlir_rope, contract_rope, "rope", symbol="rope_k")
    xr = rng.normal(0.0, 1.0, size=(mr, dr)).astype(np.float32)
    theta = rng.uniform(-math.pi, math.pi, size=(mr, dr // 2)).astype(np.float32)
    cos_t, sin_t = np.cos(theta).astype(np.float32), np.sin(theta).astype(np.float32)
    x_lo, x_hi = xr[:, : dr // 2], xr[:, dr // 2 :]
    ref_rope = np.concatenate([x_lo * cos_t - x_hi * sin_t, x_lo * sin_t + x_hi * cos_t], axis=1)
    with core.activate():
        got_rope = sim.to_numpy_fp32(
            _load_nki_kernel_in_sim(src_rope, "rope_k")(
                sim.as_hbm_tensor(xr, sim.nl.float32),
                sim.as_hbm_tensor(cos_t, sim.nl.float32),
                sim.as_hbm_tensor(sin_t, sim.nl.float32),
            )
        )
    np.testing.assert_allclose(got_rope, ref_rope, atol=1e-5, rtol=1e-5)
    np.testing.assert_allclose(np.sum(got_rope ** 2, axis=1), np.sum(xr ** 2, axis=1), atol=1e-4, rtol=1e-4)

    # (c) AdamW (3-output multi-store DAG with 128-row tail peeling: R = 192 = 128 + 64)
    ra, ca = 192, 128
    lr, b1, b2, wd, bc1, bc2, eps = 1e-3, 0.9, 0.999, 0.01, 0.9, 0.999, 1e-6
    mlir_aw, contract_aw = sw.make_adamw_program(
        ra, ca, lr=lr, beta1=b1, beta2=b2, eps=eps, wd=wd, bc1=bc1, bc2=bc2, dtype="f32"
    )
    src_aw, _ = _lower_and_get_source(mlir_aw, contract_aw, "adamw", symbol="adamw_k")
    p0 = rng.normal(0.0, 1.0, size=(ra, ca)).astype(np.float32)
    g0 = rng.normal(0.0, 0.5, size=(ra, ca)).astype(np.float32)
    m0 = rng.normal(0.0, 0.2, size=(ra, ca)).astype(np.float32)
    v0 = rng.uniform(0.01, 0.5, size=(ra, ca)).astype(np.float32)
    m_ref = b1 * m0 + (1.0 - b1) * g0
    v_ref = b2 * v0 + (1.0 - b2) * (g0 * g0)
    p_ref = (1.0 - lr * wd) * p0 - lr * (m_ref / bc1) / np.sqrt(v_ref / bc2 + eps)
    with core.activate():
        h_p_out, h_m_out, h_v_out = _load_nki_kernel_in_sim(src_aw, "adamw_k")(
            sim.as_hbm_tensor(p0, sim.nl.float32),
            sim.as_hbm_tensor(g0, sim.nl.float32),
            sim.as_hbm_tensor(m0, sim.nl.float32),
            sim.as_hbm_tensor(v0, sim.nl.float32),
        )
        got_p = sim.to_numpy_fp32(h_p_out)
        got_m = sim.to_numpy_fp32(h_m_out)
        got_v = sim.to_numpy_fp32(h_v_out)
    np.testing.assert_allclose(got_m, m_ref, atol=1e-5, rtol=1e-5)
    np.testing.assert_allclose(got_v, v_ref, atol=1e-5, rtol=1e-5)
    np.testing.assert_allclose(got_p, p_ref, atol=1e-4, rtol=1e-4)


# ---------------------------------------------------------------------------
# 8. Task 14: Mamba Selective Scan (nisa.tensor_tensor_scan, multi-tile L)
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("out_dtype", ["f32", "bf16"])
def test_nkibench_mamba_scan_multitile(out_dtype: str) -> None:
    d_dim, l_dim, n_state = 32, 640, 4  # L = 640 = 512 + 128 exercises tiled carry state
    mlir, contract = sw.make_mamba_scan_program(
        d_dim, l_dim, n_state, dtype="f32", out_dtype=out_dtype
    )
    src, _ = _lower_and_get_source(mlir, contract, "mamba_scan", symbol="mamba_k")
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
            _load_nki_kernel_in_sim(src, "mamba_k")(
                sim.as_hbm_tensor(delta, sim.nl.float32),
                sim.as_hbm_tensor(u, sim.nl.float32),
                sim.as_hbm_tensor(a, sim.nl.float32),
                sim.as_hbm_tensor(b, sim.nl.float32),
                sim.as_hbm_tensor(c, sim.nl.float32),
            )
        )
        assert core.op_counts.get("tensor_tensor_scan", 0) == n_state * 2
        assert core.op_counts.get("nc_matmul", 0) == 0
    tol = 2e-2 if out_dtype == "bf16" else 1e-3
    np.testing.assert_allclose(got, ref, atol=tol, rtol=tol)


# ---------------------------------------------------------------------------
# 9. SBUF SSA Unpin (TileSchedule(sbuf_ssa_unpin=True) vs Pinned)
# ---------------------------------------------------------------------------

@pytest.mark.parametrize(
    "case_name,builder,stage_id,expect_psum",
    [
        ("gemm_unpin", lambda: sw.make_gemm_program(128, 128, 128, in_dtype="bf16", out_dtype="f32"), "gemm", True),
        ("tmm_unpin", lambda: sw.make_gemm_program(128, 128, 128, in_dtype="bf16", out_dtype="f32", lhs_transposed=True), "gemm", True),
        ("silu_unpin", lambda: sw.make_silu_program(128, 128, dtype="f32"), "silu", False),
    ],
)
def test_trn_sbuf_ssa_unpin_emit_and_manifest(
    case_name: str,
    builder: Any,
    stage_id: str,
    expect_psum: bool,
) -> None:
    mlir, contract = builder()

    # 1. sbuf_ssa_unpin=True: zero address= on buffer=nl.sbuf lines, verified against manifest
    src_unpin, st_unpin = _lower_and_get_source(
        mlir, contract, stage_id, symbol=case_name, schedule=TileSchedule(sbuf_ssa_unpin=True)
    )
    ast.parse(src_unpin)
    assert st_unpin["lifecycle_manifest"]["sbuf_ssa_unpin"] is True
    sbuf_lines_unpin = [ln for ln in src_unpin.splitlines() if "buffer=nl.sbuf" in ln]
    assert len(sbuf_lines_unpin) > 0
    for ln in sbuf_lines_unpin:
        assert "address=" not in ln, f"Unexpected pinned address in unpinned SBUF line: {ln}"
    if expect_psum:
        psum_lines = [ln for ln in src_unpin.splitlines() if "buffer=nl.psum" in ln]
        assert len(psum_lines) > 0
        assert all("address=" not in ln for ln in psum_lines)

    # 2. sbuf_ssa_unpin=False: explicit address=(0, ...) on all buffer=nl.sbuf lines
    src_pin, st_pin = _lower_and_get_source(
        mlir, contract, stage_id, symbol=case_name, schedule=TileSchedule(sbuf_ssa_unpin=False)
    )
    ast.parse(src_pin)
    assert st_pin["lifecycle_manifest"]["sbuf_ssa_unpin"] is False
    sbuf_lines_pin = [ln for ln in src_pin.splitlines() if "buffer=nl.sbuf" in ln]
    assert len(sbuf_lines_pin) == len(sbuf_lines_unpin)
    for ln in sbuf_lines_pin:
        assert "address=(0, " in ln, f"Expected pinned address in pinned SBUF line: {ln}"
    if expect_psum:
        psum_lines_pin = [ln for ln in src_pin.splitlines() if "buffer=nl.psum" in ln]
        assert len(psum_lines_pin) > 0
        assert all("address=(0, " in ln for ln in psum_lines_pin)

    # 3. Default (omitted schedule) matches sbuf_ssa_unpin=False identically
    src_default, _ = _lower_and_get_source(mlir, contract, stage_id, symbol=case_name)
    assert src_default == src_pin


def test_trn_sbuf_ssa_unpin_false_passes_neuron_core_sim() -> None:
    rng = np.random.default_rng(42)
    m, n, k = 128, 128, 128
    a_bf = sim.round_to_bf16_fp32(rng.normal(0.0, 0.5, size=(m, k)).astype(np.float32))
    b_bf = sim.round_to_bf16_fp32(rng.normal(0.0, 0.5, size=(k, n)).astype(np.float32))
    ref = np.matmul(a_bf, b_bf).astype(np.float32)

    mlir, contract = sw.make_gemm_program(m, n, k, in_dtype="bf16", out_dtype="f32")
    src, _ = _lower_and_get_source(
        mlir, contract, "gemm", symbol="gemm_pinned_sim", schedule=TileSchedule(sbuf_ssa_unpin=False)
    )
    kernel = _load_nki_kernel_in_sim(src, "gemm_pinned_sim")
    core = sim.NeuronCoreSim(nc_arch="nc_v2")
    with core.activate():
        got = sim.to_numpy_fp32(
            kernel(
                sim.as_hbm_tensor(a_bf, sim.nl.bfloat16),
                sim.as_hbm_tensor(b_bf, sim.nl.bfloat16),
            )
        )
    np.testing.assert_allclose(got, ref, atol=1e-3, rtol=1e-3)


# ---------------------------------------------------------------------------
# 10. Fail-Closed Negative Controls
# ---------------------------------------------------------------------------

def test_nkibench_fail_closed_negative_controls() -> None:
    # (a) SDPA with head_dim > 128 rejected on trn1@v0
    mlir_big_d, contract_big_d = sw.make_sdpa_pipeline(1, 1, 1, 64, 64, 256, scale=0.0625)
    s_big_d = Session(mlir_big_d, contract_big_d, target="trn1@v0", device="trn1:0", allowed_policies=TILE_POLICIES)
    with pytest.raises(Rejected):
        lower_tile(s_big_d, ["bmm_qk", "softmax", "bmm_pv"], symbol="gqa_bad_d")

    # (b) Odd head dim n=63 rejected by scf_workloads.make_rope_program
    with pytest.raises(ValueError, match="even"):
        sw.make_rope_program(64, 63)

    # (c) Non-divisible GQA heads rejected by scf_workloads.make_sdpa_pipeline
    with pytest.raises(ValueError, match="divisible"):
        sw.make_sdpa_pipeline(1, 5, 2, 64, 64, 64)

    # (d) CUDA target a100@v0 rejects lower_tile
    mlir_silu, contract_silu = sw.make_silu_program(64, 64, dtype="f32")
    s_cuda = Session(mlir_silu, contract_silu, target="a100@v0", device="cuda:0", allowed_policies=TILE_POLICIES)
    with pytest.raises(Rejected):
        lower_tile(s_cuda, "silu", symbol="silu_cuda")

    # (e) Legacy trn.* family names rejected as unknown_subgraph_family
    s_trn = Session(mlir_silu, contract_silu, target="trn1@v0", device="trn1:0", allowed_policies=TILE_POLICIES)
    with pytest.raises(Rejected) as exc_silu:
        s_trn.lower_subgraph("trn.silu", m=64, n=64, out_dtype="f32")
    assert exc_silu.value.code == "unknown_subgraph_family"
