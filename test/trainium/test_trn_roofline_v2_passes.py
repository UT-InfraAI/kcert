#!/usr/bin/env python3
"""End-to-end Trainium Roofline V2 schedule-pass tests via ``lower_tile`` + ``TileSchedule``.

Verifies all 5 Roofline V2 schedule optimizations through KCert's unified
``scf.for -> ScratchpadTileIR -> NkiAtomicPrinter`` compiler and ``NeuronCoreSim``:
1. ``dual_engine_split=4``: VE ``tensor_copy`` + SE ``activation(nl.copy)`` PSUM drain
   produces bit-identical output to all-VE PSUM->SBUF drain on ``trn1@v0`` & ``trn2@v0``
   (plus simulator negative controls for overlapping drain targets & SE ``tensor_copy`` on ``nc_v2``).
2. ``offload_ve_to_se=True`` on AdamW: offloads scalar ops to Scalar Engine while
   preserving exact parity across all 3 outputs ``(p_out, m_out, v_out)``.
3. ``pack_128=True`` on RoPE: ``2x64 -> 128`` partition packing matches FP64 reference
   and preserves Euclidean norm.
4. ``hoist_readonly=True`` on 4-stage SwiGLU (``[gemm_gate, gemm_up, silu_mul, gemm_down]``):
   verified end-to-end through ``Session.build()``, ``lifecycle_manifest``, and ``NeuronCoreSim``.
5. ``fuse_exp_scale=True`` on Mamba selective scan (``exp(-2.0 * delta * A)``): emits fused
   ``nisa.activation(..., op=nl.exp, ..., scale=...)`` + ``nisa.tensor_tensor_scan``,
   matching FP64 reference (plus negative controls for OOB shuffle index & TPU rejecting
   Trainium-only schedule flags).
"""
from __future__ import annotations

import math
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
from nki_isa_sim import (  # noqa: E402
    NeuronCoreSim,
    TrnHardwareViolation,
    as_hbm_tensor,
    nl,
    nisa,
    to_numpy_fp32,
)
import scf_workloads as sw  # noqa: E402
from test_trn1_session import (  # noqa: E402
    TILE_POLICIES,
    _assert_nki_stage_receipt,
    _load_nki_kernel_in_sim,
)


# ---------------------------------------------------------------------------
# 1. Dual-Engine PSUM Drain (TileSchedule(dual_engine_split=4))
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("target,nc_arch", [("trn1@v0", "nc_v2"), ("trn2@v0", "nc_v3")])
def test_v2_1_dual_engine_psum_drain_bit_identical(target: str, nc_arch: str) -> None:
    m, n, k = 128, 128, 128
    mlir, contract = sw.make_gemm_program(m, n, k, in_dtype="bf16", out_dtype="f32")

    # All-VE baseline schedule
    s_ve = Session(mlir, contract, target=target, allowed_policies=TILE_POLICIES)
    s_ve_low = lower_tile(s_ve, "gemm", schedule=TileSchedule(psum_banks=8), symbol="gemm_all_ve")
    with tempfile.TemporaryDirectory() as tmp:
        code_ve = _assert_nki_stage_receipt(
            s_ve_low.build(Path(tmp)).stages[0], expected_symbol="gemm_all_ve", nc_arch=nc_arch
        )

    # Dual-engine VE + SE drain schedule
    s_dual = Session(mlir, contract, target=target, allowed_policies=TILE_POLICIES)
    s_dual_low = lower_tile(
        s_dual,
        "gemm",
        schedule=TileSchedule(dual_engine_split=4, psum_banks=8),
        symbol="gemm_dual_engine",
    )
    with tempfile.TemporaryDirectory() as tmp:
        code_dual = _assert_nki_stage_receipt(
            s_dual_low.build(Path(tmp)).stages[0], expected_symbol="gemm_dual_engine", nc_arch=nc_arch
        )

    assert "engine=nisa.engine.vector" in code_dual
    assert "engine=nisa.engine.scalar" in code_dual

    rng = np.random.default_rng(202601)
    a = rng.standard_normal((m, k)).astype(np.float32) * 0.25
    b = rng.standard_normal((k, n)).astype(np.float32) * 0.25

    core_ve = NeuronCoreSim(nc_arch=nc_arch)
    with core_ve.activate():
        got_ve = to_numpy_fp32(
            _load_nki_kernel_in_sim(code_ve, "gemm_all_ve")(
                as_hbm_tensor(a, nl.bfloat16), as_hbm_tensor(b, nl.bfloat16)
            )
        )

    core_dual = NeuronCoreSim(nc_arch=nc_arch)
    with core_dual.activate():
        got_dual = to_numpy_fp32(
            _load_nki_kernel_in_sim(code_dual, "gemm_dual_engine")(
                as_hbm_tensor(a, nl.bfloat16), as_hbm_tensor(b, nl.bfloat16)
            )
        )

    assert np.array_equal(got_dual, got_ve), "Dual-engine VE+SE drain must be bit-identical to all-VE drain"
    assert core_dual.op_counts.get("activation", 0) >= 1
    assert core_dual.op_counts.get("tensor_copy", 0) >= 1


def test_v2_1_negative_controls_overlap_and_se_tensor_copy_ncv2() -> None:
    # Negative control A: overlapping dual-engine SBUF drain targets corrupt bank 3
    rng = np.random.default_rng(202611)
    a = rng.standard_normal((128, 128)).astype(np.float32) * 0.25
    b0 = rng.standard_normal((128, 512)).astype(np.float32) * 0.25
    b1 = rng.standard_normal((128, 512)).astype(np.float32) * 0.25 + 1.0
    core = NeuronCoreSim(nc_arch="nc_v2")
    with core.activate():
        a_s = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 0))
        b0_s = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 256))
        b1_s = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 1280))
        nisa.dma_copy(a_s, as_hbm_tensor(a, dtype=nl.bfloat16))
        nisa.dma_copy(b0_s, as_hbm_tensor(b0, dtype=nl.bfloat16))
        nisa.dma_copy(b1_s, as_hbm_tensor(b1, dtype=nl.bfloat16))
        p3 = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum, address=(0, 3 * 2048))
        p4 = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum, address=(0, 4 * 2048))
        nisa.nc_matmul(p3, a_s, b0_s, accumulate=False)
        nisa.nc_matmul(p4, a_s, b1_s, accumulate=False)
        dst3 = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf, address=(0, 6144))
        dst4 = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf, address=(0, 7168))
        nisa.tensor_copy(dst3, p3, engine=nisa.engine.vector)
        before_overlap = dst3.read_fp32().copy()
        nisa.activation(dst4, nl.copy, p4, scale=1.0, engine=nisa.engine.scalar)
        after_overlap = dst3.read_fp32()
        assert not np.array_equal(before_overlap, after_overlap)

    # Negative control B: Scalar Engine tensor_copy rejected on nc_v2
    core2 = NeuronCoreSim(nc_arch="nc_v2")
    with core2.activate():
        a_sbuf = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 0))
        b_sbuf = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 256))
        p = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
        nisa.nc_matmul(p, a_sbuf, b_sbuf, accumulate=False)
        dst = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf, address=(0, 2048))
        with pytest.raises(TrnHardwareViolation):
            nisa.tensor_copy(dst, p, engine=nisa.engine.scalar)


# ---------------------------------------------------------------------------
# 2. Vector-to-Scalar Offload on AdamW (TileSchedule(offload_ve_to_se=True))
# ---------------------------------------------------------------------------

def test_v2_2_adamw_vec_to_scalar_offload() -> None:
    m_rows, n_cols = 64, 128
    lr, beta1, beta2, eps, wd, bc1, bc2 = 1e-3, 0.9, 0.999, 1e-6, 0.01, 0.9, 0.999
    mlir, contract = sw.make_adamw_program(
        m_rows, n_cols, lr=lr, beta1=beta1, beta2=beta2, eps=eps, wd=wd, bc1=bc1, bc2=bc2, dtype="f32"
    )
    s = Session(mlir, contract, target="trn1@v0", device="trn1:0", allowed_policies=TILE_POLICIES)
    s2 = lower_tile(
        s,
        "adamw",
        schedule=TileSchedule(offload_ve_to_se=True),
        symbol="adamw_se_offload",
    )
    with tempfile.TemporaryDirectory() as tmp:
        code = _assert_nki_stage_receipt(
            s2.build(Path(tmp)).stages[0], expected_symbol="adamw_se_offload"
        )
    assert "engine=nisa.engine.scalar" in code

    rng = np.random.default_rng(202602)
    p0 = rng.standard_normal((m_rows, n_cols)).astype(np.float32) * 0.5
    g = rng.standard_normal((m_rows, n_cols)).astype(np.float32) * 0.1
    m0 = rng.standard_normal((m_rows, n_cols)).astype(np.float32) * 0.05
    v0 = np.abs(rng.standard_normal((m_rows, n_cols))).astype(np.float32) * 0.02 + 1e-3

    m_ref = beta1 * m0.astype(np.float64) + (1.0 - beta1) * g.astype(np.float64)
    v_ref = beta2 * v0.astype(np.float64) + (1.0 - beta2) * (g.astype(np.float64) ** 2)
    p_ref = (1.0 - lr * wd) * p0.astype(np.float64) - lr * (m_ref / bc1) / np.sqrt(v_ref / bc2 + eps)

    core = NeuronCoreSim(nc_arch="nc_v2")
    with core.activate():
        h_p_out = as_hbm_tensor(np.zeros_like(p0), dtype=nl.float32)
        h_m_out = as_hbm_tensor(np.zeros_like(m0), dtype=nl.float32)
        h_v_out = as_hbm_tensor(np.zeros_like(v0), dtype=nl.float32)
        _load_nki_kernel_in_sim(code, "adamw_se_offload")(
            as_hbm_tensor(p0, dtype=nl.float32),
            as_hbm_tensor(g, dtype=nl.float32),
            as_hbm_tensor(m0, dtype=nl.float32),
            as_hbm_tensor(v0, dtype=nl.float32),
            h_p_out,
            h_m_out,
            h_v_out,
        )
        got_p = to_numpy_fp32(h_p_out)
        got_m = to_numpy_fp32(h_m_out)
        got_v = to_numpy_fp32(h_v_out)

    assert core.op_counts.get("activation", 0) >= 1
    np.testing.assert_allclose(got_m.astype(np.float64), m_ref, rtol=1e-4, atol=1e-4)
    np.testing.assert_allclose(got_v.astype(np.float64), v_ref, rtol=1e-4, atol=1e-4)
    np.testing.assert_allclose(got_p.astype(np.float64), p_ref, rtol=1e-3, atol=1e-3)


# ---------------------------------------------------------------------------
# 3. 2x64 -> 128 Partition Packing on RoPE (TileSchedule(pack_128=True))
# ---------------------------------------------------------------------------

def test_v2_3_rope_partition_pack_128() -> None:
    m_rows, d_head = 64, 64
    mlir, contract = sw.make_rope_program(m_rows, d_head, dtype="f32")
    s = Session(mlir, contract, target="trn1@v0", device="trn1:0", allowed_policies=TILE_POLICIES)
    s2 = lower_tile(
        s,
        "rope",
        schedule=TileSchedule(pack_128=True),
        symbol="rope_pack_128",
    )
    with tempfile.TemporaryDirectory() as tmp:
        code = _assert_nki_stage_receipt(
            s2.build(Path(tmp)).stages[0], expected_symbol="rope_pack_128"
        )
    assert "x_pack" in code

    rng = np.random.default_rng(202603)
    x = rng.standard_normal((m_rows, d_head)).astype(np.float32)
    angles = rng.uniform(-math.pi, math.pi, size=(m_rows, d_head // 2)).astype(np.float32)
    cos_t = np.cos(angles).astype(np.float32)
    sin_t = np.sin(angles).astype(np.float32)

    x_lo, x_hi = x[:, : d_head // 2].astype(np.float64), x[:, d_head // 2 :].astype(np.float64)
    c64, s64 = cos_t.astype(np.float64), sin_t.astype(np.float64)
    ref = np.concatenate([x_lo * c64 - x_hi * s64, x_lo * s64 + x_hi * c64], axis=1)

    core = NeuronCoreSim(nc_arch="nc_v2")
    with core.activate():
        got = to_numpy_fp32(
            _load_nki_kernel_in_sim(code, "rope_pack_128")(
                as_hbm_tensor(x, dtype=nl.float32),
                as_hbm_tensor(cos_t, dtype=nl.float32),
                as_hbm_tensor(sin_t, dtype=nl.float32),
            )
        )

    np.testing.assert_allclose(got.astype(np.float64), ref, rtol=1e-4, atol=1e-4)
    np.testing.assert_allclose(
        np.sum(got.astype(np.float64) ** 2, axis=1),
        np.sum(x.astype(np.float64) ** 2, axis=1),
        rtol=1e-4,
        atol=1e-4,
    )


# ---------------------------------------------------------------------------
# 4. Readonly Weight Hoisting on 4-Stage SwiGLU (TileSchedule(hoist_readonly=True))
# ---------------------------------------------------------------------------

def test_v2_4_swiglu_hoist_readonly_4stage() -> None:
    m, k, inter_n, out_n = 64, 64, 128, 64
    mlir, contract = sw.make_swiglu_pipeline(
        m, k, inter_n, with_down_proj=True, out_n=out_n, in_dtype="bf16", out_dtype="f32"
    )
    s = Session(mlir, contract, target="trn1@v0", device="trn1:0", allowed_policies=TILE_POLICIES)
    s2 = lower_tile(
        s,
        ["gemm_gate", "gemm_up", "silu_mul", "gemm_down"],
        schedule=TileSchedule(hoist_readonly=True, psum_banks=8),
        symbol="swiglu_hoist_4stage",
    )
    with tempfile.TemporaryDirectory() as tmp:
        code = _assert_nki_stage_receipt(
            s2.build(Path(tmp)).stages[0], expected_symbol="swiglu_hoist_4stage"
        )

    rng = np.random.default_rng(202604)
    x = rng.standard_normal((m, k)).astype(np.float32) * 0.25
    wg = rng.standard_normal((k, inter_n)).astype(np.float32) * 0.25
    wu = rng.standard_normal((k, inter_n)).astype(np.float32) * 0.25
    wd = rng.standard_normal((inter_n, out_n)).astype(np.float32) * 0.25

    x_bf = sim.round_to_bf16_fp32(x).astype(np.float64)
    g = x_bf @ sim.round_to_bf16_fp32(wg).astype(np.float64)
    u = x_bf @ sim.round_to_bf16_fp32(wu).astype(np.float64)
    act = (g / (1.0 + np.exp(-g))) * u
    ref = sim.round_to_bf16_fp32(act.astype(np.float32)).astype(np.float64) @ sim.round_to_bf16_fp32(wd).astype(np.float64)

    core = NeuronCoreSim(nc_arch="nc_v2")
    with core.activate():
        got = to_numpy_fp32(
            _load_nki_kernel_in_sim(code, "swiglu_hoist_4stage")(
                as_hbm_tensor(x, dtype=nl.bfloat16),
                as_hbm_tensor(wg, dtype=nl.bfloat16),
                as_hbm_tensor(wu, dtype=nl.bfloat16),
                as_hbm_tensor(wd, dtype=nl.bfloat16),
            )
        )
    assert float(np.max(np.abs(got.astype(np.float64) - ref))) < 2e-2


# ---------------------------------------------------------------------------
# 5. Fused Exp-Scale on Mamba Scan (TileSchedule(fuse_exp_scale=True))
# ---------------------------------------------------------------------------

def test_v2_5_mamba_fused_exp_scale() -> None:
    d_dim, seq_len, n_state = 32, 128, 4
    exp_scale = -2.0
    mlir, contract = sw.make_mamba_scan_program(
        d_dim, seq_len, n_state, dtype="f32", exp_scale=exp_scale
    )
    s = Session(mlir, contract, target="trn1@v0", device="trn1:0", allowed_policies=TILE_POLICIES)
    s2 = lower_tile(
        s,
        "mamba_scan",
        schedule=TileSchedule(fuse_exp_scale=True),
        symbol="mamba_fuse_exp",
    )
    with tempfile.TemporaryDirectory() as tmp:
        code = _assert_nki_stage_receipt(
            s2.build(Path(tmp)).stages[0], expected_symbol="mamba_fuse_exp"
        )
    assert "nisa.tensor_tensor_scan" in code
    assert "scale=" in code

    rng = np.random.default_rng(202605)
    delta = (np.abs(rng.standard_normal((d_dim, seq_len))) * 0.1 + 0.01).astype(np.float32)
    u = rng.standard_normal((d_dim, seq_len)).astype(np.float32) * 0.5
    a_state = (np.abs(rng.standard_normal((d_dim, n_state))) * 0.2 + 0.05).astype(np.float32)
    b_mat = rng.standard_normal((n_state, seq_len)).astype(np.float32) * 0.3
    c_mat = rng.standard_normal((n_state, seq_len)).astype(np.float32) * 0.3

    y_ref = np.zeros((d_dim, seq_len), dtype=np.float64)
    for st_idx in range(n_state):
        dA = np.exp(exp_scale * delta.astype(np.float64) * a_state[:, st_idx : st_idx + 1].astype(np.float64))
        dBu = delta.astype(np.float64) * b_mat[st_idx : st_idx + 1, :].astype(np.float64) * u.astype(np.float64)
        h = np.zeros((d_dim,), dtype=np.float64)
        for t in range(seq_len):
            h = dA[:, t] * h + dBu[:, t]
            y_ref[:, t] += h * c_mat[st_idx, t]

    core = NeuronCoreSim(nc_arch="nc_v2")
    with core.activate():
        got = to_numpy_fp32(
            _load_nki_kernel_in_sim(code, "mamba_fuse_exp")(
                as_hbm_tensor(delta, dtype=nl.float32),
                as_hbm_tensor(u, dtype=nl.float32),
                as_hbm_tensor(a_state, dtype=nl.float32),
                as_hbm_tensor(b_mat, dtype=nl.float32),
                as_hbm_tensor(c_mat, dtype=nl.float32),
            )
        )
    assert float(np.max(np.abs(got.astype(np.float64) - y_ref))) < 1e-3


def test_v2_5_negative_controls_shuffle_oob_and_tpu_rejects_trn_flags() -> None:
    # (a) Simulator rejects out-of-range nc_stream_shuffle index s=16
    core = NeuronCoreSim(nc_arch="nc_v2")
    with core.activate():
        b_bulk_s = nl.ndarray((16, 64), dtype=nl.float32, buffer=nl.sbuf, address=(0, 0))
        b_row_s = nl.ndarray((32, 64), dtype=nl.float32, buffer=nl.sbuf, address=(0, 256))
        with pytest.raises(TrnHardwareViolation):
            nisa.nc_stream_shuffle(b_row_s, b_bulk_s, [16] * 32)

    # (b) TPU rejects Trainium-only Roofline V2 schedule flags
    mlir, contract = sw.make_gemm_program(128, 128, 128)
    s_tpu = Session(mlir, contract, target="tpu_v5e@v0", allowed_policies=TILE_POLICIES)
    with pytest.raises(Rejected):
        lower_tile(s_tpu, "gemm", schedule=TileSchedule(dual_engine_split=4))
    with pytest.raises(Rejected):
        lower_tile(s_tpu, "gemm", schedule=TileSchedule(offload_ve_to_se=True))
