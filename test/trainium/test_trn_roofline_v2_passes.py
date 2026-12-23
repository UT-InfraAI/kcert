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
    # 512x1024x128 tiles into 4x2 = 8 output tiles across all 8 PSUM banks,
    # exercising pass_tp_dual_engine_drain with split=4 (banks 0..3 VE, banks 4..7 SE).
    m, n, k = 512, 1024, 128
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

    def _count_output_drains(src: str) -> tuple[int, int]:
        ve_cnt = sum(
            1
            for ln in src.splitlines()
            if "nisa.tensor_copy(" in ln
            and "engine=nisa.engine.vector" in ln
            and "psum_" in ln
            and "t_psum" not in ln
        )
        se_cnt = sum(
            1
            for ln in src.splitlines()
            if "nisa.activation(" in ln
            and "op=nl.copy" in ln
            and "engine=nisa.engine.scalar" in ln
        )
        return ve_cnt, se_cnt

    ve_base, se_base = _count_output_drains(code_ve)
    ve_dual, se_dual = _count_output_drains(code_dual)
    assert ve_base == 8 and se_base == 0, f"All-VE baseline expected (8 VE, 0 SE), got ({ve_base}, {se_base})"
    assert ve_dual >= 2 and se_dual >= 2, (
        f"Dual-engine split=4 across 8 banks must emit >= 2 VE and >= 2 SE PSUM drains, got ({ve_dual}, {se_dual})"
    )
    assert ve_dual == 4 and se_dual == 4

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

    ref = sim.round_to_bf16_fp32(a).astype(np.float64) @ sim.round_to_bf16_fp32(b).astype(np.float64)
    assert np.array_equal(got_dual, got_ve), "Dual-engine VE+SE drain must be bit-identical to all-VE drain"
    assert float(np.max(np.abs(got_dual.astype(np.float64) - ref))) < 1e-3
    assert core_ve.op_counts.get("activation", 0) == 0
    assert core_dual.op_counts.get("activation", 0) == 4
    assert core_dual.op_counts.get("tensor_copy", 0) >= 4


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
        h_p_out, h_m_out, h_v_out = _load_nki_kernel_in_sim(code, "adamw_se_offload")(
            as_hbm_tensor(p0, dtype=nl.float32),
            as_hbm_tensor(g, dtype=nl.float32),
            as_hbm_tensor(m0, dtype=nl.float32),
            as_hbm_tensor(v0, dtype=nl.float32),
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
    # (a) Multi-tile M=256 (2 M-tiles) 4-stage SwiGLU: all 3 weights hoisted outside the M loop
    m, k, inter_n, out_n = 256, 64, 128, 64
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

    lines = code.splitlines()
    m_loop_idx = next(
        (i for i, ln in enumerate(lines) if "for mi in nl.affine_range(2):" in ln),
        None,
    )
    assert m_loop_idx is not None, "Expected multi-tile M loop (for mi in nl.affine_range(2):)"
    pre_loop = "\n".join(lines[:m_loop_idx])
    in_loop = "\n".join(lines[m_loop_idx:])
    # All 3 read-only weights (buf_1=W_gate, buf_2=W_up, buf_3=W_down) must be hoisted before M-loop.
    for w_buf in ("buf_1", "buf_2", "buf_3"):
        assert any("nisa.dma_copy(" in ln and w_buf in ln for ln in pre_loop.splitlines()), (
            f"Expected {w_buf} DMA load hoisted outside M loop"
        )
        assert not any("nisa.dma_copy(" in ln and w_buf in ln for ln in in_loop.splitlines()), (
            f"Unexpected reload of {w_buf} inside M loop"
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
    # 3 hoisted weight loads + 2 M-tiles * (1 X load + 1 output store) = 7 DMAs total (zero weight reload).
    assert core.op_counts.get("dma_copy", 0) == 3 + 2 * 2
    assert float(np.max(np.abs(got.astype(np.float64) - ref))) < 2e-2

    # (b) Multi-tile M=256 with multi-K/inter_n: 3D w_down_strip hoisted outside M loop + sim parity
    m2, k2, inter_n2, out_n2 = 256, 256, 512, 256
    mlir2, contract2 = sw.make_swiglu_pipeline(
        m2, k2, inter_n2, with_down_proj=True, out_n=out_n2, in_dtype="bf16", out_dtype="f32"
    )
    s_strip = lower_tile(
        Session(mlir2, contract2, target="trn1@v0", device="trn1:0", allowed_policies=TILE_POLICIES),
        ["gemm_gate", "gemm_up", "silu_mul", "gemm_down"],
        schedule=TileSchedule(hoist_readonly=True, psum_banks=8),
        symbol="swiglu_hoist_strip",
    )
    with tempfile.TemporaryDirectory() as tmp:
        code_strip = _assert_nki_stage_receipt(
            s_strip.build(Path(tmp)).stages[0], expected_symbol="swiglu_hoist_strip"
        )
    strip_lines = code_strip.splitlines()
    strip_m_idx = next(i for i, ln in enumerate(strip_lines) if "for mi in nl.affine_range(2):" in ln)
    strip_pre = "\n".join(strip_lines[:strip_m_idx])
    strip_in = "\n".join(strip_lines[strip_m_idx:])
    assert "w_down_strip = nl.ndarray((128, 4, 512)" in strip_pre
    assert not any("nisa.dma_copy(" in ln and "buf_3" in ln for ln in strip_in.splitlines())

    x2 = rng.standard_normal((m2, k2)).astype(np.float32) * 0.15
    wg2 = rng.standard_normal((k2, inter_n2)).astype(np.float32) * 0.15
    wu2 = rng.standard_normal((k2, inter_n2)).astype(np.float32) * 0.15
    wd2 = rng.standard_normal((inter_n2, out_n2)).astype(np.float32) * 0.15
    x2_bf = sim.round_to_bf16_fp32(x2).astype(np.float64)
    g2 = x2_bf @ sim.round_to_bf16_fp32(wg2).astype(np.float64)
    u2 = x2_bf @ sim.round_to_bf16_fp32(wu2).astype(np.float64)
    act2 = (g2 / (1.0 + np.exp(-g2))) * u2
    ref2 = sim.round_to_bf16_fp32(act2.astype(np.float32)).astype(np.float64) @ sim.round_to_bf16_fp32(wd2).astype(np.float64)
    core_strip = NeuronCoreSim(nc_arch="nc_v2")
    with core_strip.activate():
        got2 = to_numpy_fp32(
            _load_nki_kernel_in_sim(code_strip, "swiglu_hoist_strip")(
                as_hbm_tensor(x2, dtype=nl.bfloat16),
                as_hbm_tensor(wg2, dtype=nl.bfloat16),
                as_hbm_tensor(wu2, dtype=nl.bfloat16),
                as_hbm_tensor(wd2, dtype=nl.bfloat16),
            )
        )
    assert float(np.max(np.abs(got2.astype(np.float64) - ref2))) < 5e-2

    # (c) Explicit hoist_readonly=True vs hoist_readonly=False structural differential check:
    # on multi-tile M=256 SDPA (seq_kv=4096 > 2048 default cap), hoist_readonly=True hoists
    # k_t_hoist & v_hoist outside the M/Q loop and lowers static DMA statement count.
    mlir_sdpa, contract_sdpa = sw.make_sdpa_pipeline(
        1, 1, 1, 256, 4096, 128, causal=False, scale=1.0 / math.sqrt(128.0), in_dtype="bf16", out_dtype="f32"
    )
    codes_sdpa: dict[bool, str] = {}
    for hr in (False, True):
        s_sdpa = lower_tile(
            Session(mlir_sdpa, contract_sdpa, target="trn1@v0", device="trn1:0", allowed_policies=TILE_POLICIES),
            ["bmm_qk", "softmax", "bmm_pv"],
            schedule=TileSchedule(hoist_readonly=hr, psum_banks=8),
            symbol=f"sdpa_hoist_{int(hr)}",
        )
        with tempfile.TemporaryDirectory() as tmp:
            codes_sdpa[hr] = _assert_nki_stage_receipt(
                s_sdpa.build(Path(tmp)).stages[0], expected_symbol=f"sdpa_hoist_{int(hr)}"
            )
    assert "k_t_hoist" in codes_sdpa[True] and "v_hoist" in codes_sdpa[True]
    assert "k_t_hoist" not in codes_sdpa[False] and "v_hoist" not in codes_sdpa[False]
    assert codes_sdpa[True].count("nisa.dma_copy(") < codes_sdpa[False].count("nisa.dma_copy(")


# ---------------------------------------------------------------------------
# 5. Fused Exp-Scale on Mamba Scan (TileSchedule(fuse_exp_scale=True))
# ---------------------------------------------------------------------------

def test_v2_5_mamba_fused_exp_scale() -> None:
    d_dim, seq_len, n_state = 32, 128, 4
    exp_scale = -2.0
    mlir, contract = sw.make_mamba_scan_program(
        d_dim, seq_len, n_state, dtype="f32", exp_scale=exp_scale
    )

    s_unfused = lower_tile(
        Session(mlir, contract, target="trn1@v0", device="trn1:0", allowed_policies=TILE_POLICIES),
        "mamba_scan",
        schedule=TileSchedule(fuse_exp_scale=False),
        symbol="mamba_unfused_exp",
    )
    with tempfile.TemporaryDirectory() as tmp:
        code_unfused = _assert_nki_stage_receipt(
            s_unfused.build(Path(tmp)).stages[0], expected_symbol="mamba_unfused_exp"
        )

    s_fused = lower_tile(
        Session(mlir, contract, target="trn1@v0", device="trn1:0", allowed_policies=TILE_POLICIES),
        "mamba_scan",
        schedule=TileSchedule(fuse_exp_scale=True),
        symbol="mamba_fuse_exp",
    )
    with tempfile.TemporaryDirectory() as tmp:
        code_fused = _assert_nki_stage_receipt(
            s_fused.build(Path(tmp)).stages[0], expected_symbol="mamba_fuse_exp"
        )

    def _fused_exp_scale_lines(src: str) -> list[str]:
        return [
            ln for ln in src.splitlines()
            if "nisa.activation(" in ln and "op=nl.exp" in ln and "scale=" in ln
        ]

    def _scalar_and_act_subop_count(src: str) -> int:
        total = 0
        for ln in src.splitlines():
            if "nisa.tensor_scalar(" in ln:
                total += 1 + (1 if "op1=" in ln else 0)
            elif "nisa.activation(" in ln:
                total += 1
        return total

    assert "nisa.tensor_tensor_scan" in code_fused
    assert len(_fused_exp_scale_lines(code_fused)) >= 1, (
        "Expected fused nisa.activation(..., op=nl.exp, ..., scale=...) line"
    )
    assert len(_fused_exp_scale_lines(code_unfused)) == 0, (
        "fuse_exp_scale=False must not emit scale= on nisa.activation(..., op=nl.exp)"
    )
    assert _scalar_and_act_subop_count(code_fused) < _scalar_and_act_subop_count(code_unfused), (
        "fuse_exp_scale=True must eliminate the extra scalar multiply sub-op compared to fuse_exp_scale=False"
    )

    # Also verify direct exp(scale * x) eliminates an entire nisa.tensor_scalar instruction (1 < 2).
    m_es, n_es = 64, 128
    mn_es = m_es * n_es
    mlir_es = f"""module attributes {{kcert.schema = "kcert.program/v1"}} {{
  func.func @pipeline(%x: memref<{mn_es}xf32>, %y: memref<{mn_es}xf32>) {{
    func.call @exp_scale(%x, %y) {{kcert.stage = "exp_scale"}} : (memref<{mn_es}xf32>, memref<{mn_es}xf32>) -> ()
    return
  }}
  func.func @exp_scale(%x: memref<{mn_es}xf32>, %y: memref<{mn_es}xf32>) {{
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %cm = arith.constant {m_es} : index
    %cn = arith.constant {n_es} : index
    %sc = arith.constant -2.0 : f32
    scf.for %i = %c0 to %cm step %c1 {{
      %row = arith.muli %i, %cn : index
      scf.for %j = %c0 to %cn step %c1 {{
        %idx = arith.addi %row, %j : index
        %vx = memref.load %x[%idx] : memref<{mn_es}xf32>
        %sx = arith.mulf %vx, %sc : f32
        %ex = math.exp %sx {{kcert.arithmetic = "fp32-exp-approx/v1"}} : f32
        memref.store %ex, %y[%idx] : memref<{mn_es}xf32>
      }}
    }}
    return
  }}
}}
"""
    contract_es = sw.make_program_contract(["input", "output"])
    es_codes: dict[bool, str] = {}
    for fe in (False, True):
        s_es = lower_tile(
            Session(mlir_es, contract_es, target="trn1@v0", device="trn1:0", allowed_policies=TILE_POLICIES),
            "exp_scale",
            schedule=TileSchedule(fuse_exp_scale=fe),
            symbol=f"es_{int(fe)}",
        )
        with tempfile.TemporaryDirectory() as tmp:
            es_codes[fe] = _assert_nki_stage_receipt(
                s_es.build(Path(tmp)).stages[0], expected_symbol=f"es_{int(fe)}"
            )
    assert len(_fused_exp_scale_lines(es_codes[True])) == 1
    assert len(_fused_exp_scale_lines(es_codes[False])) == 0
    fused_ops = es_codes[True].count("nisa.tensor_scalar(") + es_codes[True].count("nisa.activation(")
    unfused_ops = es_codes[False].count("nisa.tensor_scalar(") + es_codes[False].count("nisa.activation(")
    assert fused_ops < unfused_ops, f"Expected fewer tensor_scalar+activation ops: {fused_ops} vs {unfused_ops}"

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
            _load_nki_kernel_in_sim(code_fused, "mamba_fuse_exp")(
                as_hbm_tensor(delta, dtype=nl.float32),
                as_hbm_tensor(u, dtype=nl.float32),
                as_hbm_tensor(a_state, dtype=nl.float32),
                as_hbm_tensor(b_mat, dtype=nl.float32),
                as_hbm_tensor(c_mat, dtype=nl.float32),
            )
        )
        got_unfused = to_numpy_fp32(
            _load_nki_kernel_in_sim(code_unfused, "mamba_unfused_exp")(
                as_hbm_tensor(delta, dtype=nl.float32),
                as_hbm_tensor(u, dtype=nl.float32),
                as_hbm_tensor(a_state, dtype=nl.float32),
                as_hbm_tensor(b_mat, dtype=nl.float32),
                as_hbm_tensor(c_mat, dtype=nl.float32),
            )
        )
    assert float(np.max(np.abs(got.astype(np.float64) - y_ref))) < 1e-3
    assert float(np.max(np.abs(got.astype(np.float64) - got_unfused.astype(np.float64)))) < 1e-5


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
