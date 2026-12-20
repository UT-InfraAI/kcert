#!/usr/bin/env python3
"""Focused NeuronCoreSim tests for the 5 Trainium Roofline V2 passes:
1. Pass V2-1 (trn.dual_engine_psum_drain): VE tensor_copy + SE activation(nl.copy)
   produces bit-identical output to all-VE PSUM->SBUF drain on nc_v2 & nc_v3.
2. Pass V2-2 (trn.vec_to_scalar_offload): AdamW offloading nl.square, nl.copy(scale=),
   and nl.sqrt(scale=) to Scalar Engine matches FP32 reference.
3. Pass V2-3 (trn.partition_pack_128): 2x64 -> 128 partition packing for
   rope_single_freq_apply matches reference and preserves Euclidean norm.
4. Pass V2-4 (trn.swiglu_all_weights_sbuf): all 3 SwiGLU weights (W_gate, W_up, W_down)
   hoisted in SBUF across M-tiles (zero W_down HBM reload) matches reference.
5. Pass V2-5 (trn.mamba_fused_exp_scale_and_shuffle): bulk-loaded (16, tile_m) B/C +
   nc_stream_shuffle(shuffle_mask=[s]*32) + fused activation(nl.exp, scale=a) matches
   reference, and out-of-range shuffle index s=16 is rejected.
"""
from __future__ import annotations

import math
from pathlib import Path
import sys
import numpy as np
import pytest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "test" / "trainium"))

import nki_isa_sim as sim  # noqa: E402
from nki_isa_sim import (  # noqa: E402
    NeuronCoreSim,
    TrnHardwareViolation,
    as_hbm_tensor,
    nl,
    nisa,
    to_numpy_fp32,
)


class _SbufBump:
    """Disjoint SBUF bump allocator returning explicit (0, f_byte_off) addresses."""

    def __init__(self) -> None:
        self.offset = 0

    def alloc(self, shape: tuple[int, ...], dtype: sim.SimDType, *, p_off: int = 0) -> sim.SimTensor:
        f_elems = int(math.prod(shape[1:])) if len(shape) > 1 else 1
        f_bytes = f_elems * dtype.itemsize
        t = nl.ndarray(shape, dtype=dtype, buffer=nl.sbuf, address=(p_off, self.offset))
        self.offset += f_bytes
        return t


def _run_dual_engine_gemm(
    a_bf16: np.ndarray,
    b_bf16: np.ndarray,
    *,
    split: int,
    nc_arch: str = "nc_v2",
) -> tuple[np.ndarray, dict[str, int]]:
    """Run an 8-bank (128x128) x (128x4096) matmul draining banks < split on VE
    and banks >= split on SE via activation(nl.copy, engine=scalar)."""
    core = NeuronCoreSim(nc_arch=nc_arch)
    sb = _SbufBump()
    with core.activate():
        a_hbm = as_hbm_tensor(a_bf16, dtype=nl.bfloat16)
        b_hbm = as_hbm_tensor(b_bf16, dtype=nl.bfloat16)
        out_hbm = as_hbm_tensor(np.zeros((128, 8 * 512), dtype=np.float32), dtype=nl.float32)

        a_sbuf = sb.alloc((128, 128), nl.bfloat16)
        nisa.dma_copy(a_sbuf, a_hbm)

        psum_banks = []
        for bank in range(8):
            b_tile = sb.alloc((128, 512), nl.bfloat16)
            nisa.dma_copy(b_tile, b_hbm[:, bank * 512 : (bank + 1) * 512])
            p = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum, address=(0, bank * 2048))
            nisa.nc_matmul(p, a_sbuf, b_tile, accumulate=False)
            psum_banks.append(p)

        for bank in range(8):
            dst_sbuf = sb.alloc((128, 512), nl.float32)
            if bank < split:
                nisa.tensor_copy(dst_sbuf, psum_banks[bank], engine=nisa.engine.vector)
            else:
                nisa.activation(
                    dst_sbuf,
                    nl.copy,
                    psum_banks[bank],
                    scale=1.0,
                    engine=nisa.engine.scalar,
                )
            nisa.dma_copy(out_hbm[:, bank * 512 : (bank + 1) * 512], dst_sbuf)

        assert all(st in ("EMPTY", "DRAINED") for st in core.psum_state)
        return to_numpy_fp32(out_hbm), dict(core.op_counts)


@pytest.mark.parametrize("nc_arch", ["nc_v2", "nc_v3"])
def test_v2_1_dual_engine_psum_drain_bit_identical(nc_arch: str) -> None:
    rng = np.random.default_rng(202601)
    a = rng.standard_normal((128, 128)).astype(np.float32) * 0.25
    b = rng.standard_normal((128, 8 * 512)).astype(np.float32) * 0.25

    all_ve, counts_ve = _run_dual_engine_gemm(a, b, split=8, nc_arch=nc_arch)
    dual, counts_dual = _run_dual_engine_gemm(a, b, split=4, nc_arch=nc_arch)

    assert np.array_equal(dual, all_ve), "Dual-engine VE+SE drain must be bit-identical to all-VE drain"
    assert counts_ve.get("tensor_copy", 0) == 8
    assert counts_ve.get("activation", 0) == 0
    assert counts_dual.get("tensor_copy", 0) == 4
    assert counts_dual.get("activation", 0) == 4


def test_v2_1_negative_controls_overlap_and_se_tensor_copy_ncv2() -> None:
    # Negative control A: overlapping dual-engine SBUF drain target corrupts bank 3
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
        # Overlapping targets: [6144, 8192) and [7168, 9216)
        dst3 = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf, address=(0, 6144))
        dst4 = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf, address=(0, 7168))
        nisa.tensor_copy(dst3, p3, engine=nisa.engine.vector)
        before_overlap = dst3.read_fp32().copy()
        nisa.activation(dst4, nl.copy, p4, scale=1.0, engine=nisa.engine.scalar)
        after_overlap = dst3.read_fp32()
        assert not np.array_equal(before_overlap, after_overlap), (
            "Overlapping SBUF drain targets must alias and corrupt the earlier tile"
        )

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


def test_v2_2_adamw_vec_to_scalar_offload() -> None:
    rng = np.random.default_rng(202602)
    shape = (128, 512)
    p0 = rng.standard_normal(shape).astype(np.float32) * 0.5
    g = rng.standard_normal(shape).astype(np.float32) * 0.1
    m0 = rng.standard_normal(shape).astype(np.float32) * 0.05
    v0 = np.abs(rng.standard_normal(shape)).astype(np.float32) * 0.02 + 1e-4

    lr = np.float32(1e-3)
    wd = np.float32(1e-2)
    beta1 = np.float32(0.9)
    beta2 = np.float32(0.999)
    eps = np.float32(1e-5)
    step = 5
    bc1 = np.float32(1.0 - float(beta1) ** step)
    bc2 = np.float32(1.0 - float(beta2) ** step)
    inv_bc1 = np.float32(1.0 / float(bc1))
    inv_bc2 = np.float32(1.0 / float(bc2))

    # FP32 reference
    m_ref = beta1 * m0 + (np.float32(1.0) - beta1) * g
    v_ref = beta2 * v0 + (np.float32(1.0) - beta2) * (g * g)
    m_hat_ref = m_ref * inv_bc1
    denom_ref = np.sqrt(v_ref * inv_bc2) + eps
    p_ref = (np.float32(1.0) - lr * wd) * p0 - lr * m_hat_ref / denom_ref

    core = NeuronCoreSim(nc_arch="nc_v2")
    sb = _SbufBump()
    with core.activate():
        p_hbm = as_hbm_tensor(p0, dtype=nl.float32)
        g_hbm = as_hbm_tensor(g, dtype=nl.float32)
        m_hbm = as_hbm_tensor(m0, dtype=nl.float32)
        v_hbm = as_hbm_tensor(v0, dtype=nl.float32)
        p_out_hbm = as_hbm_tensor(np.zeros(shape, dtype=np.float32), dtype=nl.float32)

        p_s = sb.alloc(shape, nl.float32)
        g_s = sb.alloc(shape, nl.float32)
        m_s = sb.alloc(shape, nl.float32)
        v_s = sb.alloc(shape, nl.float32)
        nisa.dma_copy(p_s, p_hbm)
        nisa.dma_copy(g_s, g_hbm)
        nisa.dma_copy(m_s, m_hbm)
        nisa.dma_copy(v_s, v_hbm)

        # Offloaded to Scalar Engine: g^2 via activation(nl.square)
        g_sq = sb.alloc(shape, nl.float32)
        nisa.activation(g_sq, nl.square, g_s, engine=nisa.engine.scalar)

        # Offloaded to Scalar Engine: scale * x via activation(nl.copy, scale=...)
        m_scaled = sb.alloc(shape, nl.float32)
        g_scaled = sb.alloc(shape, nl.float32)
        nisa.activation(m_scaled, nl.copy, m_s, scale=float(beta1), engine=nisa.engine.scalar)
        nisa.activation(g_scaled, nl.copy, g_s, scale=float(1.0 - float(beta1)), engine=nisa.engine.scalar)
        m_new = sb.alloc(shape, nl.float32)
        nisa.tensor_tensor(m_new, m_scaled, g_scaled, nl.add, engine=nisa.engine.vector)

        v_scaled = sb.alloc(shape, nl.float32)
        gsq_scaled = sb.alloc(shape, nl.float32)
        nisa.activation(v_scaled, nl.copy, v_s, scale=float(beta2), engine=nisa.engine.scalar)
        nisa.activation(gsq_scaled, nl.copy, g_sq, scale=float(1.0 - float(beta2)), engine=nisa.engine.scalar)
        v_new = sb.alloc(shape, nl.float32)
        nisa.tensor_tensor(v_new, v_scaled, gsq_scaled, nl.add, engine=nisa.engine.vector)

        # Offloaded to Scalar Engine: sqrt(inv_bc2 * v_new) via activation(nl.sqrt, scale=inv_bc2)
        sqrt_v_hat = sb.alloc(shape, nl.float32)
        nisa.activation(sqrt_v_hat, nl.sqrt, v_new, scale=float(inv_bc2), engine=nisa.engine.scalar)
        denom = sb.alloc(shape, nl.float32)
        nisa.tensor_scalar(denom, sqrt_v_hat, nl.add, float(eps), engine=nisa.engine.vector)
        inv_denom = sb.alloc(shape, nl.float32)
        nisa.reciprocal(inv_denom, denom, engine=nisa.engine.vector)

        # m_hat * lr via SE activation(nl.copy, scale=lr * inv_bc1)
        lr_m_hat = sb.alloc(shape, nl.float32)
        nisa.activation(lr_m_hat, nl.copy, m_new, scale=float(lr * inv_bc1), engine=nisa.engine.scalar)
        step_upd = sb.alloc(shape, nl.float32)
        nisa.tensor_tensor(step_upd, lr_m_hat, inv_denom, nl.multiply, engine=nisa.engine.vector)

        p_decayed = sb.alloc(shape, nl.float32)
        nisa.activation(p_decayed, nl.copy, p_s, scale=float(1.0 - float(lr * wd)), engine=nisa.engine.scalar)
        p_new = sb.alloc(shape, nl.float32)
        nisa.tensor_tensor(p_new, p_decayed, step_upd, nl.subtract, engine=nisa.engine.vector)

        nisa.dma_copy(p_out_hbm, p_new)
        assert all(st == "EMPTY" for st in core.psum_state)
        p_sim = to_numpy_fp32(p_out_hbm)

    assert core.op_counts.get("activation", 0) >= 8
    np.testing.assert_allclose(p_sim, p_ref, rtol=1e-5, atol=1e-6)


def test_v2_3_rope_partition_pack_128() -> None:
    rng = np.random.default_rng(202603)
    tile_l = 256
    # Two (64, tile_l) chunks for x0, x1, cos, sin
    x0_chunks = rng.standard_normal((2, 64, tile_l)).astype(np.float32)
    x1_chunks = rng.standard_normal((2, 64, tile_l)).astype(np.float32)
    angles = rng.uniform(-np.pi, np.pi, size=(2, 64, tile_l)).astype(np.float32)
    cos_chunks = np.cos(angles).astype(np.float32)
    sin_chunks = np.sin(angles).astype(np.float32)

    # Reference on unpacked chunks
    y0_ref = x0_chunks * cos_chunks - x1_chunks * sin_chunks
    y1_ref = x0_chunks * sin_chunks + x1_chunks * cos_chunks

    # Pack 2 x (64, tile_l) -> (128, tile_l)
    x0_packed = x0_chunks.reshape(128, tile_l)
    x1_packed = x1_chunks.reshape(128, tile_l)
    cos_packed = cos_chunks.reshape(128, tile_l)
    sin_packed = sin_chunks.reshape(128, tile_l)

    core = NeuronCoreSim(nc_arch="nc_v2")
    sb = _SbufBump()
    with core.activate():
        x0_h = as_hbm_tensor(x0_packed, dtype=nl.float32)
        x1_h = as_hbm_tensor(x1_packed, dtype=nl.float32)
        c_h = as_hbm_tensor(cos_packed, dtype=nl.float32)
        s_h = as_hbm_tensor(sin_packed, dtype=nl.float32)
        y0_h = as_hbm_tensor(np.zeros((128, tile_l), dtype=np.float32), dtype=nl.float32)
        y1_h = as_hbm_tensor(np.zeros((128, tile_l), dtype=np.float32), dtype=nl.float32)

        x0_s = sb.alloc((128, tile_l), nl.float32)
        x1_s = sb.alloc((128, tile_l), nl.float32)
        c_s = sb.alloc((128, tile_l), nl.float32)
        s_s = sb.alloc((128, tile_l), nl.float32)
        nisa.dma_copy(x0_s, x0_h)
        nisa.dma_copy(x1_s, x1_h)
        nisa.dma_copy(c_s, c_h)
        nisa.dma_copy(s_s, s_h)

        t0 = sb.alloc((128, tile_l), nl.float32)
        t1 = sb.alloc((128, tile_l), nl.float32)
        t2 = sb.alloc((128, tile_l), nl.float32)
        t3 = sb.alloc((128, tile_l), nl.float32)
        y0_s = sb.alloc((128, tile_l), nl.float32)
        y1_s = sb.alloc((128, tile_l), nl.float32)

        nisa.tensor_tensor(t0, x0_s, c_s, nl.multiply, engine=nisa.engine.vector)
        nisa.tensor_tensor(t1, x1_s, s_s, nl.multiply, engine=nisa.engine.vector)
        nisa.tensor_tensor(y0_s, t0, t1, nl.subtract, engine=nisa.engine.vector)

        nisa.tensor_tensor(t2, x0_s, s_s, nl.multiply, engine=nisa.engine.vector)
        nisa.tensor_tensor(t3, x1_s, c_s, nl.multiply, engine=nisa.engine.vector)
        nisa.tensor_tensor(y1_s, t2, t3, nl.add, engine=nisa.engine.vector)

        nisa.dma_copy(y0_h, y0_s)
        nisa.dma_copy(y1_h, y1_s)
        assert all(st == "EMPTY" for st in core.psum_state)

        y0_sim = to_numpy_fp32(y0_h).reshape(2, 64, tile_l)
        y1_sim = to_numpy_fp32(y1_h).reshape(2, 64, tile_l)

    np.testing.assert_allclose(y0_sim, y0_ref, rtol=1e-6, atol=1e-6)
    np.testing.assert_allclose(y1_sim, y1_ref, rtol=1e-6, atol=1e-6)
    # Euclidean norm preservation across all packed coordinates
    norm_in = x0_chunks**2 + x1_chunks**2
    norm_out = y0_sim**2 + y1_sim**2
    np.testing.assert_allclose(norm_out, norm_in, rtol=1e-5, atol=1e-5)


def test_v2_4_swiglu_all_weights_sbuf_resident() -> None:
    rng = np.random.default_rng(202604)
    # 2 M-tiles of 128 rows each; H=128, I=256 so all 3 weights stay resident in SBUF
    m_tiles = 2
    m, h, inter = m_tiles * 128, 128, 256
    x = rng.standard_normal((m, h)).astype(np.float32) * 0.2
    w_gate = rng.standard_normal((h, inter)).astype(np.float32) * 0.2
    w_up = rng.standard_normal((h, inter)).astype(np.float32) * 0.2
    w_down = rng.standard_normal((inter, h)).astype(np.float32) * 0.2

    # Reference SwiGLU
    gate_ref = x @ w_gate
    up_ref = x @ w_up
    silu_ref = gate_ref / (1.0 + np.exp(-gate_ref))
    hid_ref = silu_ref * up_ref
    out_ref = hid_ref @ w_down

    core = NeuronCoreSim(nc_arch="nc_v2")
    sb = _SbufBump()
    with core.activate():
        x_h = as_hbm_tensor(x, dtype=nl.bfloat16)
        wg_h = as_hbm_tensor(w_gate, dtype=nl.bfloat16)
        wu_h = as_hbm_tensor(w_up, dtype=nl.bfloat16)
        # Split W_down (256, 128) into two (128, 128) K-slices resident in SBUF
        wd0_h = as_hbm_tensor(w_down[:128, :], dtype=nl.bfloat16)
        wd1_h = as_hbm_tensor(w_down[128:, :], dtype=nl.bfloat16)
        out_h = as_hbm_tensor(np.zeros((m, h), dtype=np.float32), dtype=nl.float32)

        # Hoist ALL 3 weight matrices once into SBUF before the M-tile loop
        wg_s = sb.alloc((128, inter), nl.bfloat16)
        wu_s = sb.alloc((128, inter), nl.bfloat16)
        wd0_s = sb.alloc((128, h), nl.bfloat16)
        wd1_s = sb.alloc((128, h), nl.bfloat16)
        nisa.dma_copy(wg_s, wg_h)
        nisa.dma_copy(wu_s, wu_h)
        nisa.dma_copy(wd0_s, wd0_h)
        nisa.dma_copy(wd1_s, wd1_h)
        dma_after_weight_hoist = core.op_counts.get("dma_copy", 0)

        # Scratch SBUF buffers reused across M-tiles
        x_s = sb.alloc((128, h), nl.bfloat16)
        xt_s = sb.alloc((128, 128), nl.bfloat16)
        gate_s = sb.alloc((128, inter), nl.float32)
        up_s = sb.alloc((128, inter), nl.float32)
        silu_s = sb.alloc((128, inter), nl.float32)
        hid_s = sb.alloc((128, inter), nl.bfloat16)
        ht_s = sb.alloc((128, 128), nl.bfloat16)
        out_s = sb.alloc((128, h), nl.float32)

        for mt in range(m_tiles):
            nisa.dma_copy(x_s, x_h[mt * 128 : (mt + 1) * 128, :])
            # Transpose X -> X^T (128, 128) for stationary LHS
            xt_p = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
            nisa.nc_transpose(xt_p, x_s, engine=nisa.engine.tensor)
            nisa.tensor_copy(xt_s, xt_p, engine=nisa.engine.vector)

            # Gate & Up projections using resident wg_s, wu_s
            p_gate = nl.ndarray((128, inter), dtype=nl.float32, buffer=nl.psum, address=(0, 2048))
            p_up = nl.ndarray((128, inter), dtype=nl.float32, buffer=nl.psum, address=(0, 4096))
            nisa.nc_matmul(p_gate, xt_s, wg_s, accumulate=False)
            nisa.nc_matmul(p_up, xt_s, wu_s, accumulate=False)

            nisa.tensor_copy(gate_s, p_gate, engine=nisa.engine.vector)
            nisa.activation(up_s, nl.copy, p_up, scale=1.0, engine=nisa.engine.scalar)

            nisa.activation(silu_s, nl.silu, gate_s, engine=nisa.engine.scalar)
            nisa.tensor_tensor(hid_s, silu_s, up_s, nl.multiply, engine=nisa.engine.vector)

            # Down projection using resident wd0_s, wd1_s (zero HBM reload of W_down)
            p_out = nl.ndarray((128, h), dtype=nl.float32, buffer=nl.psum, address=(0, 6144))
            for k_idx, wd_s in enumerate((wd0_s, wd1_s)):
                ht_p = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
                nisa.nc_transpose(ht_p, hid_s[:, k_idx * 128 : (k_idx + 1) * 128], engine=nisa.engine.tensor)
                nisa.tensor_copy(ht_s, ht_p, engine=nisa.engine.vector)
                nisa.nc_matmul(p_out, ht_s, wd_s, accumulate=(k_idx > 0))

            nisa.tensor_copy(out_s, p_out, engine=nisa.engine.vector)
            nisa.dma_copy(out_h[mt * 128 : (mt + 1) * 128, :], out_s)

        assert all(st in ("EMPTY", "DRAINED") for st in core.psum_state)
        out_sim = to_numpy_fp32(out_h)

    # Confirm zero weight reloads inside the M-tile loop (only 1 X load + 1 out store per M-tile)
    assert core.op_counts.get("dma_copy", 0) == dma_after_weight_hoist + 2 * m_tiles
    np.testing.assert_allclose(out_sim, out_ref, rtol=3e-2, atol=2e-2)


def test_v2_5_mamba_fused_exp_scale_and_shuffle() -> None:
    rng = np.random.default_rng(202605)
    n_state = 16
    tile_m = 64
    p_dim = 32  # 32-partition shuffle slice

    delta = rng.uniform(0.01, 0.2, size=(p_dim, tile_m)).astype(np.float32)
    u = rng.standard_normal((p_dim, tile_m)).astype(np.float32) * 0.5
    a_state = -rng.uniform(0.5, 2.0, size=(p_dim, n_state)).astype(np.float32)
    b_bulk = rng.standard_normal((n_state, tile_m)).astype(np.float32) * 0.25
    c_bulk = rng.standard_normal((n_state, tile_m)).astype(np.float32) * 0.25

    # Reference Mamba selective scan over 16 states
    y_ref = np.zeros((p_dim, tile_m), dtype=np.float32)
    for s in range(n_state):
        dA_s = np.exp(delta * a_state[:, s : s + 1])
        dBu_s = delta * b_bulk[s : s + 1, :] * u
        h = np.zeros((p_dim,), dtype=np.float32)
        scan_s = np.zeros((p_dim, tile_m), dtype=np.float32)
        for t in range(tile_m):
            h = dA_s[:, t] * h + dBu_s[:, t]
            scan_s[:, t] = h
        y_ref += scan_s * c_bulk[s : s + 1, :]

    core = NeuronCoreSim(nc_arch="nc_v2")
    sb = _SbufBump()
    with core.activate():
        delta_h = as_hbm_tensor(delta, dtype=nl.float32)
        u_h = as_hbm_tensor(u, dtype=nl.float32)
        b_h = as_hbm_tensor(b_bulk, dtype=nl.float32)
        c_h = as_hbm_tensor(c_bulk, dtype=nl.float32)
        out_h = as_hbm_tensor(np.zeros((p_dim, tile_m), dtype=np.float32), dtype=nl.float32)

        delta_s = sb.alloc((p_dim, tile_m), nl.float32)
        u_s = sb.alloc((p_dim, tile_m), nl.float32)
        b_bulk_s = sb.alloc((n_state, tile_m), nl.float32)
        c_bulk_s = sb.alloc((n_state, tile_m), nl.float32)
        nisa.dma_copy(delta_s, delta_h)
        nisa.dma_copy(u_s, u_h)
        # Bulk-load B and C once for all 16 states
        nisa.dma_copy(b_bulk_s, b_h)
        nisa.dma_copy(c_bulk_s, c_h)

        acc_s = sb.alloc((p_dim, tile_m), nl.float32)
        nisa.memset(acc_s, value=0.0, engine=nisa.engine.vector)
        zero_init = sb.alloc((p_dim, 1), nl.float32)
        nisa.memset(zero_init, value=0.0, engine=nisa.engine.vector)

        a_col_s = sb.alloc((p_dim, 1), nl.float32)
        b_row_s = sb.alloc((p_dim, tile_m), nl.float32)
        c_row_s = sb.alloc((p_dim, tile_m), nl.float32)
        dA_s = sb.alloc((p_dim, tile_m), nl.float32)
        dB_s = sb.alloc((p_dim, tile_m), nl.float32)
        dBu_s = sb.alloc((p_dim, tile_m), nl.float32)
        scan_s = sb.alloc((p_dim, tile_m), nl.float32)
        contrib_s = sb.alloc((p_dim, tile_m), nl.float32)

        for s in range(n_state):
            a_col_h = as_hbm_tensor(a_state[:, s : s + 1], dtype=nl.float32)
            nisa.dma_copy(a_col_s, a_col_h)

            # Broadcast B[s, :] and C[s, :] via nc_stream_shuffle(shuffle_mask=[s]*32)
            nisa.nc_stream_shuffle(b_row_s, b_bulk_s, [s] * 32)
            nisa.nc_stream_shuffle(c_row_s, c_bulk_s, [s] * 32)

            # Fused exp(a * delta) via activation(nl.exp, data=delta, scale=a_col)
            nisa.activation(dA_s, nl.exp, delta_s, scale=a_col_s, engine=nisa.engine.scalar)

            nisa.tensor_tensor(dB_s, delta_s, b_row_s, nl.multiply, engine=nisa.engine.vector)
            nisa.tensor_tensor(dBu_s, dB_s, u_s, nl.multiply, engine=nisa.engine.vector)

            nisa.tensor_tensor_scan(
                scan_s, dA_s, dBu_s, zero_init, nl.multiply, nl.add, engine=nisa.engine.vector
            )
            nisa.tensor_tensor(contrib_s, scan_s, c_row_s, nl.multiply, engine=nisa.engine.vector)
            nisa.tensor_tensor(acc_s, acc_s, contrib_s, nl.add, engine=nisa.engine.vector)

        nisa.dma_copy(out_h, acc_s)
        assert all(st == "EMPTY" for st in core.psum_state)
        y_sim = to_numpy_fp32(out_h)

    assert core.op_counts.get("nc_stream_shuffle", 0) == 2 * n_state
    assert core.op_counts.get("activation", 0) == n_state
    np.testing.assert_allclose(y_sim, y_ref, rtol=1e-5, atol=1e-5)


def test_v2_5_negative_control_shuffle_index_oob() -> None:
    core = NeuronCoreSim(nc_arch="nc_v2")
    sb = _SbufBump()
    with core.activate():
        b_bulk_s = sb.alloc((16, 64), nl.float32)
        b_row_s = sb.alloc((32, 64), nl.float32)
        with pytest.raises(TrnHardwareViolation):
            nisa.nc_stream_shuffle(b_row_s, b_bulk_s, [16] * 32)
