#!/usr/bin/env python3
"""Unit tests for the NKI Beta 2 functional ISA simulator, AST validator, NEFF spill inspector,
trn1@v0 target profile, and the 4 anchor kernels (BF16 GEMM, RMSNorm, Online Softmax, FlashAttention)."""
from __future__ import annotations

import json
import math
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock
import numpy as np

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(Path(__file__).resolve().parent))

from runtime import profiles  # noqa: E402
from runtime.backend import neuron_nki  # noqa: E402
from nki_isa_sim import (  # noqa: E402
    NeuronCoreSim,
    TrnHardwareViolation,
    as_hbm_tensor,
    nisa,
    nki,
    nl,
    round_to_bf16_fp32,
    to_numpy_fp32,
)


# ---------------------------------------------------------------------------
# Anchor Kernel 1: BF16 GEMM (8-bank PSUM rotation + 2-stage SBUF double buffer + tail peeling)
# ---------------------------------------------------------------------------

@nki.jit
def bf16_gemm_kernel(a_hbm, b_hbm):
    """Computes C[M, N] = A[M, K] @ B[K, N] in BF16->FP32 with 7-bank PSUM + bank-7 transpose & 2-stage SBUF."""
    m_total, k_total = a_hbm.shape
    k_total2, n_total = b_hbm.shape
    assert k_total == k_total2
    c_hbm = nl.ndarray((m_total, n_total), dtype=nl.float32, buffer=nl.shared_hbm)

    tile_m = 128
    tile_k = 128
    tile_n = 512

    # 2-stage SBUF double buffer:
    # Stage 0: A_raw [128, 128] bf16 (256B), A_T [128, 128] bf16 (256B), B [128, 512] bf16 (1024B)
    # Stage 1: placed at non-overlapping byte offsets (+2048B)
    # Output staging tile: C_sbuf [128, 512] fp32 (2048B) at byte offset 8192
    a_raw_stages = [
        nl.ndarray((tile_m, tile_k), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 0)),
        nl.ndarray((tile_m, tile_k), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 2048)),
    ]
    a_t_stages = [
        nl.ndarray((tile_k, tile_m), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 512)),
        nl.ndarray((tile_k, tile_m), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 2560)),
    ]
    b_stages = [
        nl.ndarray((tile_k, tile_n), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 1024)),
        nl.ndarray((tile_k, tile_n), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 3072)),
    ]
    c_sbuf = nl.ndarray((tile_m, tile_n), dtype=nl.float32, buffer=nl.sbuf, address=(0, 8192))

    # 7 PSUM banks for C accumulation + bank 7 for Tensor Engine float32 transpose
    psum_banks = [
        nl.ndarray((tile_m, tile_n), dtype=nl.float32, buffer=nl.psum, address=(0, b * 2048))
        for b in range(7)
    ]
    t_psum = nl.ndarray((tile_k, tile_m), dtype=nl.float32, buffer=nl.psum, address=(0, 14336))

    m_tiles = (m_total + tile_m - 1) // tile_m
    n_tiles = (n_total + tile_n - 1) // tile_n
    k_tiles = (k_total + tile_k - 1) // tile_k

    tile_idx = 0
    for mi in nl.affine_range(m_tiles):
        m0 = mi * tile_m
        m_cur = min(tile_m, m_total - m0)
        for ni in nl.affine_range(n_tiles):
            n0 = ni * tile_n
            n_cur = min(tile_n, n_total - n0)
            bank = tile_idx % 7
            tile_idx += 1
            c_psum = psum_banks[bank]

            for ki in nl.affine_range(k_tiles):
                k0 = ki * tile_k
                k_cur = min(tile_k, k_total - k0)
                stage = ki % 2
                a_raw = a_raw_stages[stage]
                a_t = a_t_stages[stage]
                b_tile = b_stages[stage]

                # Static tail peeling: only memset when this tile is ragged!
                if m_cur < tile_m or k_cur < tile_k:
                    nisa.memset(a_raw, value=0.0)
                    nisa.dma_copy(a_raw[0:m_cur, 0:k_cur], a_hbm[m0 : m0 + m_cur, k0 : k0 + k_cur])
                else:
                    nisa.dma_copy(a_raw, a_hbm[m0 : m0 + tile_m, k0 : k0 + tile_k])

                if k_cur < tile_k or n_cur < tile_n:
                    nisa.memset(b_tile, value=0.0)
                    nisa.dma_copy(b_tile[0:k_cur, 0:n_cur], b_hbm[k0 : k0 + k_cur, n0 : n0 + n_cur])
                else:
                    nisa.dma_copy(b_tile, b_hbm[k0 : k0 + tile_k, n0 : n0 + tile_n])

                # Transpose A_raw[128, 128] -> t_psum[128, 128] fp32 on Tensor Engine, then cast to bf16 SBUF
                nisa.nc_transpose(dst=t_psum, data=a_raw, engine=nisa.engine.tensor)  # non-bit-exact
                nisa.tensor_copy(dst=a_t, src=t_psum, engine=nisa.engine.vector)
                # Seed bank with accumulate=False on ki==0, accumulate=True thereafter
                nisa.nc_matmul(c_psum, a_t, b_tile, accumulate=(ki > 0))

            # Drain PSUM -> SBUF via Vector Engine (Scalar tensor_copy banned on trn1!)
            nisa.tensor_copy(c_sbuf, c_psum, engine=nisa.engine.vector)
            nisa.dma_copy(c_hbm[m0 : m0 + m_cur, n0 : n0 + n_cur], c_sbuf[0:m_cur, 0:n_cur])
    return c_hbm


# ---------------------------------------------------------------------------
# Anchor Kernel 2: RMSNorm (explicit SBUF addresses, nc_stream_shuffle broadcast)
# ---------------------------------------------------------------------------

@nki.jit
def rmsnorm_kernel(x_hbm, gamma_hbm, eps=1e-6):
    """Computes Y[M, N] = X[M, N] / sqrt(mean(X^2) + eps) * gamma[1, N]."""
    m_total, n_total = x_hbm.shape
    y_hbm = nl.ndarray((m_total, n_total), dtype=nl.float32, buffer=nl.shared_hbm)
    tile_m = 128
    # Support arbitrary N via tiling along N for variance sum, then normalize
    tile_n = 512

    x_sbuf = nl.ndarray((tile_m, tile_n), dtype=nl.float32, buffer=nl.sbuf, address=(0, 0))
    sq_sbuf = nl.ndarray((tile_m, tile_n), dtype=nl.float32, buffer=nl.sbuf, address=(0, 2048))
    part_sum = nl.ndarray((tile_m, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 4096))
    tot_sum = nl.ndarray((tile_m, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 4160))
    rms_sbuf = nl.ndarray((tile_m, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 4224))
    inv_rms = nl.ndarray((tile_m, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 4288))
    g_sbuf = nl.ndarray((1, tile_n), dtype=nl.float32, buffer=nl.sbuf, address=(0, 6144))
    y_sbuf = nl.ndarray((tile_m, tile_n), dtype=nl.float32, buffer=nl.sbuf, address=(0, 8192))
    g_bcast = nl.ndarray((tile_m, tile_n), dtype=nl.float32, buffer=nl.sbuf, address=(0, 10240))

    m_tiles = (m_total + tile_m - 1) // tile_m
    n_tiles = (n_total + tile_n - 1) // tile_n

    for mi in nl.affine_range(m_tiles):
        m0 = mi * tile_m
        m_cur = min(tile_m, m_total - m0)
        nisa.memset(tot_sum, value=0.0)

        for ni in nl.affine_range(n_tiles):
            n0 = ni * tile_n
            n_cur = min(tile_n, n_total - n0)
            nisa.memset(x_sbuf, value=0.0)
            nisa.dma_copy(x_sbuf[0:m_cur, 0:n_cur], x_hbm[m0 : m0 + m_cur, n0 : n0 + n_cur])
            nisa.tensor_tensor(sq_sbuf, x_sbuf, x_sbuf, op=nl.multiply)
            nisa.tensor_reduce(part_sum, op=nl.add, data=sq_sbuf, axis=1, keepdims=True)
            nisa.tensor_tensor(tot_sum, tot_sum, part_sum, op=nl.add)

        # mean_sq = tot_sum / n_total + eps; rms = sqrt(mean_sq); inv_rms = 1 / rms
        nisa.tensor_scalar(rms_sbuf, tot_sum, op0=nl.multiply, operand0=(1.0 / float(n_total)), op1=nl.add, operand1=float(eps))
        nisa.activation(rms_sbuf, op=nl.sqrt, data=rms_sbuf, engine=nisa.engine.scalar)
        nisa.reciprocal(inv_rms, rms_sbuf, engine=nisa.engine.vector)

        for ni in nl.affine_range(n_tiles):
            n0 = ni * tile_n
            n_cur = min(tile_n, n_total - n0)
            nisa.memset(x_sbuf, value=0.0)
            nisa.memset(g_sbuf, value=0.0)
            nisa.dma_copy(x_sbuf[0:m_cur, 0:n_cur], x_hbm[m0 : m0 + m_cur, n0 : n0 + n_cur])
            nisa.dma_copy(g_sbuf[0:1, 0:n_cur], gamma_hbm[0:1, n0 : n0 + n_cur])
            nisa.nc_stream_shuffle(dst=g_bcast[0:32, 0:512], src=g_sbuf, shuffle_mask=[0] * 32)
            nisa.nc_stream_shuffle(dst=g_bcast[32:64, 0:512], src=g_sbuf, shuffle_mask=[0] * 32)
            nisa.nc_stream_shuffle(dst=g_bcast[64:96, 0:512], src=g_sbuf, shuffle_mask=[0] * 32)
            nisa.nc_stream_shuffle(dst=g_bcast[96:128, 0:512], src=g_sbuf, shuffle_mask=[0] * 32)
            nisa.tensor_scalar(y_sbuf, x_sbuf, op0=nl.multiply, operand0=inv_rms)
            # Multiply each row by broadcasted gamma
            nisa.tensor_tensor(y_sbuf[0:m_cur, 0:n_cur], y_sbuf[0:m_cur, 0:n_cur], g_bcast[0:m_cur, 0:n_cur], op=nl.multiply)
            nisa.dma_copy(y_hbm[m0 : m0 + m_cur, n0 : n0 + n_cur], y_sbuf[0:m_cur, 0:n_cur])
    return y_hbm


# ---------------------------------------------------------------------------
# Anchor Kernel 3: Online Softmax (tiled running max + sum + Vector reciprocal)
# ---------------------------------------------------------------------------

@nki.jit
def online_softmax_kernel(x_hbm):
    """Computes row-wise softmax(X[M, N]) via two-pass online-rescaled tiling."""
    m_total, n_total = x_hbm.shape
    y_hbm = nl.ndarray((m_total, n_total), dtype=nl.float32, buffer=nl.shared_hbm)
    tile_m = 128
    tile_n = 128

    x_sbuf = nl.ndarray((tile_m, tile_n), dtype=nl.float32, buffer=nl.sbuf, address=(0, 0))
    exp_sbuf = nl.ndarray((tile_m, tile_n), dtype=nl.float32, buffer=nl.sbuf, address=(0, 2048))
    m_cur_buf = nl.ndarray((tile_m, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 4096))
    m_run = nl.ndarray((tile_m, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 4160))
    m_new = nl.ndarray((tile_m, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 4224))
    m_diff = nl.ndarray((tile_m, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 4288))
    alpha = nl.ndarray((tile_m, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 4352))
    l_tile = nl.ndarray((tile_m, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 4416))
    l_run = nl.ndarray((tile_m, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 4480))
    inv_l = nl.ndarray((tile_m, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 4544))
    neg_m = nl.ndarray((tile_m, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 4608))

    m_tiles = (m_total + tile_m - 1) // tile_m
    n_tiles = (n_total + tile_n - 1) // tile_n

    for mi in nl.affine_range(m_tiles):
        m0 = mi * tile_m
        m_len = min(tile_m, m_total - m0)
        nisa.memset(m_run, value=-1e30)
        nisa.memset(l_run, value=0.0)

        for ni in nl.affine_range(n_tiles):
            n0 = ni * tile_n
            n_len = min(tile_n, n_total - n0)
            nisa.memset(x_sbuf, value=-1e30)
            nisa.dma_copy(x_sbuf[0:m_len, 0:n_len], x_hbm[m0 : m0 + m_len, n0 : n0 + n_len])

            nisa.tensor_reduce(m_cur_buf, op=nl.max, data=x_sbuf, axis=1, keepdims=True)
            nisa.tensor_tensor(m_new, m_run, m_cur_buf, op=nl.maximum)

            # alpha = exp(m_run - m_new)
            nisa.tensor_tensor(m_diff, m_run, m_new, op=nl.subtract)
            nisa.activation(alpha, op=nl.exp, data=m_diff, engine=nisa.engine.scalar)

            # exp_tile = exp(x - m_new) via neg_m bias
            nisa.tensor_scalar(dst=neg_m, data=m_new, op0=nl.multiply, operand0=-1.0)
            nisa.activation(dst=exp_sbuf, op=nl.exp, data=x_sbuf, bias=neg_m, engine=nisa.engine.scalar)

            # l_run = alpha * l_run + sum(exp_tile)
            nisa.tensor_reduce(l_tile[0:m_len, 0:1], op=nl.add, data=exp_sbuf[0:m_len, 0:n_len], axis=1, keepdims=True)
            nisa.tensor_tensor(l_run, l_run, alpha, op=nl.multiply)
            nisa.tensor_tensor(l_run[0:m_len, 0:1], l_run[0:m_len, 0:1], l_tile[0:m_len, 0:1], op=nl.add)
            nisa.tensor_copy(m_run, m_new, engine=nisa.engine.vector)

        nisa.reciprocal(inv_l, l_run, engine=nisa.engine.vector)
        for ni in nl.affine_range(n_tiles):
            n0 = ni * tile_n
            n_len = min(tile_n, n_total - n0)
            nisa.memset(x_sbuf, value=-1e30)
            nisa.dma_copy(x_sbuf[0:m_len, 0:n_len], x_hbm[m0 : m0 + m_len, n0 : n0 + n_len])
            nisa.tensor_scalar(dst=neg_m, data=m_run, op0=nl.multiply, operand0=-1.0)
            nisa.activation(dst=exp_sbuf, op=nl.exp, data=x_sbuf, bias=neg_m, engine=nisa.engine.scalar)
            nisa.tensor_scalar(exp_sbuf, exp_sbuf, op0=nl.multiply, operand0=inv_l)
            nisa.dma_copy(y_hbm[m0 : m0 + m_len, n0 : n0 + n_len], exp_sbuf[0:m_len, 0:n_len])
    return y_hbm


# ---------------------------------------------------------------------------
# Anchor Kernel 4: Fused Online SDPA (FlashAttention)
# ---------------------------------------------------------------------------

@nki.jit
def fused_online_sdpa_kernel(q_hbm, k_hbm, v_hbm):
    """Computes O[M, D] = softmax(Q[M, D] @ K[N, D]^T / sqrt(D)) @ V[N, D] (D <= 128)."""
    m_total, d_head = q_hbm.shape
    n_total, d_head2 = k_hbm.shape
    assert d_head == d_head2 and d_head <= 128
    o_hbm = nl.ndarray((m_total, d_head), dtype=nl.float32, buffer=nl.shared_hbm)
    scale = 1.0 / math.sqrt(float(d_head))

    tile_m = 128
    tile_n = 128
    tile_d = 128

    # Explicit non-overlapping SBUF layout
    q_sbuf = nl.ndarray((tile_m, tile_d), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 0))
    q_t_sbuf = nl.ndarray((tile_d, tile_m), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 512))
    k_sbuf = nl.ndarray((tile_n, tile_d), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 1024))
    k_t_sbuf = nl.ndarray((tile_d, tile_n), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 1536))
    v_sbuf = nl.ndarray((tile_n, tile_d), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 2048))

    s_sbuf = nl.ndarray((tile_m, tile_n), dtype=nl.float32, buffer=nl.sbuf, address=(0, 4096))
    p_sbuf = nl.ndarray((tile_m, tile_n), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 6144))
    p_t_sbuf = nl.ndarray((tile_n, tile_m), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 7168))
    pv_sbuf = nl.ndarray((tile_m, tile_d), dtype=nl.float32, buffer=nl.sbuf, address=(0, 8192))
    o_acc = nl.ndarray((tile_m, tile_d), dtype=nl.float32, buffer=nl.sbuf, address=(0, 10240))

    m_run = nl.ndarray((tile_m, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 12288))
    m_cur = nl.ndarray((tile_m, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 12352))
    m_new = nl.ndarray((tile_m, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 12416))
    m_diff = nl.ndarray((tile_m, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 12480))
    alpha = nl.ndarray((tile_m, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 12544))
    l_tile = nl.ndarray((tile_m, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 12608))
    l_run = nl.ndarray((tile_m, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 12672))
    inv_l = nl.ndarray((tile_m, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 12736))
    neg_m = nl.ndarray((tile_m, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 12800))

    # Three PSUM banks: bank 0 for S = Q @ K^T, bank 1 for PV = P @ V, bank 2 for Tensor transpose
    s_psum = nl.ndarray((tile_m, tile_n), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
    pv_psum = nl.ndarray((tile_m, tile_d), dtype=nl.float32, buffer=nl.psum, address=(0, 2048))
    t_psum = nl.ndarray((tile_m, tile_n), dtype=nl.float32, buffer=nl.psum, address=(0, 4096))

    m_tiles = (m_total + tile_m - 1) // tile_m
    n_tiles = (n_total + tile_n - 1) // tile_n

    for mi in nl.affine_range(m_tiles):
        m0 = mi * tile_m
        m_len = min(tile_m, m_total - m0)

        nisa.memset(q_sbuf, value=0.0)
        nisa.dma_copy(q_sbuf[0:m_len, 0:d_head], q_hbm[m0 : m0 + m_len, 0:d_head])
        nisa.nc_transpose(dst=t_psum, data=q_sbuf, engine=nisa.engine.tensor)  # non-bit-exact
        nisa.tensor_copy(dst=q_t_sbuf, src=t_psum, engine=nisa.engine.vector)

        nisa.memset(m_run, value=-1e30)
        nisa.memset(l_run, value=0.0)
        nisa.memset(o_acc, value=0.0)

        for ni in nl.affine_range(n_tiles):
            n0 = ni * tile_n
            n_len = min(tile_n, n_total - n0)

            nisa.memset(k_sbuf, value=0.0)
            nisa.dma_copy(k_sbuf[0:n_len, 0:d_head], k_hbm[n0 : n0 + n_len, 0:d_head])
            nisa.nc_transpose(dst=t_psum, data=k_sbuf, engine=nisa.engine.tensor)  # non-bit-exact
            nisa.tensor_copy(dst=k_t_sbuf, src=t_psum, engine=nisa.engine.vector)

            # S[M, N] = Q_T[D, M]^T @ K_T[D, N]
            nisa.nc_matmul(s_psum, q_t_sbuf, k_t_sbuf, accumulate=False)
            nisa.tensor_copy(s_sbuf, s_psum, engine=nisa.engine.vector)
            nisa.tensor_scalar(s_sbuf, s_sbuf, op0=nl.multiply, operand0=scale)

            # Mask ragged K columns beyond n_len with -1e30 so exp -> 0
            if n_len < tile_n:
                nisa.memset(s_sbuf[0:tile_m, n_len:tile_n], value=-1e30)

            nisa.tensor_reduce(m_cur, op=nl.max, data=s_sbuf, axis=1, keepdims=True)
            nisa.tensor_tensor(m_new, m_run, m_cur, op=nl.maximum)
            nisa.tensor_tensor(m_diff, m_run, m_new, op=nl.subtract)
            nisa.activation(alpha, op=nl.exp, data=m_diff, engine=nisa.engine.scalar)

            nisa.tensor_scalar(dst=neg_m, data=m_new, op0=nl.multiply, operand0=-1.0)
            nisa.activation(dst=s_sbuf, op=nl.exp, data=s_sbuf, bias=neg_m, engine=nisa.engine.scalar)
            if n_len < tile_n:
                nisa.memset(s_sbuf[0:tile_m, n_len:tile_n], value=0.0)

            nisa.tensor_reduce(l_tile, op=nl.add, data=s_sbuf, axis=1, keepdims=True)
            nisa.tensor_tensor(l_run, l_run, alpha, op=nl.multiply)
            nisa.tensor_tensor(l_run, l_run, l_tile, op=nl.add)
            nisa.tensor_copy(m_run, m_new, engine=nisa.engine.vector)

            # Cast P -> BF16, transpose P -> P_T[N, M] via PSUM, matmul with V[N, D]
            nisa.tensor_copy(p_sbuf, s_sbuf, engine=nisa.engine.vector)
            nisa.nc_transpose(dst=t_psum, data=p_sbuf, engine=nisa.engine.tensor)  # non-bit-exact
            nisa.tensor_copy(dst=p_t_sbuf, src=t_psum, engine=nisa.engine.vector)

            nisa.memset(v_sbuf, value=0.0)
            nisa.dma_copy(v_sbuf[0:n_len, 0:d_head], v_hbm[n0 : n0 + n_len, 0:d_head])

            nisa.nc_matmul(pv_psum, p_t_sbuf, v_sbuf, accumulate=False)
            nisa.tensor_copy(pv_sbuf, pv_psum, engine=nisa.engine.vector)

            # o_acc = alpha * o_acc + pv_sbuf
            nisa.tensor_scalar(o_acc, o_acc, op0=nl.multiply, operand0=alpha)
            nisa.tensor_tensor(o_acc, o_acc, pv_sbuf, op=nl.add)

        nisa.reciprocal(inv_l, l_run, engine=nisa.engine.vector)
        nisa.tensor_scalar(o_acc, o_acc, op0=nl.multiply, operand0=inv_l)
        nisa.dma_copy(o_hbm[m0 : m0 + m_len, 0:d_head], o_acc[0:m_len, 0:d_head])
    return o_hbm


# ---------------------------------------------------------------------------
# Unit Tests
# ---------------------------------------------------------------------------

class AnchorKernelsTests(unittest.TestCase):
    def setUp(self):
        self.rng = np.random.default_rng(42)

    def test_bf16_gemm_aligned_and_ragged(self):
        for shape in ((128, 512, 256), (130, 530, 140), (70, 200, 90)):
            m, n, k = shape
            with self.subTest(shape=shape):
                a_np = self.rng.standard_normal((m, k), dtype=np.float32) * 0.5
                b_np = self.rng.standard_normal((k, n), dtype=np.float32) * 0.5
                a_hbm = as_hbm_tensor(a_np, nl.bfloat16)
                b_hbm = as_hbm_tensor(b_np, nl.bfloat16)
                sim = NeuronCoreSim()
                with sim.activate():
                    c_hbm = bf16_gemm_kernel(a_hbm, b_hbm)

                got = to_numpy_fp32(c_hbm)
                ref = round_to_bf16_fp32(a_np).astype(np.float64) @ round_to_bf16_fp32(b_np).astype(np.float64)
                self.assertFalse(np.any(np.isnan(got)))
                max_err = float(np.max(np.abs(got.astype(np.float64) - ref)))
                self.assertLess(max_err, 1e-4)

    def test_rmsnorm_aligned_and_ragged(self):
        for shape in ((128, 512), (130, 530), (70, 200)):
            m, n = shape
            with self.subTest(shape=shape):
                x_np = self.rng.standard_normal((m, n), dtype=np.float32)
                g_np = self.rng.uniform(0.5, 1.5, size=(1, n)).astype(np.float32)
                x_hbm = as_hbm_tensor(x_np, nl.float32)
                g_hbm = as_hbm_tensor(g_np, nl.float32)
                sim = NeuronCoreSim()
                with sim.activate():
                    y_hbm = rmsnorm_kernel(x_hbm, g_hbm, eps=1e-6)

                got = to_numpy_fp32(y_hbm)
                x64 = x_np.astype(np.float64)
                ref = x64 / np.sqrt(np.mean(x64 * x64, axis=1, keepdims=True) + 1e-6) * g_np.astype(np.float64)
                self.assertFalse(np.any(np.isnan(got)))
                max_err = float(np.max(np.abs(got.astype(np.float64) - ref)))
                self.assertLess(max_err, 1e-5)

    def test_online_softmax_aligned_and_ragged(self):
        for shape in ((128, 512), (130, 530), (70, 200)):
            m, n = shape
            with self.subTest(shape=shape):
                x_np = self.rng.standard_normal((m, n), dtype=np.float32) * 3.0
                x_hbm = as_hbm_tensor(x_np, nl.float32)
                sim = NeuronCoreSim()
                with sim.activate():
                    y_hbm = online_softmax_kernel(x_hbm)

                got = to_numpy_fp32(y_hbm)
                x64 = x_np.astype(np.float64)
                x64_shift = x64 - np.max(x64, axis=1, keepdims=True)
                ref = np.exp(x64_shift) / np.sum(np.exp(x64_shift), axis=1, keepdims=True)
                self.assertFalse(np.any(np.isnan(got)))
                max_err = float(np.max(np.abs(got.astype(np.float64) - ref)))
                self.assertLess(max_err, 1e-5)

    def test_fused_online_sdpa_aligned_and_ragged(self):
        for shape in ((128, 256, 64), (130, 140, 64), (70, 90, 64)):
            m, n, d = shape
            with self.subTest(shape=shape):
                q_np = self.rng.standard_normal((m, d), dtype=np.float32) * 0.5
                k_np = self.rng.standard_normal((n, d), dtype=np.float32) * 0.5
                v_np = self.rng.standard_normal((n, d), dtype=np.float32) * 0.5

                q_hbm = as_hbm_tensor(q_np, nl.bfloat16)
                k_hbm = as_hbm_tensor(k_np, nl.bfloat16)
                v_hbm = as_hbm_tensor(v_np, nl.bfloat16)
                sim = NeuronCoreSim()
                with sim.activate():
                    o_hbm = fused_online_sdpa_kernel(q_hbm, k_hbm, v_hbm)

                got = to_numpy_fp32(o_hbm)
                q64 = round_to_bf16_fp32(q_np).astype(np.float64)
                k64 = round_to_bf16_fp32(k_np).astype(np.float64)
                v64 = round_to_bf16_fp32(v_np).astype(np.float64)
                scores = (q64 @ k64.T) / math.sqrt(float(d))
                scores -= np.max(scores, axis=1, keepdims=True)
                probs = np.exp(scores) / np.sum(np.exp(scores), axis=1, keepdims=True)
                ref = probs @ v64
                self.assertFalse(np.any(np.isnan(got)))
                max_err = float(np.max(np.abs(got.astype(np.float64) - ref)))
                # BF16 P rounding tolerance
                self.assertLess(max_err, 5e-3)


class HardwareNegativeControlsTests(unittest.TestCase):
    def test_unseeded_psum_accumulate_caught(self):
        sim = NeuronCoreSim()
        with sim.activate():
            a = nl.ndarray((16, 16), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 0))
            b = nl.ndarray((16, 16), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 256))
            c = nl.ndarray((16, 16), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
            nisa.memset(a, value=1.0)
            nisa.memset(b, value=1.0)
            with self.assertRaisesRegex(TrnHardwareViolation, "EMPTY"):
                nisa.nc_matmul(c, a, b, accumulate=True)

    def test_drained_psum_accumulate_caught(self):
        sim = NeuronCoreSim()
        with sim.activate():
            a = nl.ndarray((16, 16), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 0))
            b = nl.ndarray((16, 16), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 256))
            c_psum = nl.ndarray((16, 16), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
            c_sbuf = nl.ndarray((16, 16), dtype=nl.float32, buffer=nl.sbuf, address=(0, 512))
            nisa.memset(a, value=1.0)
            nisa.memset(b, value=1.0)
            nisa.nc_matmul(c_psum, a, b, accumulate=False)
            nisa.tensor_copy(c_sbuf, c_psum, engine=nisa.engine.vector)
            with self.assertRaisesRegex(TrnHardwareViolation, "DRAINED"):
                nisa.nc_matmul(c_psum, a, b, accumulate=True)

    def test_memset_psum_then_accumulate_caught(self):
        sim = NeuronCoreSim()
        with sim.activate():
            a = nl.ndarray((16, 16), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 0))
            b = nl.ndarray((16, 16), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 256))
            c = nl.ndarray((16, 16), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
            nisa.memset(a, value=1.0)
            nisa.memset(b, value=1.0)
            nisa.memset(c, value=0.0)
            with self.assertRaisesRegex(TrnHardwareViolation, "MEMSET_NON_MATMUL"):
                nisa.nc_matmul(c, a, b, accumulate=True)

    def test_oob_skip_nan_prefill_bug_caught(self):
        """Missing memset(0.0) before oob_mode.skip leaves NaN bytes in SBUF, causing 0 * NaN."""
        sim = NeuronCoreSim()
        with sim.activate():
            a_hbm = as_hbm_tensor(np.ones((8, 8), dtype=np.float32), nl.bfloat16)
            b_hbm = as_hbm_tensor(np.ones((8, 8), dtype=np.float32), nl.bfloat16)
            a_sbuf = nl.ndarray((16, 16), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 0))
            b_sbuf = nl.ndarray((16, 16), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 256))
            c_psum = nl.ndarray((16, 16), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
            # Deliberately omit nisa.memset(a_sbuf, 0.0)!
            nisa.dma_copy(a_sbuf, a_hbm, oob_mode=nisa.oob_mode.skip)
            nisa.memset(b_sbuf, value=0.0)
            nisa.dma_copy(b_sbuf, b_hbm, oob_mode=nisa.oob_mode.skip)
            nisa.nc_matmul(c_psum, a_sbuf, b_sbuf, accumulate=False)
            out = to_numpy_fp32(c_psum)
            self.assertTrue(np.any(np.isnan(out)), "Expected NaN propagation from uninitialized SBUF padding")

    def test_trn1_scalar_tensor_copy_banned(self):
        sim = NeuronCoreSim(nc_arch="nc_v2")
        with sim.activate():
            src = nl.ndarray((16, 16), dtype=nl.float32, buffer=nl.sbuf, address=(0, 0))
            dst = nl.ndarray((16, 16), dtype=nl.float32, buffer=nl.sbuf, address=(0, 256))
            nisa.memset(src, value=1.0)
            with self.assertRaisesRegex(TrnHardwareViolation, "scalar"):
                nisa.tensor_copy(dst, src, engine=nisa.engine.scalar)

    def test_dual_psum_tensor_tensor_banned(self):
        sim = NeuronCoreSim(nc_arch="nc_v2")
        with sim.activate():
            a = nl.ndarray((16, 16), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 0))
            nisa.memset(a, value=1.0)
            p0 = nl.ndarray((16, 16), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
            p1 = nl.ndarray((16, 16), dtype=nl.float32, buffer=nl.psum, address=(0, 2048))
            dst = nl.ndarray((16, 16), dtype=nl.float32, buffer=nl.sbuf, address=(0, 512))
            nisa.nc_matmul(p0, a, a, accumulate=False)
            nisa.nc_matmul(p1, a, a, accumulate=False)
            with self.assertRaisesRegex(TrnHardwareViolation, "two PSUM"):
                nisa.tensor_tensor(dst, p0, p1, op=nl.add)

    def test_gpsimd_psum_banned(self):
        sim = NeuronCoreSim(nc_arch="nc_v2")
        with sim.activate():
            p0 = nl.ndarray((16, 16), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
            with self.assertRaisesRegex(TrnHardwareViolation, "GpSimd"):
                nisa.memset(p0, value=0.0, engine=nisa.engine.gpsimd)

    def test_out_of_bounds_sbuf_and_psum_caught(self):
        sim = NeuronCoreSim(nc_arch="nc_v2")
        with sim.activate():
            with self.assertRaises(TrnHardwareViolation):
                nl.ndarray((129, 16), dtype=nl.float32, buffer=nl.sbuf, address=(0, 0))
            with self.assertRaises(TrnHardwareViolation):
                nl.ndarray((16, 16), dtype=nl.float32, buffer=nl.sbuf, address=(0, 196608 - 32))
            with self.assertRaises(TrnHardwareViolation):
                nl.ndarray((16, 16), dtype=nl.float32, buffer=nl.psum, address=(0, 8 * 2048))
            with self.assertRaises(TrnHardwareViolation):
                nl.ndarray((16, 513), dtype=nl.float32, buffer=nl.psum, address=(0, 0))

    def test_tensor_vs_vector_transpose_nan_inf_corruption(self):
        sim = NeuronCoreSim(nc_arch="nc_v2")
        with sim.activate():
            x = np.arange(16, dtype=np.float32).reshape(4, 4)
            x[0, 1] = np.inf
            x[2, 3] = np.nan
            x_hbm = as_hbm_tensor(x, nl.float32)
            x_sbuf = nl.ndarray((4, 4), dtype=nl.float32, buffer=nl.sbuf, address=(0, 0))
            t_vec = nl.ndarray((4, 4), dtype=nl.float32, buffer=nl.sbuf, address=(0, 256))
            t_ten_p = nl.ndarray((4, 4), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
            t_ten = nl.ndarray((4, 4), dtype=nl.float32, buffer=nl.sbuf, address=(0, 512))
            nisa.dma_copy(x_sbuf, x_hbm)
            nisa.nc_transpose(t_vec, x_sbuf, engine=nisa.engine.vector)
            nisa.nc_transpose(t_ten_p, x_sbuf, engine=nisa.engine.tensor)
            nisa.tensor_copy(t_ten, t_ten_p, engine=nisa.engine.vector)

            vec_out = to_numpy_fp32(t_vec)
            ten_out = to_numpy_fp32(t_ten)
            # Vector transpose is bit-exact: only (1,0) is inf and (3,2) is nan
            self.assertTrue(np.isposinf(vec_out[1, 0]))
            self.assertFalse(np.isnan(vec_out[1, 1]))
            # Tensor transpose multiplies by I, so 0 * Inf = NaN corrupts off-diagonal entries
            # in row 1, and NaN corrupts the entire row 3!
            self.assertTrue(np.all(np.isnan(ten_out[1, 1:])))
            self.assertTrue(np.all(np.isnan(ten_out[3, :])))

    def test_vector_transpose_gt_32_and_stream_shuffle_rules(self):
        sim = NeuronCoreSim(nc_arch="nc_v2")
        with sim.activate():
            big_a = nl.ndarray((64, 64), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 0))
            big_b = nl.ndarray((64, 64), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 512))
            nisa.memset(big_a, value=1.0)
            with self.assertRaisesRegex(TrnHardwareViolation, "<= \\(32, 32\\)"):
                nisa.nc_transpose(big_b, big_a, engine=nisa.engine.vector)

            w_s = nl.ndarray((1, 16), dtype=nl.float32, buffer=nl.sbuf, address=(0, 2048))
            w_b = nl.ndarray((32, 16), dtype=nl.float32, buffer=nl.sbuf, address=(0, 2560))
            nisa.memset(w_s, value=3.5)
            with self.assertRaisesRegex(TrnHardwareViolation, "len\\(shuffle_mask\\) == 32"):
                nisa.nc_stream_shuffle(w_b, w_s, shuffle_mask=[0] * 16)
            nisa.nc_stream_shuffle(w_b, w_s, shuffle_mask=[0] * 32)
            np.testing.assert_allclose(to_numpy_fp32(w_b), np.full((32, 16), 3.5, dtype=np.float32))

    def test_activation_lut_domain_check(self):
        sim = NeuronCoreSim(nc_arch="nc_v2", enforce_lut_domains=True)
        with sim.activate():
            x_hbm = as_hbm_tensor(np.array([[1e-12, 1.0]], dtype=np.float32), nl.float32)
            x_sbuf = nl.ndarray((1, 2), dtype=nl.float32, buffer=nl.sbuf, address=(0, 0))
            y_sbuf = nl.ndarray((1, 2), dtype=nl.float32, buffer=nl.sbuf, address=(0, 64))
            nisa.dma_copy(x_sbuf, x_hbm)
            with self.assertRaisesRegex(TrnHardwareViolation, "LUT domain"):
                nisa.activation(y_sbuf, op=nl.reciprocal, data=x_sbuf, engine=nisa.engine.scalar)
            # Vector reciprocal handles full FP32 range cleanly
            nisa.reciprocal(y_sbuf, x_sbuf, engine=nisa.engine.vector)
            np.testing.assert_allclose(to_numpy_fp32(y_sbuf), np.array([[1e12, 1.0]], dtype=np.float32), rtol=1e-6)


class BackendValidatorAndInspectorTests(unittest.TestCase):
    VALID_SOURCE = """
import nki
import nki.language as nl
import nki.isa as nisa

@nki.jit
def sample_gemm(a_hbm, b_hbm):
    c_hbm = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.shared_hbm)
    a_t = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 0))
    b_t = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 512))
    c_p = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum, address=(0, 2048))
    c_s = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf, address=(0, 2048))
    nisa.dma_copy(a_t, a_hbm)
    nisa.dma_copy(b_t, b_hbm)
    nisa.nc_matmul(c_p, a_t, b_t, accumulate=False)
    nisa.tensor_copy(c_s, c_p, engine=nisa.vector_engine)
    nisa.dma_copy(c_hbm, c_s)
    return c_hbm
"""

    def test_trn1_profile_metadata(self):
        p = profiles.profile("trn1@v0")
        self.assertEqual(p["backend"], "neuron-nki")
        self.assertEqual(p["nc_arch"], "nc_v2")
        self.assertEqual(p["sbuf_partitions"], 128)
        self.assertEqual(p["sbuf_partition_bytes"], 196608)
        self.assertEqual(p["sbuf_bytes"], 25165824)
        self.assertEqual(p["psum_banks"], 8)
        self.assertEqual(p["psum_bank_fp32_elems"], 512)
        self.assertEqual(p["psum_bytes"], 2097152)
        self.assertEqual(p["cc_flags"], ["--auto-cast=none", "--target=trn1", "--lnc=1"])
        self.assertEqual(profiles.backend_for_profile("trn1@v0"), "neuron-nki")
        self.assertEqual(profiles.backend_for_profile("a100@v0"), "nvptx")
        self.assertIn("trn1@v0", profiles.ALL_PROFILE_IDS)
        self.assertIn("trn1@v0", profiles.NEURON_PROFILE_IDS)
        self.assertEqual(
            profiles.profile_for_target({"profile": "trn1-core-int/v1", "architecture": "nc_v2"}),
            "trn1@v0",
        )

    def test_validate_nki_source_accepts_valid(self):
        meta = neuron_nki.validate_nki_source(self.VALID_SOURCE, nc_arch="nc_v2")
        self.assertEqual(meta["kernel_name"], "sample_gemm")
        self.assertEqual(len(meta["sbuf_allocations"]), 3)
        self.assertEqual(meta["psum_banks_used"], [1])
        self.assertIn("nc_matmul", meta["nisa_ops"])
        self.assertEqual(len(meta["sha256"]), 64)

    def test_validate_rejects_deprecated_neuronxcc_nki(self):
        bad = "import neuronxcc.nki as nki\n@nki.jit\ndef k():\n    pass\n"
        with self.assertRaisesRegex(neuron_nki.NkiValidationError, "deprecated"):
            neuron_nki.validate_nki_source(bad)

    def test_validate_rejects_missing_address(self):
        bad = """
import nki
import nki.language as nl
@nki.jit
def k():
    x = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf)
"""
        with self.assertRaisesRegex(neuron_nki.NkiValidationError, "address"):
            neuron_nki.validate_nki_source(bad)

    def test_validate_rejects_sbuf_and_psum_oob(self):
        bad_sbuf = """
import nki
import nki.language as nl
@nki.jit
def k():
    x = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(1, 0))
"""
        with self.assertRaisesRegex(neuron_nki.NkiValidationError, "exceeds 128"):
            neuron_nki.validate_nki_source(bad_sbuf)

        bad_psum = """
import nki
import nki.language as nl
@nki.jit
def k():
    x = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum, address=(0, 8 * 2048))
"""
        with self.assertRaisesRegex(neuron_nki.NkiValidationError, "bank_id"):
            neuron_nki.validate_nki_source(bad_psum)

    def test_validate_rejects_scalar_tensor_copy_and_tensor_transpose(self):
        bad_copy = """
import nki
import nki.language as nl
import nki.isa as nisa
@nki.jit
def k():
    a = nl.ndarray((16, 16), dtype=nl.float32, buffer=nl.sbuf, address=(0, 0))
    b = nl.ndarray((16, 16), dtype=nl.float32, buffer=nl.sbuf, address=(0, 256))
    nisa.tensor_copy(b, a, engine=nisa.engine.scalar)
"""
        with self.assertRaisesRegex(neuron_nki.NkiValidationError, "scalar"):
            neuron_nki.validate_nki_source(bad_copy, nc_arch="nc_v2")

        bad_transpose = """
import nki
import nki.language as nl
import nki.isa as nisa
@nki.jit
def k():
    a = nl.ndarray((16, 16), dtype=nl.float32, buffer=nl.sbuf, address=(0, 0))
    b = nl.ndarray((16, 16), dtype=nl.float32, buffer=nl.sbuf, address=(0, 256))
    nisa.nc_transpose(b, a, engine=nisa.engine.tensor)
"""
        with self.assertRaisesRegex(neuron_nki.NkiValidationError, "bit-exact"):
            neuron_nki.validate_nki_source(bad_transpose, nc_arch="nc_v2")

        bad_scalar_alias = """
import nki
import nki.language as nl
import nki.isa as nisa
@nki.jit
def k():
    a = nl.ndarray((16, 16), dtype=nl.float32, buffer=nl.sbuf, address=(0, 0))
    b = nl.ndarray((16, 16), dtype=nl.float32, buffer=nl.sbuf, address=(0, 256))
    nisa.tensor_copy(b, a, engine=nisa.scalar_engine)
"""
        with self.assertRaisesRegex(neuron_nki.NkiValidationError, "scalar"):
            neuron_nki.validate_nki_source(bad_scalar_alias, nc_arch="nc_v2")

    def test_validate_rejects_eval_exec_import(self):
        bad = """
import nki
@nki.jit
def k():
    eval("1+1")
"""
        with self.assertRaisesRegex(neuron_nki.NkiValidationError, "forbidden"):
            neuron_nki.validate_nki_source(bad)

    def test_validate_rejects_adversarial_bypasses(self):
        # 1. Fully-qualified nki.language.ndarray without address=
        bad_fq_ndarray = """
import nki
@nki.jit
def k():
    x = nki.language.ndarray((16, 16), nki.language.float32, buffer=nki.language.sbuf)
"""
        with self.assertRaisesRegex(neuron_nki.NkiValidationError, "address"):
            neuron_nki.validate_nki_source(bad_fq_ndarray)

        # 2. Fully-qualified nki.isa.tensor_copy(..., engine=nki.isa.engine.scalar)
        bad_fq_copy = """
import nki
import nki.language as nl
@nki.jit
def k():
    a = nl.ndarray((16, 16), dtype=nl.float32, buffer=nl.sbuf, address=(0, 0))
    b = nl.ndarray((16, 16), dtype=nl.float32, buffer=nl.sbuf, address=(0, 256))
    nki.isa.tensor_copy(b, a, engine=nki.isa.engine.scalar)
"""
        with self.assertRaisesRegex(neuron_nki.NkiValidationError, "scalar"):
            neuron_nki.validate_nki_source(bad_fq_copy, nc_arch="nc_v2")

        # 3. Omitted buffer defaults to nl.sbuf -> requires explicit address=
        bad_omitted_buf = """
import nki
import nki.language as nl
@nki.jit
def k():
    x = nl.ndarray((16, 16), nl.float32)
"""
        with self.assertRaisesRegex(neuron_nki.NkiValidationError, "address"):
            neuron_nki.validate_nki_source(bad_omitted_buf)

        # 4. Positional buffer nl.sbuf without address= and dynamic buffer
        bad_pos_buf = """
import nki
import nki.language as nl
@nki.jit
def k():
    x = nl.ndarray((16, 16), nl.float32, nl.sbuf)
"""
        with self.assertRaisesRegex(neuron_nki.NkiValidationError, "address"):
            neuron_nki.validate_nki_source(bad_pos_buf)

        bad_dyn_buf = """
import nki
import nki.language as nl
@nki.jit
def k(buf):
    x = nl.ndarray((16, 16), nl.float32, buffer=buf, address=(0, 0))
"""
        with self.assertRaisesRegex(neuron_nki.NkiValidationError, "buffer must be a literal"):
            neuron_nki.validate_nki_source(bad_dyn_buf)

        # 5. **kwargs and *args unpacking forbidden
        bad_kwargs = """
import nki
import nki.language as nl
@nki.jit
def k(kw):
    x = nl.ndarray((16, 16), nl.float32, **kw)
"""
        with self.assertRaisesRegex(neuron_nki.NkiValidationError, r"\*\*kwargs"):
            neuron_nki.validate_nki_source(bad_kwargs)

        bad_starargs = """
import nki
import nki.language as nl
@nki.jit
def k(args):
    x = nl.ndarray(*args)
"""
        with self.assertRaisesRegex(neuron_nki.NkiValidationError, r"\*args"):
            neuron_nki.validate_nki_source(bad_starargs)

        # 6. Omitted / aliased / positional engine on tensor_copy and nc_transpose
        for bad_eng in (
            "nisa.tensor_copy(b, a)",
            "nisa.tensor_copy(b, a, engine=eng)",
            "nisa.tensor_copy(b, a, nisa.engine.vector)",
            "nisa.nc_transpose(b, a)",
            "nisa.nc_transpose(b, a, engine=eng)",
        ):
            src = f"""
import nki
import nki.language as nl
import nki.isa as nisa
@nki.jit
def k(eng):
    a = nl.ndarray((16, 16), dtype=nl.float32, buffer=nl.sbuf, address=(0, 0))
    b = nl.ndarray((16, 16), dtype=nl.float32, buffer=nl.sbuf, address=(0, 256))
    {bad_eng}
"""
            with self.subTest(bad_eng=bad_eng), self.assertRaises(neuron_nki.NkiValidationError):
                neuron_nki.validate_nki_source(src, nc_arch="nc_v2")

    def test_inspect_neff_spills(self):
        ok = neuron_nki.inspect_neff_spills({"spill_save_bytes": 0, "spill_reload_bytes": 0})
        self.assertTrue(ok["zero_spill"])
        with self.assertRaises(neuron_nki.NkiSpillError):
            neuron_nki.inspect_neff_spills({"spill_save_bytes": 4096, "spill_reload_bytes": 0})
        with self.assertRaises(neuron_nki.NkiSpillError):
            neuron_nki.inspect_neff_spills({"spills": {"save_bytes": 0, "reload_bytes": 1024}})
        # Float 0.5 must be rejected (never truncated to 0!)
        with self.assertRaisesRegex(ValueError, "non-negative integer"):
            neuron_nki.inspect_neff_spills({"spill_save_bytes": 0.5, "spill_reload_bytes": 0})
        with self.assertRaisesRegex(ValueError, "non-negative integer"):
            neuron_nki.inspect_neff_spills({"spill_save_bytes": 0, "spill_reload_bytes": -1})
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "metrics.json"
            p.write_text(json.dumps({"compiler_metrics": {"spill_save_bytes": 0, "spill_reload_bytes": 0}}))
            res = neuron_nki.inspect_neff_spills(p)
            self.assertTrue(res["zero_spill"])

    def test_compile_nki_source_compile_only_host(self):
        with mock.patch("shutil.which", return_value=None):
            res = neuron_nki.compile_nki_source(self.VALID_SOURCE, profile="trn1@v0")
        self.assertEqual(res["status"], "compile_only_host")
        self.assertEqual(res["neuron_cc_flags"], "--auto-cast=none --target=trn1 --lnc=1")
        self.assertEqual(res["nc_arch"], "nc_v2")
        self.assertEqual(len(res["source_sha256"]), 64)


if __name__ == "__main__":
    unittest.main()
