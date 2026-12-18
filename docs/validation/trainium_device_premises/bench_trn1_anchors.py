#!/usr/bin/env python3
"""Trainium (trn1) Anchor Kernel Numerical & Latency/TFLOPS Benchmark.

Benchmarks the 4 NKI Beta 2 anchor kernels against FP64 NumPy / PyTorch references:
1. BF16 GEMM (8-bank PSUM rotation + 2-stage SBUF double buffering)
2. RMSNorm
3. Online Softmax
4. Fused Online SDPA (FlashAttention)

Supports ``--sim`` for local dry-run verification against ``test/trainium/nki_isa_sim.py``
and default live ``trn1`` benchmarking against real ``nki`` + ``torch_xla``.
"""
from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
import sys
import time
from typing import Any
import numpy as np

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "test" / "trainium"))


def _neuron_device():
    import torch  # type: ignore[import-not-found]
    try:
        import torch_neuronx  # type: ignore[import-not-found]  # noqa: F401
    except Exception:
        pass
    try:
        dev = torch.device("neuron")
        torch.empty(1, device=dev)
        return dev
    except Exception:
        return torch.device("xla")


def _make_anchor_kernels(nki, nl, nisa):
    """Factory-bind all 4 NKI Beta 2 anchor kernels to the active (nki, nl, nisa) backend."""

    @nki.jit
    def bf16_gemm_kernel(a_hbm, b_hbm):
        m_total, k_total = a_hbm.shape
        k_total2, n_total = b_hbm.shape
        assert k_total == k_total2
        c_hbm = nl.ndarray((m_total, n_total), dtype=nl.float32, buffer=nl.shared_hbm)
        tile_m, tile_k, tile_n = 128, 128, 512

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
                c_psum = psum_banks[tile_idx % 7]
                tile_idx += 1
                for ki in nl.affine_range(k_tiles):
                    k0 = ki * tile_k
                    k_cur = min(tile_k, k_total - k0)
                    stage = ki % 2
                    a_raw, a_t, b_tile = a_raw_stages[stage], a_t_stages[stage], b_stages[stage]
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
                    nisa.nc_transpose(dst=t_psum, data=a_raw, engine=nisa.engine.tensor)  # non-bit-exact
                    nisa.tensor_copy(dst=a_t, src=t_psum, engine=nisa.engine.vector)
                    nisa.nc_matmul(c_psum, a_t, b_tile, accumulate=(ki > 0))
                nisa.tensor_copy(c_sbuf, c_psum, engine=nisa.engine.vector)
                nisa.dma_copy(c_hbm[m0 : m0 + m_cur, n0 : n0 + n_cur], c_sbuf[0:m_cur, 0:n_cur])
        return c_hbm

    @nki.jit
    def rmsnorm_kernel(x_hbm, gamma_hbm, eps=1e-6):
        m_total, n_total = x_hbm.shape
        y_hbm = nl.ndarray((m_total, n_total), dtype=nl.float32, buffer=nl.shared_hbm)
        tile_m, tile_n = 128, 512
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
            nisa.tensor_scalar(
                rms_sbuf, tot_sum,
                op0=nl.multiply, operand0=(1.0 / float(n_total)),
                op1=nl.add, operand1=float(eps),
            )
            nisa.activation(rms_sbuf, op=nl.sqrt, data=rms_sbuf, engine=nisa.engine.scalar)
            nisa.reciprocal(inv_rms, rms_sbuf)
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
                nisa.tensor_tensor(y_sbuf[0:m_cur, 0:n_cur], y_sbuf[0:m_cur, 0:n_cur], g_bcast[0:m_cur, 0:n_cur], op=nl.multiply)
                nisa.dma_copy(y_hbm[m0 : m0 + m_cur, n0 : n0 + n_cur], y_sbuf[0:m_cur, 0:n_cur])
        return y_hbm

    @nki.jit
    def online_softmax_kernel(x_hbm):
        m_total, n_total = x_hbm.shape
        y_hbm = nl.ndarray((m_total, n_total), dtype=nl.float32, buffer=nl.shared_hbm)
        tile_m, tile_n = 128, 128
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
                nisa.tensor_tensor(m_diff, m_run, m_new, op=nl.subtract)
                nisa.activation(alpha, op=nl.exp, data=m_diff, engine=nisa.engine.scalar)
                nisa.tensor_scalar(dst=neg_m, data=m_new, op0=nl.multiply, operand0=-1.0)
                nisa.activation(dst=exp_sbuf, op=nl.exp, data=x_sbuf, bias=neg_m, engine=nisa.engine.scalar)
                nisa.tensor_reduce(l_tile[0:m_len, 0:1], op=nl.add, data=exp_sbuf[0:m_len, 0:n_len], axis=1, keepdims=True)
                nisa.tensor_tensor(l_run, l_run, alpha, op=nl.multiply)
                nisa.tensor_tensor(l_run[0:m_len, 0:1], l_run[0:m_len, 0:1], l_tile[0:m_len, 0:1], op=nl.add)
                nisa.tensor_copy(m_run, m_new, engine=nisa.engine.vector)
            nisa.reciprocal(inv_l, l_run)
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

    @nki.jit
    def fused_online_sdpa_kernel(q_hbm, k_hbm, v_hbm):
        m_total, d_head = q_hbm.shape
        n_total, d_head2 = k_hbm.shape
        assert d_head == d_head2 and d_head <= 128
        o_hbm = nl.ndarray((m_total, d_head), dtype=nl.float32, buffer=nl.shared_hbm)
        scale = 1.0 / math.sqrt(float(d_head))
        tile_m, tile_n, tile_d = 128, 128, 128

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
                nisa.nc_matmul(s_psum, q_t_sbuf, k_t_sbuf, accumulate=False)
                nisa.tensor_copy(s_sbuf, s_psum, engine=nisa.engine.vector)
                nisa.tensor_scalar(s_sbuf, s_sbuf, op0=nl.multiply, operand0=scale)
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
                nisa.tensor_copy(p_sbuf, s_sbuf, engine=nisa.engine.vector)
                nisa.nc_transpose(dst=t_psum, data=p_sbuf, engine=nisa.engine.tensor)  # non-bit-exact
                nisa.tensor_copy(dst=p_t_sbuf, src=t_psum, engine=nisa.engine.vector)
                nisa.memset(v_sbuf, value=0.0)
                nisa.dma_copy(v_sbuf[0:n_len, 0:d_head], v_hbm[n0 : n0 + n_len, 0:d_head])
                nisa.nc_matmul(pv_psum, p_t_sbuf, v_sbuf, accumulate=False)
                nisa.tensor_copy(pv_sbuf, pv_psum, engine=nisa.engine.vector)
                nisa.tensor_scalar(o_acc, o_acc, op0=nl.multiply, operand0=alpha)
                nisa.tensor_tensor(o_acc, o_acc, pv_sbuf, op=nl.add)
            nisa.reciprocal(inv_l, l_run)
            nisa.tensor_scalar(o_acc, o_acc, op0=nl.multiply, operand0=inv_l)
            nisa.dma_copy(o_hbm[m0 : m0 + m_len, 0:d_head], o_acc[0:m_len, 0:d_head])
        return o_hbm

    return bf16_gemm_kernel, rmsnorm_kernel, online_softmax_kernel, fused_online_sdpa_kernel


def run_benchmark(use_sim: bool = False, iters: int = 3) -> dict[str, Any]:
    if use_sim:
        import nki_isa_sim as sim_mod
        nki, nl, nisa = sim_mod.nki, sim_mod.nl, sim_mod.nisa
    else:
        import nki  # type: ignore[import-not-found]
        import nki.language as nl  # type: ignore[import-not-found]
        import nki.isa as nisa  # type: ignore[import-not-found]
        sim_mod = None

    bf16_gemm_kernel, rmsnorm_kernel, online_softmax_kernel, fused_online_sdpa_kernel = (
        _make_anchor_kernels(nki, nl, nisa)
    )

    rng = np.random.default_rng(2026)
    benchmarks: dict[str, dict[str, Any]] = {}
    dev = None if use_sim else _neuron_device()

    def _wrap(arr: np.ndarray, dtype):
        if use_sim:
            return sim_mod.as_hbm_tensor(arr, dtype)
        import torch  # type: ignore[import-not-found]
        t_dt = torch.bfloat16 if dtype == nl.bfloat16 else torch.float32
        return torch.tensor(arr, dtype=t_dt, device=dev)

    def _to_np(t) -> np.ndarray:
        if use_sim:
            return sim_mod.to_numpy_fp32(t)
        return t.cpu().float().numpy()

    def _bf16_round(arr: np.ndarray) -> np.ndarray:
        if use_sim:
            return sim_mod.round_to_bf16_fp32(arr)
        import torch  # type: ignore[import-not-found]
        return torch.tensor(arr, dtype=torch.bfloat16).float().numpy()

    # 1. BF16 GEMM (128 x 512 x 256 in sim; larger on live trn1)
    m, n, k = (128, 512, 256) if use_sim else (1024, 1024, 1024)
    a_np = rng.standard_normal((m, k), dtype=np.float32) * 0.5
    b_np = rng.standard_normal((k, n), dtype=np.float32) * 0.5
    a_hbm, b_hbm = _wrap(a_np, nl.bfloat16), _wrap(b_np, nl.bfloat16)
    c_hbm = None
    t0 = time.perf_counter()
    for _ in range(iters):
        c_hbm = bf16_gemm_kernel(a_hbm, b_hbm)
    dt_gemm = (time.perf_counter() - t0) / iters
    got_gemm = _to_np(c_hbm)
    ref_gemm = _bf16_round(a_np).astype(np.float64) @ _bf16_round(b_np).astype(np.float64)
    err_gemm = float(np.max(np.abs(got_gemm.astype(np.float64) - ref_gemm)))
    flops_gemm = 2.0 * m * n * k
    benchmarks["bf16_gemm"] = {
        "passed": bool((not np.any(np.isnan(got_gemm))) and err_gemm < 1e-3),
        "shape": [m, n, k],
        "max_abs_err": err_gemm,
        "latency_ms": dt_gemm * 1e3,
        "tflops": (flops_gemm / dt_gemm) / 1e12,
    }

    # 2. RMSNorm
    rm, rn = (128, 512) if use_sim else (1024, 1024)
    x_np = rng.standard_normal((rm, rn), dtype=np.float32)
    g_np = rng.uniform(0.5, 1.5, size=(1, rn)).astype(np.float32)
    x_hbm, g_hbm = _wrap(x_np, nl.float32), _wrap(g_np, nl.float32)
    y_hbm = None
    t0 = time.perf_counter()
    for _ in range(iters):
        y_hbm = rmsnorm_kernel(x_hbm, g_hbm, eps=1e-6)
    dt_rms = (time.perf_counter() - t0) / iters
    got_rms = _to_np(y_hbm)
    x64 = x_np.astype(np.float64)
    ref_rms = x64 / np.sqrt(np.mean(x64 * x64, axis=1, keepdims=True) + 1e-6) * g_np.astype(np.float64)
    err_rms = float(np.max(np.abs(got_rms.astype(np.float64) - ref_rms)))
    benchmarks["rmsnorm"] = {
        "passed": bool((not np.any(np.isnan(got_rms))) and err_rms < 1e-5),
        "shape": [rm, rn],
        "max_abs_err": err_rms,
        "latency_ms": dt_rms * 1e3,
    }

    # 3. Online Softmax
    sm, sn = (128, 512) if use_sim else (1024, 1024)
    sx_np = rng.standard_normal((sm, sn), dtype=np.float32) * 2.0
    sx_hbm = _wrap(sx_np, nl.float32)
    sy_hbm = None
    t0 = time.perf_counter()
    for _ in range(iters):
        sy_hbm = online_softmax_kernel(sx_hbm)
    dt_sm = (time.perf_counter() - t0) / iters
    got_sm = _to_np(sy_hbm)
    sx64 = sx_np.astype(np.float64)
    sx64 -= np.max(sx64, axis=1, keepdims=True)
    ref_sm = np.exp(sx64) / np.sum(np.exp(sx64), axis=1, keepdims=True)
    err_sm = float(np.max(np.abs(got_sm.astype(np.float64) - ref_sm)))
    benchmarks["online_softmax"] = {
        "passed": bool((not np.any(np.isnan(got_sm))) and err_sm < 1e-5),
        "shape": [sm, sn],
        "max_abs_err": err_sm,
        "latency_ms": dt_sm * 1e3,
    }

    # 4. Fused Online SDPA (FlashAttention)
    am, an, ad = (128, 256, 64) if use_sim else (512, 512, 64)
    q_np = rng.standard_normal((am, ad), dtype=np.float32) * 0.5
    k_np = rng.standard_normal((an, ad), dtype=np.float32) * 0.5
    v_np = rng.standard_normal((an, ad), dtype=np.float32) * 0.5
    q_hbm = _wrap(q_np, nl.bfloat16)
    k_hbm = _wrap(k_np, nl.bfloat16)
    v_hbm = _wrap(v_np, nl.bfloat16)
    o_hbm = None
    t0 = time.perf_counter()
    for _ in range(iters):
        o_hbm = fused_online_sdpa_kernel(q_hbm, k_hbm, v_hbm)
    dt_sdpa = (time.perf_counter() - t0) / iters
    got_sdpa = _to_np(o_hbm)
    q64 = _bf16_round(q_np).astype(np.float64)
    k64 = _bf16_round(k_np).astype(np.float64)
    v64 = _bf16_round(v_np).astype(np.float64)
    scores = (q64 @ k64.T) / math.sqrt(float(ad))
    scores -= np.max(scores, axis=1, keepdims=True)
    probs = np.exp(scores) / np.sum(np.exp(scores), axis=1, keepdims=True)
    ref_sdpa = probs @ v64
    err_sdpa = float(np.max(np.abs(got_sdpa.astype(np.float64) - ref_sdpa)))
    flops_sdpa = 4.0 * am * an * ad
    benchmarks["fused_online_sdpa"] = {
        "passed": bool((not np.any(np.isnan(got_sdpa))) and err_sdpa < 5e-3),
        "shape": [am, an, ad],
        "max_abs_err": err_sdpa,
        "latency_ms": dt_sdpa * 1e3,
        "tflops": (flops_sdpa / dt_sdpa) / 1e12,
    }

    all_passed = all(b["passed"] for b in benchmarks.values())
    return {
        "benchmark": "bench_trn1_anchors",
        "mode": "sim" if use_sim else "trn1_live",
        "all_passed": all_passed,
        "benchmarks": benchmarks,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Trainium anchor kernel numerical & performance benchmark")
    parser.add_argument("--sim", action="store_true", help="Run against local NKI ISA simulator")
    parser.add_argument("--iters", type=int, default=2, help="Timed iterations per kernel")
    parser.add_argument("--out", type=Path, default=None, help="Optional JSON output path")
    args = parser.parse_args()

    result = run_benchmark(use_sim=args.sim, iters=args.iters)
    text = json.dumps(result, indent=2)
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(text + "\n", encoding="utf-8")
    print(text)
    return 0 if result["all_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
