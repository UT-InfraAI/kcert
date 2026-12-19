#!/usr/bin/env python3
"""NKIBench-aligned Trainium (trn1) roofline benchmark suite.

Supports both ``--sim`` (physical NKI ISA simulator on compact shapes) and default
live ``trn1`` execution on ``torch.device("neuron")`` (with ``torch_xla`` fallback),
measuring device-only latency (synchronizing once after the timed loop), TFLOPS / GB/s,
percentage of single-NeuronCore NCv2 theoretical peak (91.75 TFLOPS nominal @ 2.8 GHz /
105.0 TFLOPS datasheet BF16, 410 GB/s HBM2e), speedup vs PyTorch NeuronX eager, and
numerical error against FP64/PyTorch references.
"""

from __future__ import annotations

import argparse
import json
import os
import pathlib
import sys
import time
from typing import Any

# Prevent torch_neuronx trace cache collisions across distinct kernel closures.
os.environ.setdefault("NKI_ENABLE_TRACE_CACHE", "0")

import numpy as np

REPO_ROOT = pathlib.Path(__file__).resolve().parents[3]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

NCV2_PEAK_BF16_TFLOPS_NOMINAL = 91.75
NCV2_PEAK_BF16_TFLOPS_MAX = 105.0
NCV2_PEAK_HBM_GBPS = 410.0


def _neuron_device():
    import torch  # type: ignore[import-not-found]
    try:
        import torch_neuronx  # noqa: F401  # type: ignore[import-not-found]
        return torch.device("neuron")
    except Exception:
        return torch.device("xla")


def _load_backend(use_sim: bool):
    if use_sim:
        import importlib.util
        sim_path = REPO_ROOT / "test" / "trainium" / "nki_isa_sim.py"
        spec = importlib.util.spec_from_file_location("kcert_nki_isa_sim", str(sim_path))
        sim_mod = importlib.util.module_from_spec(spec)
        sys.modules["kcert_nki_isa_sim"] = sim_mod
        assert spec and spec.loader
        spec.loader.exec_module(sim_mod)
        if not hasattr(sim_mod.nl, "static_range"):
            sim_mod.nl.static_range = range
        return sim_mod.nki, sim_mod.nl, sim_mod.nisa, sim_mod
    import nki  # type: ignore[import-not-found]
    import nki.isa as nisa  # type: ignore[import-not-found]
    import nki.language as nl  # type: ignore[import-not-found]
    return nki, nl, nisa, None


def _bench_device(fn, *args, warmup: int = 10, iters: int = 60):
    for _ in range(warmup):
        y = fn(*args)
    _ = y.cpu()
    t0 = time.perf_counter()
    for _ in range(iters):
        y = fn(*args)
    out = y.cpu()
    ms = (time.perf_counter() - t0) * 1000.0 / iters
    return out, ms


def _alloc(nl, shape, dtype, buf, byte_off: int, use_sim: bool):
    if use_sim:
        return nl.ndarray(shape, dtype=dtype, buffer=buf, address=(0, byte_off))
    return nl.ndarray(shape, dtype=dtype, buffer=buf)


def _make_roofline_gemm(nki, nl, nisa, M: int, N: int, K: int, *, use_sim: bool):
    mb_cnt = 2 if use_sim else 4
    nb_cnt = 2
    m_groups = M // (mb_cnt * 128)
    n_groups = N // (nb_cnt * 512)
    k_tiles = K // 128

    def kernel(a_t_hbm, b_hbm):
        c_hbm = nl.ndarray((M, N), dtype=nl.bfloat16, buffer=nl.shared_hbm)
        for mg in nl.affine_range(m_groups):
            for ng in nl.affine_range(n_groups):
                accs = [
                    [_alloc(nl, (128, 512), nl.float32, nl.psum, (mb * nb_cnt + nb) * 2048, use_sim) for nb in range(nb_cnt)]
                    for mb in range(mb_cnt)
                ]
                for ki in nl.affine_range(k_tiles):
                    k0 = ki * 128
                    a_blk = _alloc(nl, (128, mb_cnt * 128), nl.bfloat16, nl.sbuf, 0, use_sim)
                    b_blk = _alloc(nl, (128, nb_cnt * 512), nl.bfloat16, nl.sbuf, 2048, use_sim)
                    nisa.dma_copy(dst=a_blk, src=a_t_hbm[k0 : k0 + 128, mg * (mb_cnt * 128) : (mg + 1) * (mb_cnt * 128)])
                    nisa.dma_copy(dst=b_blk, src=b_hbm[k0 : k0 + 128, ng * (nb_cnt * 512) : (ng + 1) * (nb_cnt * 512)])
                    for mb in nl.static_range(mb_cnt):
                        for nb in nl.static_range(nb_cnt):
                            if ki == 0:
                                nisa.nc_matmul(
                                    dst=accs[mb][nb],
                                    stationary=a_blk[0:128, mb * 128 : (mb + 1) * 128],
                                    moving=b_blk[0:128, nb * 512 : (nb + 1) * 512],
                                    accumulate=False,
                                )
                            else:
                                nisa.nc_matmul(
                                    dst=accs[mb][nb],
                                    stationary=a_blk[0:128, mb * 128 : (mb + 1) * 128],
                                    moving=b_blk[0:128, nb * 512 : (nb + 1) * 512],
                                    accumulate=True,
                                )
                for mb in nl.static_range(mb_cnt):
                    out_row = _alloc(nl, (128, nb_cnt * 512), nl.bfloat16, nl.sbuf, 8192, use_sim)
                    for nb in nl.static_range(nb_cnt):
                        nisa.tensor_copy(dst=out_row[0:128, nb * 512 : (nb + 1) * 512], src=accs[mb][nb])
                    nisa.dma_copy(
                        dst=c_hbm[(mg * mb_cnt + mb) * 128 : (mg * mb_cnt + mb + 1) * 128, ng * (nb_cnt * 512) : (ng + 1) * (nb_cnt * 512)],
                        src=out_row,
                    )
        return c_hbm

    kernel.__name__ = f"roofline_gemm_{M}x{N}x{K}"
    return nki.jit(kernel)


def _make_roofline_rmsnorm(nki, nl, nisa, R: int, D: int, *, use_sim: bool):
    r_tiles = R // 128
    inv_d = 1.0 / float(D)
    s_bf = D * 2

    def kernel(x_hbm, w_hbm):
        y_hbm = nl.ndarray((R, D), dtype=nl.bfloat16, buffer=nl.shared_hbm)
        w_s = _alloc(nl, (1, D), nl.bfloat16, nl.sbuf, 0, use_sim)
        w_b = _alloc(nl, (128, D), nl.bfloat16, nl.sbuf, s_bf, use_sim)
        nisa.dma_copy(dst=w_s, src=w_hbm)
        for q in nl.static_range(4):
            nisa.nc_stream_shuffle(dst=w_b[q * 32 : (q + 1) * 32, 0:D], src=w_s, shuffle_mask=[0] * 32)
        for ri in nl.affine_range(r_tiles):
            x_bf = _alloc(nl, (128, D), nl.bfloat16, nl.sbuf, 2 * s_bf, use_sim)
            sq_bf = _alloc(nl, (128, D), nl.bfloat16, nl.sbuf, 3 * s_bf, use_sim)
            s = _alloc(nl, (128, 1), nl.float32, nl.sbuf, 4 * s_bf, use_sim)
            inv = _alloc(nl, (128, 1), nl.float32, nl.sbuf, 4 * s_bf + 64, use_sim)
            y_bf = _alloc(nl, (128, D), nl.bfloat16, nl.sbuf, 4 * s_bf + 128, use_sim)
            nisa.dma_copy(dst=x_bf, src=x_hbm[ri * 128 : (ri + 1) * 128, 0:D])
            nisa.activation_reduce(dst=sq_bf, op=nl.square, data=x_bf, reduce_op=nl.add, reduce_res=s)
            nisa.tensor_scalar(dst=s, data=s, op0=nl.multiply, operand0=inv_d, op1=nl.add, operand1=1e-6)
            nisa.activation(dst=inv, op=nl.rsqrt, data=s, engine=nisa.engine.scalar)
            nisa.tensor_scalar(dst=y_bf, data=x_bf, op0=nl.multiply, operand0=inv)
            nisa.tensor_tensor(dst=y_bf, data1=y_bf, data2=w_b, op=nl.multiply)
            nisa.dma_copy(dst=y_hbm[ri * 128 : (ri + 1) * 128, 0:D], src=y_bf)
        return y_hbm

    kernel.__name__ = f"roofline_rmsnorm_{R}x{D}"
    return nki.jit(kernel)


def _make_roofline_sdpa_512(nki, nl, nisa, S: int, D: int = 128, *, use_sim: bool = False):
    q_tiles = S // 128
    kv_blocks = S // 512

    def kernel(q_hbm, k_t_hbm, v_hbm):
        o_hbm = nl.ndarray((S, D), dtype=nl.bfloat16, buffer=nl.shared_hbm)
        for qi in nl.affine_range(q_tiles):
            q_s = _alloc(nl, (128, D), nl.bfloat16, nl.sbuf, 0, use_sim)
            q_tp = _alloc(nl, (D, 128), nl.float32, nl.psum, 0, use_sim)
            q_ts = _alloc(nl, (D, 128), nl.bfloat16, nl.sbuf, 512, use_sim)
            nisa.dma_copy(dst=q_s, src=q_hbm[qi * 128 : (qi + 1) * 128, 0:D])
            nisa.nc_transpose(dst=q_tp, data=q_s, engine=nisa.engine.tensor)
            nisa.tensor_copy(dst=q_ts, src=q_tp)
            m_run = _alloc(nl, (128, 1), nl.float32, nl.sbuf, 1024, use_sim)
            l_run = _alloc(nl, (128, 1), nl.float32, nl.sbuf, 1088, use_sim)
            o_run = _alloc(nl, (128, D), nl.float32, nl.sbuf, 1280, use_sim)
            nisa.memset(dst=m_run, value=-1e30, engine=nisa.engine.vector)
            nisa.memset(dst=l_run, value=0.0, engine=nisa.engine.vector)
            nisa.memset(dst=o_run, value=0.0, engine=nisa.engine.vector)
            for kb in nl.affine_range(kv_blocks):
                k_blk = _alloc(nl, (D, 512), nl.bfloat16, nl.sbuf, 2048, use_sim)
                nisa.dma_copy(dst=k_blk, src=k_t_hbm[0:D, kb * 512 : (kb + 1) * 512])
                s_p = _alloc(nl, (128, 512), nl.float32, nl.psum, 2048, use_sim)
                s_s = _alloc(nl, (128, 512), nl.float32, nl.sbuf, 4096, use_sim)
                nisa.nc_matmul(dst=s_p, stationary=q_ts, moving=k_blk, accumulate=False)
                nisa.tensor_copy(dst=s_s, src=s_p)
                nisa.tensor_scalar(dst=s_s, data=s_s, op0=nl.multiply, operand0=0.125)
                m_blk = _alloc(nl, (128, 1), nl.float32, nl.sbuf, 6144, use_sim)
                m_new = _alloc(nl, (128, 1), nl.float32, nl.sbuf, 6208, use_sim)
                m_diff = _alloc(nl, (128, 1), nl.float32, nl.sbuf, 6272, use_sim)
                alpha = _alloc(nl, (128, 1), nl.float32, nl.sbuf, 6336, use_sim)
                neg_m = _alloc(nl, (128, 1), nl.float32, nl.sbuf, 6400, use_sim)
                p_f = _alloc(nl, (128, 512), nl.float32, nl.sbuf, 6656, use_sim)
                p_bf = _alloc(nl, (128, 512), nl.bfloat16, nl.sbuf, 8704, use_sim)
                l_blk = _alloc(nl, (128, 1), nl.float32, nl.sbuf, 9728, use_sim)
                nisa.tensor_reduce(dst=m_blk, op=nl.maximum, data=s_s, axis=1, keepdims=True)
                nisa.tensor_tensor(dst=m_new, data1=m_run, data2=m_blk, op=nl.maximum)
                nisa.tensor_tensor(dst=m_diff, data1=m_run, data2=m_new, op=nl.subtract)
                nisa.activation(dst=alpha, op=nl.exp, data=m_diff, engine=nisa.engine.scalar)
                nisa.tensor_scalar(dst=neg_m, data=m_new, op0=nl.multiply, operand0=-1.0)
                nisa.activation(dst=p_f, op=nl.exp, data=s_s, bias=neg_m, engine=nisa.engine.scalar)
                nisa.tensor_reduce(dst=l_blk, op=nl.add, data=p_f, axis=1, keepdims=True)
                nisa.tensor_copy(dst=p_bf, src=p_f)
                nisa.tensor_tensor(dst=l_run, data1=l_run, data2=alpha, op=nl.multiply)
                nisa.tensor_tensor(dst=l_run, data1=l_run, data2=l_blk, op=nl.add)
                nisa.tensor_scalar(dst=o_run, data=o_run, op0=nl.multiply, operand0=alpha)
                pv_p = _alloc(nl, (128, D), nl.float32, nl.psum, 4096, use_sim)
                for j in nl.static_range(4):
                    p_tp = _alloc(nl, (128, 128), nl.float32, nl.psum, 6144, use_sim)
                    p_ts = _alloc(nl, (128, 128), nl.bfloat16, nl.sbuf, 10240, use_sim)
                    v_s = _alloc(nl, (128, D), nl.bfloat16, nl.sbuf, 10752, use_sim)
                    nisa.dma_copy(dst=v_s, src=v_hbm[(kb * 4 + j) * 128 : (kb * 4 + j + 1) * 128, 0:D])
                    nisa.nc_transpose(dst=p_tp, data=p_bf[0:128, j * 128 : (j + 1) * 128], engine=nisa.engine.tensor)
                    nisa.tensor_copy(dst=p_ts, src=p_tp)
                    if j == 0:
                        nisa.nc_matmul(dst=pv_p, stationary=p_ts, moving=v_s, accumulate=False)
                    else:
                        nisa.nc_matmul(dst=pv_p, stationary=p_ts, moving=v_s, accumulate=True)
                pv_s = _alloc(nl, (128, D), nl.float32, nl.sbuf, 11264, use_sim)
                nisa.tensor_copy(dst=pv_s, src=pv_p)
                nisa.tensor_tensor(dst=o_run, data1=o_run, data2=pv_s, op=nl.add)
                nisa.tensor_copy(dst=m_run, src=m_new)
            inv_l = _alloc(nl, (128, 1), nl.float32, nl.sbuf, 12032, use_sim)
            o_bf = _alloc(nl, (128, D), nl.bfloat16, nl.sbuf, 12288, use_sim)
            nisa.reciprocal(dst=inv_l, data=l_run)
            nisa.tensor_scalar(dst=o_run, data=o_run, op0=nl.multiply, operand0=inv_l)
            nisa.tensor_copy(dst=o_bf, src=o_run)
            nisa.dma_copy(dst=o_hbm[qi * 128 : (qi + 1) * 128, 0:D], src=o_bf)
        return o_hbm

    kernel.__name__ = f"roofline_sdpa_512_{S}x{D}"
    return nki.jit(kernel)


def _make_roofline_add_rmsnorm_matmul(nki, nl, nisa, M: int, K: int, N: int, *, use_sim: bool):
    mb_cnt = 1 if use_sim else 4
    nb_blk = 1 if use_sim else 2
    m_groups = M // (mb_cnt * 128)
    n_groups = N // (nb_blk * 512)
    k_tiles = K // 128
    inv_k = 1.0 / float(K)
    s_bf = K * 2

    def kernel(a_hbm, b_hbm, w_rms_hbm, w_mat_hbm):
        y_hbm = nl.ndarray((M, N), dtype=nl.bfloat16, buffer=nl.shared_hbm)
        w_s = _alloc(nl, (1, K), nl.bfloat16, nl.sbuf, 0, use_sim)
        w_b = _alloc(nl, (128, K), nl.bfloat16, nl.sbuf, s_bf, use_sim)
        nisa.dma_copy(dst=w_s, src=w_rms_hbm)
        for q in nl.static_range(4):
            nisa.nc_stream_shuffle(dst=w_b[q * 32 : (q + 1) * 32, 0:K], src=w_s, shuffle_mask=[0] * 32)
        for mg in nl.affine_range(m_groups):
            xts = [
                _alloc(nl, (128, mb_cnt * 128), nl.bfloat16, nl.sbuf, 2 * s_bf + ki * (mb_cnt * 256), use_sim)
                for ki in range(k_tiles)
            ]
            base = 2 * s_bf + k_tiles * (mb_cnt * 256) + 256
            for mb in nl.static_range(mb_cnt):
                r0 = (mg * mb_cnt + mb) * 128
                a_bf = _alloc(nl, (128, K), nl.bfloat16, nl.sbuf, base, use_sim)
                b_bf = _alloc(nl, (128, K), nl.bfloat16, nl.sbuf, base + s_bf, use_sim)
                res = _alloc(nl, (128, K), nl.bfloat16, nl.sbuf, base + 2 * s_bf, use_sim)
                sq = _alloc(nl, (128, K), nl.bfloat16, nl.sbuf, base + 3 * s_bf, use_sim)
                s = _alloc(nl, (128, 1), nl.float32, nl.sbuf, base + 4 * s_bf, use_sim)
                inv = _alloc(nl, (128, 1), nl.float32, nl.sbuf, base + 4 * s_bf + 64, use_sim)
                xn_bf = _alloc(nl, (128, K), nl.bfloat16, nl.sbuf, base + 4 * s_bf + 128, use_sim)
                nisa.dma_copy(dst=a_bf, src=a_hbm[r0 : r0 + 128, 0:K])
                nisa.dma_copy(dst=b_bf, src=b_hbm[r0 : r0 + 128, 0:K])
                nisa.tensor_tensor(dst=res, data1=a_bf, data2=b_bf, op=nl.add)
                nisa.activation_reduce(dst=sq, op=nl.square, data=res, reduce_op=nl.add, reduce_res=s)
                nisa.tensor_scalar(dst=s, data=s, op0=nl.multiply, operand0=inv_k, op1=nl.add, operand1=1e-6)
                nisa.activation(dst=inv, op=nl.rsqrt, data=s, engine=nisa.engine.scalar)
                nisa.tensor_scalar(dst=xn_bf, data=res, op0=nl.multiply, operand0=inv)
                nisa.tensor_tensor(dst=xn_bf, data1=xn_bf, data2=w_b, op=nl.multiply)
                for ki in nl.static_range(k_tiles):
                    tp = _alloc(nl, (128, 128), nl.float32, nl.psum, 0, use_sim)
                    nisa.nc_transpose(dst=tp, data=xn_bf[0:128, ki * 128 : (ki + 1) * 128], engine=nisa.engine.tensor)
                    nisa.tensor_copy(dst=xts[ki][0:128, mb * 128 : (mb + 1) * 128], src=tp)
            for ng in nl.static_range(n_groups):
                accs = [
                    [_alloc(nl, (128, 512), nl.float32, nl.psum, (mb * nb_blk + nb) * 2048, use_sim) for nb in range(nb_blk)]
                    for mb in range(mb_cnt)
                ]
                n_w = nb_blk * 512
                for ki in nl.static_range(k_tiles):
                    w_blk = _alloc(nl, (128, n_w), nl.bfloat16, nl.sbuf, base + 5 * s_bf + 256, use_sim)
                    nisa.dma_copy(dst=w_blk, src=w_mat_hbm[ki * 128 : (ki + 1) * 128, ng * n_w : (ng + 1) * n_w])
                    for mb in nl.static_range(mb_cnt):
                        for nb in nl.static_range(nb_blk):
                            if ki == 0:
                                nisa.nc_matmul(
                                    dst=accs[mb][nb],
                                    stationary=xts[ki][0:128, mb * 128 : (mb + 1) * 128],
                                    moving=w_blk[0:128, nb * 512 : (nb + 1) * 512],
                                    accumulate=False,
                                )
                            else:
                                nisa.nc_matmul(
                                    dst=accs[mb][nb],
                                    stationary=xts[ki][0:128, mb * 128 : (mb + 1) * 128],
                                    moving=w_blk[0:128, nb * 512 : (nb + 1) * 512],
                                    accumulate=True,
                                )
                for mb in nl.static_range(mb_cnt):
                    r0 = (mg * mb_cnt + mb) * 128
                    out_row = _alloc(nl, (128, n_w), nl.bfloat16, nl.sbuf, base + 5 * s_bf + n_w * 2 + 512, use_sim)
                    for nb in nl.static_range(nb_blk):
                        nisa.tensor_copy(dst=out_row[0:128, nb * 512 : (nb + 1) * 512], src=accs[mb][nb])
                    nisa.dma_copy(dst=y_hbm[r0 : r0 + 128, ng * n_w : (ng + 1) * n_w], src=out_row)
        return y_hbm

    kernel.__name__ = f"roofline_add_rmsnorm_matmul_{M}x{K}x{N}"
    return nki.jit(kernel)


def _make_roofline_bmm_softmax(nki, nl, nisa, B: int, M: int, N: int, K: int, *, use_sim: bool):
    m_tiles = M // 128
    n_tiles = N // 512

    def kernel(q_hbm, k_hbm):
        out_hbm = nl.ndarray((B, M, N), dtype=nl.bfloat16, buffer=nl.shared_hbm)
        for bi in nl.affine_range(B):
            for mi in nl.affine_range(m_tiles):
                q_s = _alloc(nl, (128, K), nl.bfloat16, nl.sbuf, 0, use_sim)
                q_tp = _alloc(nl, (K, 128), nl.float32, nl.psum, 0, use_sim)
                q_ts = _alloc(nl, (K, 128), nl.bfloat16, nl.sbuf, 512, use_sim)
                nisa.dma_copy(dst=q_s, src=q_hbm[bi, mi * 128 : (mi + 1) * 128, 0:K])
                nisa.nc_transpose(dst=q_tp, data=q_s, engine=nisa.engine.tensor)
                nisa.tensor_copy(dst=q_ts, src=q_tp)
                k_s = _alloc(nl, (K, N), nl.bfloat16, nl.sbuf, 1024, use_sim)
                nisa.dma_copy(dst=k_s, src=k_hbm[bi, 0:K, 0:N])
                s_all = _alloc(nl, (128, N), nl.float32, nl.sbuf, 1024 + N * 2 + 256, use_sim)
                for nb in nl.static_range(n_tiles):
                    s_p = _alloc(nl, (128, 512), nl.float32, nl.psum, 2048, use_sim)
                    nisa.nc_matmul(dst=s_p, stationary=q_ts, moving=k_s[0:K, nb * 512 : (nb + 1) * 512], accumulate=False)
                    nisa.tensor_copy(dst=s_all[0:128, nb * 512 : (nb + 1) * 512], src=s_p)
                b2 = 1024 + N * 6 + 512
                m_s = _alloc(nl, (128, 1), nl.float32, nl.sbuf, b2, use_sim)
                neg_m = _alloc(nl, (128, 1), nl.float32, nl.sbuf, b2 + 64, use_sim)
                e_s = _alloc(nl, (128, N), nl.float32, nl.sbuf, b2 + 128, use_sim)
                l_s = _alloc(nl, (128, 1), nl.float32, nl.sbuf, b2 + 128 + N * 4, use_sim)
                inv_l = _alloc(nl, (128, 1), nl.float32, nl.sbuf, b2 + 192 + N * 4, use_sim)
                y_bf = _alloc(nl, (128, N), nl.bfloat16, nl.sbuf, b2 + 256 + N * 4, use_sim)
                nisa.tensor_reduce(dst=m_s, op=nl.maximum, data=s_all, axis=1, keepdims=True)
                nisa.tensor_scalar(dst=neg_m, data=m_s, op0=nl.multiply, operand0=-1.0)
                nisa.activation(dst=e_s, op=nl.exp, data=s_all, bias=neg_m, engine=nisa.engine.scalar)
                nisa.tensor_reduce(dst=l_s, op=nl.add, data=e_s, axis=1, keepdims=True)
                nisa.reciprocal(dst=inv_l, data=l_s)
                nisa.tensor_scalar(dst=e_s, data=e_s, op0=nl.multiply, operand0=inv_l)
                nisa.tensor_copy(dst=y_bf, src=e_s)
                nisa.dma_copy(dst=out_hbm[bi, mi * 128 : (mi + 1) * 128, 0:N], src=y_bf)
        return out_hbm

    kernel.__name__ = f"roofline_bmm_softmax_{B}x{M}x{N}x{K}"
    return nki.jit(kernel)


def run_benchmarks(use_sim: bool) -> dict[str, Any]:
    nki, nl, nisa, sim_mod = _load_backend(use_sim)
    rng = np.random.default_rng(2026)
    dev = None if use_sim else _neuron_device()
    benches: dict[str, dict[str, Any]] = {}

    if not use_sim:
        import torch  # type: ignore[import-not-found]
        import torch.nn.functional as F  # type: ignore[import-not-found]

    # 1. BF16 GEMM (8-bank 4x2 roofline)
    gemm_shapes = [(256, 1024, 256)] if use_sim else [(2048, 2048, 2048), (2048, 4096, 2048), (4096, 4096, 4096)]
    for M, N, K in gemm_shapes:
        k_fn = _make_roofline_gemm(nki, nl, nisa, M, N, K, use_sim=use_sim)
        a_np = (rng.standard_normal((M, K)) * 0.05).astype(np.float32)
        b_np = (rng.standard_normal((K, N)) * 0.05).astype(np.float32)
        if use_sim:
            sim = sim_mod.NeuronCoreSim(nc_arch="nc_v2")
            with sim.activate():
                out_t = k_fn(sim_mod.as_hbm_tensor(a_np.T, nl.bfloat16), sim_mod.as_hbm_tensor(b_np, nl.bfloat16))
            got = sim_mod.to_numpy_fp32(out_t).astype(np.float64)
            a_q = sim_mod.bf16_u16_to_fp32(sim_mod.fp32_to_bf16_u16(a_np)).astype(np.float64)
            b_q = sim_mod.bf16_u16_to_fp32(sim_mod.fp32_to_bf16_u16(b_np)).astype(np.float64)
            ref = a_q @ b_q
            err = float(np.max(np.abs(got - ref)))
            benches[f"bf16_gemm_{M}x{N}x{K}"] = {"passed": bool(err < 1e-2), "shape": [M, N, K], "max_abs_err": err}
        else:
            A = torch.tensor(a_np, dtype=torch.bfloat16, device=dev)
            AT = A.transpose(0, 1).contiguous()
            B = torch.tensor(b_np, dtype=torch.bfloat16, device=dev)
            y_nki, ms_nki = _bench_device(k_fn, AT, B)
            y_pt, ms_pt = _bench_device(lambda a, b: torch.matmul(a, b), A, B)
            err = float((y_nki.float() - y_pt.float()).abs().max())
            flops = 2.0 * M * N * K
            tf = flops / (ms_nki * 1e-3) / 1e12
            tf_pt = flops / (ms_pt * 1e-3) / 1e12
            benches[f"bf16_gemm_{M}x{N}x{K}"] = {
                "passed": bool((not torch.isnan(y_nki).any()) and err < 0.02),
                "shape": [M, N, K],
                "latency_ms": round(ms_nki, 4),
                "tflops": round(tf, 2),
                "pct_peak_nominal": round(100.0 * tf / NCV2_PEAK_BF16_TFLOPS_NOMINAL, 1),
                "pct_peak_max": round(100.0 * tf / NCV2_PEAK_BF16_TFLOPS_MAX, 1),
                "eager_latency_ms": round(ms_pt, 4),
                "eager_tflops": round(tf_pt, 2),
                "speedup_vs_eager": round(ms_pt / ms_nki, 2),
                "max_diff_vs_pt": round(err, 6),
            }

    # 2. RMSNorm BF16 I/O
    R_rms, D_rms = (128, 512) if use_sim else (2048, 4096)
    k_rms = _make_roofline_rmsnorm(nki, nl, nisa, R_rms, D_rms, use_sim=use_sim)
    x_np = rng.standard_normal((R_rms, D_rms)).astype(np.float32)
    w_np = rng.uniform(0.5, 1.5, (1, D_rms)).astype(np.float32)
    if use_sim:
        sim = sim_mod.NeuronCoreSim(nc_arch="nc_v2")
        with sim.activate():
            out_t = k_rms(sim_mod.as_hbm_tensor(x_np, nl.bfloat16), sim_mod.as_hbm_tensor(w_np, nl.bfloat16))
        got = sim_mod.to_numpy_fp32(out_t).astype(np.float64)
        x_q = sim_mod.bf16_u16_to_fp32(sim_mod.fp32_to_bf16_u16(x_np)).astype(np.float64)
        ref = (x_q / np.sqrt(np.mean(x_q * x_q, axis=1, keepdims=True) + 1e-6)) * w_np.astype(np.float64)
        err = float(np.max(np.abs(got - ref)))
        benches["rmsnorm_bf16_io"] = {"passed": bool(err < 0.05), "shape": [R_rms, D_rms], "max_abs_err": err}
    else:
        Xr = torch.tensor(x_np, dtype=torch.bfloat16, device=dev)
        Wr = torch.tensor(w_np, dtype=torch.bfloat16, device=dev)
        y_nki, ms_nki = _bench_device(k_rms, Xr, Wr)
        y_pt, ms_pt = _bench_device(lambda x, w: F.rms_norm(x.float(), (D_rms,), w.squeeze(0).float(), eps=1e-6).to(torch.bfloat16), Xr, Wr)
        err = float((y_nki.float() - y_pt.float()).abs().max())
        gbps = (2 * R_rms * D_rms * 2) / (ms_nki * 1e-3) / 1e9
        benches["rmsnorm_bf16_io"] = {
            "passed": bool((not torch.isnan(y_nki).any()) and err < 0.05),
            "shape": [R_rms, D_rms],
            "latency_ms": round(ms_nki, 4),
            "gbps": round(gbps, 1),
            "pct_peak_hbm": round(100.0 * gbps / NCV2_PEAK_HBM_GBPS, 1),
            "eager_latency_ms": round(ms_pt, 4),
            "speedup_vs_eager": round(ms_pt / ms_nki, 2),
            "max_diff_vs_pt": round(err, 6),
        }

    # 3. 512-wide SDPA
    sdpa_lens = [512] if use_sim else [1024, 2048, 4096]
    for S in sdpa_lens:
        k_sdpa = _make_roofline_sdpa_512(nki, nl, nisa, S, 128, use_sim=use_sim)
        q_np = (rng.standard_normal((S, 128)) * 0.5).astype(np.float32)
        k_np = (rng.standard_normal((S, 128)) * 0.5).astype(np.float32)
        v_np = (rng.standard_normal((S, 128)) * 0.5).astype(np.float32)
        if use_sim:
            sim = sim_mod.NeuronCoreSim(nc_arch="nc_v2")
            with sim.activate():
                out_t = k_sdpa(
                    sim_mod.as_hbm_tensor(q_np, nl.bfloat16),
                    sim_mod.as_hbm_tensor(k_np.T, nl.bfloat16),
                    sim_mod.as_hbm_tensor(v_np, nl.bfloat16),
                )
            got = sim_mod.to_numpy_fp32(out_t).astype(np.float64)
            q_q = sim_mod.bf16_u16_to_fp32(sim_mod.fp32_to_bf16_u16(q_np)).astype(np.float64)
            k_q = sim_mod.bf16_u16_to_fp32(sim_mod.fp32_to_bf16_u16(k_np)).astype(np.float64)
            v_q = sim_mod.bf16_u16_to_fp32(sim_mod.fp32_to_bf16_u16(v_np)).astype(np.float64)
            s64 = (q_q @ k_q.T) * 0.125
            p64 = np.exp(s64 - np.max(s64, axis=1, keepdims=True))
            ref = (p64 / np.sum(p64, axis=1, keepdims=True)) @ v_q
            err = float(np.max(np.abs(got - ref)))
            benches[f"sdpa_512_S{S}_D128"] = {"passed": bool(err < 1e-2), "shape": [S, S, 128], "max_abs_err": err}
        else:
            Q = torch.tensor(q_np, dtype=torch.bfloat16, device=dev)
            K = torch.tensor(k_np, dtype=torch.bfloat16, device=dev)
            KT = K.transpose(0, 1).contiguous()
            V = torch.tensor(v_np, dtype=torch.bfloat16, device=dev)
            y_nki, ms_nki = _bench_device(k_sdpa, Q, KT, V)
            def _pt_sdpa(q, k, v):
                s = torch.matmul(q, k.transpose(0, 1)).float() * 0.125
                return torch.matmul(torch.softmax(s, dim=-1).to(torch.bfloat16), v)
            y_pt, ms_pt = _bench_device(_pt_sdpa, Q, K, V)
            err = float((y_nki.float() - y_pt.float()).abs().max())
            benches[f"sdpa_512_S{S}_D128"] = {
                "passed": bool((not torch.isnan(y_nki).any()) and err < 0.02),
                "shape": [S, S, 128],
                "latency_ms": round(ms_nki, 4),
                "eager_latency_ms": round(ms_pt, 4),
                "speedup_vs_eager": round(ms_pt / ms_nki, 2),
                "max_diff_vs_pt": round(err, 6),
            }

    # 4. Fused Add+RMSNorm+Matmul (Qwen3 shape live)
    M_a, K_a, N_a = (128, 128, 512) if use_sim else (4096, 1024, 2048)
    k_arm = _make_roofline_add_rmsnorm_matmul(nki, nl, nisa, M_a, K_a, N_a, use_sim=use_sim)
    a_np = (rng.standard_normal((M_a, K_a)) * 0.5).astype(np.float32)
    b_np = (rng.standard_normal((M_a, K_a)) * 0.5).astype(np.float32)
    wr_np = rng.uniform(0.5, 1.5, (1, K_a)).astype(np.float32)
    wm_np = (rng.standard_normal((K_a, N_a)) * 0.05).astype(np.float32)
    if use_sim:
        sim = sim_mod.NeuronCoreSim(nc_arch="nc_v2")
        with sim.activate():
            out_t = k_arm(
                sim_mod.as_hbm_tensor(a_np, nl.bfloat16),
                sim_mod.as_hbm_tensor(b_np, nl.bfloat16),
                sim_mod.as_hbm_tensor(wr_np, nl.bfloat16),
                sim_mod.as_hbm_tensor(wm_np, nl.bfloat16),
            )
        got = sim_mod.to_numpy_fp32(out_t).astype(np.float64)
        res64 = sim_mod.bf16_u16_to_fp32(sim_mod.fp32_to_bf16_u16(a_np)).astype(np.float64) + sim_mod.bf16_u16_to_fp32(sim_mod.fp32_to_bf16_u16(b_np)).astype(np.float64)
        xn = (res64 / np.sqrt(np.mean(res64 * res64, axis=1, keepdims=True) + 1e-6)) * wr_np.astype(np.float64)
        ref = xn @ sim_mod.bf16_u16_to_fp32(sim_mod.fp32_to_bf16_u16(wm_np)).astype(np.float64)
        err = float(np.max(np.abs(got - ref)))
        benches["fused_add_rmsnorm_matmul"] = {"passed": bool(err < 0.1), "shape": [M_a, K_a, N_a], "max_abs_err": err}
    else:
        Aa = torch.tensor(a_np, dtype=torch.bfloat16, device=dev)
        Ab = torch.tensor(b_np, dtype=torch.bfloat16, device=dev)
        Aw = torch.tensor(wr_np, dtype=torch.bfloat16, device=dev)
        Am = torch.tensor(wm_np, dtype=torch.bfloat16, device=dev)
        y_nki, ms_nki = _bench_device(k_arm, Aa, Ab, Aw, Am)
        def _pt_arm(a, b, wr, wm):
            xn = F.rms_norm(a.float() + b.float(), (K_a,), wr.squeeze(0).float(), eps=1e-6).to(torch.bfloat16)
            return torch.matmul(xn, wm)
        y_pt, ms_pt = _bench_device(_pt_arm, Aa, Ab, Aw, Am)
        err = float((y_nki.float() - y_pt.float()).abs().max())
        flops = 2.0 * M_a * K_a * N_a
        tf = flops / (ms_nki * 1e-3) / 1e12
        benches["fused_add_rmsnorm_matmul"] = {
            "passed": bool((not torch.isnan(y_nki).any()) and err < 0.1),
            "shape": [M_a, K_a, N_a],
            "latency_ms": round(ms_nki, 4),
            "tflops": round(tf, 2),
            "pct_peak_nominal": round(100.0 * tf / NCV2_PEAK_BF16_TFLOPS_NOMINAL, 1),
            "eager_latency_ms": round(ms_pt, 4),
            "speedup_vs_eager": round(ms_pt / ms_nki, 2),
            "max_diff_vs_pt": round(err, 6),
        }

    # 5. Fused 3D BatchMatmul + Softmax
    B_s, M_s, N_s, K_s = (2, 128, 512, 64) if use_sim else (4, 1024, 1024, 64)
    k_bs = _make_roofline_bmm_softmax(nki, nl, nisa, B_s, M_s, N_s, K_s, use_sim=use_sim)
    qb_np = (rng.standard_normal((B_s, M_s, K_s)) * 0.5).astype(np.float32)
    kb_np = (rng.standard_normal((B_s, K_s, N_s)) * 0.5).astype(np.float32)
    if use_sim:
        sim = sim_mod.NeuronCoreSim(nc_arch="nc_v2")
        with sim.activate():
            out_t = k_bs(sim_mod.as_hbm_tensor(qb_np, nl.bfloat16), sim_mod.as_hbm_tensor(kb_np, nl.bfloat16))
        got = sim_mod.to_numpy_fp32(out_t).astype(np.float64)
        qq = sim_mod.bf16_u16_to_fp32(sim_mod.fp32_to_bf16_u16(qb_np)).astype(np.float64)
        kq = sim_mod.bf16_u16_to_fp32(sim_mod.fp32_to_bf16_u16(kb_np)).astype(np.float64)
        s64 = np.matmul(qq, kq)
        p64 = np.exp(s64 - np.max(s64, axis=-1, keepdims=True))
        ref = p64 / np.sum(p64, axis=-1, keepdims=True)
        err = float(np.max(np.abs(got - ref)))
        benches["fused_bmm_softmax"] = {"passed": bool(err < 0.02), "shape": [B_s, M_s, N_s, K_s], "max_abs_err": err}
    else:
        Qb = torch.tensor(qb_np, dtype=torch.bfloat16, device=dev)
        Kb = torch.tensor(kb_np, dtype=torch.bfloat16, device=dev)
        y_nki, ms_nki = _bench_device(k_bs, Qb, Kb)
        y_pt, ms_pt = _bench_device(lambda q, k: torch.softmax(torch.bmm(q, k).float(), dim=-1).to(torch.bfloat16), Qb, Kb)
        err = float((y_nki.float() - y_pt.float()).abs().max())
        benches["fused_bmm_softmax"] = {
            "passed": bool((not torch.isnan(y_nki).any()) and err < 0.02),
            "shape": [B_s, M_s, N_s, K_s],
            "latency_ms": round(ms_nki, 4),
            "eager_latency_ms": round(ms_pt, 4),
            "speedup_vs_eager": round(ms_pt / ms_nki, 2),
            "max_diff_vs_pt": round(err, 6),
        }

    return {
        "benchmark": "bench_nkibench_trn1",
        "mode": "sim" if use_sim else "trn1_live",
        "ncv2_peak_bf16_tflops_nominal": NCV2_PEAK_BF16_TFLOPS_NOMINAL,
        "ncv2_peak_bf16_tflops_max": NCV2_PEAK_BF16_TFLOPS_MAX,
        "ncv2_peak_hbm_gbps": NCV2_PEAK_HBM_GBPS,
        "all_passed": all(v["passed"] for v in benches.values()),
        "benchmarks": benches,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="NKIBench-aligned Trainium roofline benchmark suite")
    parser.add_argument("--sim", action="store_true", help="Run in physical NKI ISA simulator")
    parser.add_argument("--out", type=pathlib.Path, default=None, help="Optional JSON output path")
    args = parser.parse_args()
    result = run_benchmarks(use_sim=args.sim)
    text = json.dumps(result, indent=2)
    print(text)
    if args.out is not None:
        args.out.write_text(text + "\n", encoding="utf-8")
    return 0 if result["all_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
