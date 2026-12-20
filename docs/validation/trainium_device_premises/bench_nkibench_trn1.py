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
import math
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


def _bench_device(fn, *args, warmup: int = 8, iters: int = 40):
    for _ in range(warmup):
        y = fn(*args)
    _ = y.cpu() if not isinstance(y, (tuple, list)) else y[0].cpu()
    t0 = time.perf_counter()
    for _ in range(iters):
        y = fn(*args)
    out = y.cpu() if not isinstance(y, (tuple, list)) else tuple(t.cpu() for t in y)
    ms = (time.perf_counter() - t0) * 1000.0 / iters
    return out, ms


def _alloc(nl, shape, dtype, buf, byte_off: int, use_sim: bool):
    if use_sim:
        return nl.ndarray(shape, dtype=dtype, buffer=buf, address=(0, byte_off))
    return nl.ndarray(shape, dtype=dtype, buffer=buf)


# ---------------------------------------------------------------------------
# 1. BF16 GEMM (N-outer 4x2 with B-strip SBUF residency)
# ---------------------------------------------------------------------------
def _make_roofline_gemm(nki, nl, nisa, M: int, N: int, K: int, *, use_sim: bool):
    mb_cnt = 2 if use_sim else 4
    nb_cnt = 2
    m_groups = M // (mb_cnt * 128)
    n_groups = N // (nb_cnt * 512)
    k_tiles = K // 128

    if use_sim:
        def kernel(a_t_hbm, b_hbm):
            c_hbm = nl.ndarray((M, N), dtype=nl.bfloat16, buffer=nl.shared_hbm)
            for ng in nl.affine_range(n_groups):
                b_strip = [
                    _alloc(nl, (128, nb_cnt * 512), nl.bfloat16, nl.sbuf, ki * (nb_cnt * 1024), True)
                    for ki in range(k_tiles)
                ]
                for ki in nl.static_range(k_tiles):
                    k0 = ki * 128
                    nisa.dma_copy(dst=b_strip[ki], src=b_hbm[k0 : k0 + 128, ng * (nb_cnt * 512) : (ng + 1) * (nb_cnt * 512)])
                base = k_tiles * (nb_cnt * 1024) + 256
                for mg in nl.affine_range(m_groups):
                    accs = [
                        [_alloc(nl, (128, 512), nl.float32, nl.psum, (mb * nb_cnt + nb) * 2048, True) for nb in range(nb_cnt)]
                        for mb in range(mb_cnt)
                    ]
                    for ki in nl.static_range(k_tiles):
                        k0 = ki * 128
                        a_blk = _alloc(nl, (128, mb_cnt * 128), nl.bfloat16, nl.sbuf, base, True)
                        nisa.dma_copy(dst=a_blk, src=a_t_hbm[k0 : k0 + 128, mg * (mb_cnt * 128) : (mg + 1) * (mb_cnt * 128)])
                        for mb in nl.static_range(mb_cnt):
                            for nb in nl.static_range(nb_cnt):
                                nisa.nc_matmul(
                                    dst=accs[mb][nb],
                                    stationary=a_blk[0:128, mb * 128 : (mb + 1) * 128],
                                    moving=b_strip[ki][0:128, nb * 512 : (nb + 1) * 512],
                                    accumulate=(ki != 0),
                                )
                    for mb in nl.static_range(mb_cnt):
                        out_row = _alloc(nl, (128, nb_cnt * 512), nl.bfloat16, nl.sbuf, base + 4096, True)
                        for nb in nl.static_range(nb_cnt):
                            nisa.tensor_copy(dst=out_row[0:128, nb * 512 : (nb + 1) * 512], src=accs[mb][nb])
                        nisa.dma_copy(
                            dst=c_hbm[(mg * mb_cnt + mb) * 128 : (mg * mb_cnt + mb + 1) * 128, ng * (nb_cnt * 512) : (ng + 1) * (nb_cnt * 512)],
                            src=out_row,
                        )
            return c_hbm
    else:
        def kernel(a_t_hbm, b_hbm):
            c_hbm = nl.ndarray((M, N), dtype=nl.bfloat16, buffer=nl.shared_hbm)
            for ng in nl.affine_range(n_groups):
                b_strip = nl.ndarray((128, k_tiles, nb_cnt * 512), dtype=nl.bfloat16, buffer=nl.sbuf)
                for ki in nl.affine_range(k_tiles):
                    k0 = ki * 128
                    nisa.dma_copy(
                        dst=b_strip[0:128, ki, 0 : nb_cnt * 512],
                        src=b_hbm[k0 : k0 + 128, ng * (nb_cnt * 512) : (ng + 1) * (nb_cnt * 512)],
                    )
                for mg in nl.affine_range(m_groups):
                    accs = [
                        [nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum) for _ in range(nb_cnt)]
                        for _ in range(mb_cnt)
                    ]
                    for ki in nl.affine_range(k_tiles):
                        k0 = ki * 128
                        a_blk = nl.ndarray((128, mb_cnt * 128), dtype=nl.bfloat16, buffer=nl.sbuf)
                        nisa.dma_copy(dst=a_blk, src=a_t_hbm[k0 : k0 + 128, mg * (mb_cnt * 128) : (mg + 1) * (mb_cnt * 128)])
                        for mb in nl.static_range(mb_cnt):
                            for nb in nl.static_range(nb_cnt):
                                nisa.nc_matmul(
                                    dst=accs[mb][nb],
                                    stationary=a_blk[0:128, mb * 128 : (mb + 1) * 128],
                                    moving=b_strip[0:128, ki, nb * 512 : (nb + 1) * 512],
                                    accumulate=(ki != 0),
                                )
                    for mb in nl.static_range(mb_cnt):
                        out_row = nl.ndarray((128, nb_cnt * 512), dtype=nl.bfloat16, buffer=nl.sbuf)
                        for nb in nl.static_range(nb_cnt):
                            nisa.tensor_copy(dst=out_row[0:128, nb * 512 : (nb + 1) * 512], src=accs[mb][nb])
                        nisa.dma_copy(
                            dst=c_hbm[(mg * mb_cnt + mb) * 128 : (mg * mb_cnt + mb + 1) * 128, ng * (nb_cnt * 512) : (ng + 1) * (nb_cnt * 512)],
                            src=out_row,
                        )
            return c_hbm

    kernel.__name__ = f"roofline_gemm_bres_{M}x{N}x{K}"
    return nki.jit(kernel)


# ---------------------------------------------------------------------------
# 2. Falcon-40B BatchMatmul (K=64, B[bi] hoisted in SBUF, 2x4 8-bank PSUM)
# ---------------------------------------------------------------------------
def _make_roofline_bmm(nki, nl, nisa, B: int, M: int, N: int, K: int, *, use_sim: bool):
    mb_cnt = 2
    nb_cnt = 1 if use_sim else 4
    m_groups = M // (mb_cnt * 128)
    n_groups = N // (nb_cnt * 512)

    def kernel(a_t_hbm, b_hbm):
        c_hbm = nl.ndarray((B, M, N), dtype=nl.bfloat16, buffer=nl.shared_hbm)
        for bi in nl.affine_range(B):
            b_all = _alloc(nl, (K, N), nl.bfloat16, nl.sbuf, 0, use_sim)
            nisa.dma_copy(dst=b_all, src=b_hbm[bi, 0:K, 0:N])
            base = N * 2 + 256
            for mg in nl.affine_range(m_groups):
                a_blk = _alloc(nl, (K, mb_cnt * 128), nl.bfloat16, nl.sbuf, base, use_sim)
                nisa.dma_copy(dst=a_blk, src=a_t_hbm[bi, 0:K, mg * (mb_cnt * 128) : (mg + 1) * (mb_cnt * 128)])
                for ng in nl.affine_range(n_groups):
                    accs = [
                        [_alloc(nl, (128, 512), nl.float32, nl.psum, (mb * nb_cnt + nb) * 2048, use_sim) for nb in range(nb_cnt)]
                        for mb in range(mb_cnt)
                    ]
                    for mb in nl.static_range(mb_cnt):
                        for nb in nl.static_range(nb_cnt):
                            nisa.nc_matmul(
                                dst=accs[mb][nb],
                                stationary=a_blk[0:K, mb * 128 : (mb + 1) * 128],
                                moving=b_all[0:K, (ng * nb_cnt + nb) * 512 : (ng * nb_cnt + nb + 1) * 512],
                                accumulate=False,
                            )
                    for mb in nl.static_range(mb_cnt):
                        out_row = _alloc(nl, (128, nb_cnt * 512), nl.bfloat16, nl.sbuf, base + 2048, use_sim)
                        for nb in nl.static_range(nb_cnt):
                            nisa.tensor_copy(dst=out_row[0:128, nb * 512 : (nb + 1) * 512], src=accs[mb][nb])
                        nisa.dma_copy(
                            dst=c_hbm[
                                bi,
                                (mg * mb_cnt + mb) * 128 : (mg * mb_cnt + mb + 1) * 128,
                                ng * (nb_cnt * 512) : (ng + 1) * (nb_cnt * 512),
                            ],
                            src=out_row,
                        )
        return c_hbm

    kernel.__name__ = f"roofline_bmm_{B}x{M}x{N}x{K}"
    return nki.jit(kernel)


# ---------------------------------------------------------------------------
# 3. RMSNorm BF16 I/O (activation_reduce(nl.square) + Vector/Scalar overlap)
# ---------------------------------------------------------------------------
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
            nisa.tensor_tensor(dst=y_bf, data1=x_bf, data2=w_b, op=nl.multiply)
            nisa.tensor_scalar(dst=y_bf, data=y_bf, op0=nl.multiply, operand0=inv)
            nisa.dma_copy(dst=y_hbm[ri * 128 : (ri + 1) * 128, 0:D], src=y_bf)
        return y_hbm

    kernel.__name__ = f"roofline_rmsnorm_{R}x{D}"
    return nki.jit(kernel)


# ---------------------------------------------------------------------------
# 4. Fused Add + RMSNorm + Matmul (W_mat SBUF-resident + in-place reuse + 2x4)
# ---------------------------------------------------------------------------
def _make_roofline_add_rmsnorm_matmul(nki, nl, nisa, M: int, K: int, N: int, *, use_sim: bool):
    mb_cnt = 1 if use_sim else 2
    nb_cnt = 1 if use_sim else 4
    m_groups = M // (mb_cnt * 128)
    n_groups = N // (nb_cnt * 512)
    k_tiles = K // 128
    inv_k = 1.0 / float(K)
    n_w = nb_cnt * 512
    s_bf = K * 2

    if use_sim:
        def kernel(a_hbm, b_hbm, w_rms_hbm, w_mat_hbm):
            y_hbm = nl.ndarray((M, N), dtype=nl.bfloat16, buffer=nl.shared_hbm)
            w_s = _alloc(nl, (1, K), nl.bfloat16, nl.sbuf, 0, True)
            w_b = _alloc(nl, (128, K), nl.bfloat16, nl.sbuf, s_bf, True)
            nisa.dma_copy(dst=w_s, src=w_rms_hbm)
            for q in nl.static_range(4):
                nisa.nc_stream_shuffle(dst=w_b[q * 32 : (q + 1) * 32, 0:K], src=w_s, shuffle_mask=[0] * 32)
            w_mat_s = [_alloc(nl, (128, N), nl.bfloat16, nl.sbuf, 2 * s_bf + ki * (N * 2), True) for ki in range(k_tiles)]
            for ki in nl.static_range(k_tiles):
                nisa.dma_copy(dst=w_mat_s[ki], src=w_mat_hbm[ki * 128 : (ki + 1) * 128, 0:N])
            b0 = 2 * s_bf + k_tiles * (N * 2) + 256
            for mg in nl.affine_range(m_groups):
                xts = [_alloc(nl, (128, mb_cnt * 128), nl.bfloat16, nl.sbuf, b0 + ki * (mb_cnt * 256), True) for ki in range(k_tiles)]
                base = b0 + k_tiles * (mb_cnt * 256) + 256
                for mb in nl.static_range(mb_cnt):
                    r0 = (mg * mb_cnt + mb) * 128
                    a_bf = _alloc(nl, (128, K), nl.bfloat16, nl.sbuf, base, True)
                    b_bf = _alloc(nl, (128, K), nl.bfloat16, nl.sbuf, base + s_bf, True)
                    s = _alloc(nl, (128, 1), nl.float32, nl.sbuf, base + 2 * s_bf, True)
                    inv = _alloc(nl, (128, 1), nl.float32, nl.sbuf, base + 2 * s_bf + 64, True)
                    nisa.dma_copy(dst=a_bf, src=a_hbm[r0 : r0 + 128, 0:K])
                    nisa.dma_copy(dst=b_bf, src=b_hbm[r0 : r0 + 128, 0:K])
                    nisa.tensor_tensor(dst=a_bf, data1=a_bf, data2=b_bf, op=nl.add)
                    nisa.activation_reduce(dst=b_bf, op=nl.square, data=a_bf, reduce_op=nl.add, reduce_res=s)
                    nisa.tensor_scalar(dst=s, data=s, op0=nl.multiply, operand0=inv_k, op1=nl.add, operand1=1e-6)
                    nisa.activation(dst=inv, op=nl.rsqrt, data=s, engine=nisa.engine.scalar)
                    nisa.tensor_tensor(dst=a_bf, data1=a_bf, data2=w_b, op=nl.multiply)
                    nisa.tensor_scalar(dst=a_bf, data=a_bf, op0=nl.multiply, operand0=inv)
                    for ki in nl.static_range(k_tiles):
                        tp = _alloc(nl, (128, 128), nl.float32, nl.psum, 0, True)
                        nisa.nc_transpose(dst=tp, data=a_bf[0:128, ki * 128 : (ki + 1) * 128], engine=nisa.engine.tensor)
                        nisa.tensor_copy(dst=xts[ki][0:128, mb * 128 : (mb + 1) * 128], src=tp)
                for ng in nl.static_range(n_groups):
                    accs = [[_alloc(nl, (128, 512), nl.float32, nl.psum, (mb * nb_cnt + nb) * 2048, True) for nb in range(nb_cnt)] for mb in range(mb_cnt)]
                    for ki in nl.static_range(k_tiles):
                        for mb in nl.static_range(mb_cnt):
                            for nb in nl.static_range(nb_cnt):
                                nisa.nc_matmul(
                                    dst=accs[mb][nb],
                                    stationary=xts[ki][0:128, mb * 128 : (mb + 1) * 128],
                                    moving=w_mat_s[ki][0:128, ng * n_w + nb * 512 : ng * n_w + (nb + 1) * 512],
                                    accumulate=(ki != 0),
                                )
                    for mb in nl.static_range(mb_cnt):
                        r0 = (mg * mb_cnt + mb) * 128
                        out_row = _alloc(nl, (128, n_w), nl.bfloat16, nl.sbuf, base + 2 * s_bf + 256, True)
                        for nb in nl.static_range(nb_cnt):
                            nisa.tensor_copy(dst=out_row[0:128, nb * 512 : (nb + 1) * 512], src=accs[mb][nb])
                        nisa.dma_copy(dst=y_hbm[r0 : r0 + 128, ng * n_w : (ng + 1) * n_w], src=out_row)
            return y_hbm
    else:
        def kernel(a_hbm, b_hbm, w_rms_hbm, w_mat_hbm):
            y_hbm = nl.ndarray((M, N), dtype=nl.bfloat16, buffer=nl.shared_hbm)
            w_s = nl.ndarray((1, K), dtype=nl.bfloat16, buffer=nl.sbuf)
            w_b = nl.ndarray((128, K), dtype=nl.bfloat16, buffer=nl.sbuf)
            nisa.dma_copy(dst=w_s, src=w_rms_hbm)
            for q in nl.static_range(4):
                nisa.nc_stream_shuffle(dst=w_b[q * 32 : (q + 1) * 32, 0:K], src=w_s, shuffle_mask=[0] * 32)
            w_mat_s = nl.ndarray((128, k_tiles, N), dtype=nl.bfloat16, buffer=nl.sbuf)
            for ki in nl.affine_range(k_tiles):
                nisa.dma_copy(dst=w_mat_s[0:128, ki, 0:N], src=w_mat_hbm[ki * 128 : (ki + 1) * 128, 0:N])
            for mg in nl.affine_range(m_groups):
                xts = nl.ndarray((128, k_tiles, mb_cnt * 128), dtype=nl.bfloat16, buffer=nl.sbuf)
                for mb in nl.static_range(mb_cnt):
                    r0 = (mg * mb_cnt + mb) * 128
                    a_bf = nl.ndarray((128, K), dtype=nl.bfloat16, buffer=nl.sbuf)
                    b_bf = nl.ndarray((128, K), dtype=nl.bfloat16, buffer=nl.sbuf)
                    s = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf)
                    inv = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf)
                    nisa.dma_copy(dst=a_bf, src=a_hbm[r0 : r0 + 128, 0:K])
                    nisa.dma_copy(dst=b_bf, src=b_hbm[r0 : r0 + 128, 0:K])
                    nisa.tensor_tensor(dst=a_bf, data1=a_bf, data2=b_bf, op=nl.add)
                    nisa.activation_reduce(dst=b_bf, op=nl.square, data=a_bf, reduce_op=nl.add, reduce_res=s)
                    nisa.tensor_scalar(dst=s, data=s, op0=nl.multiply, operand0=inv_k, op1=nl.add, operand1=1e-6)
                    nisa.activation(dst=inv, op=nl.rsqrt, data=s, engine=nisa.engine.scalar)
                    nisa.tensor_tensor(dst=a_bf, data1=a_bf, data2=w_b, op=nl.multiply)
                    nisa.tensor_scalar(dst=a_bf, data=a_bf, op0=nl.multiply, operand0=inv)
                    for ki in nl.static_range(k_tiles):
                        tp = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum)
                        nisa.nc_transpose(dst=tp, data=a_bf[0:128, ki * 128 : (ki + 1) * 128], engine=nisa.engine.tensor)
                        nisa.tensor_copy(dst=xts[0:128, ki, mb * 128 : (mb + 1) * 128], src=tp)
                for ng in nl.static_range(n_groups):
                    accs = [[nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum) for _ in range(nb_cnt)] for _ in range(mb_cnt)]
                    for ki in nl.static_range(k_tiles):
                        for mb in nl.static_range(mb_cnt):
                            for nb in nl.static_range(nb_cnt):
                                nisa.nc_matmul(
                                    dst=accs[mb][nb],
                                    stationary=xts[0:128, ki, mb * 128 : (mb + 1) * 128],
                                    moving=w_mat_s[0:128, ki, ng * n_w + nb * 512 : ng * n_w + (nb + 1) * 512],
                                    accumulate=(ki != 0),
                                )
                    for mb in nl.static_range(mb_cnt):
                        r0 = (mg * mb_cnt + mb) * 128
                        out_row = nl.ndarray((128, n_w), dtype=nl.bfloat16, buffer=nl.sbuf)
                        for nb in nl.static_range(nb_cnt):
                            nisa.tensor_copy(dst=out_row[0:128, nb * 512 : (nb + 1) * 512], src=accs[mb][nb])
                        nisa.dma_copy(dst=y_hbm[r0 : r0 + 128, ng * n_w : (ng + 1) * n_w], src=out_row)
            return y_hbm

    kernel.__name__ = f"roofline_add_rmsnorm_matmul_{M}x{K}x{N}"
    return nki.jit(kernel)


# ---------------------------------------------------------------------------
# 5. Fused BatchMatmul + Softmax (K[bi] hoist + activation_reduce(exp) + BF16 out)
# ---------------------------------------------------------------------------
def _make_roofline_bmm_softmax(nki, nl, nisa, B: int, M: int, N: int, K: int, *, use_sim: bool):
    m_tiles = M // 128
    n_tiles = N // 512

    def kernel(q_hbm, k_hbm):
        out_hbm = nl.ndarray((B, M, N), dtype=nl.bfloat16, buffer=nl.shared_hbm)
        for bi in nl.affine_range(B):
            k_s = _alloc(nl, (K, N), nl.bfloat16, nl.sbuf, 0, use_sim)
            nisa.dma_copy(dst=k_s, src=k_hbm[bi, 0:K, 0:N])
            b1 = N * 2 + 256
            for mi in nl.affine_range(m_tiles):
                q_s = _alloc(nl, (128, K), nl.bfloat16, nl.sbuf, b1, use_sim)
                q_tp = _alloc(nl, (K, 128), nl.float32, nl.psum, 0, use_sim)
                q_ts = _alloc(nl, (K, 128), nl.bfloat16, nl.sbuf, b1 + 512, use_sim)
                nisa.dma_copy(dst=q_s, src=q_hbm[bi, mi * 128 : (mi + 1) * 128, 0:K])
                nisa.nc_transpose(dst=q_tp, data=q_s, engine=nisa.engine.tensor)
                nisa.tensor_copy(dst=q_ts, src=q_tp)
                s_all = _alloc(nl, (128, N), nl.float32, nl.sbuf, b1 + 1024, use_sim)
                for nb in nl.static_range(n_tiles):
                    s_p = _alloc(nl, (128, 512), nl.float32, nl.psum, 2048, use_sim)
                    nisa.nc_matmul(dst=s_p, stationary=q_ts, moving=k_s[0:K, nb * 512 : (nb + 1) * 512], accumulate=False)
                    nisa.tensor_copy(dst=s_all[0:128, nb * 512 : (nb + 1) * 512], src=s_p)
                b2 = b1 + 1024 + N * 4 + 256
                m_s = _alloc(nl, (128, 1), nl.float32, nl.sbuf, b2, use_sim)
                neg_m = _alloc(nl, (128, 1), nl.float32, nl.sbuf, b2 + 64, use_sim)
                e_s = _alloc(nl, (128, N), nl.float32, nl.sbuf, b2 + 128, use_sim)
                l_s = _alloc(nl, (128, 1), nl.float32, nl.sbuf, b2 + 128 + N * 4, use_sim)
                inv_l = _alloc(nl, (128, 1), nl.float32, nl.sbuf, b2 + 192 + N * 4, use_sim)
                y_bf = _alloc(nl, (128, N), nl.bfloat16, nl.sbuf, b2 + 256 + N * 4, use_sim)
                nisa.tensor_reduce(dst=m_s, op=nl.maximum, data=s_all, axis=1, keepdims=True)
                nisa.tensor_scalar(dst=neg_m, data=m_s, op0=nl.multiply, operand0=-1.0)
                nisa.activation_reduce(dst=e_s, op=nl.exp, data=s_all, bias=neg_m, reduce_op=nl.add, reduce_res=l_s)
                nisa.reciprocal(dst=inv_l, data=l_s)
                nisa.tensor_scalar(dst=y_bf, data=e_s, op0=nl.multiply, operand0=inv_l)
                nisa.dma_copy(dst=out_hbm[bi, mi * 128 : (mi + 1) * 128, 0:N], src=y_bf)
        return out_hbm

    kernel.__name__ = f"roofline_bmm_softmax_{B}x{M}x{N}x{K}"
    return nki.jit(kernel)


# ---------------------------------------------------------------------------
# 6. Fused Online SDPA (kv=1024/2048 single-pass & 2-pass + activation_reduce)
# ---------------------------------------------------------------------------
def _make_roofline_sdpa(nki, nl, nisa, S: int, D: int = 128, *, use_sim: bool = False):
    kv_w = 512 if use_sim else min(S, 2048)
    kv_blocks = S // kv_w
    n_512 = kv_w // 512
    n_128 = kv_w // 128
    q_unroll = 1 if (use_sim or kv_blocks == 1) else 2
    q_groups = S // (128 * q_unroll)
    scale = 1.0 / math.sqrt(float(D))

    if kv_blocks == 1:
        def kernel(q_hbm, k_t_hbm, v_hbm):
            o_hbm = nl.ndarray((S, D), dtype=nl.bfloat16, buffer=nl.shared_hbm)
            k_blk = _alloc(nl, (D, kv_w), nl.bfloat16, nl.sbuf, 0, use_sim)
            nisa.dma_copy(dst=k_blk, src=k_t_hbm[0:D, 0:kv_w])
            v_off = kv_w * 2 + 256
            v_blks = [_alloc(nl, (128, D), nl.bfloat16, nl.sbuf, v_off + j * (D * 2), use_sim) for j in range(n_128)]
            for j in nl.static_range(n_128):
                nisa.dma_copy(dst=v_blks[j], src=v_hbm[j * 128 : (j + 1) * 128, 0:D])
            b0 = v_off + n_128 * (D * 2) + 256
            for qi in nl.affine_range(S // 128):
                q_s = _alloc(nl, (128, D), nl.bfloat16, nl.sbuf, b0, use_sim)
                q_tp = _alloc(nl, (D, 128), nl.float32, nl.psum, 0, use_sim)
                q_ts = _alloc(nl, (D, 128), nl.bfloat16, nl.sbuf, b0 + 512, use_sim)
                nisa.dma_copy(dst=q_s, src=q_hbm[qi * 128 : (qi + 1) * 128, 0:D])
                nisa.nc_transpose(dst=q_tp, data=q_s, engine=nisa.engine.tensor)
                nisa.tensor_copy(dst=q_ts, src=q_tp)
                s_s = _alloc(nl, (128, kv_w), nl.float32, nl.sbuf, b0 + 1024, use_sim)
                for nb in nl.static_range(n_512):
                    s_p = _alloc(nl, (128, 512), nl.float32, nl.psum, 2048, use_sim)
                    nisa.nc_matmul(dst=s_p, stationary=q_ts, moving=k_blk[0:D, nb * 512 : (nb + 1) * 512], accumulate=False)
                    nisa.tensor_scalar(dst=s_s[0:128, nb * 512 : (nb + 1) * 512], data=s_p, op0=nl.multiply, operand0=scale)
                b1 = b0 + 1024 + kv_w * 4 + 256
                m_s = _alloc(nl, (128, 1), nl.float32, nl.sbuf, b1, use_sim)
                neg_m = _alloc(nl, (128, 1), nl.float32, nl.sbuf, b1 + 64, use_sim)
                p_bf = _alloc(nl, (128, kv_w), nl.bfloat16, nl.sbuf, b1 + 128, use_sim)
                l_s = _alloc(nl, (128, 1), nl.float32, nl.sbuf, b1 + 128 + kv_w * 2, use_sim)
                inv_l = _alloc(nl, (128, 1), nl.float32, nl.sbuf, b1 + 192 + kv_w * 2, use_sim)
                nisa.tensor_reduce(dst=m_s, op=nl.maximum, data=s_s, axis=1, keepdims=True)
                nisa.tensor_scalar(dst=neg_m, data=m_s, op0=nl.multiply, operand0=-1.0)
                nisa.activation_reduce(dst=p_bf, op=nl.exp, data=s_s, bias=neg_m, reduce_op=nl.add, reduce_res=l_s)
                nisa.reciprocal(dst=inv_l, data=l_s)
                pv_p = _alloc(nl, (128, D), nl.float32, nl.psum, 4096, use_sim)
                b2 = b1 + 256 + kv_w * 2
                for j in nl.static_range(n_128):
                    p_tp = _alloc(nl, (128, 128), nl.float32, nl.psum, 6144, use_sim)
                    p_ts = _alloc(nl, (128, 128), nl.bfloat16, nl.sbuf, b2, use_sim)
                    nisa.nc_transpose(dst=p_tp, data=p_bf[0:128, j * 128 : (j + 1) * 128], engine=nisa.engine.tensor)
                    nisa.tensor_copy(dst=p_ts, src=p_tp)
                    nisa.nc_matmul(dst=pv_p, stationary=p_ts, moving=v_blks[j], accumulate=(j != 0))
                o_bf = _alloc(nl, (128, D), nl.bfloat16, nl.sbuf, b2 + 512, use_sim)
                nisa.tensor_scalar(dst=o_bf, data=pv_p, op0=nl.multiply, operand0=inv_l)
                nisa.dma_copy(dst=o_hbm[qi * 128 : (qi + 1) * 128, 0:D], src=o_bf)
            return o_hbm
    else:
        def kernel(q_hbm, k_t_hbm, v_hbm):
            o_hbm = nl.ndarray((S, D), dtype=nl.bfloat16, buffer=nl.shared_hbm)
            for qg in nl.affine_range(q_groups):
                q_ts = [nl.ndarray((D, 128), dtype=nl.bfloat16, buffer=nl.sbuf) for _ in range(q_unroll)]
                m_run = [nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf) for _ in range(q_unroll)]
                l_run = [nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf) for _ in range(q_unroll)]
                o_run = [nl.ndarray((128, D), dtype=nl.float32, buffer=nl.sbuf) for _ in range(q_unroll)]
                for u in nl.static_range(q_unroll):
                    qi = qg * q_unroll + u
                    q_s = nl.ndarray((128, D), dtype=nl.bfloat16, buffer=nl.sbuf)
                    q_tp = nl.ndarray((D, 128), dtype=nl.float32, buffer=nl.psum)
                    nisa.dma_copy(dst=q_s, src=q_hbm[qi * 128 : (qi + 1) * 128, 0:D])
                    nisa.nc_transpose(dst=q_tp, data=q_s, engine=nisa.engine.tensor)
                    nisa.tensor_copy(dst=q_ts[u], src=q_tp)
                    nisa.memset(dst=m_run[u], value=-1e30, engine=nisa.engine.vector)
                    nisa.memset(dst=l_run[u], value=0.0, engine=nisa.engine.vector)
                    nisa.memset(dst=o_run[u], value=0.0, engine=nisa.engine.vector)
                for kb in nl.affine_range(kv_blocks):
                    k_blk = nl.ndarray((D, kv_w), dtype=nl.bfloat16, buffer=nl.sbuf)
                    nisa.dma_copy(dst=k_blk, src=k_t_hbm[0:D, kb * kv_w : (kb + 1) * kv_w])
                    v_blks = [nl.ndarray((128, D), dtype=nl.bfloat16, buffer=nl.sbuf) for _ in range(n_128)]
                    for j in nl.static_range(n_128):
                        nisa.dma_copy(dst=v_blks[j], src=v_hbm[(kb * n_128 + j) * 128 : (kb * n_128 + j + 1) * 128, 0:D])
                    for u in nl.static_range(q_unroll):
                        s_s = nl.ndarray((128, kv_w), dtype=nl.float32, buffer=nl.sbuf)
                        for nb in nl.static_range(n_512):
                            s_p = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum)
                            nisa.nc_matmul(dst=s_p, stationary=q_ts[u], moving=k_blk[0:D, nb * 512 : (nb + 1) * 512], accumulate=False)
                            nisa.tensor_scalar(dst=s_s[0:128, nb * 512 : (nb + 1) * 512], data=s_p, op0=nl.multiply, operand0=scale)
                        m_blk = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf)
                        m_new = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf)
                        m_diff = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf)
                        alpha = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf)
                        neg_m = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf)
                        p_bf = nl.ndarray((128, kv_w), dtype=nl.bfloat16, buffer=nl.sbuf)
                        l_blk = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf)
                        nisa.tensor_reduce(dst=m_blk, op=nl.maximum, data=s_s, axis=1, keepdims=True)
                        nisa.tensor_tensor(dst=m_new, data1=m_run[u], data2=m_blk, op=nl.maximum)
                        nisa.tensor_tensor(dst=m_diff, data1=m_run[u], data2=m_new, op=nl.subtract)
                        nisa.activation(dst=alpha, op=nl.exp, data=m_diff, engine=nisa.engine.scalar)
                        nisa.tensor_scalar(dst=neg_m, data=m_new, op0=nl.multiply, operand0=-1.0)
                        nisa.activation_reduce(dst=p_bf, op=nl.exp, data=s_s, bias=neg_m, reduce_op=nl.add, reduce_res=l_blk)
                        nisa.tensor_tensor(dst=l_run[u], data1=l_run[u], data2=alpha, op=nl.multiply)
                        nisa.tensor_tensor(dst=l_run[u], data1=l_run[u], data2=l_blk, op=nl.add)
                        nisa.tensor_scalar(dst=o_run[u], data=o_run[u], op0=nl.multiply, operand0=alpha)
                        pv_p = nl.ndarray((128, D), dtype=nl.float32, buffer=nl.psum)
                        for j in nl.static_range(n_128):
                            p_tp = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum)
                            p_ts = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf)
                            nisa.nc_transpose(dst=p_tp, data=p_bf[0:128, j * 128 : (j + 1) * 128], engine=nisa.engine.tensor)
                            nisa.tensor_copy(dst=p_ts, src=p_tp)
                            nisa.nc_matmul(dst=pv_p, stationary=p_ts, moving=v_blks[j], accumulate=(j != 0))
                        pv_s = nl.ndarray((128, D), dtype=nl.float32, buffer=nl.sbuf)
                        nisa.tensor_copy(dst=pv_s, src=pv_p)
                        nisa.tensor_tensor(dst=o_run[u], data1=o_run[u], data2=pv_s, op=nl.add)
                        nisa.tensor_copy(dst=m_run[u], src=m_new)
                for u in nl.static_range(q_unroll):
                    qi = qg * q_unroll + u
                    inv_l = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf)
                    o_bf = nl.ndarray((128, D), dtype=nl.bfloat16, buffer=nl.sbuf)
                    nisa.reciprocal(dst=inv_l, data=l_run[u])
                    nisa.tensor_scalar(dst=o_bf, data=o_run[u], op0=nl.multiply, operand0=inv_l)
                    nisa.dma_copy(dst=o_hbm[qi * 128 : (qi + 1) * 128, 0:D], src=o_bf)
            return o_hbm

    kernel.__name__ = f"roofline_sdpa_kv{kv_w}_{S}x{D}"
    return nki.jit(kernel)


# ---------------------------------------------------------------------------
# 7. Qwen3 GQA (KV-head group reuse + single-pass S<=2048 K/V hoist)
# ---------------------------------------------------------------------------
def _make_roofline_gqa(nki, nl, nisa, H_q: int, H_kv: int, S: int, D: int = 128, *, use_sim: bool = False):
    G = H_q // H_kv
    q_tiles = S // 128
    n_512 = S // 512
    n_128 = S // 128
    scale = 1.0 / math.sqrt(float(D))

    def kernel(q_hbm, k_t_hbm, v_hbm):
        o_hbm = nl.ndarray((H_q, S, D), dtype=nl.bfloat16, buffer=nl.shared_hbm)
        for hkv in nl.affine_range(H_kv):
            k_blk = _alloc(nl, (D, S), nl.bfloat16, nl.sbuf, 0, use_sim)
            nisa.dma_copy(dst=k_blk, src=k_t_hbm[hkv, 0:D, 0:S])
            v_off = S * 2 + 256
            v_blks = [_alloc(nl, (128, D), nl.bfloat16, nl.sbuf, v_off + j * (D * 2), use_sim) for j in range(n_128)]
            for j in nl.static_range(n_128):
                nisa.dma_copy(dst=v_blks[j], src=v_hbm[hkv, j * 128 : (j + 1) * 128, 0:D])
            b0 = v_off + n_128 * (D * 2) + 256
            for g in nl.static_range(G):
                hq = hkv * G + g
                for qi in nl.affine_range(q_tiles):
                    q_s = _alloc(nl, (128, D), nl.bfloat16, nl.sbuf, b0, use_sim)
                    q_tp = _alloc(nl, (D, 128), nl.float32, nl.psum, 0, use_sim)
                    q_ts = _alloc(nl, (D, 128), nl.bfloat16, nl.sbuf, b0 + 512, use_sim)
                    nisa.dma_copy(dst=q_s, src=q_hbm[hq, qi * 128 : (qi + 1) * 128, 0:D])
                    nisa.nc_transpose(dst=q_tp, data=q_s, engine=nisa.engine.tensor)
                    nisa.tensor_copy(dst=q_ts, src=q_tp)
                    s_s = _alloc(nl, (128, S), nl.float32, nl.sbuf, b0 + 1024, use_sim)
                    for nb in nl.static_range(n_512):
                        s_p = _alloc(nl, (128, 512), nl.float32, nl.psum, 2048, use_sim)
                        nisa.nc_matmul(dst=s_p, stationary=q_ts, moving=k_blk[0:D, nb * 512 : (nb + 1) * 512], accumulate=False)
                        nisa.tensor_scalar(dst=s_s[0:128, nb * 512 : (nb + 1) * 512], data=s_p, op0=nl.multiply, operand0=scale)
                    b1 = b0 + 1024 + S * 4 + 256
                    m_s = _alloc(nl, (128, 1), nl.float32, nl.sbuf, b1, use_sim)
                    neg_m = _alloc(nl, (128, 1), nl.float32, nl.sbuf, b1 + 64, use_sim)
                    p_bf = _alloc(nl, (128, S), nl.bfloat16, nl.sbuf, b1 + 128, use_sim)
                    l_s = _alloc(nl, (128, 1), nl.float32, nl.sbuf, b1 + 128 + S * 2, use_sim)
                    inv_l = _alloc(nl, (128, 1), nl.float32, nl.sbuf, b1 + 192 + S * 2, use_sim)
                    nisa.tensor_reduce(dst=m_s, op=nl.maximum, data=s_s, axis=1, keepdims=True)
                    nisa.tensor_scalar(dst=neg_m, data=m_s, op0=nl.multiply, operand0=-1.0)
                    nisa.activation_reduce(dst=p_bf, op=nl.exp, data=s_s, bias=neg_m, reduce_op=nl.add, reduce_res=l_s)
                    nisa.reciprocal(dst=inv_l, data=l_s)
                    pv_p = _alloc(nl, (128, D), nl.float32, nl.psum, 4096, use_sim)
                    b2 = b1 + 256 + S * 2
                    for j in nl.static_range(n_128):
                        p_tp = _alloc(nl, (128, 128), nl.float32, nl.psum, 6144, use_sim)
                        p_ts = _alloc(nl, (128, 128), nl.bfloat16, nl.sbuf, b2, use_sim)
                        nisa.nc_transpose(dst=p_tp, data=p_bf[0:128, j * 128 : (j + 1) * 128], engine=nisa.engine.tensor)
                        nisa.tensor_copy(dst=p_ts, src=p_tp)
                        nisa.nc_matmul(dst=pv_p, stationary=p_ts, moving=v_blks[j], accumulate=(j != 0))
                    o_bf = _alloc(nl, (128, D), nl.bfloat16, nl.sbuf, b2 + 512, use_sim)
                    nisa.tensor_scalar(dst=o_bf, data=pv_p, op0=nl.multiply, operand0=inv_l)
                    nisa.dma_copy(dst=o_hbm[hq, qi * 128 : (qi + 1) * 128, 0:D], src=o_bf)
        return o_hbm

    kernel.__name__ = f"roofline_gqa_{H_q}x{H_kv}_{S}x{D}"
    return nki.jit(kernel)


# ---------------------------------------------------------------------------
# 8. Fused AdamW (DeepSeek-MoE-16B 11008x2048 FP32, in-place low-SBUF)
# ---------------------------------------------------------------------------
def _make_roofline_adamw(
    nki, nl, nisa, R: int, C: int, *, use_sim: bool,
    lr: float = 1e-3, beta1: float = 0.9, beta2: float = 0.999,
    eps: float = 1e-8, wd: float = 0.01, step: int = 10,
):
    tile_c = C if use_sim else 1024
    r_tiles = R // 128
    c_tiles = C // tile_c
    bc1 = 1.0 - (beta1 ** step)
    bc2 = 1.0 - (beta2 ** step)
    step_size = -lr / bc1
    inv_bc2 = 1.0 / bc2
    decay = 1.0 - lr * wd
    one_m_b1 = 1.0 - beta1
    one_m_b2 = 1.0 - beta2
    sb = tile_c * 4

    def kernel(p_hbm, g_hbm, m_hbm, v_hbm):
        p_out = nl.ndarray((R, C), dtype=nl.float32, buffer=nl.shared_hbm)
        m_out = nl.ndarray((R, C), dtype=nl.float32, buffer=nl.shared_hbm)
        v_out = nl.ndarray((R, C), dtype=nl.float32, buffer=nl.shared_hbm)
        for ri in nl.affine_range(r_tiles):
            r0 = ri * 128
            for ci in nl.affine_range(c_tiles):
                c0 = ci * tile_c
                p_s = _alloc(nl, (128, tile_c), nl.float32, nl.sbuf, 0, use_sim)
                g_s = _alloc(nl, (128, tile_c), nl.float32, nl.sbuf, sb, use_sim)
                m_s = _alloc(nl, (128, tile_c), nl.float32, nl.sbuf, 2 * sb, use_sim)
                v_s = _alloc(nl, (128, tile_c), nl.float32, nl.sbuf, 3 * sb, use_sim)
                tmp = _alloc(nl, (128, tile_c), nl.float32, nl.sbuf, 4 * sb, use_sim)
                nisa.dma_copy(dst=p_s, src=p_hbm[r0 : r0 + 128, c0 : c0 + tile_c])
                nisa.dma_copy(dst=g_s, src=g_hbm[r0 : r0 + 128, c0 : c0 + tile_c])
                nisa.dma_copy(dst=m_s, src=m_hbm[r0 : r0 + 128, c0 : c0 + tile_c])
                nisa.dma_copy(dst=v_s, src=v_hbm[r0 : r0 + 128, c0 : c0 + tile_c])

                nisa.tensor_scalar(dst=m_s, data=m_s, op0=nl.multiply, operand0=beta1)
                nisa.tensor_scalar(dst=tmp, data=g_s, op0=nl.multiply, operand0=one_m_b1)
                nisa.tensor_tensor(dst=m_s, data1=m_s, data2=tmp, op=nl.add)
                nisa.dma_copy(dst=m_out[r0 : r0 + 128, c0 : c0 + tile_c], src=m_s)

                nisa.tensor_tensor(dst=g_s, data1=g_s, data2=g_s, op=nl.multiply)
                nisa.tensor_scalar(dst=g_s, data=g_s, op0=nl.multiply, operand0=one_m_b2)
                nisa.tensor_scalar(dst=v_s, data=v_s, op0=nl.multiply, operand0=beta2)
                nisa.tensor_tensor(dst=v_s, data1=v_s, data2=g_s, op=nl.add)
                nisa.dma_copy(dst=v_out[r0 : r0 + 128, c0 : c0 + tile_c], src=v_s)

                nisa.tensor_scalar(dst=tmp, data=v_s, op0=nl.multiply, operand0=inv_bc2)
                nisa.activation(dst=g_s, op=nl.sqrt, data=tmp, engine=nisa.engine.scalar)
                nisa.tensor_scalar(dst=g_s, data=g_s, op0=nl.add, operand0=eps)
                nisa.reciprocal(dst=tmp, data=g_s)

                nisa.tensor_tensor(dst=tmp, data1=m_s, data2=tmp, op=nl.multiply)
                nisa.tensor_scalar(dst=tmp, data=tmp, op0=nl.multiply, operand0=step_size)
                nisa.tensor_scalar(dst=p_s, data=p_s, op0=nl.multiply, operand0=decay)
                nisa.tensor_tensor(dst=p_s, data1=p_s, data2=tmp, op=nl.add)
                nisa.dma_copy(dst=p_out[r0 : r0 + 128, c0 : c0 + tile_c], src=p_s)
        return p_out, m_out, v_out

    kernel.__name__ = f"roofline_adamw_{R}x{C}"
    return nki.jit(kernel)


def run_benchmarks(use_sim: bool) -> dict[str, Any]:
    nki, nl, nisa, sim_mod = _load_backend(use_sim)
    rng = np.random.default_rng(2026)
    dev = None if use_sim else _neuron_device()
    benches: dict[str, dict[str, Any]] = {}

    if not use_sim:
        import torch  # type: ignore[import-not-found]

    # 1. BF16 GEMM (N-outer 4x2 B-strip SBUF residency)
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
            err = float(np.max(np.abs(got - (a_q @ b_q))))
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

    # 2. Falcon-40B BatchMatmul (B=16, 4096x4096x64)
    B_b, M_b, N_b, K_b = (2, 256, 512, 64) if use_sim else (16, 4096, 4096, 64)
    k_bmm = _make_roofline_bmm(nki, nl, nisa, B_b, M_b, N_b, K_b, use_sim=use_sim)
    ab_np = (rng.standard_normal((B_b, M_b, K_b)) * 0.05).astype(np.float32)
    bb_np = (rng.standard_normal((B_b, K_b, N_b)) * 0.05).astype(np.float32)
    if use_sim:
        sim = sim_mod.NeuronCoreSim(nc_arch="nc_v2")
        with sim.activate():
            out_t = k_bmm(
                sim_mod.as_hbm_tensor(np.transpose(ab_np, (0, 2, 1)), nl.bfloat16),
                sim_mod.as_hbm_tensor(bb_np, nl.bfloat16),
            )
        got = sim_mod.to_numpy_fp32(out_t).astype(np.float64)
        err = float(np.max(np.abs(got - (ab_np @ bb_np))))
        benches["falcon_bmm"] = {"passed": bool(err < 2e-2), "shape": [B_b, M_b, N_b, K_b], "max_abs_err": err}
    else:
        Ab = torch.tensor(ab_np, dtype=torch.bfloat16, device=dev)
        AbT = Ab.transpose(1, 2).contiguous()
        Bb = torch.tensor(bb_np, dtype=torch.bfloat16, device=dev)
        y_nki, ms_nki = _bench_device(k_bmm, AbT, Bb, warmup=5, iters=20)
        y_pt, ms_pt = _bench_device(lambda a, b: torch.bmm(a, b), Ab, Bb, warmup=5, iters=20)
        err = float((y_nki.float() - y_pt.float()).abs().max())
        flops = 2.0 * B_b * M_b * N_b * K_b
        tf = flops / (ms_nki * 1e-3) / 1e12
        benches["falcon_bmm"] = {
            "passed": bool((not torch.isnan(y_nki).any()) and err < 0.02),
            "shape": [B_b, M_b, N_b, K_b],
            "latency_ms": round(ms_nki, 4),
            "tflops": round(tf, 2),
            "eager_latency_ms": round(ms_pt, 4),
            "speedup_vs_eager": round(ms_pt / ms_nki, 2),
            "max_diff_vs_pt": round(err, 6),
        }

    # 3. RMSNorm BF16 I/O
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
        benches["rmsnorm_bf16_io"] = {"passed": bool(err < 5e-2), "shape": [R_rms, D_rms], "max_abs_err": err}
    else:
        X = torch.tensor(x_np, dtype=torch.bfloat16, device=dev)
        W = torch.tensor(w_np, dtype=torch.bfloat16, device=dev)

        def pt_rms(x, w):
            return (x.float() * torch.rsqrt(x.float().pow(2).mean(dim=-1, keepdim=True) + 1e-6)).to(torch.bfloat16) * w

        y_nki, ms_nki = _bench_device(k_rms, X, W)
        y_pt, ms_pt = _bench_device(pt_rms, X, W)
        err = float((y_nki.float() - y_pt.float()).abs().max())
        tot_bytes = 2.0 * R_rms * D_rms * 2.0 + D_rms * 2.0
        gbps = tot_bytes / (ms_nki * 1e-3) / 1e9
        benches["rmsnorm_bf16_io"] = {
            "passed": bool((not torch.isnan(y_nki).any()) and err < 0.1),
            "shape": [R_rms, D_rms],
            "latency_ms": round(ms_nki, 4),
            "hbm_gbps": round(gbps, 1),
            "pct_hbm_peak": round(100.0 * gbps / NCV2_PEAK_HBM_GBPS, 1),
            "eager_latency_ms": round(ms_pt, 4),
            "speedup_vs_eager": round(ms_pt / ms_nki, 2),
            "max_diff_vs_pt": round(err, 6),
        }

    # 4. Fused Add + RMSNorm + Matmul (Qwen3 4096x1024x2048)
    M_f, K_f, N_f = (128, 256, 512) if use_sim else (4096, 1024, 2048)
    k_arm = _make_roofline_add_rmsnorm_matmul(nki, nl, nisa, M_f, K_f, N_f, use_sim=use_sim)
    a_f = (rng.standard_normal((M_f, K_f)) * 0.2).astype(np.float32)
    b_f = (rng.standard_normal((M_f, K_f)) * 0.2).astype(np.float32)
    wr_f = rng.uniform(0.5, 1.5, (1, K_f)).astype(np.float32)
    wm_f = (rng.standard_normal((K_f, N_f)) * 0.05).astype(np.float32)
    if use_sim:
        sim = sim_mod.NeuronCoreSim(nc_arch="nc_v2")
        with sim.activate():
            out_t = k_arm(
                sim_mod.as_hbm_tensor(a_f, nl.bfloat16),
                sim_mod.as_hbm_tensor(b_f, nl.bfloat16),
                sim_mod.as_hbm_tensor(wr_f, nl.bfloat16),
                sim_mod.as_hbm_tensor(wm_f, nl.bfloat16),
            )
        got = sim_mod.to_numpy_fp32(out_t).astype(np.float64)
        res = a_f.astype(np.float64) + b_f.astype(np.float64)
        xn = (res / np.sqrt(np.mean(res * res, axis=1, keepdims=True) + 1e-6)) * wr_f.astype(np.float64)
        err = float(np.max(np.abs(got - (xn @ wm_f.astype(np.float64)))))
        benches["fused_add_rmsnorm_matmul"] = {"passed": bool(err < 0.08), "shape": [M_f, K_f, N_f], "max_abs_err": err}
    else:
        Af = torch.tensor(a_f, dtype=torch.bfloat16, device=dev)
        Bf = torch.tensor(b_f, dtype=torch.bfloat16, device=dev)
        WRf = torch.tensor(wr_f, dtype=torch.bfloat16, device=dev)
        WMf = torch.tensor(wm_f, dtype=torch.bfloat16, device=dev)

        def pt_arm(a, b, wr, wm):
            r = a + b
            xn = (r.float() * torch.rsqrt(r.float().pow(2).mean(dim=-1, keepdim=True) + 1e-6)).to(torch.bfloat16) * wr
            return torch.matmul(xn, wm)

        y_nki, ms_nki = _bench_device(k_arm, Af, Bf, WRf, WMf)
        y_pt, ms_pt = _bench_device(pt_arm, Af, Bf, WRf, WMf)
        err = float((y_nki.float() - y_pt.float()).abs().max())
        flops = 2.0 * M_f * K_f * N_f
        tf = flops / (ms_nki * 1e-3) / 1e12
        benches["fused_add_rmsnorm_matmul"] = {
            "passed": bool((not torch.isnan(y_nki).any()) and err < 0.15),
            "shape": [M_f, K_f, N_f],
            "latency_ms": round(ms_nki, 4),
            "tflops": round(tf, 2),
            "pct_peak_nominal": round(100.0 * tf / NCV2_PEAK_BF16_TFLOPS_NOMINAL, 1),
            "eager_latency_ms": round(ms_pt, 4),
            "speedup_vs_eager": round(ms_pt / ms_nki, 2),
            "max_diff_vs_pt": round(err, 6),
        }

    # 5. Fused BatchMatmul + Softmax
    bs_shapes = [(2, 128, 512, 64)] if use_sim else [(4, 1024, 1024, 64), (16, 2048, 2048, 64)]
    for B_s, M_s, N_s, K_s in bs_shapes:
        k_bs = _make_roofline_bmm_softmax(nki, nl, nisa, B_s, M_s, N_s, K_s, use_sim=use_sim)
        qb_np = (rng.standard_normal((B_s, M_s, K_s)) * 0.2).astype(np.float32)
        kb_np = (rng.standard_normal((B_s, K_s, N_s)) * 0.2).astype(np.float32)
        tag = f"fused_bmm_softmax_{B_s}x{M_s}x{N_s}x{K_s}"
        if use_sim:
            sim = sim_mod.NeuronCoreSim(nc_arch="nc_v2")
            with sim.activate():
                out_t = k_bs(sim_mod.as_hbm_tensor(qb_np, nl.bfloat16), sim_mod.as_hbm_tensor(kb_np, nl.bfloat16))
            got = sim_mod.to_numpy_fp32(out_t).astype(np.float64)
            sc = qb_np.astype(np.float64) @ kb_np.astype(np.float64)
            sc -= np.max(sc, axis=-1, keepdims=True)
            ref = np.exp(sc) / np.sum(np.exp(sc), axis=-1, keepdims=True)
            err = float(np.max(np.abs(got - ref)))
            benches[tag] = {"passed": bool(err < 1e-2), "shape": [B_s, M_s, N_s, K_s], "max_abs_err": err}
        else:
            Qb = torch.tensor(qb_np, dtype=torch.bfloat16, device=dev)
            Kb = torch.tensor(kb_np, dtype=torch.bfloat16, device=dev)

            def pt_bs(q, k):
                return torch.softmax(torch.bmm(q, k).float(), dim=-1).to(torch.bfloat16)

            y_nki, ms_nki = _bench_device(k_bs, Qb, Kb, warmup=6, iters=30)
            y_pt, ms_pt = _bench_device(pt_bs, Qb, Kb, warmup=6, iters=30)
            err = float((y_nki.float() - y_pt.float()).abs().max())
            tot_bytes = (B_s * M_s * K_s + B_s * K_s * N_s + B_s * M_s * N_s) * 2.0
            gbps = tot_bytes / (ms_nki * 1e-3) / 1e9
            benches[tag] = {
                "passed": bool((not torch.isnan(y_nki).any()) and err < 1e-2),
                "shape": [B_s, M_s, N_s, K_s],
                "latency_ms": round(ms_nki, 4),
                "hbm_gbps": round(gbps, 1),
                "eager_latency_ms": round(ms_pt, 4),
                "speedup_vs_eager": round(ms_pt / ms_nki, 2),
                "max_diff_vs_pt": round(err, 6),
            }

    # 6. Fused Online SDPA (kv=1024/2048 single-pass & 2-pass)
    sdpa_lens = [512] if use_sim else [1024, 2048, 4096]
    for S in sdpa_lens:
        D = 128
        k_sdpa = _make_roofline_sdpa(nki, nl, nisa, S, D, use_sim=use_sim)
        q_np = (rng.standard_normal((S, D)) * 0.2).astype(np.float32)
        k_np = (rng.standard_normal((S, D)) * 0.2).astype(np.float32)
        v_np = (rng.standard_normal((S, D)) * 0.2).astype(np.float32)
        if use_sim:
            sim = sim_mod.NeuronCoreSim(nc_arch="nc_v2")
            with sim.activate():
                out_t = k_sdpa(
                    sim_mod.as_hbm_tensor(q_np, nl.bfloat16),
                    sim_mod.as_hbm_tensor(k_np.T, nl.bfloat16),
                    sim_mod.as_hbm_tensor(v_np, nl.bfloat16),
                )
            got = sim_mod.to_numpy_fp32(out_t).astype(np.float64)
            sc = (q_np.astype(np.float64) @ k_np.astype(np.float64).T) / math.sqrt(D)
            sc -= np.max(sc, axis=1, keepdims=True)
            p = np.exp(sc) / np.sum(np.exp(sc), axis=1, keepdims=True)
            err = float(np.max(np.abs(got - (p @ v_np.astype(np.float64)))))
            benches[f"sdpa_opt_S{S}_D{D}"] = {"passed": bool(err < 2e-2), "shape": [S, D], "max_abs_err": err}
        else:
            Q = torch.tensor(q_np, dtype=torch.bfloat16, device=dev)
            Km = torch.tensor(k_np, dtype=torch.bfloat16, device=dev)
            KT = Km.transpose(0, 1).contiguous()
            V = torch.tensor(v_np, dtype=torch.bfloat16, device=dev)

            def pt_sdpa(q, k, v):
                s = torch.matmul(q, k.transpose(0, 1)).float() * (1.0 / math.sqrt(D))
                p = torch.softmax(s, dim=-1).to(torch.bfloat16)
                return torch.matmul(p, v)

            y_nki, ms_nki = _bench_device(k_sdpa, Q, KT, V)
            y_pt, ms_pt = _bench_device(pt_sdpa, Q, Km, V)
            err = float((y_nki.float() - y_pt.float()).abs().max())
            flops = 4.0 * S * S * D
            tf = flops / (ms_nki * 1e-3) / 1e12
            benches[f"sdpa_opt_S{S}_D{D}"] = {
                "passed": bool((not torch.isnan(y_nki).any()) and err < 2e-2),
                "shape": [S, D],
                "latency_ms": round(ms_nki, 4),
                "tflops": round(tf, 2),
                "pct_peak_nominal": round(100.0 * tf / NCV2_PEAK_BF16_TFLOPS_NOMINAL, 1),
                "eager_latency_ms": round(ms_pt, 4),
                "speedup_vs_eager": round(ms_pt / ms_nki, 2),
                "max_diff_vs_pt": round(err, 6),
            }

    # 7. Qwen3 GQA (H_q=16, H_kv=8, S=2048, D=128)
    Hq, Hkv, Sg, Dg = (2, 1, 512, 128) if use_sim else (16, 8, 2048, 128)
    Gg = Hq // Hkv
    k_gqa = _make_roofline_gqa(nki, nl, nisa, Hq, Hkv, Sg, Dg, use_sim=use_sim)
    qg_np = (rng.standard_normal((Hq, Sg, Dg)) * 0.2).astype(np.float32)
    kg_np = (rng.standard_normal((Hkv, Sg, Dg)) * 0.2).astype(np.float32)
    vg_np = (rng.standard_normal((Hkv, Sg, Dg)) * 0.2).astype(np.float32)
    if use_sim:
        sim = sim_mod.NeuronCoreSim(nc_arch="nc_v2")
        with sim.activate():
            out_t = k_gqa(
                sim_mod.as_hbm_tensor(qg_np, nl.bfloat16),
                sim_mod.as_hbm_tensor(np.transpose(kg_np, (0, 2, 1)), nl.bfloat16),
                sim_mod.as_hbm_tensor(vg_np, nl.bfloat16),
            )
        got = sim_mod.to_numpy_fp32(out_t).astype(np.float64)
        k_rep = np.repeat(kg_np, Gg, axis=0).astype(np.float64)
        v_rep = np.repeat(vg_np, Gg, axis=0).astype(np.float64)
        sc = (qg_np.astype(np.float64) @ np.transpose(k_rep, (0, 2, 1))) / math.sqrt(Dg)
        sc -= np.max(sc, axis=-1, keepdims=True)
        p = np.exp(sc) / np.sum(np.exp(sc), axis=-1, keepdims=True)
        err = float(np.max(np.abs(got - (p @ v_rep))))
        benches["qwen3_gqa"] = {"passed": bool(err < 2e-2), "shape": [Hq, Hkv, Sg, Dg], "max_abs_err": err}
    else:
        Qg = torch.tensor(qg_np, dtype=torch.bfloat16, device=dev)
        Kg = torch.tensor(kg_np, dtype=torch.bfloat16, device=dev)
        KgT = Kg.transpose(1, 2).contiguous()
        Vg = torch.tensor(vg_np, dtype=torch.bfloat16, device=dev)

        def pt_gqa(q, k, v):
            k_r = k.repeat_interleave(Gg, dim=0)
            v_r = v.repeat_interleave(Gg, dim=0)
            s = torch.bmm(q, k_r.transpose(1, 2)).float() * (1.0 / math.sqrt(Dg))
            p = torch.softmax(s, dim=-1).to(torch.bfloat16)
            return torch.bmm(p, v_r)

        y_nki, ms_nki = _bench_device(k_gqa, Qg, KgT, Vg, warmup=5, iters=20)
        y_pt, ms_pt = _bench_device(pt_gqa, Qg, Kg, Vg, warmup=5, iters=20)
        err = float((y_nki.float() - y_pt.float()).abs().max())
        flops = 4.0 * Hq * Sg * Sg * Dg
        tf = flops / (ms_nki * 1e-3) / 1e12
        benches["qwen3_gqa"] = {
            "passed": bool((not torch.isnan(y_nki).any()) and err < 2e-2),
            "shape": [Hq, Hkv, Sg, Dg],
            "latency_ms": round(ms_nki, 4),
            "tflops": round(tf, 2),
            "pct_peak_nominal": round(100.0 * tf / NCV2_PEAK_BF16_TFLOPS_NOMINAL, 1),
            "eager_latency_ms": round(ms_pt, 4),
            "speedup_vs_eager": round(ms_pt / ms_nki, 2),
            "max_diff_vs_pt": round(err, 6),
        }

    # 8. Fused AdamW (DeepSeek-MoE-16B 11008x2048 FP32)
    R_aw, C_aw = (128, 512) if use_sim else (11008, 2048)
    k_aw = _make_roofline_adamw(nki, nl, nisa, R_aw, C_aw, use_sim=use_sim)
    p_np = rng.standard_normal((R_aw, C_aw)).astype(np.float32)
    g_np = (rng.standard_normal((R_aw, C_aw)) * 0.1).astype(np.float32)
    m_np = (rng.standard_normal((R_aw, C_aw)) * 0.05).astype(np.float32)
    v_np = (np.abs(rng.standard_normal((R_aw, C_aw))) * 0.05 + 1e-4).astype(np.float32)
    if use_sim:
        sim = sim_mod.NeuronCoreSim(nc_arch="nc_v2")
        with sim.activate():
            po, mo, vo = k_aw(
                sim_mod.as_hbm_tensor(p_np, nl.float32),
                sim_mod.as_hbm_tensor(g_np, nl.float32),
                sim_mod.as_hbm_tensor(m_np, nl.float32),
                sim_mod.as_hbm_tensor(v_np, nl.float32),
            )
        got_p = sim_mod.to_numpy_fp32(po)
        m_ref = 0.9 * m_np + 0.1 * g_np
        v_ref = 0.999 * v_np + 0.001 * (g_np * g_np)
        p_ref = p_np * (1.0 - 1e-3 * 0.01) - (1e-3 / (1.0 - 0.9**10)) * m_ref / (np.sqrt(v_ref / (1.0 - 0.999**10)) + 1e-8)
        err = float(np.max(np.abs(got_p - p_ref)))
        benches["fused_adamw_fp32"] = {"passed": bool(err < 1e-4), "shape": [R_aw, C_aw], "max_abs_err": err}
    else:
        Pt = torch.tensor(p_np, dtype=torch.float32, device=dev)
        Gt = torch.tensor(g_np, dtype=torch.float32, device=dev)
        Mt = torch.tensor(m_np, dtype=torch.float32, device=dev)
        Vt = torch.tensor(v_np, dtype=torch.float32, device=dev)

        def pt_adamw(p, g, m, v):
            m_n = 0.9 * m + 0.1 * g
            v_n = 0.999 * v + 0.001 * (g * g)
            p_n = p * (1.0 - 1e-3 * 0.01) - (1e-3 / (1.0 - 0.9**10)) * m_n / (torch.sqrt(v_n / (1.0 - 0.999**10)) + 1e-8)
            return p_n, m_n, v_n

        (pn, mn, vn), ms_nki = _bench_device(k_aw, Pt, Gt, Mt, Vt, warmup=5, iters=20)
        (pp, mp, vp), ms_pt = _bench_device(pt_adamw, Pt, Gt, Mt, Vt, warmup=5, iters=20)
        err = float((pn - pp).abs().max())
        tot_bytes = 7.0 * R_aw * C_aw * 4.0
        gbps = tot_bytes / (ms_nki * 1e-3) / 1e9
        benches["fused_adamw_fp32"] = {
            "passed": bool((not torch.isnan(pn).any()) and err < 1e-4),
            "shape": [R_aw, C_aw],
            "latency_ms": round(ms_nki, 4),
            "hbm_gbps": round(gbps, 1),
            "pct_hbm_peak": round(100.0 * gbps / NCV2_PEAK_HBM_GBPS, 1),
            "eager_latency_ms": round(ms_pt, 4),
            "speedup_vs_eager": round(ms_pt / ms_nki, 2),
            "max_diff_vs_pt": round(err, 6),
        }

    all_passed = all(v["passed"] for v in benches.values())
    return {
        "mode": "sim" if use_sim else "live_trn1",
        "nc_v2_peak_bf16_tflops_nominal": NCV2_PEAK_BF16_TFLOPS_NOMINAL,
        "nc_v2_peak_bf16_tflops_max": NCV2_PEAK_BF16_TFLOPS_MAX,
        "nc_v2_peak_hbm_gbps": NCV2_PEAK_HBM_GBPS,
        "all_passed": all_passed,
        "benchmarks": benches,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="NKIBench-aligned Trainium trn1 roofline benchmark suite")
    ap.add_argument("--sim", action="store_true", help="Run on physical NKI ISA simulator instead of live trn1")
    ap.add_argument("--output", type=str, default=None, help="Optional JSON output path")
    args = ap.parse_args()
    res = run_benchmarks(use_sim=args.sim)
    text = json.dumps(res, indent=2)
    print(text)
    if args.output:
        pathlib.Path(args.output).write_text(text + "\n")
    return 0 if res["all_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
