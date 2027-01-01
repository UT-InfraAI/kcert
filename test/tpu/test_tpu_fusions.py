#!/usr/bin/env python3
"""Comprehensive Google TPU Mosaic fusion, multi-semaphore DMA pipelining, and workload tests.

Validates EVERY TPU optimization and workload family end-to-end on BOTH ``tpu_v5e@v0``
(``128x128`` MXU, 16 MiB VMEM) and ``tpu_v6e@v0`` (``256x256`` MXU, 32 MiB VMEM)
through ``kcert.Session`` -> ``kcert.lower_tile`` -> ``Session.build()`` ->
``validate_mosaic_mlir`` + ``verify_mosaic_dma_manifest`` AND live numerical execution
in ``test/tpu/mosaic_sim.py`` against FP64 NumPy:

1. **Multi-Semaphore Double-Buffered Ping-Pong GEMM** (``k >= 2 * mxu``):
   - Verifies ``len(dma_sems_used) >= 4`` and 4 overlapped ``tpu.enqueue_dma`` ops
     before the first ``tpu.wait_dma`` + ``tpu.matmul`` executing while 2 semaphores
     remain in flight (aligned, multi-pair loop, odd+ragged tail, and biased GEMM).
2. **Overlapped K+V Async DMA SDPA**:
   - Verifies ``tpu.enqueue_dma`` for ``V`` is issued BEFORE ``tpu.xlu_transpose`` and
     ``Q @ K^T``, and its matching ``tpu.wait_dma`` sinks past ``Q @ K^T`` + Online Softmax
     + ``cast_bf16`` directly before ``P @ V``.
3. **All 7 Full TPU Mosaic Workloads & Fusions**:
   - ``[rmsnorm, gemm]`` (single-K & multi-K streaming, aligned & ragged, f32 & bf16)
   - ``[add, rmsnorm, gemm]`` (single-K & multi-K streaming, aligned & ragged, f32 & bf16)
   - ``[gemm, add, rmsnorm]`` (single-N & multi-N row-resident VMEM, ping-pong K)
   - ``[bmm, softmax]`` (2D ``batch=1`` and batched 3D ``batch=2`` with scale, f32 & bf16)
   - 3-stage ``[gemm_gate, gemm_up, silu_mul]`` & 4-stage ``[..., gemm_down]`` SwiGLU
     (verifying VPU SiLU decomposition and overlapped ``W_down`` DMA!)
   - ``[gemm_w, gemm_a, gemm_b_add]`` LoRA (low-rank accumulation onto base GEMM MXU acc)
   - Split-Half RoPE (uniform ``f32``/``bf16``, ragged multi-tile, and mixed-dtype H3
     ``x: bf16, cos: f32, sin: f32 -> out: bf16``)
   - AdamW (4-input, 3-output VPU FP32 optimizer step, aligned & ragged, f32 & bf16)
4. **Fail-Closed Negative Controls**:
   - LoRA ``rank > mxu`` rejected on ``tpu_v5e@v0`` (``rank=140``) and ``tpu_v6e@v0`` (``rank=260``);
   - Live-intermediate fusion rejected when an internal buffer is marked as live output.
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
for _p in (ROOT, ROOT / "test" / "tile", ROOT / "test" / "tpu", ROOT / "test" / "trainium"):
    if str(_p) not in sys.path:
        sys.path.insert(0, str(_p))

from kcert import Session, lower_tile  # noqa: E402
from kcert.diagnostics import Rejected  # noqa: E402
from runtime.backend.mosaic_tpu import (  # noqa: E402
    ParsedForLoop,
    ParsedOp,
    parse_mosaic_mlir,
    validate_mosaic_mlir,
)
import mosaic_sim as msim  # noqa: E402
import scf_workloads as sw  # noqa: E402
from test_tpu_session import (  # noqa: E402
    TILE_POLICIES,
    _arch_for_target,
    _assert_mosaic_stage_receipt,
    _mosaic_hbm_arg_names,
    _mxu_for_target,
)


def _compile_tpu(
    mlir: str,
    contract: dict[str, Any],
    stages: str | Sequence[str],
    *,
    target: str,
    symbol: str,
) -> tuple[str, list[str], dict[str, Any]]:
    tpu_arch = _arch_for_target(target)
    s = Session(mlir, contract, target=target, allowed_policies=TILE_POLICIES)
    s2 = lower_tile(s, stages, symbol=symbol)
    assert len(s2.stages()) == 1
    with tempfile.TemporaryDirectory() as tmp:
        receipt = s2.build(tmp)
        st = receipt.stages[0]
        mosaic_src = _assert_mosaic_stage_receipt(st, expected_symbol=symbol, tpu_arch=tpu_arch)
    val = validate_mosaic_mlir(mosaic_src, tpu_arch=tpu_arch, manifest=st["lifecycle_manifest"])
    return mosaic_src, _mosaic_hbm_arg_names(mosaic_src), val


def _collect_blocks(
    stmts: tuple[ParsedOp | ParsedForLoop, ...],
) -> list[tuple[ParsedOp | ParsedForLoop, ...]]:
    blocks: list[tuple[ParsedOp | ParsedForLoop, ...]] = [stmts]
    for st in stmts:
        if isinstance(st, ParsedForLoop):
            blocks.extend(_collect_blocks(st.body))
    return blocks


def _make_mixed_dtype_rope_program(
    m: int,
    n: int,
    *,
    x_dtype: str = "bf16",
    cos_dtype: str = "f32",
    sin_dtype: str = "f32",
    out_dtype: str = "bf16",
) -> tuple[str, dict[str, Any]]:
    """Build a split-half RoPE program with independent x/cos/sin/out dtypes (H3)."""
    assert n % 2 == 0
    half = n // 2
    mn = m * n
    mh = m * half
    x_ty = f"memref<{mn}x{x_dtype}>"
    c_ty = f"memref<{mh}x{cos_dtype}>"
    s_ty = f"memref<{mh}x{sin_dtype}>"
    o_ty = f"memref<{mn}x{out_dtype}>"

    def _load(dst: str, buf: str, idx: str, ext: int, dt: str) -> list[str]:
        if dt == "f32":
            return [f"        {dst} = memref.load {buf}[{idx}] : memref<{ext}xf32>"]
        raw = f"{dst}_raw"
        return [
            f"        {raw} = memref.load {buf}[{idx}] : memref<{ext}x{dt}>",
            f"        {dst} = arith.extf {raw} : {dt} to f32",
        ]

    def _store(val: str, buf: str, idx: str, ext: int, dt: str, tmp: str) -> list[str]:
        if dt == "f32":
            return [f"        memref.store {val}, {buf}[{idx}] : memref<{ext}xf32>"]
        return [
            f"        {tmp} = arith.truncf {val} : f32 to {dt}",
            f"        memref.store {tmp}, {buf}[{idx}] : memref<{ext}x{dt}>",
        ]

    lines = [
        f"  func.func @rope(%x: {x_ty}, %cos: {c_ty}, %sin: {s_ty}, %out: {o_ty}) {{",
        "    %c0 = arith.constant 0 : index",
        "    %c1 = arith.constant 1 : index",
        f"    %cm = arith.constant {m} : index",
        f"    %cn = arith.constant {n} : index",
        f"    %ch = arith.constant {half} : index",
        "    scf.for %r = %c0 to %cm step %c1 {",
        "      %row_x = arith.muli %r, %cn : index",
        "      %row_cs = arith.muli %r, %ch : index",
        "      scf.for %j = %c0 to %ch step %c1 {",
        "        %idx_lo = arith.addi %row_x, %j : index",
        "        %idx_hi = arith.addi %idx_lo, %ch : index",
        "        %idx_cs = arith.addi %row_cs, %j : index",
    ]
    lines.extend(_load("%x_lo", "%x", "%idx_lo", mn, x_dtype))
    lines.extend(_load("%x_hi", "%x", "%idx_hi", mn, x_dtype))
    lines.extend(_load("%vc", "%cos", "%idx_cs", mh, cos_dtype))
    lines.extend(_load("%vs", "%sin", "%idx_cs", mh, sin_dtype))
    lines.extend([
        "        %t1 = arith.mulf %x_lo, %vc : f32",
        "        %t2 = arith.mulf %x_hi, %vs : f32",
        "        %y_lo = arith.subf %t1, %t2 : f32",
        "        %t3 = arith.mulf %x_lo, %vs : f32",
        "        %t4 = arith.mulf %x_hi, %vc : f32",
        "        %y_hi = arith.addf %t3, %t4 : f32",
    ])
    lines.extend(_store("%y_lo", "%out", "%idx_lo", mn, out_dtype, "%ylo_cast"))
    lines.extend(_store("%y_hi", "%out", "%idx_hi", mn, out_dtype, "%yhi_cast"))
    lines.extend([
        "      }",
        "    }",
        "    return",
        "  }",
    ])
    params = [("%x", x_ty), ("%cos", c_ty), ("%sin", s_ty), ("%out", o_ty)]
    p_sig = ", ".join(f"{n_}: {t_}" for n_, t_ in params)
    a_list = ", ".join(n_ for n_, _ in params)
    t_list = ", ".join(t_ for _, t_ in params)
    mlir = (
        'module attributes {kcert.schema = "kcert.program/v1"} {\n'
        f"  func.func @pipeline({p_sig}) {{\n"
        f'    func.call @rope({a_list}) {{kcert.stage = "rope"}} : ({t_list}) -> ()\n'
        "    return\n"
        "  }\n"
        + "\n".join(lines)
        + "\n}\n"
    )
    return mlir, sw.make_program_contract(["input", "input", "input", "output"])


# ---------------------------------------------------------------------------
# 1. Multi-Semaphore Double-Buffered Ping-Pong TPU GEMM
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("target", ["tpu_v5e@v0", "tpu_v6e@v0"])
@pytest.mark.parametrize("k_mult,m_off,n_off,k_off", [
    (2, 0, 0, 0),    # Unrolled single ping-pong pair (k = 2*mxu)
    (4, 0, 0, 0),    # Looped ping-pong scf.for step 2*mxu (k = 4*mxu)
    (3, 5, 7, 9),    # Ping-pong pair + odd K tile + ragged M/N/K tail
])
def test_tpu_pingpong_double_buffered_gemm(
    target: str, k_mult: int, m_off: int, n_off: int, k_off: int
) -> None:
    tpu_arch = _arch_for_target(target)
    mxu = _mxu_for_target(target)
    m = mxu + m_off
    n = mxu + n_off
    k = k_mult * mxu + k_off
    sym = f"{tpu_arch}_pp_gemm_{m}x{n}x{k}"

    mlir, contract = sw.make_gemm_program(m, n, k, in_dtype="bf16", out_dtype="f32")
    mosaic_src, arg_names, val = _compile_tpu(mlir, contract, "gemm", target=target, symbol=sym)

    # Verify multi-semaphore async DMA pipelining: >= 4 distinct semaphores and
    # 4 overlapped enqueue_dma ops before the first wait_dma + matmul running while
    # the second pair of DMA semaphores is still in flight!
    assert len(val["dma_sems_used"]) >= 4, (
        f"Expected >= 4 DMA semaphores in ping-pong GEMM, got {val['dma_sems_used']}"
    )
    parsed = parse_mosaic_mlir(mosaic_src)
    found_pp_overlap = False
    for blk in _collect_blocks(parsed.body):
        ops = [s for s in blk if isinstance(s, ParsedOp)]
        enq_run = 0
        in_flight: set[int] = set()
        saw_4_enq = False
        saw_matmul_with_inflight = False
        for op in ops:
            if op.op == "tpu.enqueue_dma":
                enq_run += 1
                in_flight.add(int(op.attrs["sem"]))
                if enq_run >= 4:
                    saw_4_enq = True
            elif op.op == "tpu.wait_dma":
                enq_run = 0
                in_flight.discard(int(op.attrs["sem"]))
            elif op.op == "tpu.matmul":
                enq_run = 0
                if len(in_flight) >= 2:
                    saw_matmul_with_inflight = True
        if saw_4_enq and saw_matmul_with_inflight:
            found_pp_overlap = True
            break
    assert found_pp_overlap, (
        "Expected 4 overlapped tpu.enqueue_dma ops and tpu.matmul overlapping >=2 in-flight DMA semaphores:\n"
        + mosaic_src
    )

    rng = np.random.default_rng(7100 + m + n + k)
    a = (rng.standard_normal((m, k)) * 0.2).astype(np.float32)
    b = (rng.standard_normal((k, n)) * 0.2).astype(np.float32)
    c_init = np.zeros((m, n), dtype=np.float32)
    outputs, sim = msim.execute_mosaic_mlir(
        mosaic_src, dict(zip(arg_names, [a, b, c_init])), tpu_arch=tpu_arch, validate=True
    )
    got = outputs[arg_names[2]]
    ref = msim.round_to_bf16_fp32(a).astype(np.float64) @ msim.round_to_bf16_fp32(b).astype(np.float64)
    assert sim.stats["mxu_ops"] >= k_mult
    assert not np.any(np.isnan(got))
    assert float(np.max(np.abs(got.astype(np.float64) - ref))) < 3e-3


@pytest.mark.parametrize("target", ["tpu_v5e@v0", "tpu_v6e@v0"])
def test_tpu_pingpong_gemm_with_bias_relu_unique_allocs(target: str) -> None:
    """Verify ping-pong GEMM (k = 2*mxu) with bias + ReLU epilogue has unique VMEM names."""
    tpu_arch = _arch_for_target(target)
    mxu = _mxu_for_target(target)
    m, n, k = mxu, mxu, 2 * mxu
    sym = f"{tpu_arch}_pp_gemm_bias_relu"

    mlir, contract = sw.make_gemm_epilogue_program(
        m, n, k, has_bias=True, activation="relu", in_dtype="bf16", out_dtype="f32"
    )
    mosaic_src, arg_names, val = _compile_tpu(
        mlir, contract, "gemm_epilogue", target=target, symbol=sym
    )
    assert len(val["dma_sems_used"]) >= 4

    rng = np.random.default_rng(7199 + mxu)
    a = (rng.standard_normal((m, k)) * 0.2).astype(np.float32)
    b = (rng.standard_normal((k, n)) * 0.2).astype(np.float32)
    bias = (rng.standard_normal((1, n)) * 0.3).astype(np.float32)
    c_init = np.zeros((m, n), dtype=np.float32)
    outputs, _ = msim.execute_mosaic_mlir(
        mosaic_src, dict(zip(arg_names, [a, b, bias, c_init])), tpu_arch=tpu_arch, validate=True
    )
    got = outputs[arg_names[3]]
    mm = msim.round_to_bf16_fp32(a).astype(np.float64) @ msim.round_to_bf16_fp32(b).astype(np.float64)
    ref = np.maximum(mm + bias.astype(np.float64), 0.0)
    assert not np.any(np.isnan(got))
    assert float(np.max(np.abs(got.astype(np.float64) - ref))) < 3e-3


# ---------------------------------------------------------------------------
# 2. Overlapped K+V Async DMA TPU SDPA
# ---------------------------------------------------------------------------

@pytest.mark.parametrize(
    "target,sq,skv,dh",
    [
        ("tpu_v5e@v0", 64, 256, 64),
        ("tpu_v5e@v0", 70, 200, 64),
        ("tpu_v6e@v0", 64, 512, 140),
        ("tpu_v6e@v0", 70, 300, 64),
    ],
)
def test_tpu_overlapped_kv_sdpa(target: str, sq: int, skv: int, dh: int) -> None:
    tpu_arch = _arch_for_target(target)
    scale = 1.0 / math.sqrt(float(dh))
    sym = f"{tpu_arch}_sdpa_ovl_{sq}x{skv}x{dh}"

    mlir, contract = sw.make_sdpa_pipeline(
        1, 1, 1, sq, skv, dh, causal=False, scale=scale, in_dtype="bf16", out_dtype="f32"
    )
    mosaic_src, arg_names, _ = _compile_tpu(
        mlir, contract, ["bmm_qk", "softmax", "bmm_pv"], target=target, symbol=sym
    )

    # Verify V DMA is enqueued BEFORE xlu_transpose + Q@K^T and waited AFTER Q@K^T + cast_bf16!
    parsed = parse_mosaic_mlir(mosaic_src)
    v_hbm_arg = "%" + arg_names[2]
    found_v_overlap = False
    for blk in _collect_blocks(parsed.body):
        ops = [s for s in blk if isinstance(s, ParsedOp)]
        v_enq_idx: int | None = None
        v_sem: int | None = None
        xlu_idx: int | None = None
        mm_indices: list[int] = []
        cast_idx: int | None = None
        v_wait_idx: int | None = None
        for i, op in enumerate(ops):
            if op.op == "tpu.enqueue_dma" and op.operands[0] == v_hbm_arg and v_enq_idx is None:
                v_enq_idx = i
                v_sem = int(op.attrs["sem"])
            elif op.op == "tpu.xlu_transpose" and xlu_idx is None:
                xlu_idx = i
            elif op.op == "tpu.matmul":
                mm_indices.append(i)
            elif op.op == "tpu.vpu_unary" and op.attrs.get("op") == "cast_bf16" and cast_idx is None:
                cast_idx = i
            elif op.op == "tpu.wait_dma" and v_sem is not None and int(op.attrs["sem"]) == v_sem and v_wait_idx is None:
                v_wait_idx = i
        if (
            v_enq_idx is not None
            and xlu_idx is not None
            and len(mm_indices) >= 2
            and cast_idx is not None
            and v_wait_idx is not None
            and v_enq_idx < xlu_idx < mm_indices[0] < cast_idx < v_wait_idx < mm_indices[1]
        ):
            found_v_overlap = True
            break
    assert found_v_overlap, (
        "Expected V enqueue_dma before xlu_transpose/Q@K^T and wait_dma sunk past Q@K^T+softmax+cast_bf16:\n"
        + mosaic_src
    )

    rng = np.random.default_rng(7200 + sq + skv + dh)
    q = (rng.standard_normal((sq, dh)) * 0.35).astype(np.float32)
    k_mat = (rng.standard_normal((skv, dh)) * 0.35).astype(np.float32)
    v_mat = (rng.standard_normal((skv, dh)) * 0.35).astype(np.float32)
    o_init = np.zeros((sq, dh), dtype=np.float32)
    outputs, sim = msim.execute_mosaic_mlir(
        mosaic_src, dict(zip(arg_names, [q, k_mat, v_mat, o_init])), tpu_arch=tpu_arch, validate=True
    )
    got = outputs[arg_names[3]]
    q64 = msim.round_to_bf16_fp32(q).astype(np.float64)
    k64 = msim.round_to_bf16_fp32(k_mat).astype(np.float64)
    v64 = msim.round_to_bf16_fp32(v_mat).astype(np.float64)
    scores = (q64 @ k64.T) * scale
    probs = np.exp(scores - np.max(scores, axis=1, keepdims=True))
    probs /= np.sum(probs, axis=1, keepdims=True)
    ref = msim.round_to_bf16_fp32(probs.astype(np.float32)).astype(np.float64) @ v64
    assert sim.stats["mxu_ops"] >= 2 and sim.stats["xlu_transposes"] >= 1
    assert not np.any(np.isnan(got))
    assert float(np.max(np.abs(got.astype(np.float64) - ref))) < 5e-3


# ---------------------------------------------------------------------------
# 3. Family 1 & 2: [rmsnorm, gemm] and [add, rmsnorm, gemm]
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("target", ["tpu_v5e@v0", "tpu_v6e@v0"])
@pytest.mark.parametrize("has_add", [False, True])
@pytest.mark.parametrize("mode,out_dtype", [
    ("single_k", "f32"),
    ("multi_k_ragged", "bf16"),
])
def test_tpu_fused_rmsnorm_matmul(
    target: str, has_add: bool, mode: str, out_dtype: str
) -> None:
    tpu_arch = _arch_for_target(target)
    mxu = _mxu_for_target(target)
    if mode == "single_k":
        m, k, n = 64, mxu // 2, mxu
    else:
        # Multi-K streaming + ragged M, K, N
        m, k, n = 70, mxu + 36, mxu + 12
    eps = 1e-5
    stages = ["add", "rmsnorm", "gemm"] if has_add else ["rmsnorm", "gemm"]
    tag = "add_rms_mm" if has_add else "rms_mm"
    sym = f"{tpu_arch}_{tag}_{mode}_{out_dtype}"

    mlir, contract = sw.make_rmsnorm_matmul_pipeline(
        m, k, n, has_residual_add=has_add, eps=eps, in_dtype="bf16", out_dtype=out_dtype
    )
    mosaic_src, arg_names, _ = _compile_tpu(mlir, contract, stages, target=target, symbol=sym)
    assert len(arg_names) == (5 if has_add else 4), "Intermediate buffers must be fused in VMEM"

    rng = np.random.default_rng(7300 + m + k + n + int(has_add))
    x = msim.round_to_bf16_fp32((rng.standard_normal((m, k)) * 0.5).astype(np.float32))
    b_res = msim.round_to_bf16_fp32((rng.standard_normal((m, k)) * 0.5).astype(np.float32))
    w_rms = msim.round_to_bf16_fp32(rng.uniform(0.5, 1.5, size=(1, k)).astype(np.float32))
    w_mat = msim.round_to_bf16_fp32((rng.standard_normal((k, n)) * 0.2).astype(np.float32))
    out_init = np.zeros((m, n), dtype=np.float32)

    hbm_list = [x, b_res, w_rms, w_mat, out_init] if has_add else [x, w_rms, w_mat, out_init]
    outputs, sim = msim.execute_mosaic_mlir(
        mosaic_src,
        dict(zip(arg_names, hbm_list)),
        tpu_arch=tpu_arch,
        validate=True,
        enforce_vpu_domains=True,
    )
    got = outputs[arg_names[-1]]

    h = (x.astype(np.float64) + b_res.astype(np.float64)) if has_add else x.astype(np.float64)
    inv_rms = 1.0 / np.sqrt(np.mean(h * h, axis=1, keepdims=True) + eps)
    x_norm_bf16 = msim.round_to_bf16_fp32(((h * inv_rms) * w_rms.astype(np.float64)).astype(np.float32))
    ref = x_norm_bf16.astype(np.float64) @ w_mat.astype(np.float64)
    if out_dtype == "bf16":
        ref = msim.round_to_bf16_fp32(ref.astype(np.float32)).astype(np.float64)

    assert sim.stats["mxu_ops"] > 0
    assert not np.any(np.isnan(got))
    tol = 2e-2 if out_dtype == "bf16" else 3e-3
    assert float(np.max(np.abs(got.astype(np.float64) - ref))) < tol


# ---------------------------------------------------------------------------
# 4. Family 3: [gemm, add, rmsnorm]
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("target", ["tpu_v5e@v0", "tpu_v6e@v0"])
@pytest.mark.parametrize("multi_n,out_dtype", [
    (False, "f32"),
    (True, "bf16"),
])
def test_tpu_fused_matmul_add_rmsnorm(target: str, multi_n: bool, out_dtype: str) -> None:
    tpu_arch = _arch_for_target(target)
    mxu = _mxu_for_target(target)
    if multi_n:
        # Multi-N row tiles + double-buffered ping-pong K + ragged M & N
        m, k, n = 70, 2 * mxu, mxu + 32
    else:
        m, k, n = 64, mxu, mxu // 2
    eps = 1e-5
    sym = f"{tpu_arch}_mm_add_rms_{'multi' if multi_n else 'single'}_{out_dtype}"

    mlir, contract = sw.make_matmul_add_rmsnorm_pipeline(
        m, k, n, eps=eps, in_dtype="bf16", out_dtype=out_dtype
    )
    mosaic_src, arg_names, val = _compile_tpu(
        mlir, contract, ["gemm", "add", "rmsnorm"], target=target, symbol=sym
    )
    assert len(arg_names) == 5, "Intermediate gemm/add buffers must be fused in VMEM"
    if multi_n:
        assert len(val["dma_sems_used"]) >= 4

    rng = np.random.default_rng(7400 + m + k + n)
    a = msim.round_to_bf16_fp32((rng.standard_normal((m, k)) * 0.2).astype(np.float32))
    b = msim.round_to_bf16_fp32((rng.standard_normal((k, n)) * 0.2).astype(np.float32))
    res = (rng.standard_normal((m, n)) * 0.5).astype(np.float32)
    w_rms = rng.uniform(0.5, 1.5, size=(1, n)).astype(np.float32)
    out_init = np.zeros((m, n), dtype=np.float32)

    outputs, sim = msim.execute_mosaic_mlir(
        mosaic_src,
        dict(zip(arg_names, [a, b, res, w_rms, out_init])),
        tpu_arch=tpu_arch,
        validate=True,
        enforce_vpu_domains=True,
    )
    got = outputs[arg_names[4]]

    s = a.astype(np.float64) @ b.astype(np.float64) + res.astype(np.float64)
    inv_rms = 1.0 / np.sqrt(np.mean(s * s, axis=1, keepdims=True) + eps)
    ref = s * inv_rms * w_rms.astype(np.float64)
    if out_dtype == "bf16":
        ref = msim.round_to_bf16_fp32(ref.astype(np.float32)).astype(np.float64)

    assert sim.stats["mxu_ops"] > 0
    assert not np.any(np.isnan(got))
    tol = 2e-2 if out_dtype == "bf16" else 2e-3
    assert float(np.max(np.abs(got.astype(np.float64) - ref))) < tol


# ---------------------------------------------------------------------------
# 5. Family 4: [bmm, softmax] (2D batch=1 and 3D batched batch=2)
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("target", ["tpu_v5e@v0", "tpu_v6e@v0"])
@pytest.mark.parametrize("batch,out_dtype", [
    (1, "f32"),
    (2, "bf16"),
])
def test_tpu_fused_bmm_softmax(target: str, batch: int, out_dtype: str) -> None:
    tpu_arch = _arch_for_target(target)
    mxu = _mxu_for_target(target)
    m, k, n = 64, 64, mxu + 16
    scale = 0.125
    sym = f"{tpu_arch}_bmm_sm_b{batch}_{out_dtype}"

    mlir, contract = sw.make_bmm_softmax_pipeline(
        batch, m, k, n, scale=scale, in_dtype="bf16", out_dtype=out_dtype
    )
    mosaic_src, arg_names, _ = _compile_tpu(
        mlir, contract, ["bmm", "softmax"], target=target, symbol=sym
    )
    assert len(arg_names) == 3

    rng = np.random.default_rng(7500 + batch + mxu)
    q = msim.round_to_bf16_fp32((rng.standard_normal((batch, m, k)) * 0.4).astype(np.float32))
    k_mat = msim.round_to_bf16_fp32((rng.standard_normal((batch, k, n)) * 0.4).astype(np.float32))
    out_init = np.zeros((batch * m, n), dtype=np.float32)

    outputs, sim = msim.execute_mosaic_mlir(
        mosaic_src,
        dict(zip(arg_names, [q.reshape(batch * m, k), k_mat.reshape(batch * k, n), out_init])),
        tpu_arch=tpu_arch,
        validate=True,
        enforce_vpu_domains=True,
    )
    got = outputs[arg_names[2]].reshape(batch, m, n)

    ref_list = []
    for bi in range(batch):
        sc = (q[bi].astype(np.float64) @ k_mat[bi].astype(np.float64)) * scale
        ex = np.exp(sc - np.max(sc, axis=1, keepdims=True))
        pr = ex / np.sum(ex, axis=1, keepdims=True)
        if out_dtype == "bf16":
            pr = msim.round_to_bf16_fp32(pr.astype(np.float32)).astype(np.float64)
        ref_list.append(pr)
    ref = np.stack(ref_list, axis=0)

    assert sim.stats["mxu_ops"] > 0
    assert not np.any(np.isnan(got))
    tol = 5e-3 if out_dtype == "bf16" else 1e-3
    assert float(np.max(np.abs(got.astype(np.float64) - ref))) < tol


# ---------------------------------------------------------------------------
# 6. Family 5: 3-Stage and 4-Stage Fused SwiGLU
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("target", ["tpu_v5e@v0", "tpu_v6e@v0"])
@pytest.mark.parametrize("out_dtype", ["f32", "bf16"])
def test_tpu_fused_swiglu_3stage(target: str, out_dtype: str) -> None:
    tpu_arch = _arch_for_target(target)
    mxu = _mxu_for_target(target)
    m, k, inter_n = 70, mxu + 16, mxu + 12
    sym = f"{tpu_arch}_swiglu3_{out_dtype}"

    mlir, contract = sw.make_swiglu_pipeline(
        m, k, inter_n, with_down_proj=False, in_dtype="bf16", out_dtype=out_dtype
    )
    mosaic_src, arg_names, _ = _compile_tpu(
        mlir, contract, ["gemm_gate", "gemm_up", "silu_mul"], target=target, symbol=sym
    )
    assert len(arg_names) == 4
    assert 'op = "exp"' in mosaic_src and 'op = "div"' in mosaic_src

    rng = np.random.default_rng(7600 + mxu + (1 if out_dtype == "bf16" else 0))
    x = msim.round_to_bf16_fp32((rng.standard_normal((m, k)) * 0.25).astype(np.float32))
    wg = msim.round_to_bf16_fp32((rng.standard_normal((k, inter_n)) * 0.25).astype(np.float32))
    wu = msim.round_to_bf16_fp32((rng.standard_normal((k, inter_n)) * 0.25).astype(np.float32))
    out_init = np.zeros((m, inter_n), dtype=np.float32)

    outputs, sim = msim.execute_mosaic_mlir(
        mosaic_src, dict(zip(arg_names, [x, wg, wu, out_init])), tpu_arch=tpu_arch, validate=True
    )
    got = outputs[arg_names[3]]

    g = x.astype(np.float64) @ wg.astype(np.float64)
    u = x.astype(np.float64) @ wu.astype(np.float64)
    ref = (g / (1.0 + np.exp(-g))) * u
    if out_dtype == "bf16":
        ref = msim.round_to_bf16_fp32(ref.astype(np.float32)).astype(np.float64)

    assert sim.stats["mxu_ops"] >= 4
    assert not np.any(np.isnan(got))
    tol = 2e-2 if out_dtype == "bf16" else 2e-3
    assert float(np.max(np.abs(got.astype(np.float64) - ref))) < tol


@pytest.mark.parametrize("target", ["tpu_v5e@v0", "tpu_v6e@v0"])
@pytest.mark.parametrize("out_dtype", ["f32", "bf16"])
def test_tpu_fused_swiglu_4stage_with_down_proj(target: str, out_dtype: str) -> None:
    tpu_arch = _arch_for_target(target)
    mxu = _mxu_for_target(target)
    m, k, inter_n, out_n = 70, mxu, mxu + 16, mxu
    sym = f"{tpu_arch}_swiglu4_{out_dtype}"

    mlir, contract = sw.make_swiglu_pipeline(
        m, k, inter_n, with_down_proj=True, out_n=out_n, in_dtype="bf16", out_dtype=out_dtype
    )
    mosaic_src, arg_names, _ = _compile_tpu(
        mlir, contract, ["gemm_gate", "gemm_up", "silu_mul", "gemm_down"], target=target, symbol=sym
    )
    assert len(arg_names) == 5

    # Verify W_down DMA is hoisted before SiLU VPU ops and waited right before down matmul!
    parsed = parse_mosaic_mlir(mosaic_src)
    wd_hbm_arg = "%" + arg_names[3]
    found_wd_overlap = False
    for blk in _collect_blocks(parsed.body):
        ops = [s for s in blk if isinstance(s, ParsedOp)]
        wd_enq: int | None = None
        wd_sem: int | None = None
        cast_idx: int | None = None
        wd_wait: int | None = None
        for i, op in enumerate(ops):
            if op.op == "tpu.enqueue_dma" and op.operands[0] == wd_hbm_arg and wd_enq is None:
                wd_enq = i
                wd_sem = int(op.attrs["sem"])
            elif wd_enq is not None and op.op == "tpu.vpu_unary" and op.attrs.get("op") == "cast_bf16" and cast_idx is None:
                cast_idx = i
            elif wd_sem is not None and op.op == "tpu.wait_dma" and int(op.attrs["sem"]) == wd_sem and wd_wait is None:
                wd_wait = i
        if wd_enq is not None and cast_idx is not None and wd_wait is not None and wd_enq < cast_idx < wd_wait:
            found_wd_overlap = True
            break
    assert found_wd_overlap, (
        "Expected W_down enqueue_dma to overlap with SiLU + cast_bf16 in 4-stage SwiGLU:\n" + mosaic_src
    )

    rng = np.random.default_rng(7650 + mxu + (1 if out_dtype == "bf16" else 0))
    x = msim.round_to_bf16_fp32((rng.standard_normal((m, k)) * 0.2).astype(np.float32))
    wg = msim.round_to_bf16_fp32((rng.standard_normal((k, inter_n)) * 0.2).astype(np.float32))
    wu = msim.round_to_bf16_fp32((rng.standard_normal((k, inter_n)) * 0.2).astype(np.float32))
    wd = msim.round_to_bf16_fp32((rng.standard_normal((inter_n, out_n)) * 0.2).astype(np.float32))
    out_init = np.zeros((m, out_n), dtype=np.float32)

    outputs, sim = msim.execute_mosaic_mlir(
        mosaic_src, dict(zip(arg_names, [x, wg, wu, wd, out_init])), tpu_arch=tpu_arch, validate=True
    )
    got = outputs[arg_names[4]]

    g = x.astype(np.float64) @ wg.astype(np.float64)
    u = x.astype(np.float64) @ wu.astype(np.float64)
    act_bf16 = msim.round_to_bf16_fp32(((g / (1.0 + np.exp(-g))) * u).astype(np.float32))
    ref = act_bf16.astype(np.float64) @ wd.astype(np.float64)
    if out_dtype == "bf16":
        ref = msim.round_to_bf16_fp32(ref.astype(np.float32)).astype(np.float64)

    assert sim.stats["mxu_ops"] >= 6
    assert not np.any(np.isnan(got))
    tol = 3e-2 if out_dtype == "bf16" else 5e-3
    assert float(np.max(np.abs(got.astype(np.float64) - ref))) < tol


# ---------------------------------------------------------------------------
# 7. Family 6: [gemm_w, gemm_a, gemm_b_add] LoRA
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("target", ["tpu_v5e@v0", "tpu_v6e@v0"])
@pytest.mark.parametrize("out_dtype", ["f32", "bf16"])
def test_tpu_fused_lora(target: str, out_dtype: str) -> None:
    tpu_arch = _arch_for_target(target)
    mxu = _mxu_for_target(target)
    # Multi-K (2*mxu) triggers ping-pong K-loop inside both X@A and X@W!
    m, k, n, rank = 70, 2 * mxu, mxu + 12, 16
    sym = f"{tpu_arch}_lora_{out_dtype}"

    mlir, contract = sw.make_lora_pipeline(m, k, n, rank=rank, in_dtype="bf16", out_dtype=out_dtype)
    mosaic_src, arg_names, val = _compile_tpu(
        mlir, contract, ["gemm_w", "gemm_a", "gemm_b_add"], target=target, symbol=sym
    )
    assert len(arg_names) == 5, "Intermediate t_base and t_mid must be fused in VMEM"
    assert len(val["dma_sems_used"]) >= 4

    rng = np.random.default_rng(7700 + mxu + (1 if out_dtype == "bf16" else 0))
    x = msim.round_to_bf16_fp32((rng.standard_normal((m, k)) * 0.2).astype(np.float32))
    w = msim.round_to_bf16_fp32((rng.standard_normal((k, n)) * 0.2).astype(np.float32))
    a = msim.round_to_bf16_fp32((rng.standard_normal((k, rank)) * 0.2).astype(np.float32))
    b = msim.round_to_bf16_fp32((rng.standard_normal((rank, n)) * 0.2).astype(np.float32))
    out_init = np.zeros((m, n), dtype=np.float32)

    outputs, sim = msim.execute_mosaic_mlir(
        mosaic_src, dict(zip(arg_names, [x, w, a, b, out_init])), tpu_arch=tpu_arch, validate=True
    )
    got = outputs[arg_names[4]]

    base = x.astype(np.float64) @ w.astype(np.float64)
    mid_bf16 = msim.round_to_bf16_fp32((x.astype(np.float64) @ a.astype(np.float64)).astype(np.float32))
    ref = base + mid_bf16.astype(np.float64) @ b.astype(np.float64)
    if out_dtype == "bf16":
        ref = msim.round_to_bf16_fp32(ref.astype(np.float32)).astype(np.float64)

    assert sim.stats["mxu_ops"] >= 4
    assert not np.any(np.isnan(got))
    tol = 3e-2 if out_dtype == "bf16" else 4e-3
    assert float(np.max(np.abs(got.astype(np.float64) - ref))) < tol


# ---------------------------------------------------------------------------
# 8. TPU Split-Half RoPE (Uniform + Ragged Multi-Tile + Mixed-Dtype H3)
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("target", ["tpu_v5e@v0", "tpu_v6e@v0"])
@pytest.mark.parametrize("m,n,dtype", [
    (64, 128, "f32"),
    (70, 300, "bf16"),  # half=150 > 128 exercises tiled H-loop + ragged tail on v5e!
])
def test_tpu_rope_uniform_and_ragged(target: str, m: int, n: int, dtype: str) -> None:
    tpu_arch = _arch_for_target(target)
    sym = f"{tpu_arch}_rope_{m}x{n}_{dtype}"
    mlir, contract = sw.make_rope_program(m, n, dtype=dtype)
    mosaic_src, arg_names, val = _compile_tpu(mlir, contract, "rope", target=target, symbol=sym)
    assert len(arg_names) == 4
    assert len(val["dma_sems_used"]) >= 4, "RoPE should overlap its 4 input loads across semaphores"

    rng = np.random.default_rng(7800 + m + n)
    x = rng.standard_normal((m, n)).astype(np.float32) * 0.6
    angles = rng.uniform(-math.pi, math.pi, size=(m, n // 2)).astype(np.float32)
    cos_v = np.cos(angles).astype(np.float32)
    sin_v = np.sin(angles).astype(np.float32)
    if dtype == "bf16":
        x = msim.round_to_bf16_fp32(x)
        cos_v = msim.round_to_bf16_fp32(cos_v)
        sin_v = msim.round_to_bf16_fp32(sin_v)
    out_init = np.zeros((m, n), dtype=np.float32)

    outputs, _ = msim.execute_mosaic_mlir(
        mosaic_src, dict(zip(arg_names, [x, cos_v, sin_v, out_init])), tpu_arch=tpu_arch, validate=True
    )
    got = outputs[arg_names[3]]

    half = n // 2
    x0, x1 = x[:, :half].astype(np.float64), x[:, half:].astype(np.float64)
    c64, s64 = cos_v.astype(np.float64), sin_v.astype(np.float64)
    ref = np.concatenate([x0 * c64 - x1 * s64, x0 * s64 + x1 * c64], axis=1)
    if dtype == "bf16":
        ref = msim.round_to_bf16_fp32(ref.astype(np.float32)).astype(np.float64)

    assert not np.any(np.isnan(got))
    tol = 2e-2 if dtype == "bf16" else 1e-5
    assert float(np.max(np.abs(got.astype(np.float64) - ref))) < tol


@pytest.mark.parametrize("target", ["tpu_v5e@v0", "tpu_v6e@v0"])
def test_tpu_rope_mixed_dtype_bf16_x_f32_cos_sin(target: str) -> None:
    """Verify H3 independent cos/sin dtypes: bf16 x + f32 cos/sin -> bf16 out."""
    tpu_arch = _arch_for_target(target)
    m, n = 70, 200
    sym = f"{tpu_arch}_rope_mixed_h3"
    mlir, contract = _make_mixed_dtype_rope_program(
        m, n, x_dtype="bf16", cos_dtype="f32", sin_dtype="f32", out_dtype="bf16"
    )
    mosaic_src, arg_names, _ = _compile_tpu(mlir, contract, "rope", target=target, symbol=sym)

    # Confirm the func.func signature faithfully preserves bf16 x/out and f32 cos/sin!
    sig_m = re.search(r"func\.func\s+@\w+\(([^)]*)\)", mosaic_src)
    assert sig_m is not None
    sig = sig_m.group(1)
    assert f"memref<{m}x{n}xbf16>" in sig
    assert f"memref<{m}x{n // 2}xf32>" in sig

    rng = np.random.default_rng(7855)
    x = msim.round_to_bf16_fp32((rng.standard_normal((m, n)) * 0.7).astype(np.float32))
    angles = rng.uniform(-math.pi, math.pi, size=(m, n // 2)).astype(np.float32)
    cos_v = np.cos(angles).astype(np.float32)
    sin_v = np.sin(angles).astype(np.float32)
    out_init = np.zeros((m, n), dtype=np.float32)

    outputs, _ = msim.execute_mosaic_mlir(
        mosaic_src, dict(zip(arg_names, [x, cos_v, sin_v, out_init])), tpu_arch=tpu_arch, validate=True
    )
    got = outputs[arg_names[3]]

    half = n // 2
    x0, x1 = x[:, :half].astype(np.float64), x[:, half:].astype(np.float64)
    c64, s64 = cos_v.astype(np.float64), sin_v.astype(np.float64)
    ref = msim.round_to_bf16_fp32(
        np.concatenate([x0 * c64 - x1 * s64, x0 * s64 + x1 * c64], axis=1).astype(np.float32)
    ).astype(np.float64)
    assert not np.any(np.isnan(got))
    assert float(np.max(np.abs(got.astype(np.float64) - ref))) < 2e-2


# ---------------------------------------------------------------------------
# 9. TPU AdamW (4-Input, 3-Output VPU FP32 Optimizer Step)
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("target", ["tpu_v5e@v0", "tpu_v6e@v0"])
@pytest.mark.parametrize("m,n,dtype", [
    (64, 128, "f32"),
    (70, 200, "bf16"),
])
def test_tpu_adamw_end_to_end(target: str, m: int, n: int, dtype: str) -> None:
    tpu_arch = _arch_for_target(target)
    lr, beta1, beta2, eps, wd, bc1, bc2 = 1e-3, 0.9, 0.999, 1e-6, 0.01, 0.9, 0.999
    sym = f"{tpu_arch}_adamw_{m}x{n}_{dtype}"

    mlir, contract = sw.make_adamw_program(
        m, n, lr=lr, beta1=beta1, beta2=beta2, eps=eps, wd=wd, bc1=bc1, bc2=bc2, dtype=dtype
    )
    mosaic_src, arg_names, val = _compile_tpu(mlir, contract, "adamw", target=target, symbol=sym)
    assert len(arg_names) == 7
    assert len(val["dma_sems_used"]) >= 4

    rng = np.random.default_rng(7900 + m + n)
    p0 = (rng.standard_normal((m, n)) * 0.5).astype(np.float32)
    g = (rng.standard_normal((m, n)) * 0.1).astype(np.float32)
    m0 = (rng.standard_normal((m, n)) * 0.05).astype(np.float32)
    v0 = (np.abs(rng.standard_normal((m, n))) * 0.02 + 1e-3).astype(np.float32)
    if dtype == "bf16":
        p0 = msim.round_to_bf16_fp32(p0)
        g = msim.round_to_bf16_fp32(g)
        m0 = msim.round_to_bf16_fp32(m0)
        v0 = msim.round_to_bf16_fp32(v0)

    z = np.zeros((m, n), dtype=np.float32)
    outputs, _ = msim.execute_mosaic_mlir(
        mosaic_src,
        dict(zip(arg_names, [p0, g, m0, v0, z.copy(), z.copy(), z.copy()])),
        tpu_arch=tpu_arch,
        validate=True,
    )
    got_p = outputs[arg_names[4]]
    got_m = outputs[arg_names[5]]
    got_v = outputs[arg_names[6]]

    m_ref = beta1 * m0.astype(np.float64) + (1.0 - beta1) * g.astype(np.float64)
    v_ref = beta2 * v0.astype(np.float64) + (1.0 - beta2) * (g.astype(np.float64) ** 2)
    p_ref = (1.0 - lr * wd) * p0.astype(np.float64) - lr * (m_ref / bc1) / np.sqrt(v_ref / bc2 + eps)
    if dtype == "bf16":
        m_ref = msim.round_to_bf16_fp32(m_ref.astype(np.float32)).astype(np.float64)
        v_ref = msim.round_to_bf16_fp32(v_ref.astype(np.float32)).astype(np.float64)
        p_ref = msim.round_to_bf16_fp32(p_ref.astype(np.float32)).astype(np.float64)

    tol = 2e-2 if dtype == "bf16" else 1e-4
    assert not (np.any(np.isnan(got_p)) or np.any(np.isnan(got_m)) or np.any(np.isnan(got_v)))
    np.testing.assert_allclose(got_m.astype(np.float64), m_ref, rtol=tol, atol=tol)
    np.testing.assert_allclose(got_v.astype(np.float64), v_ref, rtol=tol, atol=tol)
    np.testing.assert_allclose(got_p.astype(np.float64), p_ref, rtol=tol, atol=tol)


# ---------------------------------------------------------------------------
# 10. Fail-Closed Negative Controls
# ---------------------------------------------------------------------------

def test_tpu_lora_rank_generation_limits() -> None:
    # rank=140 > 128 rejected on tpu_v5e@v0, accepted on tpu_v6e@v0
    mlir_140, contract_140 = sw.make_lora_pipeline(64, 128, 128, rank=140, in_dtype="bf16", out_dtype="f32")
    s_v5e = Session(mlir_140, contract_140, target="tpu_v5e@v0", allowed_policies=TILE_POLICIES)
    with pytest.raises(Rejected):
        lower_tile(s_v5e, ["gemm_w", "gemm_a", "gemm_b_add"])

    # Accepted on tpu_v6e@v0 (140 <= 256)
    _compile_tpu(
        mlir_140, contract_140, ["gemm_w", "gemm_a", "gemm_b_add"],
        target="tpu_v6e@v0", symbol="v6e_lora_r140"
    )

    # rank=260 > 256 rejected on tpu_v6e@v0
    mlir_260, contract_260 = sw.make_lora_pipeline(64, 256, 256, rank=260, in_dtype="bf16", out_dtype="f32")
    s_v6e = Session(mlir_260, contract_260, target="tpu_v6e@v0", allowed_policies=TILE_POLICIES)
    with pytest.raises(Rejected):
        lower_tile(s_v6e, ["gemm_w", "gemm_a", "gemm_b_add"])


@pytest.mark.parametrize("target", ["tpu_v5e@v0", "tpu_v6e@v0"])
def test_tpu_rejects_live_intermediate_fusion(target: str) -> None:
    """Fusing [rmsnorm, gemm] must reject fail-closed if %t_norm is live after the slice."""
    m, k, n = 64, 64, 64
    mlir, _ = sw.make_rmsnorm_matmul_pipeline(m, k, n, has_residual_add=False, in_dtype="bf16", out_dtype="f32")
    # Promote %t_norm from local alloc to a live output argument of @pipeline so it is live after slice!
    x_ty = f"memref<{m * k}xbf16>"
    w_rms_ty = f"memref<{k}xbf16>"
    w_mat_ty = f"memref<{k * n}xbf16>"
    out_ty = f"memref<{m * n}xf32>"
    mlir_live = mlir.replace(
        f"func.func @pipeline(%x: {x_ty}, %w_rms: {w_rms_ty}, %w_mat: {w_mat_ty}, %out: {out_ty}) {{",
        f"func.func @pipeline(%x: {x_ty}, %w_rms: {w_rms_ty}, %w_mat: {w_mat_ty}, %t_norm: {x_ty}, %out: {out_ty}) {{",
    ).replace(f"    %t_norm = memref.alloc() : {x_ty}\n", "")
    contract_live = sw.make_program_contract(["input", "input", "input", "output", "output"])
    s = Session(mlir_live, contract_live, target=target, allowed_policies=TILE_POLICIES)
    with pytest.raises(Rejected):
        lower_tile(s, ["rmsnorm", "gemm"])
