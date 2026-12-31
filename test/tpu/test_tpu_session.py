#!/usr/bin/env python3
"""End-to-end KCert Session(..., target="tpu_v5e@v0" | "tpu_v6e@v0") and Mosaic simulator tests.

Verifies KCert's unified minimal-TCB ``scf.for -> ScratchpadTileIR -> MosaicAtomicPrinter``
compiler through ``lower_tile`` / ``"tile.compile"``:
1. All 4 Google TPU anchor workloads (aligned + ragged shapes on ``tpu_v5e@v0`` & ``tpu_v6e@v0``):
   - GEMM (``128x128`` MXU on v5e, ``256x256`` MXU on v6e)
   - RMSNorm (single-stage 2-pass row reduction)
   - Online Softmax (single-stage 2-pass row softmax)
   - 3-stage Fused Online SDPA (``[bmm_qk, softmax, bmm_pv]``, incl. ``d_head=140`` on v6e)
2. Exact numerical policy (``policy="exact"``) on pure FP32 elementwise DAG:
   verifies ``device_premises == []`` and ``compile_verified_tile_slice_exact_refinement``.
3. Unseen generic VPU DAG (``tanh(a * x + b)``) with zero workload-specific dispatch.
4. Multi-stage Layer-1 exact graph rewrites (``prune_dead`` + ``reorder``) before ``lower_tile``.
5. ``Session.build()`` receipt + independent ``lifecycle_manifest`` DMA/VMEM translation validation +
   live execution in ``test/tpu/mosaic_sim.py`` vs FP64 NumPy.
6. Fail-closed negative controls:
   - Legacy ``"tpu.bf16_gemm"`` / ``"trn.bf16_gemm"`` families rejected as unknown;
   - Legacy ``"tpu-bf16-matmul/v1"`` policy rejected;
   - CUDA targets (``a100@v0``, ``h100@v0``) reject ``tile.compile``;
   - TPU targets reject CUDA/Hopper lowerings and Trainium-only ``TileSchedule`` flags;
   - ``tpu_v5e@v0`` rejects SDPA with ``d_head=140 > 128`` and ``tpu_v6e@v0`` rejects ``d_head=257 > 256``;
   - Bogus ``scf.for``, ``policy="exact"`` on systolic GEMM, invalid symbols, and integer ``i32``
     buffers are rejected fail-closed.
"""
from __future__ import annotations

from pathlib import Path
import re
import sys
import tempfile
from typing import Any
import numpy as np
import pytest

ROOT = Path(__file__).resolve().parents[2]
for _p in (ROOT, ROOT / "test" / "tile", ROOT / "test" / "tpu", ROOT / "test" / "trainium"):
    if str(_p) not in sys.path:
        sys.path.insert(0, str(_p))

from kcert import Session, TileSchedule, lower_tile  # noqa: E402
from kcert.diagnostics import Rejected  # noqa: E402
from kcert.hopper import emit_hopper_wgmma  # noqa: E402
from runtime.backend.mosaic_tpu import (  # noqa: E402
    validate_mosaic_mlir,
    verify_mosaic_dma_manifest,
)
import mosaic_sim as msim  # noqa: E402
import scf_workloads as sw  # noqa: E402
from test_trn1_session import (  # noqa: E402
    TILE_EXACT_THEOREM,
    TILE_POLICIES,
    _bogus_gemm_mlir,
    _multistage_dead_rms_gemm_mlir,
)

MOSAIC_BOUNDED_THEOREM = (
    "Kcert.Numerics.output.TileNativeRefinement.compile_verified_tile_slice_mosaic_refinement"
)


def _arch_for_target(target: str) -> str:
    return "tpu_v5e" if target == "tpu_v5e@v0" else "tpu_v6e"


def _mxu_for_target(target: str) -> int:
    return 128 if target == "tpu_v5e@v0" else 256


def _mosaic_hbm_arg_names(mlir: str) -> list[str]:
    m = re.search(r"func\.func\s+@\w+\(([^)]*)\)", mlir)
    assert m is not None, f"Missing func.func signature in:\n{mlir[:300]}"
    return re.findall(r"%([A-Za-z_][A-Za-z0-9_]*)\s*:", m.group(1))


def _assert_mosaic_stage_receipt(
    st: dict[str, Any],
    *,
    expected_symbol: str,
    tpu_arch: str,
    expected_policy: str = "bounded",
    expected_theorem: str = MOSAIC_BOUNDED_THEOREM,
) -> str:
    assert st["kind"] == "native_launch"
    assert st["backend"] == "mosaic-tpu"
    assert st["artifact_ext"] == ".tpu.mlir"
    assert Path(st["artifact"]).suffixes[-2:] == [".tpu", ".mlir"]
    assert st["policy"] == expected_policy
    expected_label = "proved" if expected_policy == "exact" else "backend-proved"
    assert st["emission_assurance"]["label"] == expected_label
    assert st["emission_assurance"]["theorem"] == expected_theorem
    assert st["validation"]["tpu_arch"] == tpu_arch
    assert st["validation"]["kernel_name"] == expected_symbol
    assert "lifecycle_manifest" in st
    assert st["validation"]["manifest_verification"]["verified"] is True

    mosaic_src = st["mosaic_source"]
    res = verify_mosaic_dma_manifest(mosaic_src, st["lifecycle_manifest"], tpu_arch=tpu_arch)
    assert res["verified"] is True
    val = validate_mosaic_mlir(mosaic_src, tpu_arch=tpu_arch, manifest=st["lifecycle_manifest"])
    assert val["manifest_verification"]["verified"] is True
    return mosaic_src


# ---------------------------------------------------------------------------
# 1. GEMM (aligned + ragged on tpu_v5e@v0 and tpu_v6e@v0)
# ---------------------------------------------------------------------------

@pytest.mark.parametrize(
    "target,m,n,k",
    [
        ("tpu_v5e@v0", 128, 128, 128),
        ("tpu_v5e@v0", 130, 140, 135),
        ("tpu_v6e@v0", 256, 256, 256),
        ("tpu_v6e@v0", 260, 270, 265),
    ],
)
def test_tpu_bf16_gemm_end_to_end(target: str, m: int, n: int, k: int) -> None:
    tpu_arch = _arch_for_target(target)
    mxu = _mxu_for_target(target)
    sym = f"{tpu_arch}_gemm_{m}x{n}x{k}"
    mlir, contract = sw.make_gemm_program(m, n, k, in_dtype="bf16", out_dtype="f32")
    s = Session(mlir, contract, target=target, allowed_policies=TILE_POLICIES)
    s2 = lower_tile(s, "gemm", symbol=sym)

    with tempfile.TemporaryDirectory() as tmp:
        receipt = s2.build(tmp)
        mosaic_src = _assert_mosaic_stage_receipt(
            receipt.stages[0], expected_symbol=sym, tpu_arch=tpu_arch
        )

    val = validate_mosaic_mlir(mosaic_src, tpu_arch=tpu_arch)
    assert val["mxu_ops"]
    assert all(op["m"] == mxu and op["n"] == mxu and op["k"] == mxu for op in val["mxu_ops"])

    rng = np.random.default_rng(1000 + m + n + k)
    a = rng.standard_normal((m, k), dtype=np.float32) * 0.25
    b = rng.standard_normal((k, n), dtype=np.float32) * 0.25
    c_init = np.zeros((m, n), dtype=np.float32)
    arg_names = _mosaic_hbm_arg_names(mosaic_src)
    outputs, sim = msim.execute_mosaic_mlir(
        mosaic_src,
        dict(zip(arg_names, [a, b, c_init])),
        tpu_arch=tpu_arch,
        validate=True,
    )
    got = outputs[arg_names[2]]
    ref = msim.round_to_bf16_fp32(a).astype(np.float64) @ msim.round_to_bf16_fp32(b).astype(np.float64)
    assert not np.any(np.isnan(got))
    assert sim.stats["mxu_ops"] > 0
    assert float(np.max(np.abs(got.astype(np.float64) - ref))) < 1e-4


# ---------------------------------------------------------------------------
# 2. RMSNorm (aligned + ragged 70x200 on tpu_v5e@v0 and tpu_v6e@v0)
# ---------------------------------------------------------------------------

@pytest.mark.parametrize(
    "target,m,n",
    [
        ("tpu_v5e@v0", 128, 256),
        ("tpu_v5e@v0", 70, 200),
        ("tpu_v6e@v0", 128, 256),
        ("tpu_v6e@v0", 70, 200),
    ],
)
def test_tpu_rmsnorm_end_to_end(target: str, m: int, n: int) -> None:
    tpu_arch = _arch_for_target(target)
    sym = f"{tpu_arch}_rmsnorm_{m}x{n}"
    mlir, contract = sw.make_rmsnorm_program(m, n, eps=1e-6, in_dtype="f32", out_dtype="f32")
    s = Session(mlir, contract, target=target, allowed_policies=TILE_POLICIES)
    s2 = lower_tile(s, "rmsnorm", symbol=sym)

    with tempfile.TemporaryDirectory() as tmp:
        receipt = s2.build(tmp)
        mosaic_src = _assert_mosaic_stage_receipt(
            receipt.stages[0], expected_symbol=sym, tpu_arch=tpu_arch
        )

    rng = np.random.default_rng(2000 + m + n)
    x = rng.standard_normal((m, n), dtype=np.float32) * 0.5
    w = rng.uniform(0.5, 1.5, size=(1, n)).astype(np.float32)
    y_init = np.zeros((m, n), dtype=np.float32)
    arg_names = _mosaic_hbm_arg_names(mosaic_src)
    outputs, _ = msim.execute_mosaic_mlir(
        mosaic_src,
        dict(zip(arg_names, [x, w, y_init])),
        tpu_arch=tpu_arch,
        validate=True,
        enforce_vpu_domains=True,
    )
    got = outputs[arg_names[2]]
    x64 = x.astype(np.float64)
    ref = x64 / np.sqrt(np.mean(x64 * x64, axis=1, keepdims=True) + 1e-6) * w.astype(np.float64)
    assert not np.any(np.isnan(got))
    assert float(np.max(np.abs(got.astype(np.float64) - ref))) < 1e-5


# ---------------------------------------------------------------------------
# 3. Online Softmax (aligned + ragged 70x200 on tpu_v5e@v0 and tpu_v6e@v0)
# ---------------------------------------------------------------------------

@pytest.mark.parametrize(
    "target,m,n",
    [
        ("tpu_v5e@v0", 128, 128),
        ("tpu_v5e@v0", 70, 200),
        ("tpu_v6e@v0", 128, 256),
        ("tpu_v6e@v0", 70, 200),
    ],
)
def test_tpu_online_softmax_end_to_end(target: str, m: int, n: int) -> None:
    tpu_arch = _arch_for_target(target)
    sym = f"{tpu_arch}_softmax_{m}x{n}"
    mlir, contract = sw.make_softmax_program(m, n, in_dtype="f32", out_dtype="f32")
    s = Session(mlir, contract, target=target, allowed_policies=TILE_POLICIES)
    s2 = lower_tile(s, "softmax", symbol=sym)

    with tempfile.TemporaryDirectory() as tmp:
        receipt = s2.build(tmp)
        mosaic_src = _assert_mosaic_stage_receipt(
            receipt.stages[0], expected_symbol=sym, tpu_arch=tpu_arch
        )

    rng = np.random.default_rng(3000 + m + n)
    x = rng.standard_normal((m, n), dtype=np.float32) * 2.0
    y_init = np.zeros((m, n), dtype=np.float32)
    arg_names = _mosaic_hbm_arg_names(mosaic_src)
    outputs, _ = msim.execute_mosaic_mlir(
        mosaic_src,
        dict(zip(arg_names, [x, y_init])),
        tpu_arch=tpu_arch,
        validate=True,
    )
    got = outputs[arg_names[1]]
    x64 = x.astype(np.float64)
    e = np.exp(x64 - np.max(x64, axis=1, keepdims=True))
    ref = e / np.sum(e, axis=1, keepdims=True)
    assert not np.any(np.isnan(got))
    assert float(np.max(np.abs(got.astype(np.float64) - ref))) < 1e-5


# ---------------------------------------------------------------------------
# 4. 3-Stage Fused Online SDPA (aligned + ragged, incl. head_dim=140 on v6e)
# ---------------------------------------------------------------------------

@pytest.mark.parametrize(
    "target,m,n,d,scale",
    [
        ("tpu_v5e@v0", 64, 128, 64, 0.125),
        ("tpu_v5e@v0", 70, 200, 64, 0.125),
        ("tpu_v6e@v0", 64, 128, 64, 0.125),
        ("tpu_v6e@v0", 70, 200, 140, 1.0 / 12.0),
    ],
)
def test_tpu_fused_online_sdpa_end_to_end(
    target: str, m: int, n: int, d: int, scale: float
) -> None:
    tpu_arch = _arch_for_target(target)
    sym = f"{tpu_arch}_sdpa_{m}x{n}x{d}"
    mlir, contract = sw.make_sdpa_pipeline(
        1, 1, 1, m, n, d, causal=False, scale=scale, in_dtype="bf16", out_dtype="f32"
    )
    s = Session(mlir, contract, target=target, allowed_policies=TILE_POLICIES)
    s2 = lower_tile(s, ["bmm_qk", "softmax", "bmm_pv"], symbol=sym)

    with tempfile.TemporaryDirectory() as tmp:
        receipt = s2.build(tmp)
        mosaic_src = _assert_mosaic_stage_receipt(
            receipt.stages[0], expected_symbol=sym, tpu_arch=tpu_arch
        )

    rng = np.random.default_rng(4000 + m + n + d)
    q = rng.standard_normal((m, d), dtype=np.float32) * 0.35
    k_mat = rng.standard_normal((n, d), dtype=np.float32) * 0.35
    v = rng.standard_normal((n, d), dtype=np.float32) * 0.35
    o_init = np.zeros((m, d), dtype=np.float32)
    arg_names = _mosaic_hbm_arg_names(mosaic_src)
    outputs, sim = msim.execute_mosaic_mlir(
        mosaic_src,
        dict(zip(arg_names, [q, k_mat, v, o_init])),
        tpu_arch=tpu_arch,
        validate=True,
    )
    got = outputs[arg_names[3]]
    q64 = msim.round_to_bf16_fp32(q).astype(np.float64)
    k64 = msim.round_to_bf16_fp32(k_mat).astype(np.float64)
    v64 = msim.round_to_bf16_fp32(v).astype(np.float64)
    scores = (q64 @ k64.T) * scale
    p = np.exp(scores - np.max(scores, axis=1, keepdims=True))
    p = p / np.sum(p, axis=1, keepdims=True)
    ref = msim.round_to_bf16_fp32(p.astype(np.float32)).astype(np.float64) @ v64
    assert not np.any(np.isnan(got))
    assert sim.stats["mxu_ops"] > 0
    assert sim.stats["xlu_transposes"] > 0
    assert float(np.max(np.abs(got.astype(np.float64) - ref))) < 5e-3


# ---------------------------------------------------------------------------
# 5. Exact Elementwise (Zero Premises) & Unseen Generic VPU DAG
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("target", ["tpu_v5e@v0", "tpu_v6e@v0"])
def test_tpu_exact_elementwise_and_unseen_vpu_dag(target: str) -> None:
    tpu_arch = _arch_for_target(target)
    m, n = 64, 128

    # (a) Exact policy elementwise: y = a * x + b (zero device premises)
    mlir_ex, contract_ex = sw.make_generic_elementwise_program(
        m, n, variant="affine_exact", dtype="f32"
    )
    s_ex = Session(mlir_ex, contract_ex, target=target, allowed_policies=("exact",))
    s_ex2 = lower_tile(s_ex, "elemwise", policy="exact", symbol=f"{tpu_arch}_exact_affine")
    assert s_ex2.summary()["device_premises"] == []
    with tempfile.TemporaryDirectory() as tmp:
        src_ex = _assert_mosaic_stage_receipt(
            s_ex2.build(tmp).stages[0],
            expected_symbol=f"{tpu_arch}_exact_affine",
            tpu_arch=tpu_arch,
            expected_policy="exact",
            expected_theorem=TILE_EXACT_THEOREM,
        )

    rng = np.random.default_rng(5001)
    a = rng.standard_normal((m, n)).astype(np.float32)
    x = rng.standard_normal((m, n)).astype(np.float32)
    b = rng.standard_normal((m, n)).astype(np.float32)
    y0 = np.zeros((m, n), dtype=np.float32)
    names_ex = _mosaic_hbm_arg_names(src_ex)
    out_ex, _ = msim.execute_mosaic_mlir(
        src_ex, dict(zip(names_ex, [a, x, b, y0])), tpu_arch=tpu_arch, validate=True
    )
    got_ex = out_ex[names_ex[3]].astype(np.float32)
    ref_ex = (a * x + b).astype(np.float32)
    assert not np.any(np.isnan(got_ex))
    assert float(np.max(np.abs(got_ex - ref_ex))) == 0.0
    assert np.array_equal(got_ex.view(np.uint32), ref_ex.view(np.uint32))

    # (b) Unseen generic VPU DAG: y = tanh(a * x + b)
    mlir_th, contract_th = sw.make_generic_elementwise_program(
        m, n, variant="tanh_affine", dtype="f32"
    )
    s_th = Session(mlir_th, contract_th, target=target, allowed_policies=TILE_POLICIES)
    s_th2 = lower_tile(s_th, "elemwise", symbol=f"{tpu_arch}_axpy_tanh")
    with tempfile.TemporaryDirectory() as tmp:
        src_th = _assert_mosaic_stage_receipt(
            s_th2.build(tmp).stages[0],
            expected_symbol=f"{tpu_arch}_axpy_tanh",
            tpu_arch=tpu_arch,
        )

    a2 = (rng.standard_normal((m, n)) * 0.5).astype(np.float32)
    x2 = (rng.standard_normal((m, n)) * 0.5).astype(np.float32)
    b2 = (rng.standard_normal((m, n)) * 0.5).astype(np.float32)
    names_th = _mosaic_hbm_arg_names(src_th)
    out_th, _ = msim.execute_mosaic_mlir(
        src_th,
        dict(zip(names_th, [a2, x2, b2, np.zeros((m, n), dtype=np.float32)])),
        tpu_arch=tpu_arch,
        validate=True,
    )
    ref_th = np.tanh(a2.astype(np.float64) * x2.astype(np.float64) + b2.astype(np.float64))
    assert float(np.max(np.abs(out_th[names_th[3]].astype(np.float64) - ref_th))) < 1e-4


# ---------------------------------------------------------------------------
# 6. Multi-Stage Layer-1 (prune_dead + reorder) -> lower_tile on TPU
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("target", ["tpu_v5e@v0", "tpu_v6e@v0"])
def test_tpu_multistage_layer1_prune_reorder_and_lower(target: str) -> None:
    tpu_arch = _arch_for_target(target)
    mlir, contract = _multistage_dead_rms_gemm_mlir()
    s = Session(mlir, contract, target=target, allowed_policies=TILE_POLICIES)
    assert [st.id for st in s.stages()] == ["dead_stage", "stage_rms", "stage_gemm"]

    s = s.prune_dead(["dead_stage"])
    assert [st.id for st in s.stages()] == ["stage_rms", "stage_gemm"]

    s = s.reorder("stage_rms", "stage_gemm")
    assert [st.id for st in s.stages()] == ["stage_gemm", "stage_rms"]

    s = lower_tile(s, "stage_gemm", symbol="pipe_gemm")
    s = lower_tile(s, "stage_rms", symbol="pipe_rms")

    with tempfile.TemporaryDirectory() as tmp:
        receipt = s.build(tmp)
        assert len(receipt.stages) == 2
        _assert_mosaic_stage_receipt(receipt.stages[0], expected_symbol="pipe_gemm", tpu_arch=tpu_arch)
        _assert_mosaic_stage_receipt(receipt.stages[1], expected_symbol="pipe_rms", tpu_arch=tpu_arch)


# ---------------------------------------------------------------------------
# 7. Fail-Closed Negative Controls
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("cuda_target", ["a100@v0", "h100@v0"])
def test_cuda_targets_reject_tile_compile(cuda_target: str) -> None:
    mlir, contract = sw.make_gemm_program(64, 64, 64)
    s = Session(mlir, contract, target=cuda_target, allowed_policies=TILE_POLICIES)
    with pytest.raises(Rejected):
        lower_tile(s, "gemm")


@pytest.mark.parametrize("tpu_target", ["tpu_v5e@v0", "tpu_v6e@v0"])
def test_tpu_targets_reject_legacy_families_cuda_and_trn_schedules(tpu_target: str) -> None:
    gemm_mlir, contract = sw.make_gemm_program(64, 64, 64)
    s = Session(
        gemm_mlir,
        contract,
        target=tpu_target,
        allowed_policies=TILE_POLICIES + ("a100-tf32-mma/v1",),
    )
    # Legacy families rejected as unknown
    for legacy_fam in ("tpu.bf16_gemm", "trn.bf16_gemm", "trn.lnc2_bf16_gemm"):
        with pytest.raises(Rejected) as exc:
            s.lower_subgraph(legacy_fam, m=64, n=64, k=64)
        assert exc.value.code == "unknown_subgraph_family"

    # Legacy TPU policy rejected
    with pytest.raises(ValueError, match="Legacy workload-scoped policy"):
        lower_tile(s, "gemm", policy="tpu-bf16-matmul/v1")
    with pytest.raises(Rejected):
        s.lower_subgraph("gemm", "tile.compile", policy="tpu-bf16-matmul/v1")

    # Trainium-only schedule flags rejected on TPU
    with pytest.raises(Rejected):
        lower_tile(s, "gemm", schedule=TileSchedule(spmd_lnc2=True))
    with pytest.raises(Rejected):
        lower_tile(s, "gemm", schedule=TileSchedule(dual_engine_split=4))
    with pytest.raises(Rejected):
        lower_tile(s, "gemm", schedule=TileSchedule(sbuf_ssa_unpin=True))

    # CUDA/Hopper lowerings rejected on TPU
    with pytest.raises(Rejected):
        s.lower_subgraph("contraction.tf32_mma_bmm")
    with pytest.raises(Exception):
        emit_hopper_wgmma(variant="bf16_m64n256k16", m=128, n=256, k=128, target=tpu_target)


def test_tpu_sdpa_head_dim_generation_limits() -> None:
    # v5e rejects d_head=140 > 128
    mlir_140, contract_140 = sw.make_sdpa_pipeline(1, 1, 1, 64, 64, 140, scale=0.125)
    s_v5e = Session(mlir_140, contract_140, target="tpu_v5e@v0", allowed_policies=TILE_POLICIES)
    with pytest.raises(Rejected):
        lower_tile(s_v5e, ["bmm_qk", "softmax", "bmm_pv"])

    # v6e rejects d_head=257 > 256
    mlir_257, contract_257 = sw.make_sdpa_pipeline(1, 1, 1, 32, 32, 257, scale=0.125)
    s_v6e = Session(mlir_257, contract_257, target="tpu_v6e@v0", allowed_policies=TILE_POLICIES)
    with pytest.raises(Rejected):
        lower_tile(s_v6e, ["bmm_qk", "softmax", "bmm_pv"])


@pytest.mark.parametrize("tpu_target", ["tpu_v5e@v0", "tpu_v6e@v0"])
def test_tpu_rejects_bogus_scf_exact_gemm_and_invalid_symbol(tpu_target: str) -> None:
    # Bogus scf.for (a[i,k]*a[i,k] + b[k,j]) rejected by Rocq binder
    bogus_mlir, bogus_contract = _bogus_gemm_mlir(64, 64, 64)
    s_bogus = Session(bogus_mlir, bogus_contract, target=tpu_target, allowed_policies=TILE_POLICIES)
    with pytest.raises(Rejected):
        lower_tile(s_bogus, "bogus")

    # allowed_policies=("exact",) and policy="exact" rejected for systolic GEMM
    gemm_mlir, gemm_contract = sw.make_gemm_program(64, 64, 64)
    s_exact = Session(gemm_mlir, gemm_contract, target=tpu_target, allowed_policies=("exact",))
    with pytest.raises(Rejected):
        lower_tile(s_exact, "gemm", policy="bounded")
    s_full = Session(gemm_mlir, gemm_contract, target=tpu_target, allowed_policies=TILE_POLICIES)
    with pytest.raises(Rejected):
        lower_tile(s_full, "gemm", policy="exact")

    # Invalid MLIR symbol rejected
    with pytest.raises(Rejected):
        lower_tile(s_full, "gemm", symbol="123bad")

    # RMSNorm eps < 1e-6 (1e-12 and 0.0) rejected fail-closed
    rms_mlir, rms_contract = sw.make_rmsnorm_program(64, 64, eps=1e-6, in_dtype="f32", out_dtype="f32")
    eps_str = sw._fmt_f32(1e-6)
    for bad_eps_str in ("1.0e-12", "0.0"):
        bad_rms = rms_mlir.replace(f"%eps = arith.constant {eps_str} : f32", f"%eps = arith.constant {bad_eps_str} : f32")
        assert bad_rms != rms_mlir
        s_rms = Session(bad_rms, rms_contract, target=tpu_target, allowed_policies=TILE_POLICIES)
        with pytest.raises(Rejected):
            lower_tile(s_rms, "rmsnorm")


@pytest.mark.parametrize("tpu_target", ["tpu_v5e@v0", "tpu_v6e@v0"])
def test_tpu_rejects_integer_i32_buffers(tpu_target: str) -> None:
    """Integer memref<16xi32> buffers must be rejected fail-closed by tile.compile."""
    i32_gemm_mlir = b"""module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @i32_gemm(%a: memref<16xi32>, %b: memref<16xi32>, %c: memref<16xi32>) kernel {
      %c0 = arith.constant 0 : index
      %c1 = arith.constant 1 : index
      %c4 = arith.constant 4 : index
      %z_i32 = arith.constant 0 : i32
      %z_f32 = arith.constant 0.0 : f32
      %one_f32 = arith.constant 1.0 : f32
      scf.for %i = %c0 to %c4 step %c1 {
        %row = arith.muli %i, %c4 : index
        scf.for %j = %c0 to %c4 step %c1 {
          %acc = scf.for %p = %c0 to %c4 step %c1 iter_args(%s = %z_i32) -> (i32) {
            %ia = arith.addi %row, %p : index
            %pk = arith.muli %p, %c4 : index
            %ib = arith.addi %pk, %j : index
            %va = memref.load %a[%ia] : memref<16xi32>
            %vb = memref.load %b[%ib] : memref<16xi32>
            %pr = arith.muli %va, %vb : i32
            %nx = arith.addi %s, %pr : i32
            %f_pr = arith.mulf %z_f32, %one_f32 : f32
            %_f_sum = arith.addf %f_pr, %one_f32 : f32
            scf.yield %nx : i32
          }
          %ic = arith.addi %row, %j : index
          memref.store %acc, %c[%ic] : memref<16xi32>
        }
      }
      gpu.return
    }
  }
}"""
    s = Session(
        i32_gemm_mlir,
        sw.make_program_contract(["input", "input", "output"]),
        target=tpu_target,
        allowed_policies=TILE_POLICIES,
    )
    with pytest.raises(Rejected):
        lower_tile(s, "i32_gemm")
