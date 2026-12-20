#!/usr/bin/env python3
"""End-to-end KCert Session(..., target="tpu_v5e@v0" | "tpu_v6e@v0") and Mosaic MLIR simulator tests.

Verifies:
1. Real `Session(mlir_src, contract, target="tpu_v5e@v0" | "tpu_v6e@v0", allowed_policies=...)`
   admission, Layer-1 rewrites (`prune_dead`, `reorder`), and `lower_subgraph` for all 4 TPU
   anchor kernels using real MLIR kernels matching each family's exact buffer counts,
   `(m, n, k)` extents, ABI, and operations:
   - `tpu.bf16_gemm` (`policy="tpu-bf16-matmul/v1"`)
   - `tpu.rmsnorm` (`policy="tpu-rmsnorm-vpu/v1"`)
   - `tpu.online_softmax` (`policy="tpu-online-softmax-vpu/v1"`)
   - `tpu.fused_online_sdpa` (`policy="tpu-fused-sdpa/v1"`)
2. Validation of every KCert-emitted `.tpu.mlir` artifact via
   `runtime.backend.mosaic_tpu.validate_mosaic_mlir(..., tpu_arch="tpu_v5e" | "tpu_v6e")`.
3. `Session.build()` receipt metadata (`backend="mosaic-tpu"`, `artifact_ext=".tpu.mlir"`,
   `mosaic_source`, `mosaic_sha256`, `validation`, `emission_assurance.label == "proved"`,
   and `Kcert.Numerics.output.TpuNativeRefinement.tpu_v5e_*` / `tpu_v6e_*` theorem).
4. Live execution of the EXACT KCert-emitted `.tpu.mlir` text inside
   `test/tpu/mosaic_sim.py` on both aligned and ragged shapes (`130x140x135`,
   `260x270x265`, `70x200`), compared against exact FP64 NumPy references.
5. Fail-closed negative controls:
   - `a100@v0`, `h100@v0`, `trn1@v0`, `trn2@v0` reject all `tpu.*` lowerings;
   - `tpu_v5e@v0` and `tpu_v6e@v0` reject `trn.*` and CUDA/Hopper lowerings;
   - `tpu_v5e@v0` rejects `tpu.fused_online_sdpa` with `k=140 > 128` while `tpu_v6e@v0`
     accepts `k=140` and rejects `k=257 > 256`;
   - 1D copy loops, mismatched buffer extents, cross-family MLIR bodies, and
     `allowed_policies=("exact",)` are rejected.
"""
from __future__ import annotations

from pathlib import Path
import sys
import tempfile
from typing import Any
import numpy as np
import pytest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "test" / "tpu"))
sys.path.insert(0, str(ROOT / "test" / "trainium"))

from kcert import Session  # noqa: E402
from kcert.diagnostics import Rejected  # noqa: E402
from kcert.hopper import emit_hopper_wgmma  # noqa: E402
from runtime.backend.mosaic_tpu import validate_mosaic_mlir  # noqa: E402
import mosaic_sim as msim  # noqa: E402
from test_trn1_session import (  # noqa: E402
    _bf16_gemm_mlir,
    _contract_for_roles,
    _copy_stage_mlir,
    _fused_online_sdpa_mlir,
    _multistage_gemm_rmsnorm_mlir,
    _online_softmax_mlir,
    _rmsnorm_mlir,
)

ALL_TPU_POLICIES = (
    "exact",
    "tpu-bf16-matmul/v1",
    "tpu-rmsnorm-vpu/v1",
    "tpu-online-softmax-vpu/v1",
    "tpu-fused-sdpa/v1",
)


def _arch_for_target(target: str) -> str:
    return "tpu_v5e" if target == "tpu_v5e@v0" else "tpu_v6e"


def _mxu_for_target(target: str) -> int:
    return 128 if target == "tpu_v5e@v0" else 256


# ---------------------------------------------------------------------------
# 1. tpu.bf16_gemm (aligned + ragged on tpu_v5e@v0 and tpu_v6e@v0)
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
def test_tpu_bf16_gemm_end_to_end(target: str, m: int, n: int, k: int):
    tpu_arch = _arch_for_target(target)
    mxu = _mxu_for_target(target)
    sym = f"{tpu_arch}_gemm_{m}x{n}x{k}"
    mlir = _bf16_gemm_mlir(m, n, k, sym=sym)
    contract = _contract_for_roles(["input", "input", "output"])
    s = Session(mlir, contract, target=target, allowed_policies=ALL_TPU_POLICIES)
    s = s.lower_subgraph("tpu.bf16_gemm", m=m, n=n, k=k, symbol=sym)

    with tempfile.TemporaryDirectory() as tmp:
        receipt = s.build(tmp)
        st = receipt.stages[0]
        assert st["kind"] == "native_launch"
        assert st["backend"] == "mosaic-tpu"
        assert st["artifact_ext"] == ".tpu.mlir"
        assert Path(st["artifact"]).suffixes[-2:] == [".tpu", ".mlir"]
        assert st["emission_assurance"]["label"] == "proved"
        expected_thm = f"Kcert.Numerics.output.TpuNativeRefinement.{tpu_arch}_bf16_gemm_emit_refined"
        assert st["emission_assurance"]["theorem"] == expected_thm
        assert st["validation"]["tpu_arch"] == tpu_arch
        assert st["validation"]["kernel_name"] == sym
        mosaic_src = st["mosaic_source"]

    val = validate_mosaic_mlir(mosaic_src, tpu_arch=tpu_arch)
    assert val["mxu_ops"]
    assert all(op["m"] == mxu and op["n"] == mxu and op["k"] == mxu for op in val["mxu_ops"])

    rng = np.random.default_rng(1000 + m + n + k)
    a = rng.standard_normal((m, k), dtype=np.float32) * 0.25
    b = rng.standard_normal((k, n), dtype=np.float32) * 0.25
    c_init = np.zeros((m, n), dtype=np.float32)
    outputs, sim = msim.execute_mosaic_mlir(
        mosaic_src,
        {"A": a, "B": b, "C": c_init},
        tpu_arch=tpu_arch,
        validate=True,
    )
    got = outputs["C"]
    ref = msim.round_to_bf16_fp32(a).astype(np.float64) @ msim.round_to_bf16_fp32(b).astype(np.float64)
    assert not np.any(np.isnan(got))
    assert sim.stats["mxu_ops"] > 0
    assert float(np.max(np.abs(got.astype(np.float64) - ref))) < 1e-4


# ---------------------------------------------------------------------------
# 2. tpu.rmsnorm (aligned + ragged 70x200 on tpu_v5e@v0 and tpu_v6e@v0)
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
def test_tpu_rmsnorm_end_to_end(target: str, m: int, n: int):
    tpu_arch = _arch_for_target(target)
    sym = f"{tpu_arch}_rmsnorm_{m}x{n}"
    mlir = _rmsnorm_mlir(m, n, sym=sym)
    contract = _contract_for_roles(["input", "input", "output"])
    s = Session(mlir, contract, target=target, allowed_policies=ALL_TPU_POLICIES)
    s = s.lower_subgraph("tpu.rmsnorm", m=m, n=n, eps_num=1, eps_den=1000000, symbol=sym)

    with tempfile.TemporaryDirectory() as tmp:
        receipt = s.build(tmp)
        st = receipt.stages[0]
        assert st["backend"] == "mosaic-tpu"
        assert st["artifact_ext"] == ".tpu.mlir"
        assert st["emission_assurance"]["label"] == "proved"
        expected_thm = f"Kcert.Numerics.output.TpuNativeRefinement.{tpu_arch}_rmsnorm_emit_refined"
        assert st["emission_assurance"]["theorem"] == expected_thm
        assert st["validation"]["tpu_arch"] == tpu_arch
        mosaic_src = st["mosaic_source"]

    validate_mosaic_mlir(mosaic_src, tpu_arch=tpu_arch)

    rng = np.random.default_rng(2000 + m + n)
    x = rng.standard_normal((m, n), dtype=np.float32) * 0.5
    w = rng.uniform(0.5, 1.5, size=(1, n)).astype(np.float32)
    y_init = np.zeros((m, n), dtype=np.float32)
    outputs, _ = msim.execute_mosaic_mlir(
        mosaic_src,
        {"X": x, "W": w, "Y": y_init},
        tpu_arch=tpu_arch,
        validate=True,
        enforce_vpu_domains=True,
    )
    got = outputs["Y"]
    x64 = x.astype(np.float64)
    ref = x64 / np.sqrt(np.mean(x64 * x64, axis=1, keepdims=True) + 1e-6) * w.astype(np.float64)
    assert not np.any(np.isnan(got))
    assert float(np.max(np.abs(got.astype(np.float64) - ref))) < 1e-5


# ---------------------------------------------------------------------------
# 3. tpu.online_softmax (aligned + ragged 70x200 on tpu_v5e@v0 and tpu_v6e@v0)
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
def test_tpu_online_softmax_end_to_end(target: str, m: int, n: int):
    tpu_arch = _arch_for_target(target)
    sym = f"{tpu_arch}_softmax_{m}x{n}"
    mlir = _online_softmax_mlir(m, n, sym=sym)
    contract = _contract_for_roles(["input", "output"])
    s = Session(mlir, contract, target=target, allowed_policies=ALL_TPU_POLICIES)
    s = s.lower_subgraph("tpu.online_softmax", m=m, n=n, symbol=sym)

    with tempfile.TemporaryDirectory() as tmp:
        receipt = s.build(tmp)
        st = receipt.stages[0]
        assert st["backend"] == "mosaic-tpu"
        assert st["artifact_ext"] == ".tpu.mlir"
        assert st["emission_assurance"]["label"] == "proved"
        expected_thm = f"Kcert.Numerics.output.TpuNativeRefinement.{tpu_arch}_online_softmax_emit_refined"
        assert st["emission_assurance"]["theorem"] == expected_thm
        assert st["validation"]["tpu_arch"] == tpu_arch
        mosaic_src = st["mosaic_source"]

    validate_mosaic_mlir(mosaic_src, tpu_arch=tpu_arch)

    rng = np.random.default_rng(3000 + m + n)
    x = rng.standard_normal((m, n), dtype=np.float32) * 2.0
    y_init = np.zeros((m, n), dtype=np.float32)
    outputs, _ = msim.execute_mosaic_mlir(
        mosaic_src,
        {"X": x, "Y": y_init},
        tpu_arch=tpu_arch,
        validate=True,
    )
    got = outputs["Y"]
    x64 = x.astype(np.float64)
    e = np.exp(x64 - np.max(x64, axis=1, keepdims=True))
    ref = e / np.sum(e, axis=1, keepdims=True)
    assert not np.any(np.isnan(got))
    assert float(np.max(np.abs(got.astype(np.float64) - ref))) < 1e-5


# ---------------------------------------------------------------------------
# 4. tpu.fused_online_sdpa (aligned + ragged, incl. head_dim=140 on v6e)
# ---------------------------------------------------------------------------

@pytest.mark.parametrize(
    "target,m,n,d,scale_num,scale_den",
    [
        ("tpu_v5e@v0", 64, 128, 64, 1, 8),
        ("tpu_v5e@v0", 70, 200, 64, 1, 8),
        ("tpu_v6e@v0", 64, 128, 64, 1, 8),
        ("tpu_v6e@v0", 70, 200, 140, 1, 12),
    ],
)
def test_tpu_fused_online_sdpa_end_to_end(
    target: str, m: int, n: int, d: int, scale_num: int, scale_den: int
):
    tpu_arch = _arch_for_target(target)
    sym = f"{tpu_arch}_sdpa_{m}x{n}x{d}"
    scale = scale_num / scale_den
    mlir = _fused_online_sdpa_mlir(m, n, d, scale, sym=sym)
    contract = _contract_for_roles(["input", "input", "input", "output"])
    s = Session(mlir, contract, target=target, allowed_policies=ALL_TPU_POLICIES)
    s = s.lower_subgraph(
        "tpu.fused_online_sdpa",
        m=m, n=n, k=d, scale_num=scale_num, scale_den=scale_den, symbol=sym,
    )

    with tempfile.TemporaryDirectory() as tmp:
        receipt = s.build(tmp)
        st = receipt.stages[0]
        assert st["backend"] == "mosaic-tpu"
        assert st["artifact_ext"] == ".tpu.mlir"
        assert st["emission_assurance"]["label"] == "proved"
        expected_thm = f"Kcert.Numerics.output.TpuNativeRefinement.{tpu_arch}_fused_online_sdpa_emit_refined"
        assert st["emission_assurance"]["theorem"] == expected_thm
        assert st["validation"]["tpu_arch"] == tpu_arch
        mosaic_src = st["mosaic_source"]

    validate_mosaic_mlir(mosaic_src, tpu_arch=tpu_arch)

    rng = np.random.default_rng(4000 + m + n + d)
    q = rng.standard_normal((m, d), dtype=np.float32) * 0.35
    k_mat = rng.standard_normal((n, d), dtype=np.float32) * 0.35
    v = rng.standard_normal((n, d), dtype=np.float32) * 0.35
    o_init = np.zeros((m, d), dtype=np.float32)
    outputs, sim = msim.execute_mosaic_mlir(
        mosaic_src,
        {"Q": q, "K": k_mat, "V": v, "O": o_init},
        tpu_arch=tpu_arch,
        validate=True,
    )
    got = outputs["O"]
    q64 = msim.round_to_bf16_fp32(q).astype(np.float64)
    k64 = msim.round_to_bf16_fp32(k_mat).astype(np.float64)
    v64 = msim.round_to_bf16_fp32(v).astype(np.float64)
    scores = (q64 @ k64.T) * scale
    p = np.exp(scores - np.max(scores, axis=1, keepdims=True))
    p = p / np.sum(p, axis=1, keepdims=True)
    ref = p @ v64
    assert not np.any(np.isnan(got))
    assert sim.stats["mxu_ops"] > 0
    assert sim.stats["xlu_transposes"] > 0
    assert float(np.max(np.abs(got.astype(np.float64) - ref))) < 5e-3


# ---------------------------------------------------------------------------
# 5. Multi-stage Layer-1 (prune_dead + reorder) -> lower_subgraph on TPU
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("target", ["tpu_v5e@v0", "tpu_v6e@v0"])
def test_tpu_multistage_layer1_prune_reorder_and_lower(target: str):
    tpu_arch = _arch_for_target(target)
    mlir = _multistage_gemm_rmsnorm_mlir()
    contract = _contract_for_roles(["input", "input", "output", "input", "input", "output"])
    s = Session(mlir, contract, target=target, allowed_policies=ALL_TPU_POLICIES)
    assert [st.id for st in s.stages()] == ["dead_stage", "stage_rms", "stage_gemm"]

    s = s.prune_dead(["dead_stage"])
    assert [st.id for st in s.stages()] == ["stage_rms", "stage_gemm"]

    s = s.reorder("stage_rms", "stage_gemm")
    assert [st.id for st in s.stages()] == ["stage_gemm", "stage_rms"]

    s = s.lower_subgraph("tpu.bf16_gemm", stages=["stage_gemm"], m=128, n=128, k=128, symbol="pipe_gemm")
    s = s.lower_subgraph("tpu.rmsnorm", stages=["stage_rms"], m=128, n=256, eps_num=1, eps_den=1000000, symbol="pipe_rms")

    with tempfile.TemporaryDirectory() as tmp:
        receipt = s.build(tmp)
        assert len(receipt.stages) == 2
        for st in receipt.stages:
            assert st["backend"] == "mosaic-tpu"
            assert st["artifact_ext"] == ".tpu.mlir"
            assert st["emission_assurance"]["label"] == "proved"
            assert st["validation"]["tpu_arch"] == tpu_arch
            validate_mosaic_mlir(st["mosaic_source"], tpu_arch=tpu_arch)


# ---------------------------------------------------------------------------
# 6. Fail-Closed Negative Controls
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("non_tpu_target", ["a100@v0", "h100@v0", "trn1@v0", "trn2@v0"])
def test_non_tpu_targets_reject_all_tpu_lowerings(non_tpu_target: str):
    # bf16_gemm
    s1 = Session(_bf16_gemm_mlir(64, 64, 64), _contract_for_roles(["input", "input", "output"]),
                 target=non_tpu_target, allowed_policies=ALL_TPU_POLICIES)
    with pytest.raises(Rejected):
        s1.lower_subgraph("tpu.bf16_gemm", m=64, n=64, k=64)

    # rmsnorm
    s2 = Session(_rmsnorm_mlir(64, 64), _contract_for_roles(["input", "input", "output"]),
                 target=non_tpu_target, allowed_policies=ALL_TPU_POLICIES)
    with pytest.raises(Rejected):
        s2.lower_subgraph("tpu.rmsnorm", m=64, n=64)

    # online_softmax
    s3 = Session(_online_softmax_mlir(64, 64), _contract_for_roles(["input", "output"]),
                 target=non_tpu_target, allowed_policies=ALL_TPU_POLICIES)
    with pytest.raises(Rejected):
        s3.lower_subgraph("tpu.online_softmax", m=64, n=64)

    # fused_online_sdpa
    s4 = Session(_fused_online_sdpa_mlir(64, 64, 64, 0.125),
                 _contract_for_roles(["input", "input", "input", "output"]),
                 target=non_tpu_target, allowed_policies=ALL_TPU_POLICIES)
    with pytest.raises(Rejected):
        s4.lower_subgraph("tpu.fused_online_sdpa", m=64, n=64, k=64, scale_num=1, scale_den=8)


@pytest.mark.parametrize("tpu_target", ["tpu_v5e@v0", "tpu_v6e@v0"])
def test_tpu_targets_reject_trn_and_cuda_hopper_lowerings(tpu_target: str):
    gemm_mlir = _bf16_gemm_mlir(64, 64, 64)
    contract = _contract_for_roles(["input", "input", "output"])
    s = Session(
        gemm_mlir,
        contract,
        target=tpu_target,
        allowed_policies=("exact", "trn1-bf16-matmul/v1", "trn2-lnc2-bf16-matmul/v1", "a100-tf32-mma/v1"),
    )
    with pytest.raises(Rejected):
        s.lower_subgraph("trn.bf16_gemm", m=64, n=64, k=64)
    with pytest.raises(Rejected):
        s.lower_subgraph("trn.lnc2_bf16_gemm", m=64, n=64, k=64)
    with pytest.raises(Rejected):
        s.lower_subgraph("contraction.tf32_mma_bmm")
    with pytest.raises(Exception):
        emit_hopper_wgmma(variant="bf16_m64n256k16", m=128, n=256, k=128, target=tpu_target)


def test_tpu_sdpa_head_dim_generation_limits():
    # v5e rejects k=140 > 128
    s_v5e = Session(
        _fused_online_sdpa_mlir(64, 64, 140, 0.125),
        _contract_for_roles(["input", "input", "input", "output"]),
        target="tpu_v5e@v0",
        allowed_policies=ALL_TPU_POLICIES,
    )
    with pytest.raises(Rejected):
        s_v5e.lower_subgraph("tpu.fused_online_sdpa", m=64, n=64, k=140, scale_num=1, scale_den=8)

    # v6e rejects k=257 > 256
    s_v6e = Session(
        _fused_online_sdpa_mlir(32, 32, 257, 0.125),
        _contract_for_roles(["input", "input", "input", "output"]),
        target="tpu_v6e@v0",
        allowed_policies=ALL_TPU_POLICIES,
    )
    with pytest.raises(Rejected):
        s_v6e.lower_subgraph("tpu.fused_online_sdpa", m=32, n=32, k=257, scale_num=1, scale_den=8)


@pytest.mark.parametrize("tpu_target", ["tpu_v5e@v0", "tpu_v6e@v0"])
def test_tpu_rejects_copy_loop_extent_mismatch_cross_family_and_exact_only(tpu_target: str):
    # 1D copy loop rejected for online_softmax (same arity 2, same extents 16)
    s_copy = Session(
        _copy_stage_mlir(size=16),
        _contract_for_roles(["input", "output"]),
        target=tpu_target,
        allowed_policies=ALL_TPU_POLICIES,
    )
    with pytest.raises(Rejected):
        s_copy.lower_subgraph("tpu.online_softmax", m=4, n=4)

    # Mismatched buffer extents rejected
    s_ext = Session(
        _bf16_gemm_mlir(64, 64, 64),
        _contract_for_roles(["input", "input", "output"]),
        target=tpu_target,
        allowed_policies=ALL_TPU_POLICIES,
    )
    with pytest.raises(Rejected):
        s_ext.lower_subgraph("tpu.bf16_gemm", m=64, n=64, k=32)

    # Cross-family: GEMM MLIR lowered as RMSNorm rejected
    with pytest.raises(Rejected):
        s_ext.lower_subgraph("tpu.rmsnorm", m=64, n=64)

    # Cross-family: RMSNorm MLIR lowered as GEMM rejected
    s_rms = Session(
        _rmsnorm_mlir(64, 64),
        _contract_for_roles(["input", "input", "output"]),
        target=tpu_target,
        allowed_policies=ALL_TPU_POLICIES,
    )
    with pytest.raises(Rejected):
        s_rms.lower_subgraph("tpu.bf16_gemm", m=64, n=64, k=1)

    # allowed_policies=("exact",) rejected for all TPU numerical lowerings
    s_exact = Session(
        _bf16_gemm_mlir(64, 64, 64),
        _contract_for_roles(["input", "input", "output"]),
        target=tpu_target,
        allowed_policies=("exact",),
    )
    with pytest.raises(Rejected):
        s_exact.lower_subgraph("tpu.bf16_gemm", m=64, n=64, k=64)

    # Explicit wrong policy (policy="exact" and policy="tpu-rmsnorm-vpu/v1" on tpu.bf16_gemm) rejected
    with pytest.raises(Rejected):
        s_ext.lower_subgraph("tpu.bf16_gemm", m=64, n=64, k=64, policy="exact")
    with pytest.raises(Rejected):
        s_ext.lower_subgraph("tpu.bf16_gemm", m=64, n=64, k=64, policy="tpu-rmsnorm-vpu/v1")

    # Invalid MLIR symbol rejected
    with pytest.raises(Rejected):
        s_ext.lower_subgraph("tpu.bf16_gemm", m=64, n=64, k=64, symbol="123bad")

    # RMSNorm eps < 1e-6 rejected by Coq tpu_kernel_dims_validb
    with pytest.raises(Rejected):
        s_rms.lower_subgraph("tpu.rmsnorm", m=64, n=64, eps_num=1, eps_den=10000000)


@pytest.mark.parametrize("tpu_target", ["tpu_v5e@v0", "tpu_v6e@v0"])
def test_tpu_rejects_integer_i32_buffers(tpu_target: str):
    """Integer memref<16xi32> buffers must be rejected fail-closed by TPU families."""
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
        _contract_for_roles(["input", "input", "output"]),
        target=tpu_target,
        allowed_policies=ALL_TPU_POLICIES,
    )
    with pytest.raises(Rejected) as exc:
        s.lower_subgraph("tpu.bf16_gemm", m=4, n=4, k=4)
    assert exc.value.code == "template_refused"
    assert exc.value.diagnostic is not None
    assert exc.value.diagnostic.get("reason") == "elem_type_mismatch"
