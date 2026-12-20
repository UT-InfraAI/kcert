"""Tests for Google TPU (tpu_v5e@v0 & tpu_v6e@v0) profiles, Mosaic MLIR validator, and physical simulator."""
from __future__ import annotations

import math
from pathlib import Path
import sys
import tempfile
import numpy as np
import pytest

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
TPU_TEST_DIR = Path(__file__).resolve().parent
if str(TPU_TEST_DIR) not in sys.path:
    sys.path.insert(0, str(TPU_TEST_DIR))

from runtime import profiles
from runtime.backend.mosaic_tpu import (
    MosaicValidationError,
    compile_mosaic_mlir,
    validate_mosaic_mlir,
)
from mosaic_sim import (
    TpuHardwareViolation,
    TpuTensorCoreSim,
    build_bf16_gemm_mlir,
    build_fused_online_sdpa_mlir,
    build_online_softmax_mlir,
    build_rmsnorm_mlir,
    execute_mosaic_mlir,
    round_to_bf16_fp32,
)


# ---------------------------------------------------------------------------
# 1. Target profile & compile driver tests
# ---------------------------------------------------------------------------


def test_tpu_target_profiles_and_backward_compat():
    assert profiles.PROFILE_IDS == ("a100@v0", "h100@v0")
    assert profiles.NEURON_PROFILE_IDS == ("trn1@v0", "trn2@v0")
    assert profiles.TPU_PROFILE_IDS == ("tpu_v5e@v0", "tpu_v6e@v0")
    assert set(profiles.ALL_PROFILE_IDS) == {
        "a100@v0", "h100@v0", "trn1@v0", "trn2@v0", "tpu_v5e@v0", "tpu_v6e@v0",
    }

    v5e = profiles.profile("tpu_v5e@v0")
    v6e = profiles.profile("tpu_v6e@v0")
    assert profiles.backend_for_profile("tpu_v5e@v0") == "mosaic-tpu"
    assert profiles.backend_for_profile("tpu_v6e@v0") == "mosaic-tpu"
    assert (v5e["tpu_arch"], v5e["mxu_dim"], v5e["vmem_bytes"], v5e["dma_sems"]) == ("tpu_v5e", 128, 16777216, 8)
    assert (v6e["tpu_arch"], v6e["mxu_dim"], v6e["vmem_bytes"], v6e["dma_sems"]) == ("tpu_v6e", 256, 33554432, 8)
    assert v5e["vreg_sublanes"] == 8 and v5e["vreg_lanes"] == 128 and v5e["smem_bytes"] == 1048576
    assert v6e["vreg_sublanes"] == 8 and v6e["vreg_lanes"] == 128 and v6e["smem_bytes"] == 1048576

    assert profiles.profile_for_target({"profile": "tpu-v5e-core-int/v1", "architecture": "tpu_v5e"}) == "tpu_v5e@v0"
    assert profiles.profile_for_target({"profile": "tpu-v6e-core-scalar-fp/v1", "architecture": "tpu_v6e"}) == "tpu_v6e@v0"
    with pytest.raises(ValueError, match="architecture differs"):
        profiles.profile_for_target({"profile": "tpu-v5e-core-int/v1", "architecture": "tpu_v6e"})
    assert not profiles.device_matches("tpu_v5e@v0", (8, 0), "NVIDIA A100")


def test_compile_mosaic_mlir_receipt():
    code = build_bf16_gemm_mlir(128, 128, 128, tpu_arch="tpu_v5e")
    with tempfile.TemporaryDirectory() as tmp:
        receipt = compile_mosaic_mlir(code, profile="tpu_v5e@v0", out_dir=Path(tmp))
        assert receipt["schema"] == "kcert.mosaic-tpu-receipt/v1"
        assert receipt["backend"] == "mosaic-tpu"
        assert receipt["tpu_arch"] == "tpu_v5e"
        assert receipt["status"] in ("compile_only_host", "ready_for_tpu_execution")
        assert len(receipt["sha256"]) == 64
        assert receipt["validation"]["kernel_name"] == "tpu_bf16_gemm"
        assert receipt["artifact_path"] is not None
        assert Path(receipt["artifact_path"]).is_file()


# ---------------------------------------------------------------------------
# 2. All 4 anchor Mosaic MLIR kernels on tpu_v5e (128x128) & tpu_v6e (256x256)
#    across aligned AND ragged shapes against exact FP64 NumPy references
# ---------------------------------------------------------------------------


@pytest.mark.parametrize(
    "tpu_arch,shape",
    [
        ("tpu_v5e", (128, 128, 128)),
        ("tpu_v5e", (130, 140, 135)),
        ("tpu_v6e", (256, 256, 256)),
        ("tpu_v6e", (260, 270, 265)),
    ],
)
def test_anchor_bf16_gemm(tpu_arch: str, shape: tuple[int, int, int]):
    m, n, k = shape
    rng = np.random.default_rng(1000 + m + n + k)
    a = (rng.standard_normal((m, k)) * 0.5).astype(np.float32)
    b = (rng.standard_normal((k, n)) * 0.5).astype(np.float32)
    c = np.zeros((m, n), dtype=np.float32)

    code = build_bf16_gemm_mlir(m, n, k, tpu_arch=tpu_arch, zero_pad=True)
    meta = validate_mosaic_mlir(code, tpu_arch=tpu_arch)
    assert meta["kernel_name"] == "tpu_bf16_gemm"
    assert meta["tpu_arch"] == tpu_arch
    assert len(meta["mxu_ops"]) == 1

    out, sim = execute_mosaic_mlir(code, {"A": a, "B": b, "C": c}, tpu_arch=tpu_arch)
    got = out["C"]
    ref = round_to_bf16_fp32(a).astype(np.float64) @ round_to_bf16_fp32(b).astype(np.float64)
    assert not np.any(np.isnan(got))
    max_err = float(np.max(np.abs(got.astype(np.float64) - ref)))
    assert max_err < 1e-4, f"{tpu_arch} {shape}: max_err={max_err}"
    assert sim.stats["mxu_ops"] >= 1


@pytest.mark.parametrize(
    "tpu_arch,shape",
    [
        ("tpu_v5e", (128, 128)),
        ("tpu_v5e", (130, 140)),
        ("tpu_v6e", (256, 256)),
        ("tpu_v6e", (260, 270)),
    ],
)
def test_anchor_rmsnorm(tpu_arch: str, shape: tuple[int, int]):
    rows, cols = shape
    eps = 1e-5
    rng = np.random.default_rng(2000 + rows + cols)
    x = (rng.standard_normal((rows, cols)) * 0.75).astype(np.float32)
    w = (rng.standard_normal((1, cols)) * 0.5 + 1.0).astype(np.float32)
    y = np.zeros((rows, cols), dtype=np.float32)

    code = build_rmsnorm_mlir(rows, cols, eps=eps, tpu_arch=tpu_arch)
    out, _ = execute_mosaic_mlir(
        code, {"X": x, "W": w, "Y": y}, tpu_arch=tpu_arch, enforce_vpu_domains=True
    )
    got = out["Y"]
    x64 = x.astype(np.float64)
    w64 = w.astype(np.float64)
    ref = x64 * (1.0 / np.sqrt(np.mean(x64 * x64, axis=1, keepdims=True) + eps)) * w64
    assert not np.any(np.isnan(got))
    max_err = float(np.max(np.abs(got.astype(np.float64) - ref)))
    assert max_err < 1e-5, f"{tpu_arch} {shape}: max_err={max_err}"


@pytest.mark.parametrize(
    "tpu_arch,shape",
    [
        ("tpu_v5e", (128, 256)),
        ("tpu_v5e", (130, 140)),
        ("tpu_v6e", (256, 512)),
        ("tpu_v6e", (260, 270)),
    ],
)
def test_anchor_online_softmax(tpu_arch: str, shape: tuple[int, int]):
    rows, cols = shape
    rng = np.random.default_rng(3000 + rows + cols)
    x = (rng.standard_normal((rows, cols)) * 2.0).astype(np.float32)
    y = np.zeros((rows, cols), dtype=np.float32)

    code = build_online_softmax_mlir(rows, cols, tpu_arch=tpu_arch)
    out, _ = execute_mosaic_mlir(code, {"X": x, "Y": y}, tpu_arch=tpu_arch)
    got = out["Y"]
    x64 = x.astype(np.float64)
    shifted = x64 - np.max(x64, axis=1, keepdims=True)
    ex = np.exp(shifted)
    ref = ex / np.sum(ex, axis=1, keepdims=True)
    assert not np.any(np.isnan(got))
    max_err = float(np.max(np.abs(got.astype(np.float64) - ref)))
    assert max_err < 1e-6, f"{tpu_arch} {shape}: max_err={max_err}"
    row_sums = np.sum(got.astype(np.float64), axis=1)
    assert float(np.max(np.abs(row_sums - 1.0))) < 1e-5


@pytest.mark.parametrize(
    "tpu_arch,shape",
    [
        ("tpu_v5e", (128, 128, 64)),
        ("tpu_v5e", (130, 140, 64)),
        ("tpu_v6e", (256, 256, 128)),
        ("tpu_v6e", (260, 270, 64)),
    ],
)
def test_anchor_fused_online_sdpa(tpu_arch: str, shape: tuple[int, int, int]):
    q_len, kv_len, head_dim = shape
    rng = np.random.default_rng(4000 + q_len + kv_len + head_dim)
    q = (rng.standard_normal((q_len, head_dim)) * 0.5).astype(np.float32)
    k = (rng.standard_normal((kv_len, head_dim)) * 0.5).astype(np.float32)
    v = (rng.standard_normal((kv_len, head_dim)) * 0.5).astype(np.float32)
    o = np.zeros((q_len, head_dim), dtype=np.float32)

    code = build_fused_online_sdpa_mlir(q_len, kv_len, head_dim, tpu_arch=tpu_arch)
    out, sim = execute_mosaic_mlir(code, {"Q": q, "K": k, "V": v, "O": o}, tpu_arch=tpu_arch)
    got = out["O"]

    q64 = round_to_bf16_fp32(q).astype(np.float64)
    k64 = round_to_bf16_fp32(k).astype(np.float64)
    v64 = round_to_bf16_fp32(v).astype(np.float64)
    scores = (q64 @ k64.T) * (1.0 / math.sqrt(float(head_dim)))
    scores -= np.max(scores, axis=1, keepdims=True)
    probs = np.exp(scores)
    probs /= np.sum(probs, axis=1, keepdims=True)
    ref = probs @ v64

    assert not np.any(np.isnan(got))
    max_err = float(np.max(np.abs(got.astype(np.float64) - ref)))
    # BF16 P matrix quantization gives ~2e-3 tolerance vs exact FP64 probs
    assert max_err < 5e-3, f"{tpu_arch} {shape}: max_err={max_err}"
    assert sim.stats["xlu_transposes"] >= 1
    assert sim.stats["mxu_ops"] >= 2


# ---------------------------------------------------------------------------
# 3. Adversarial negative controls (validator + hardware simulator)
# ---------------------------------------------------------------------------


def test_negative_fastmath_rejected():
    bad = """module {
  func.func @bad_fm(%X: memref<16x16xf32>) attributes {fastmath = fastmath<fast>} {
    return
  }
}
"""
    with pytest.raises(MosaicValidationError, match="fastmath"):
        validate_mosaic_mlir(bad, tpu_arch="tpu_v5e")

    good = """module {
  func.func @ok_fm(%X: memref<16x16xf32>) attributes {fastmath = fastmath<none>} {
    return
  }
}
"""
    meta = validate_mosaic_mlir(good, tpu_arch="tpu_v5e")
    assert meta["kernel_name"] == "ok_fm"


def test_negative_overlapping_vmem_rejected():
    bad = """module {
  func.func @overlap(%A: memref<64x64xbf16>) {
    %b0 = tpu.vmem_alloc {byte_offset = 0, byte_len = 8192} : memref<64x64xbf16, #tpu.vmem>
    %b1 = tpu.vmem_alloc {byte_offset = 4096, byte_len = 8192} : memref<64x64xbf16, #tpu.vmem>
    return
  }
}
"""
    with pytest.raises(MosaicValidationError, match="overlaps"):
        validate_mosaic_mlir(bad, tpu_arch="tpu_v5e")


def test_negative_unaligned_vmem_offset_rejected():
    bad = """module {
  func.func @unaligned(%A: memref<64x64xbf16>) {
    %b0 = tpu.vmem_alloc {byte_offset = 512, byte_len = 8192} : memref<64x64xbf16, #tpu.vmem>
    return
  }
}
"""
    with pytest.raises(MosaicValidationError, match="multiples of 4096"):
        validate_mosaic_mlir(bad, tpu_arch="tpu_v5e")


def test_negative_vmem_overflow_v5e_rejected_but_v6e_accepted():
    # 20 MiB allocation: exceeds 16 MiB on tpu_v5e, fits in 32 MiB on tpu_v6e
    code = """module {
  func.func @big_vmem(%A: memref<16x16xf32>) {
    %b0 = tpu.vmem_alloc {byte_offset = 0, byte_len = 20971520} : memref<16x16xf32, #tpu.vmem>
    return
  }
}
"""
    with pytest.raises(MosaicValidationError, match="exceeds tpu_v5e capacity"):
        validate_mosaic_mlir(code, tpu_arch="tpu_v5e")
    meta = validate_mosaic_mlir(code, tpu_arch="tpu_v6e")
    assert meta["vmem_allocations"][0]["byte_len"] == 20971520


def test_negative_256_mxu_rejected_on_v5e_accepted_on_v6e():
    code = build_bf16_gemm_mlir(256, 256, 256, tpu_arch="tpu_v6e")
    with pytest.raises(MosaicValidationError, match="exceeds tpu_v5e MXU limit"):
        validate_mosaic_mlir(code, tpu_arch="tpu_v5e")
    meta = validate_mosaic_mlir(code, tpu_arch="tpu_v6e")
    assert meta["mxu_ops"][0]["m"] == 256


def test_negative_unknown_op_rejected_fail_closed():
    bad = """module {
  func.func @unknown_op(%A: memref<16x16xf32>) {
    %x = llvm.inline_asm "nop"
    return
  }
}
"""
    with pytest.raises(MosaicValidationError, match="unknown or disallowed"):
        validate_mosaic_mlir(bad, tpu_arch="tpu_v5e")


def test_negative_missing_wait_dma_validator_and_runtime_violation():
    # Case A: using VMEM buffer while DMA is IN_FLIGHT
    use_while_in_flight = """module {
  func.func @no_wait_use(%A: memref<16x16xbf16>, %B: memref<16x16xbf16>, %C: memref<16x16xf32>) {
    %a = tpu.vmem_alloc {byte_offset = 0, byte_len = 4096} : memref<16x16xbf16, #tpu.vmem>
    %b = tpu.vmem_alloc {byte_offset = 4096, byte_len = 4096} : memref<16x16xbf16, #tpu.vmem>
    %c = tpu.vmem_alloc {byte_offset = 8192, byte_len = 4096} : memref<16x16xf32, #tpu.vmem>
    tpu.enqueue_dma %A[0, 0], %a[0, 0] {rows = 16, cols = 16, sem = 0}
    tpu.enqueue_dma %B[0, 0], %b[0, 0] {rows = 16, cols = 16, sem = 1}
    tpu.wait_dma {sem = 1}
    tpu.matmul %a, %b, %c {m = 16, n = 16, k = 16, accumulate = false}
    tpu.wait_dma {sem = 0}
    return
  }
}
"""
    with pytest.raises(MosaicValidationError, match="in flight on DMA semaphore 0"):
        validate_mosaic_mlir(use_while_in_flight, tpu_arch="tpu_v5e")

    args = {
        "A": np.ones((16, 16), dtype=np.float32),
        "B": np.ones((16, 16), dtype=np.float32),
        "C": np.zeros((16, 16), dtype=np.float32),
    }
    with pytest.raises(TpuHardwareViolation, match="IN_FLIGHT on DMA semaphore 0"):
        execute_mosaic_mlir(use_while_in_flight, args, tpu_arch="tpu_v5e", validate=False)

    # Case B: returning with a semaphore still IN_FLIGHT
    exit_in_flight = """module {
  func.func @no_wait_exit(%A: memref<16x16xbf16>) {
    %a = tpu.vmem_alloc {byte_offset = 0, byte_len = 4096} : memref<16x16xbf16, #tpu.vmem>
    tpu.enqueue_dma %A[0, 0], %a[0, 0] {rows = 16, cols = 16, sem = 3}
    return
  }
}
"""
    with pytest.raises(MosaicValidationError, match="still in flight at function return"):
        validate_mosaic_mlir(exit_in_flight, tpu_arch="tpu_v5e")
    with pytest.raises(TpuHardwareViolation, match="still IN_FLIGHT"):
        execute_mosaic_mlir(
            exit_in_flight, {"A": np.ones((16, 16), dtype=np.float32)}, tpu_arch="tpu_v5e", validate=False
        )


def test_negative_unzeroed_padded_vmem_triggers_zero_times_nan():
    # Ragged 70x64 @ 64x90 inside 128x128 tile WITHOUT tpu.vmem_zero -> NaN corruption!
    m, n, k = 70, 90, 64
    a = np.ones((m, k), dtype=np.float32)
    b = np.ones((k, n), dtype=np.float32)
    c = np.zeros((m, n), dtype=np.float32)

    bad_code = build_bf16_gemm_mlir(m, n, k, tpu_arch="tpu_v5e", zero_pad=False)
    out_bad, _ = execute_mosaic_mlir(bad_code, {"A": a, "B": b, "C": c}, tpu_arch="tpu_v5e")
    assert np.any(np.isnan(out_bad["C"])), "unzeroed padded VMEM must trigger 0 * NaN corruption"

    good_code = build_bf16_gemm_mlir(m, n, k, tpu_arch="tpu_v5e", zero_pad=True)
    out_good, _ = execute_mosaic_mlir(good_code, {"A": a, "B": b, "C": c}, tpu_arch="tpu_v5e")
    assert not np.any(np.isnan(out_good["C"]))
    assert np.allclose(out_good["C"], float(k), atol=1e-4)


def test_vpu_domain_check_and_xlu_bit_exact_transpose():
    # VPU domain check negative control
    dom_code = """module {
  func.func @exp_dom(%X: memref<8x8xf32>, %Y: memref<8x8xf32>) {
    %x = tpu.vmem_alloc {byte_offset = 0, byte_len = 4096} : memref<8x8xf32, #tpu.vmem>
    %y = tpu.vmem_alloc {byte_offset = 4096, byte_len = 4096} : memref<8x8xf32, #tpu.vmem>
    tpu.enqueue_dma %X[0, 0], %x[0, 0] {rows = 8, cols = 8, sem = 0}
    tpu.wait_dma {sem = 0}
    tpu.vpu_unary %x, %y {op = "exp", domain_lo = -80.0, domain_hi = 80.0}
    tpu.enqueue_dma %y[0, 0], %Y[0, 0] {rows = 8, cols = 8, sem = 1}
    tpu.wait_dma {sem = 1}
    return
  }
}
"""
    x_oob = np.full((8, 8), 100.0, dtype=np.float32)
    with pytest.raises(TpuHardwareViolation, match="domain_hi"):
        execute_mosaic_mlir(dom_code, {"X": x_oob, "Y": np.zeros((8, 8), dtype=np.float32)}, tpu_arch="tpu_v5e")

    # XLU bit-exact 8x128 transpose preserves NaN and Inf bit patterns verbatim
    xlu_code = """module {
  func.func @xlu_t(%X: memref<8x128xf32>, %Y: memref<128x8xf32>) {
    %x = tpu.vmem_alloc {byte_offset = 0, byte_len = 4096} : memref<8x128xf32, #tpu.vmem>
    %y = tpu.vmem_alloc {byte_offset = 4096, byte_len = 4096} : memref<128x8xf32, #tpu.vmem>
    tpu.enqueue_dma %X[0, 0], %x[0, 0] {rows = 8, cols = 128, sem = 0}
    tpu.wait_dma {sem = 0}
    tpu.xlu_transpose %x, %y {rows = 8, cols = 128}
    tpu.enqueue_dma %y[0, 0], %Y[0, 0] {rows = 128, cols = 8, sem = 1}
    tpu.wait_dma {sem = 1}
    return
  }
}
"""
    src = np.arange(8 * 128, dtype=np.float32).reshape(8, 128)
    src[0, 0] = np.nan
    src[3, 17] = np.inf
    src[7, 127] = -np.inf
    out, sim = execute_mosaic_mlir(xlu_code, {"X": src, "Y": np.zeros((128, 8), dtype=np.float32)}, tpu_arch="tpu_v5e")
    got_bits = out["Y"].view(np.uint32)
    ref_bits = src.T.copy().view(np.uint32)
    assert np.array_equal(got_bits, ref_bits)
    assert sim.stats["xlu_transposes"] == 1
