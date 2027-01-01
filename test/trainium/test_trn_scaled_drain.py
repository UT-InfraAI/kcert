#!/usr/bin/env python3
"""Unit tests for scaled PSUM drain (nisa.tensor_scalar) and pre-cast FP32 activation_reduce.

Covers:
1. NeuronCoreSim: nc_matmul -> nisa.tensor_scalar(dst, psum, op0=nl.multiply, operand0=..., engine=nisa.engine.vector)
   with both (128, 1) SBUF operand0 and scalar float operand0, PSUM DRAINED state transition,
   double-drain rejection, empty-bank rejection, non-vector engine rejection, and bank reuse.
2. runtime.backend.neuron_nki: validate_nki_source + verify_nki_lifecycle_manifest agreement
   for tensor_scalar PSUM drain (op="tensor_scalar", engine="vector") and fail-closed rejection
   of illegal engines (scalar / gpsimd) and mismatched manifest bank / engine / op.
3. NeuronCoreSim: nisa.activation_reduce(dst=bf16_buf, op=nl.exp, data=x_f32, bias=neg_m,
   reduce_op=nl.add, reduce_res=sum_f32) reduces pre-cast FP32 values into reduce_res before
   casting dst to BF16, including (P, 1) bias broadcasting against (P, F) data.
"""
from __future__ import annotations

import copy
import json
from pathlib import Path
import sys
from typing import Any
import numpy as np
import pytest

ROOT = Path(__file__).resolve().parents[2]
for _p in (ROOT, Path(__file__).resolve().parent):
    if str(_p) not in sys.path:
        sys.path.insert(0, str(_p))

from runtime.backend.neuron_nki import (  # noqa: E402
    NkiValidationError,
    validate_nki_source,
    verify_nki_lifecycle_manifest,
)
import nki_isa_sim as sim  # noqa: E402


def _exec_nki_kernel(code: str, fn_name: str):
    ns: dict[str, Any] = {"nki": sim.nki, "nl": sim.nl, "nisa": sim.nisa}
    body_lines = [ln for ln in code.splitlines() if not ln.startswith("import nki")]
    exec("\n".join(body_lines), ns)  # noqa: S102
    return ns[fn_name]


# ---------------------------------------------------------------------------
# 1. NeuronCoreSim: nisa.tensor_scalar PSUM Scaled Drain & Lifecycle Checks
# ---------------------------------------------------------------------------


def test_sim_tensor_scalar_psum_drain_sbuf_vector_scale() -> None:
    rng = np.random.default_rng(42)
    a_np = (rng.standard_normal((128, 128)) * 0.25).astype(np.float32)
    b_np = (rng.standard_normal((128, 128)) * 0.25).astype(np.float32)
    scale_np = rng.uniform(0.1, 2.5, size=(128, 1)).astype(np.float32)

    core = sim.NeuronCoreSim(nc_arch="nc_v2")
    with core.activate():
        a_sbuf = sim.nl.ndarray((128, 128), dtype=sim.nl.bfloat16, buffer=sim.nl.sbuf, address=(0, 0))
        b_sbuf = sim.nl.ndarray((128, 128), dtype=sim.nl.bfloat16, buffer=sim.nl.sbuf, address=(0, 256))
        scale_sbuf = sim.nl.ndarray((128, 1), dtype=sim.nl.float32, buffer=sim.nl.sbuf, address=(0, 512))
        dst_sbuf = sim.nl.ndarray((128, 128), dtype=sim.nl.float32, buffer=sim.nl.sbuf, address=(0, 1024))
        p0 = sim.nl.ndarray((128, 128), dtype=sim.nl.float32, buffer=sim.nl.psum, address=(0, 0))

        a_sbuf.write_fp32(a_np)
        b_sbuf.write_fp32(b_np)
        scale_sbuf.write_fp32(scale_np)

        sim.nisa.nc_matmul(p0, a_sbuf, b_sbuf, accumulate=False)
        assert core.psum_state[0] == "OVERWRITTEN"

        sim.nisa.tensor_scalar(
            dst_sbuf, p0, op0=sim.nl.multiply, operand0=scale_sbuf, engine=sim.nisa.engine.vector
        )
        assert core.psum_state[0] == "DRAINED"
        got = dst_sbuf.read_fp32()

        # Double-drain on already-drained PSUM bank must raise TrnHardwareViolation.
        with pytest.raises(sim.TrnHardwareViolation, match="DRAINED"):
            sim.nisa.tensor_scalar(
                dst_sbuf, p0, op0=sim.nl.multiply, operand0=scale_sbuf, engine=sim.nisa.engine.vector
            )

    a_bf = sim.round_to_bf16_fp32(a_np)
    b_bf = sim.round_to_bf16_fp32(b_np)
    ref = (np.matmul(a_bf.T, b_bf).astype(np.float32) * scale_np).astype(np.float32)
    np.testing.assert_allclose(got, ref, rtol=1e-6, atol=1e-6)


def test_sim_tensor_scalar_psum_drain_scalar_float_and_accum_reuse() -> None:
    rng = np.random.default_rng(99)
    a0 = (rng.standard_normal((128, 128)) * 0.2).astype(np.float32)
    b0 = (rng.standard_normal((128, 64)) * 0.2).astype(np.float32)
    a1 = (rng.standard_normal((128, 128)) * 0.2).astype(np.float32)
    b1 = (rng.standard_normal((128, 64)) * 0.2).astype(np.float32)
    inv_sqrt_d = 0.125

    core = sim.NeuronCoreSim(nc_arch="nc_v2")
    with core.activate():
        a_sbuf = sim.nl.ndarray((128, 128), dtype=sim.nl.bfloat16, buffer=sim.nl.sbuf, address=(0, 0))
        b_sbuf = sim.nl.ndarray((128, 64), dtype=sim.nl.bfloat16, buffer=sim.nl.sbuf, address=(0, 256))
        dst_sbuf = sim.nl.ndarray((128, 64), dtype=sim.nl.float32, buffer=sim.nl.sbuf, address=(0, 512))
        p2 = sim.nl.ndarray((128, 64), dtype=sim.nl.float32, buffer=sim.nl.psum, address=(0, 2 * 2048))

        # Draining an EMPTY bank must raise TrnHardwareViolation.
        with pytest.raises(sim.TrnHardwareViolation, match="EMPTY"):
            sim.nisa.tensor_scalar(
                dst_sbuf, p2, op0=sim.nl.multiply, operand0=inv_sqrt_d, engine=sim.nisa.engine.vector
            )

        a_sbuf.write_fp32(a0)
        b_sbuf.write_fp32(b0)
        sim.nisa.nc_matmul(p2, a_sbuf, b_sbuf, accumulate=False)
        a_sbuf.write_fp32(a1)
        b_sbuf.write_fp32(b1)
        sim.nisa.nc_matmul(p2, a_sbuf, b_sbuf, accumulate=True)
        assert core.psum_state[2] == "ACCUM"

        sim.nisa.tensor_scalar(
            dst_sbuf, p2, op0=sim.nl.multiply, operand0=inv_sqrt_d, engine=sim.nisa.engine.vector
        )
        assert core.psum_state[2] == "DRAINED"
        got1 = dst_sbuf.read_fp32()

        # Re-seeding bank 2 with accumulate=False after drain succeeds and can be drained again.
        sim.nisa.nc_matmul(p2, a_sbuf, b_sbuf, accumulate=False)
        assert core.psum_state[2] == "OVERWRITTEN"
        sim.nisa.tensor_scalar(
            dst_sbuf, p2, op0=sim.nl.multiply, operand0=-0.5, engine=sim.nisa.engine.vector
        )
        assert core.psum_state[2] == "DRAINED"
        got2 = dst_sbuf.read_fp32()

    ref1 = (
        (
            np.matmul(sim.round_to_bf16_fp32(a0).T, sim.round_to_bf16_fp32(b0)).astype(np.float32)
            + np.matmul(sim.round_to_bf16_fp32(a1).T, sim.round_to_bf16_fp32(b1)).astype(np.float32)
        ).astype(np.float32)
        * np.float32(inv_sqrt_d)
    ).astype(np.float32)
    ref2 = (
        np.matmul(sim.round_to_bf16_fp32(a1).T, sim.round_to_bf16_fp32(b1)).astype(np.float32)
        * np.float32(-0.5)
    ).astype(np.float32)
    np.testing.assert_allclose(got1, ref1, rtol=1e-6, atol=1e-6)
    np.testing.assert_allclose(got2, ref2, rtol=1e-6, atol=1e-6)


@pytest.mark.parametrize("bad_engine", ["scalar", "gpsimd", "tensor", "dma"])
def test_sim_tensor_scalar_psum_drain_rejects_non_vector_engine(bad_engine: str) -> None:
    core = sim.NeuronCoreSim(nc_arch="nc_v2")
    with core.activate():
        a_sbuf = sim.nl.ndarray((128, 128), dtype=sim.nl.bfloat16, buffer=sim.nl.sbuf, address=(0, 0))
        b_sbuf = sim.nl.ndarray((128, 128), dtype=sim.nl.bfloat16, buffer=sim.nl.sbuf, address=(0, 256))
        dst_sbuf = sim.nl.ndarray((128, 128), dtype=sim.nl.float32, buffer=sim.nl.sbuf, address=(0, 512))
        p0 = sim.nl.ndarray((128, 128), dtype=sim.nl.float32, buffer=sim.nl.psum, address=(0, 0))
        a_sbuf.write_fp32(np.ones((128, 128), dtype=np.float32))
        b_sbuf.write_fp32(np.ones((128, 128), dtype=np.float32))
        sim.nisa.nc_matmul(p0, a_sbuf, b_sbuf, accumulate=False)

        with pytest.raises(sim.TrnHardwareViolation):
            sim.nisa.tensor_scalar(
                dst_sbuf, p0, op0=sim.nl.multiply, operand0=0.5, engine=bad_engine
            )
        # Bank must remain undrained after failed call.
        assert core.psum_state[0] == "OVERWRITTEN"


# ---------------------------------------------------------------------------
# 2. neuron_nki AST Validation & Lifecycle Manifest Agreement
# ---------------------------------------------------------------------------


def _scaled_drain_kernel_and_manifest() -> tuple[str, dict[str, Any]]:
    code = """import nki
import nki.language as nl
import nki.isa as nisa

@nki.jit
def scaled_gemm_tile(a_hbm, b_hbm, s_hbm):
    c_hbm = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.shared_hbm)
    a_sbuf = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 0))
    b_sbuf = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 256))
    s_sbuf = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 512))
    c_sbuf = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 1024))
    c_psum = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
    nisa.dma_copy(a_sbuf, a_hbm)
    nisa.dma_copy(b_sbuf, b_hbm)
    nisa.dma_copy(s_sbuf, s_hbm)
    nisa.nc_matmul(c_psum, a_sbuf, b_sbuf, accumulate=False)
    nisa.tensor_scalar(c_sbuf, c_psum, op0=nl.multiply, operand0=s_sbuf, engine=nisa.engine.vector)
    nisa.dma_copy(c_hbm, c_sbuf)
    return c_hbm
"""
    manifest = {
        "schema": "kcert.nki-lifecycle-manifest/v1",
        "kernel_name": "scaled_gemm_tile",
        "nc_arch": "nc_v2",
        "lnc_cores": 1,
        "sbuf_ssa_unpin": False,
        "sbuf_allocs": [
            {
                "buf_id": 0, "var": "a_sbuf", "shape": [128, 128], "dtype": "bfloat16",
                "p_start": 0, "p_len": 128, "f_byte_start": 0, "f_byte_len": 256, "zeroed": False,
            },
            {
                "buf_id": 1, "var": "b_sbuf", "shape": [128, 128], "dtype": "bfloat16",
                "p_start": 0, "p_len": 128, "f_byte_start": 256, "f_byte_len": 256, "zeroed": False,
            },
            {
                "buf_id": 2, "var": "s_sbuf", "shape": [128, 1], "dtype": "float32",
                "p_start": 0, "p_len": 128, "f_byte_start": 512, "f_byte_len": 4, "zeroed": False,
            },
            {
                "buf_id": 3, "var": "c_sbuf", "shape": [128, 128], "dtype": "float32",
                "p_start": 0, "p_len": 128, "f_byte_start": 1024, "f_byte_len": 512, "zeroed": False,
            },
        ],
        "psum_allocs": [
            {"bank": 0, "var": "c_psum", "p_len": 128, "f_elems": 128, "address": [0, 0]},
        ],
        "psum_ops": [
            {"kind": "matmul", "bank": 0, "psum_var": "c_psum", "accumulate": False, "double_row": False},
            {
                "kind": "drain", "bank": 0, "psum_var": "c_psum", "dst_var": "c_sbuf",
                "engine": "vector", "op": "tensor_scalar",
            },
        ],
        "engine_ports": [
            {"op": "dma_copy", "engine": "dma"},
            {"op": "dma_copy", "engine": "dma"},
            {"op": "dma_copy", "engine": "dma"},
            {"op": "nc_matmul", "engine": "tensor"},
            {"op": "tensor_scalar", "engine": "vector"},
            {"op": "dma_copy", "engine": "dma"},
        ],
    }
    return code, manifest


def test_validate_and_manifest_accepts_tensor_scalar_psum_drain() -> None:
    code, manifest = _scaled_drain_kernel_and_manifest()
    val = validate_nki_source(code, nc_arch="nc_v2", manifest=manifest)
    assert val["kernel_name"] == "scaled_gemm_tile"
    assert val["manifest_verification"]["verified"] is True
    assert val["manifest_verification"]["psum_ops_checked"] == 2

    res = verify_nki_lifecycle_manifest(code, json.dumps(manifest), nc_arch="nc_v2")
    assert res["verified"] is True

    # Also verify execution parity in NeuronCoreSim.
    rng = np.random.default_rng(123)
    a_np = (rng.standard_normal((128, 128)) * 0.25).astype(np.float32)
    b_np = (rng.standard_normal((128, 128)) * 0.25).astype(np.float32)
    s_np = rng.uniform(0.25, 2.0, size=(128, 1)).astype(np.float32)
    core = sim.NeuronCoreSim(nc_arch="nc_v2")
    with core.activate():
        fn = _exec_nki_kernel(code, "scaled_gemm_tile")
        out = sim.to_numpy_fp32(
            fn(
                sim.as_hbm_tensor(a_np, sim.BFLOAT16),
                sim.as_hbm_tensor(b_np, sim.BFLOAT16),
                sim.as_hbm_tensor(s_np, sim.FLOAT32),
            )
        )
        assert core.psum_state[0] == "DRAINED"
    ref = (
        np.matmul(sim.round_to_bf16_fp32(a_np).T, sim.round_to_bf16_fp32(b_np)).astype(np.float32) * s_np
    ).astype(np.float32)
    np.testing.assert_allclose(out, ref, rtol=1e-6, atol=1e-6)


@pytest.mark.parametrize(
    "bad_engine_expr",
    [
        "nisa.engine.scalar",
        "nisa.engine.gpsimd",
        "nisa.scalar_engine",
        "nisa.gpsimd_engine",
    ],
)
def test_validate_nki_source_rejects_illegal_tensor_scalar_psum_engine(bad_engine_expr: str) -> None:
    code, _ = _scaled_drain_kernel_and_manifest()
    bad_code = code.replace("engine=nisa.engine.vector", f"engine={bad_engine_expr}")
    with pytest.raises(NkiValidationError, match="tensor_scalar.*PSUM.*vector"):
        validate_nki_source(bad_code, nc_arch="nc_v2")
    with pytest.raises(NkiValidationError, match="tensor_scalar.*PSUM.*vector"):
        validate_nki_source(bad_code, nc_arch="nc_v3")


def test_manifest_rejects_wrong_engine_bank_or_op_on_tensor_scalar_drain() -> None:
    code, manifest = _scaled_drain_kernel_and_manifest()

    bad_engine_manifest = copy.deepcopy(manifest)
    bad_engine_manifest["psum_ops"][1]["engine"] = "scalar"
    with pytest.raises(NkiValidationError, match="PSUM operation sequence mismatch"):
        verify_nki_lifecycle_manifest(code, bad_engine_manifest, nc_arch="nc_v2")

    bad_bank_manifest = copy.deepcopy(manifest)
    bad_bank_manifest["psum_ops"][1]["bank"] = 1
    with pytest.raises(NkiValidationError, match="PSUM operation sequence mismatch"):
        verify_nki_lifecycle_manifest(code, bad_bank_manifest, nc_arch="nc_v2")

    bad_op_manifest = copy.deepcopy(manifest)
    bad_op_manifest["psum_ops"][1]["op"] = "tensor_copy"
    with pytest.raises(NkiValidationError, match="PSUM operation sequence mismatch"):
        verify_nki_lifecycle_manifest(code, bad_op_manifest, nc_arch="nc_v2")

    # Even if both source and manifest claim engine=scalar on PSUM drain, reject fail-closed.
    bad_src = code.replace("engine=nisa.engine.vector", "engine=nisa.engine.scalar")
    bad_both_manifest = copy.deepcopy(manifest)
    bad_both_manifest["psum_ops"][1]["engine"] = "scalar"
    bad_both_manifest["engine_ports"][4]["engine"] = "scalar"
    with pytest.raises(NkiValidationError, match="tensor_scalar.*PSUM.*vector"):
        verify_nki_lifecycle_manifest(bad_src, bad_both_manifest, nc_arch="nc_v2")


# ---------------------------------------------------------------------------
# 3. NeuronCoreSim: activation_reduce Pre-Cast FP32 Precision with BF16 dst
# ---------------------------------------------------------------------------


def test_sim_activation_reduce_bf16_dst_preserves_fp32_reduction_sum() -> None:
    rng = np.random.default_rng(2026)
    p_dim, f_dim = 128, 256
    # Construct logits in [-2, 0] with fine FP32 variation so BF16 rounding creates large sum drift.
    x_np = rng.uniform(-2.0, 2.0, size=(p_dim, f_dim)).astype(np.float32)
    m_np = np.max(x_np, axis=1, keepdims=True).astype(np.float32)
    neg_m_np = (-m_np).astype(np.float32)

    core = sim.NeuronCoreSim(nc_arch="nc_v2")
    with core.activate():
        x_f32 = sim.nl.ndarray((p_dim, f_dim), dtype=sim.nl.float32, buffer=sim.nl.sbuf, address=(0, 0))
        neg_m = sim.nl.ndarray((p_dim, 1), dtype=sim.nl.float32, buffer=sim.nl.sbuf, address=(0, 2048))
        bf16_buf = sim.nl.ndarray((p_dim, f_dim), dtype=sim.nl.bfloat16, buffer=sim.nl.sbuf, address=(0, 4096))
        sum_f32 = sim.nl.ndarray((p_dim, 1), dtype=sim.nl.float32, buffer=sim.nl.sbuf, address=(0, 8192))

        x_f32.write_fp32(x_np)
        neg_m.write_fp32(neg_m_np)

        sim.nisa.activation_reduce(
            dst=bf16_buf,
            op=sim.nl.exp,
            data=x_f32,
            bias=neg_m,
            reduce_op=sim.nl.add,
            reduce_res=sum_f32,
        )
        got_bf16 = bf16_buf.read_fp32()
        got_sum = sum_f32.read_fp32()

    exp_fp32 = np.exp((x_np + neg_m_np).astype(np.float32)).astype(np.float32)
    ref_sum_fp32 = np.sum(exp_fp32, axis=1, keepdims=True, dtype=np.float32)
    ref_sum_bf16_truncated = np.sum(
        sim.round_to_bf16_fp32(exp_fp32), axis=1, keepdims=True, dtype=np.float32
    )

    # dst must still store BF16-rounded values.
    np.testing.assert_array_equal(got_bf16, sim.round_to_bf16_fp32(exp_fp32))

    # reduce_res must match the FP32 pre-cast sum tightly (far tighter than BF16-rounded sum).
    fp32_err = float(np.max(np.abs(got_sum - ref_sum_fp32)))
    bf16_trunc_err = float(np.max(np.abs(ref_sum_bf16_truncated - ref_sum_fp32)))
    assert fp32_err < 1e-5
    assert bf16_trunc_err > 1e-2
    assert fp32_err < bf16_trunc_err / 100.0


def test_sim_activation_reduce_bf16_dst_preserves_fp32_max() -> None:
    p_dim, f_dim = 128, 64
    # Values around 1.0 + 1e-3 where BF16 rounds all values near 1.0 to 1.0 or 1.0078125.
    x_np = np.full((p_dim, f_dim), 0.002, dtype=np.float32)
    x_np[:, 7] = 0.0029
    neg_m_np = np.full((p_dim, 1), -0.001, dtype=np.float32)

    core = sim.NeuronCoreSim(nc_arch="nc_v2")
    with core.activate():
        x_f32 = sim.nl.ndarray((p_dim, f_dim), dtype=sim.nl.float32, buffer=sim.nl.sbuf, address=(0, 0))
        neg_m = sim.nl.ndarray((p_dim, 1), dtype=sim.nl.float32, buffer=sim.nl.sbuf, address=(0, 512))
        bf16_buf = sim.nl.ndarray((p_dim, f_dim), dtype=sim.nl.bfloat16, buffer=sim.nl.sbuf, address=(0, 1024))
        max_f32 = sim.nl.ndarray((p_dim, 1), dtype=sim.nl.float32, buffer=sim.nl.sbuf, address=(0, 2048))
        x_f32.write_fp32(x_np)
        neg_m.write_fp32(neg_m_np)

        sim.nisa.activation_reduce(
            dst=bf16_buf,
            op=sim.nl.exp,
            data=x_f32,
            bias=neg_m,
            reduce_op=sim.nl.maximum,
            reduce_res=max_f32,
        )
        got_max = max_f32.read_fp32()

    ref_max = np.max(np.exp((x_np + neg_m_np).astype(np.float32)).astype(np.float32), axis=1, keepdims=True)
    bf16_max = np.max(
        sim.round_to_bf16_fp32(np.exp((x_np + neg_m_np).astype(np.float32)).astype(np.float32)),
        axis=1,
        keepdims=True,
    )
    assert float(np.max(np.abs(got_max - ref_max))) < 1e-6
    assert float(np.max(np.abs(bf16_max - ref_max))) > 1e-3
