"""End-to-End Rocq TileBackendCodegen -> Translation Validator -> Physical Simulator Parity Tests.

Compiles 33 concrete TileSourceBinders-bound scf.for single-stage and multi-stage
pipeline slices through Kcert.Emit.TileBackendCodegen.compile_bound_tile_slice in Rocq,
verifies every (code, manifest) pair with verify_nki_lifecycle_manifest /
verify_mosaic_dma_manifest, and executes every runnable kernel in the physical
NeuronCore ISA simulator (nki_isa_sim.py) and Google TPU Mosaic simulator
(mosaic_sim.py), checking numerical parity against FP64 NumPy references.
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from typing import Any

import numpy as np
import pytest

ROOT = Path(__file__).resolve().parents[2]
for p in (ROOT, ROOT / "test" / "trainium", ROOT / "test" / "tpu"):
    if str(p) not in sys.path:
        sys.path.insert(0, str(p))

from runtime.backend.neuron_nki import (
    validate_nki_source,
    verify_nki_lifecycle_manifest,
)
from runtime.backend.mosaic_tpu import (
    validate_mosaic_mlir,
    verify_mosaic_dma_manifest,
)
from nki_isa_sim import (
    BFLOAT16,
    FLOAT32,
    FLOAT8_E4M3FN,
    NeuronCoreSim,
    as_hbm_tensor,
    nisa,
    nl,
    nki,
    round_to_bf16_fp32,
    round_to_fp8_e4m3fn_fp32,
    to_numpy_fp32,
)
from mosaic_sim import execute_mosaic_mlir


# ---------------------------------------------------------------------------
# Rocq Driver Fixture: compile & extract all 33 artifacts via vm_compute
# ---------------------------------------------------------------------------

def _find_rocq() -> str:
    for env_key in ("KCERT_ROCQ", "ROCQ"):
        val = os.environ.get(env_key)
        if val and os.path.isfile(val) and os.access(val, os.X_OK):
            return val
    found = shutil.which("rocq")
    if found:
        return found
    for root_key, rel in (
        ("OPAMROOT", Path("kdv") / "bin" / "rocq"),
        ("KDSL_TOOLCHAIN_ROOT", Path("opam") / "kdv" / "bin" / "rocq"),
    ):
        root = os.environ.get(root_key)
        if root:
            cand = Path(root) / rel
            if cand.is_file() and os.access(cand, os.X_OK):
                return str(cand)
    pytest.skip("rocq binary not found in PATH or ROCQ/OPAMROOT environment")


def _rocq_q_args() -> list[str]:
    return [
        "-Q", str(ROOT / "src" / "spec"), "Kcert.Spec",
        "-Q", str(ROOT / "src" / "analyses"), "Kcert.Analyses",
        "-Q", str(ROOT / "src" / "forms"), "Kcert.Forms",
        "-Q", str(ROOT / "src" / "framework"), "Kcert.Framework",
        "-Q", str(ROOT / "src" / "domains"), "Kcert.Domains",
        "-Q", str(ROOT / "src" / "core"), "Kcert.Core",
        "-Q", str(ROOT / "src" / "numerics"), "Kcert.Numerics",
        "-Q", str(ROOT / "src" / "emit"), "Kcert.Emit",
        "-Q", str(ROOT / "src" / "extract"), "Kcert.Extract",
        "-Q", str(ROOT / "src" / "policies"), "Kcert.Policies",
    ]


def _parse_rocq_string_evals(raw: str) -> list[str]:
    """Parse multiple Rocq `= "..." : string` outputs into raw Python strings."""
    results: list[str] = []
    for m in re.finditer(r'=\s*"((?:[^"]|"")*)"(?:%string)?\s*:\s*string', raw):
        results.append(m.group(1).replace('""', '"'))
    return results


@pytest.fixture(scope="module")
def compiled_cases(tmp_path_factory: pytest.TempPathFactory) -> dict[str, dict[str, Any]]:
    rocq = _find_rocq()
    work = tmp_path_factory.mktemp("rocq_codegen_parity")
    driver_src = ROOT / "test" / "tile" / "TileBackendCodegenDriver.v"
    driver_copy = work / "TileBackendCodegenDriver.v"
    shutil.copy2(driver_src, driver_copy)

    # 1. Compile the driver into tmp dir (verifies all 9 negative controls & 33 positive cases)
    q_args = _rocq_q_args() + ["-Q", str(work), "Kcert.Test.tile"]
    comp = subprocess.run(
        [rocq, "compile", *q_args, str(driver_copy)],
        capture_output=True,
        text=True,
        check=False,
    )
    if comp.returncode != 0:
        raise RuntimeError(
            f"TileBackendCodegenDriver.v failed to compile:\nSTDOUT:\n{comp.stdout}\nSTDERR:\n{comp.stderr}"
        )

    # 2. Extract each case's JSON individually (keeps Coq string depth small, zero stack overflow)
    n_cases = 33
    eval_lines = [
        "From Stdlib Require Import Strings.String.",
        "From Kcert.Test.tile Require Import TileBackendCodegenDriver.",
        "Open Scope string_scope.",
        "Set Printing Width 1000000.",
    ] + [f"Eval vm_compute in parity_case_json {i}%nat." for i in range(n_cases)]
    extract_v = work / "ExtractParityJson.v"
    extract_v.write_text("\n".join(eval_lines) + "\n", encoding="utf-8")
    ext = subprocess.run(
        [rocq, "compile", *q_args, str(extract_v)],
        capture_output=True,
        text=True,
        check=False,
    )
    if ext.returncode != 0:
        raise RuntimeError(
            f"ExtractParityJson.v failed:\nSTDOUT:\n{ext.stdout}\nSTDERR:\n{ext.stderr}"
        )
    raw_items = _parse_rocq_string_evals(ext.stdout)
    assert len(raw_items) == n_cases, f"Expected {n_cases} cases, parsed {len(raw_items)}"
    cases: dict[str, dict[str, Any]] = {}
    for item in raw_items:
        obj = json.loads(item)
        assert isinstance(obj, dict) and len(obj) == 1
        for k, v in obj.items():
            assert v is not None, f"Parity case {k!r} compiled to None!"
            cases[k] = v
    return cases


# ---------------------------------------------------------------------------
# Simulator Execution Helpers
# ---------------------------------------------------------------------------

def _exec_nki_fn(code: str, fn_name: str):
    ns: dict[str, Any] = {"nki": nki, "nl": nl, "nisa": nisa}
    body_lines = [ln for ln in code.splitlines() if not ln.startswith("import nki")]
    exec(compile("\n".join(body_lines), f"<{fn_name}>", "exec"), ns, ns)
    return ns[fn_name]


def _validate_nki(art: dict[str, Any], nc_arch: str) -> dict[str, Any]:
    assert art["backend"] == "neuron-nki"
    assert art["ext"] == ".nki.py"
    code = art["code"]
    manifest = art["manifest"]
    res = verify_nki_lifecycle_manifest(code, manifest, nc_arch=nc_arch)
    assert res["verified"] is True
    val = validate_nki_source(code, nc_arch=nc_arch, manifest=json.loads(manifest))
    assert val["manifest_verification"]["verified"] is True
    return res


def _validate_mosaic(art: dict[str, Any], tpu_arch: str) -> dict[str, Any]:
    assert art["backend"] == "mosaic-tpu"
    assert art["ext"] == ".tpu.mlir"
    code = art["code"]
    manifest = art["manifest"]
    res = verify_mosaic_dma_manifest(code, manifest, tpu_arch=tpu_arch)
    assert res["verified"] is True
    val = validate_mosaic_mlir(code, tpu_arch=tpu_arch, manifest=json.loads(manifest))
    assert val["manifest_verification"]["verified"] is True
    return res


def _mosaic_hbm_arg_names(mlir: str) -> list[str]:
    m = re.search(r"func\.func\s+@\w+\(([^)]*)\)", mlir)
    assert m is not None, f"Missing func.func signature in:\n{mlir[:300]}"
    return re.findall(r"%([A-Za-z_][A-Za-z0-9_]*)\s*:", m.group(1))


def _ref_rmsnorm(x: np.ndarray, w: np.ndarray, eps: float = 1e-6) -> np.ndarray:
    x64 = x.astype(np.float64)
    w64 = w.astype(np.float64)
    ms = np.mean(x64 * x64, axis=-1, keepdims=True)
    return x64 / np.sqrt(ms + eps) * w64


def _ref_softmax(x: np.ndarray) -> np.ndarray:
    x64 = x.astype(np.float64)
    m = np.max(x64, axis=-1, keepdims=True)
    e = np.exp(x64 - m)
    return e / np.sum(e, axis=-1, keepdims=True)


# ---------------------------------------------------------------------------
# Trainium (trn1@v0 & trn2@v0) Tests
# ---------------------------------------------------------------------------

def test_trn1_gemm_aligned(compiled_cases):
    art = compiled_cases["trn1_gemm_aligned"]
    _validate_nki(art, "nc_v2")
    assert art["policy"] == "bounded"
    assert "trn_nc_matmul_bf16_conformance" in art["premises"]

    rng = np.random.default_rng(1)
    a = (rng.standard_normal((128, 128)) * 0.25).astype(np.float32)
    b = (rng.standard_normal((128, 128)) * 0.25).astype(np.float32)
    sim = NeuronCoreSim(nc_arch="nc_v2")
    with sim.activate():
        fn = _exec_nki_fn(art["code"], "trn1_gemm_aligned")
        got = to_numpy_fp32(fn(as_hbm_tensor(a, BFLOAT16), as_hbm_tensor(b, BFLOAT16)))
    ref = round_to_bf16_fp32(a).astype(np.float64) @ round_to_bf16_fp32(b).astype(np.float64)
    assert np.max(np.abs(got.astype(np.float64) - ref)) < 1e-3


def test_trn1_gemm_ragged(compiled_cases):
    art = compiled_cases["trn1_gemm_ragged"]
    _validate_nki(art, "nc_v2")

    rng = np.random.default_rng(2)
    a = (rng.standard_normal((96, 80)) * 0.25).astype(np.float32)
    b = (rng.standard_normal((80, 100)) * 0.25).astype(np.float32)
    sim = NeuronCoreSim(nc_arch="nc_v2")
    with sim.activate():
        fn = _exec_nki_fn(art["code"], "trn1_gemm_ragged")
        got = to_numpy_fp32(fn(as_hbm_tensor(a, BFLOAT16), as_hbm_tensor(b, BFLOAT16)))
    assert got.shape == (96, 100)
    ref = round_to_bf16_fp32(a).astype(np.float64) @ round_to_bf16_fp32(b).astype(np.float64)
    assert np.max(np.abs(got.astype(np.float64) - ref)) < 1e-3


def test_trn1_gemm_superblock_2x2(compiled_cases):
    art = compiled_cases["trn1_gemm_superblock_2x2"]
    _validate_nki(art, "nc_v2")

    rng = np.random.default_rng(3)
    a = (rng.standard_normal((256, 128)) * 0.2).astype(np.float32)
    b = (rng.standard_normal((128, 256)) * 0.2).astype(np.float32)
    sim = NeuronCoreSim(nc_arch="nc_v2")
    with sim.activate():
        fn = _exec_nki_fn(art["code"], "trn1_gemm_sb2x2")
        got = to_numpy_fp32(fn(as_hbm_tensor(a, BFLOAT16), as_hbm_tensor(b, BFLOAT16)))
    assert got.shape == (256, 256)
    ref = round_to_bf16_fp32(a).astype(np.float64) @ round_to_bf16_fp32(b).astype(np.float64)
    assert np.max(np.abs(got.astype(np.float64) - ref)) < 1e-3


def test_trn1_gemm_dual_engine(compiled_cases):
    art = compiled_cases["trn1_gemm_dual_engine"]
    _validate_nki(art, "nc_v2")
    assert "engine=nisa.engine.scalar" in art["code"]
    assert "engine=nisa.engine.vector" in art["code"]

    rng = np.random.default_rng(4)
    a = (rng.standard_normal((128, 128)) * 0.25).astype(np.float32)
    b = (rng.standard_normal((128, 128)) * 0.25).astype(np.float32)
    sim = NeuronCoreSim(nc_arch="nc_v2")
    with sim.activate():
        fn = _exec_nki_fn(art["code"], "trn1_gemm_dual")
        got = to_numpy_fp32(fn(as_hbm_tensor(a, BFLOAT16), as_hbm_tensor(b, BFLOAT16)))
    ref = round_to_bf16_fp32(a).astype(np.float64) @ round_to_bf16_fp32(b).astype(np.float64)
    assert np.max(np.abs(got.astype(np.float64) - ref)) < 1e-3


def test_trn1_gemm_ssa_unpin(compiled_cases):
    art = compiled_cases["trn1_gemm_ssa_unpin"]
    res = _validate_nki(art, "nc_v2")
    assert res["sbuf_ssa_unpin"] is True
    val = validate_nki_source(art["code"], nc_arch="nc_v2", manifest=json.loads(art["manifest"]))
    assert all(a["address"] is None for a in val["sbuf_allocations"])


def test_trn1_gemm_transposed(compiled_cases):
    art = compiled_cases["trn1_gemm_transposed"]
    _validate_nki(art, "nc_v2")

    rng = np.random.default_rng(6)
    a_km = (rng.standard_normal((64, 64)) * 0.25).astype(np.float32)
    b = (rng.standard_normal((64, 128)) * 0.25).astype(np.float32)
    sim = NeuronCoreSim(nc_arch="nc_v2")
    with sim.activate():
        fn = _exec_nki_fn(art["code"], "trn1_gemm_t")
        got = to_numpy_fp32(fn(as_hbm_tensor(a_km, BFLOAT16), as_hbm_tensor(b, BFLOAT16)))
    ref = round_to_bf16_fp32(a_km).T.astype(np.float64) @ round_to_bf16_fp32(b).astype(np.float64)
    assert np.max(np.abs(got.astype(np.float64) - ref)) < 1e-3


def test_trn1_bmm(compiled_cases):
    art = compiled_cases["trn1_bmm"]
    _validate_nki(art, "nc_v2")

    rng = np.random.default_rng(7)
    a = (rng.standard_normal((2, 64, 64)) * 0.25).astype(np.float32)
    b = (rng.standard_normal((2, 64, 64)) * 0.25).astype(np.float32)
    sim = NeuronCoreSim(nc_arch="nc_v2")
    with sim.activate():
        fn = _exec_nki_fn(art["code"], "trn1_bmm")
        got = to_numpy_fp32(fn(as_hbm_tensor(a, BFLOAT16), as_hbm_tensor(b, BFLOAT16)))
    ref = round_to_bf16_fp32(a).astype(np.float64) @ round_to_bf16_fp32(b).astype(np.float64)
    assert np.max(np.abs(got.astype(np.float64) - ref)) < 1e-3


def test_trn2_gemm_lnc2(compiled_cases):
    art = compiled_cases["trn2_gemm_lnc2"]
    res = _validate_nki(art, "nc_v3")
    assert res["lnc_cores"] == 2
    assert "nisa.core_barrier" in art["code"]

    rng = np.random.default_rng(8)
    a = (rng.standard_normal((256, 128)) * 0.2).astype(np.float32)
    b = (rng.standard_normal((128, 128)) * 0.2).astype(np.float32)
    sim = NeuronCoreSim(nc_arch="nc_v3", lnc=2)
    with sim.activate():
        fn = _exec_nki_fn(art["code"], "trn2_gemm_lnc2")
        got = to_numpy_fp32(fn(as_hbm_tensor(a, BFLOAT16), as_hbm_tensor(b, BFLOAT16)))
        assert sim.core_barrier_count == 2
    ref = round_to_bf16_fp32(a).astype(np.float64) @ round_to_bf16_fp32(b).astype(np.float64)
    assert np.max(np.abs(got.astype(np.float64) - ref)) < 1e-3


def test_trn2_gemm_fp8_double_row(compiled_cases):
    art = compiled_cases["trn2_gemm_fp8_double_row"]
    _validate_nki(art, "nc_v3")
    assert "double_row" in art["code"]
    assert "trn2_nc_matmul_fp8_conformance" in art["premises"]

    rng = np.random.default_rng(9)
    a = (rng.standard_normal((128, 256)) * 0.25).astype(np.float32)
    b = (rng.standard_normal((256, 128)) * 0.25).astype(np.float32)
    sim = NeuronCoreSim(nc_arch="nc_v3")
    with sim.activate():
        fn = _exec_nki_fn(art["code"], "trn2_gemm_fp8")
        got = to_numpy_fp32(fn(as_hbm_tensor(a, FLOAT8_E4M3FN), as_hbm_tensor(b, FLOAT8_E4M3FN)))
    ref = round_to_fp8_e4m3fn_fp32(a).astype(np.float64) @ round_to_fp8_e4m3fn_fp32(b).astype(np.float64)
    assert np.max(np.abs(got.astype(np.float64) - ref)) < 5e-2


def test_trn1_rmsnorm(compiled_cases):
    art = compiled_cases["trn1_rmsnorm"]
    _validate_nki(art, "nc_v2")
    assert "trn_activation_conformance" in art["premises"]

    rng = np.random.default_rng(10)
    x = rng.standard_normal((64, 256)).astype(np.float32)
    w = (rng.standard_normal((256,)) * 0.5 + 1.0).astype(np.float32)
    sim = NeuronCoreSim(nc_arch="nc_v2")
    with sim.activate():
        fn = _exec_nki_fn(art["code"], "trn1_rmsnorm")
        got = to_numpy_fp32(fn(as_hbm_tensor(x, FLOAT32), as_hbm_tensor(w.reshape(1, 256), FLOAT32)))
    ref = _ref_rmsnorm(x, w)
    assert np.max(np.abs(got.astype(np.float64) - ref)) < 1e-4


def test_trn1_softmax(compiled_cases):
    art = compiled_cases["trn1_softmax"]
    _validate_nki(art, "nc_v2")

    rng = np.random.default_rng(11)
    x = rng.standard_normal((64, 256)).astype(np.float32)
    sim = NeuronCoreSim(nc_arch="nc_v2")
    with sim.activate():
        fn = _exec_nki_fn(art["code"], "trn1_softmax")
        got = to_numpy_fp32(fn(as_hbm_tensor(x, FLOAT32)))
    ref = _ref_softmax(x)
    assert np.max(np.abs(got.astype(np.float64) - ref)) < 1e-4


def test_trn1_silu(compiled_cases):
    art = compiled_cases["trn1_silu"]
    _validate_nki(art, "nc_v2")
    assert "nl.silu" in art["code"]

    rng = np.random.default_rng(12)
    x = rng.standard_normal((1, 512)).astype(np.float32)
    sim = NeuronCoreSim(nc_arch="nc_v2")
    with sim.activate():
        fn = _exec_nki_fn(art["code"], "trn1_silu")
        got = to_numpy_fp32(fn(as_hbm_tensor(x, FLOAT32)))
    x64 = x.astype(np.float64)
    ref = x64 / (1.0 + np.exp(-x64))
    assert np.max(np.abs(got.reshape(1, 512).astype(np.float64) - ref)) < 1e-4


def test_trn1_rope_pack128(compiled_cases):
    art = compiled_cases["trn1_rope_pack128"]
    _validate_nki(art, "nc_v2")

    rng = np.random.default_rng(13)
    x = rng.standard_normal((64, 64)).astype(np.float32)
    ang = rng.uniform(-np.pi, np.pi, size=(64, 32)).astype(np.float32)
    c = np.cos(ang).astype(np.float32)
    s = np.sin(ang).astype(np.float32)
    sim = NeuronCoreSim(nc_arch="nc_v2")
    with sim.activate():
        fn = _exec_nki_fn(art["code"], "trn1_rope")
        got = to_numpy_fp32(fn(as_hbm_tensor(x, FLOAT32), as_hbm_tensor(c, FLOAT32), as_hbm_tensor(s, FLOAT32)))
    x_lo, x_hi = x[:, :32].astype(np.float64), x[:, 32:].astype(np.float64)
    c64, s64 = c.astype(np.float64), s.astype(np.float64)
    ref = np.concatenate([x_lo * c64 - x_hi * s64, x_lo * s64 + x_hi * c64], axis=1)
    assert np.max(np.abs(got.astype(np.float64) - ref)) < 1e-4


def test_trn1_adamw_se_offload(compiled_cases):
    art = compiled_cases["trn1_adamw_se_offload"]
    _validate_nki(art, "nc_v2")
    assert "engine=nisa.engine.scalar" in art["code"]

    rng = np.random.default_rng(14)
    p = rng.standard_normal((64, 128)).astype(np.float32)
    g = rng.standard_normal((64, 128)).astype(np.float32) * 0.1
    m = rng.standard_normal((64, 128)).astype(np.float32) * 0.05
    v = np.abs(rng.standard_normal((64, 128))).astype(np.float32) * 0.05 + 0.01
    p_out = np.zeros_like(p)
    m_out = np.zeros_like(m)
    v_out = np.zeros_like(v)
    lr, b1, b2 = 0.001, 0.9, 0.999

    sim = NeuronCoreSim(nc_arch="nc_v2")
    with sim.activate():
        fn = _exec_nki_fn(art["code"], "trn1_adamw")
        h_p_out = as_hbm_tensor(p_out, FLOAT32)
        h_m_out = as_hbm_tensor(m_out, FLOAT32)
        h_v_out = as_hbm_tensor(v_out, FLOAT32)
        fn(
            as_hbm_tensor(p, FLOAT32), as_hbm_tensor(g, FLOAT32),
            as_hbm_tensor(m, FLOAT32), as_hbm_tensor(v, FLOAT32),
            h_p_out, h_m_out, h_v_out,
            lr, b1, b2,
        )
        got_p = to_numpy_fp32(h_p_out)
        got_m = to_numpy_fp32(h_m_out)
        got_v = to_numpy_fp32(h_v_out)
    m_ref = b1 * m.astype(np.float64) + (1.0 - b1) * g.astype(np.float64)
    v_ref = b2 * v.astype(np.float64) + (1.0 - b2) * (g.astype(np.float64) ** 2)
    p_ref = p.astype(np.float64) - lr * (m_ref / np.sqrt(v_ref + 1e-6))
    assert np.max(np.abs(got_m.astype(np.float64) - m_ref)) < 1e-4
    assert np.max(np.abs(got_v.astype(np.float64) - v_ref)) < 1e-4
    assert np.max(np.abs(got_p.astype(np.float64) - p_ref)) < 1e-3


def test_trn1_mamba_scan_fuse_exp(compiled_cases):
    art = compiled_cases["trn1_mamba_scan_fuse_exp"]
    _validate_nki(art, "nc_v2")
    assert "nisa.tensor_tensor_scan" in art["code"]
    assert "scale=" in art["code"]

    rng = np.random.default_rng(15)
    delta = (np.abs(rng.standard_normal((32, 128))) * 0.1 + 0.01).astype(np.float32)
    u = rng.standard_normal((32, 128)).astype(np.float32) * 0.5
    A = (np.abs(rng.standard_normal((32, 4))) * 0.2 + 0.05).astype(np.float32)
    B = rng.standard_normal((4, 128)).astype(np.float32) * 0.3
    C = rng.standard_normal((4, 128)).astype(np.float32) * 0.3
    sim = NeuronCoreSim(nc_arch="nc_v2")
    with sim.activate():
        fn = _exec_nki_fn(art["code"], "trn1_mamba")
        got = to_numpy_fp32(fn(
            as_hbm_tensor(delta, FLOAT32), as_hbm_tensor(u, FLOAT32),
            as_hbm_tensor(A, FLOAT32), as_hbm_tensor(B, FLOAT32), as_hbm_tensor(C, FLOAT32),
        ))
    y_ref = np.zeros((32, 128), dtype=np.float64)
    for s in range(4):
        dA = np.exp(-2.0 * delta.astype(np.float64) * A[:, s : s + 1].astype(np.float64))
        dBu = delta.astype(np.float64) * B[s : s + 1, :].astype(np.float64) * u.astype(np.float64)
        h = np.zeros((32,), dtype=np.float64)
        for t in range(128):
            h = dA[:, t] * h + dBu[:, t]
            y_ref[:, t] += h * C[s, t]
    assert np.max(np.abs(got.astype(np.float64) - y_ref)) < 1e-3


def test_trn1_fused_add_rmsnorm_gemm(compiled_cases):
    art = compiled_cases["trn1_fused_add_rmsnorm_gemm"]
    _validate_nki(art, "nc_v2")
    assert set(art["discarded"]) == {5, 6}

    rng = np.random.default_rng(16)
    x0 = rng.standard_normal((64, 128)).astype(np.float32) * 0.5
    x1 = rng.standard_normal((64, 128)).astype(np.float32) * 0.5
    w = (rng.standard_normal((128,)) * 0.3 + 1.0).astype(np.float32)
    b = rng.standard_normal((128, 64)).astype(np.float32) * 0.25
    sim = NeuronCoreSim(nc_arch="nc_v2")
    with sim.activate():
        fn = _exec_nki_fn(art["code"], "trn1_fused_arg")
        got = to_numpy_fp32(fn(
            as_hbm_tensor(x0, FLOAT32), as_hbm_tensor(x1, FLOAT32),
            as_hbm_tensor(w.reshape(1, 128), FLOAT32), as_hbm_tensor(b, FLOAT32),
        ))
    normed = _ref_rmsnorm(x0 + x1, w)
    ref = round_to_bf16_fp32(normed.astype(np.float32)).astype(np.float64) @ round_to_bf16_fp32(b).astype(np.float64)
    assert np.max(np.abs(got.astype(np.float64) - ref)) < 5e-2


def test_trn1_fused_gemm_add_rmsnorm(compiled_cases):
    art = compiled_cases["trn1_fused_gemm_add_rmsnorm"]
    _validate_nki(art, "nc_v2")
    assert set(art["discarded"]) == {5, 6}

    rng = np.random.default_rng(17)
    a = rng.standard_normal((64, 64)).astype(np.float32) * 0.25
    b = rng.standard_normal((64, 128)).astype(np.float32) * 0.25
    res = rng.standard_normal((64, 128)).astype(np.float32) * 0.25
    w = (rng.standard_normal((128,)) * 0.3 + 1.0).astype(np.float32)
    sim = NeuronCoreSim(nc_arch="nc_v2")
    with sim.activate():
        fn = _exec_nki_fn(art["code"], "trn1_fused_gar")
        got = to_numpy_fp32(fn(
            as_hbm_tensor(a, BFLOAT16), as_hbm_tensor(b, BFLOAT16),
            as_hbm_tensor(res, FLOAT32), as_hbm_tensor(w.reshape(1, 128), FLOAT32),
        ))
    mm = round_to_bf16_fp32(a).astype(np.float64) @ round_to_bf16_fp32(b).astype(np.float64)
    ref = _ref_rmsnorm(mm + res.astype(np.float64), w)
    assert np.max(np.abs(got.astype(np.float64) - ref)) < 1e-3


def test_trn1_fused_bmm_softmax(compiled_cases):
    art = compiled_cases["trn1_fused_bmm_softmax"]
    _validate_nki(art, "nc_v2")
    assert art["discarded"] == [3]

    rng = np.random.default_rng(18)
    a = rng.standard_normal((2, 64, 32)).astype(np.float32) * 0.3
    b = rng.standard_normal((2, 32, 64)).astype(np.float32) * 0.3
    sim = NeuronCoreSim(nc_arch="nc_v2")
    with sim.activate():
        fn = _exec_nki_fn(art["code"], "trn1_fused_bsm")
        got = to_numpy_fp32(fn(as_hbm_tensor(a, BFLOAT16), as_hbm_tensor(b, BFLOAT16)))
    mm = round_to_bf16_fp32(a).astype(np.float64) @ round_to_bf16_fp32(b).astype(np.float64)
    ref = _ref_softmax(mm)
    assert np.max(np.abs(got.astype(np.float64) - ref)) < 1e-3


def test_trn1_fused_swiglu(compiled_cases):
    art = compiled_cases["trn1_fused_swiglu"]
    _validate_nki(art, "nc_v2")
    assert set(art["discarded"]) == {5, 6, 7}

    rng = np.random.default_rng(19)
    x = rng.standard_normal((64, 64)).astype(np.float32) * 0.25
    wg = rng.standard_normal((64, 128)).astype(np.float32) * 0.25
    wu = rng.standard_normal((64, 128)).astype(np.float32) * 0.25
    wd = rng.standard_normal((128, 64)).astype(np.float32) * 0.25
    sim = NeuronCoreSim(nc_arch="nc_v2")
    with sim.activate():
        fn = _exec_nki_fn(art["code"], "trn1_fused_swiglu")
        got = to_numpy_fp32(fn(
            as_hbm_tensor(x, BFLOAT16), as_hbm_tensor(wg, BFLOAT16),
            as_hbm_tensor(wu, BFLOAT16), as_hbm_tensor(wd, BFLOAT16),
        ))
    x_bf = round_to_bf16_fp32(x).astype(np.float64)
    g = x_bf @ round_to_bf16_fp32(wg).astype(np.float64)
    u = x_bf @ round_to_bf16_fp32(wu).astype(np.float64)
    act = (g / (1.0 + np.exp(-g))) * u
    ref = round_to_bf16_fp32(act.astype(np.float32)).astype(np.float64) @ round_to_bf16_fp32(wd).astype(np.float64)
    assert np.max(np.abs(got.astype(np.float64) - ref)) < 2e-2


def test_trn1_fused_lora(compiled_cases):
    art = compiled_cases["trn1_fused_lora"]
    _validate_nki(art, "nc_v2")
    assert set(art["discarded"]) == {5, 6, 7}

    rng = np.random.default_rng(20)
    x = rng.standard_normal((64, 64)).astype(np.float32) * 0.25
    w = rng.standard_normal((64, 64)).astype(np.float32) * 0.25
    la = rng.standard_normal((64, 32)).astype(np.float32) * 0.25
    lb = rng.standard_normal((32, 64)).astype(np.float32) * 0.25
    sim = NeuronCoreSim(nc_arch="nc_v2")
    with sim.activate():
        fn = _exec_nki_fn(art["code"], "trn1_fused_lora")
        got = to_numpy_fp32(fn(
            as_hbm_tensor(x, BFLOAT16), as_hbm_tensor(w, BFLOAT16),
            as_hbm_tensor(la, BFLOAT16), as_hbm_tensor(lb, BFLOAT16),
        ))
    x_bf = round_to_bf16_fp32(x).astype(np.float64)
    base = x_bf @ round_to_bf16_fp32(w).astype(np.float64)
    h = x_bf @ round_to_bf16_fp32(la).astype(np.float64)
    lora = round_to_bf16_fp32(h.astype(np.float32)).astype(np.float64) @ round_to_bf16_fp32(lb).astype(np.float64)
    ref = base + lora
    assert np.max(np.abs(got.astype(np.float64) - ref)) < 2e-2


def test_trn1_fused_gqa_causal_sdpa(compiled_cases):
    art = compiled_cases["trn1_fused_gqa_causal_sdpa"]
    _validate_nki(art, "nc_v2")
    assert set(art["discarded"]) == {4, 5}

    rng = np.random.default_rng(21)
    q = rng.standard_normal((4, 64, 64)).astype(np.float32) * 0.25
    k = rng.standard_normal((2, 128, 64)).astype(np.float32) * 0.25
    v = rng.standard_normal((2, 128, 64)).astype(np.float32) * 0.25
    sim = NeuronCoreSim(nc_arch="nc_v2")
    with sim.activate():
        fn = _exec_nki_fn(art["code"], "trn1_fused_sdpa")
        got = to_numpy_fp32(fn(
            as_hbm_tensor(q, BFLOAT16), as_hbm_tensor(k, BFLOAT16), as_hbm_tensor(v, BFLOAT16),
        ))
    ref = np.zeros((4, 64, 64), dtype=np.float64)
    mask = np.triu(np.ones((64, 128), dtype=bool), k=1)
    for qh in range(4):
        kvh = qh // 2
        qh_bf = round_to_bf16_fp32(q[qh]).astype(np.float64)
        kh_bf = round_to_bf16_fp32(k[kvh]).astype(np.float64)
        vh_bf = round_to_bf16_fp32(v[kvh]).astype(np.float64)
        scores = (qh_bf @ kh_bf.T) * 0.125
        scores = np.where(mask, -1e30, scores)
        probs = _ref_softmax(scores)
        ref[qh] = round_to_bf16_fp32(probs.astype(np.float32)).astype(np.float64) @ vh_bf
    assert np.max(np.abs(got.astype(np.float64) - ref)) < 2e-2


def test_trn1_unseen_axpy_tanh(compiled_cases):
    art = compiled_cases["trn1_unseen_axpy_tanh"]
    _validate_nki(art, "nc_v2")
    assert "nl.tanh" in art["code"]

    rng = np.random.default_rng(22)
    x = rng.standard_normal((64, 128)).astype(np.float32)
    b = rng.standard_normal((64, 128)).astype(np.float32) * 0.5
    sim = NeuronCoreSim(nc_arch="nc_v2")
    with sim.activate():
        fn = _exec_nki_fn(art["code"], "trn1_axpy_tanh")
        got = to_numpy_fp32(fn(as_hbm_tensor(x, FLOAT32), as_hbm_tensor(b, FLOAT32)))
    ref = np.tanh(0.5 * x.astype(np.float64) + b.astype(np.float64))
    assert np.max(np.abs(got.astype(np.float64) - ref)) < 1e-4


def test_trn1_unseen_gemm_bias_relu(compiled_cases):
    art = compiled_cases["trn1_unseen_gemm_bias_relu"]
    _validate_nki(art, "nc_v2")

    rng = np.random.default_rng(23)
    a = rng.standard_normal((64, 64)).astype(np.float32) * 0.25
    b = rng.standard_normal((64, 128)).astype(np.float32) * 0.25
    bias = rng.standard_normal((128,)).astype(np.float32) * 0.2
    sim = NeuronCoreSim(nc_arch="nc_v2")
    with sim.activate():
        fn = _exec_nki_fn(art["code"], "trn1_gemm_bias_relu")
        got = to_numpy_fp32(fn(
            as_hbm_tensor(a, BFLOAT16), as_hbm_tensor(b, BFLOAT16),
            as_hbm_tensor(bias.reshape(1, 128), FLOAT32),
        ))
    mm = round_to_bf16_fp32(a).astype(np.float64) @ round_to_bf16_fp32(b).astype(np.float64)
    ref = np.maximum(mm + bias.astype(np.float64), 0.0)
    assert np.max(np.abs(got.astype(np.float64) - ref)) < 1e-3


def test_trn1_exact_mul_add(compiled_cases):
    art = compiled_cases["trn1_exact_mul_add"]
    _validate_nki(art, "nc_v2")
    assert art["policy"] == "exact"
    assert art["premises"] == []

    rng = np.random.default_rng(24)
    x = rng.standard_normal((64, 128)).astype(np.float32)
    w = rng.standard_normal((64, 128)).astype(np.float32)
    b = rng.standard_normal((64, 128)).astype(np.float32)
    sim = NeuronCoreSim(nc_arch="nc_v2")
    with sim.activate():
        fn = _exec_nki_fn(art["code"], "trn1_exact_mul_add")
        got = to_numpy_fp32(fn(as_hbm_tensor(x, FLOAT32), as_hbm_tensor(w, FLOAT32), as_hbm_tensor(b, FLOAT32)))
    ref = x.astype(np.float32) * w.astype(np.float32) + b.astype(np.float32)
    assert np.max(np.abs(got - ref)) < 1e-6


# ---------------------------------------------------------------------------
# Google TPU (tpu_v5e@v0 & tpu_v6e@v0) Tests
# ---------------------------------------------------------------------------

def test_tpu_v5e_gemm_aligned(compiled_cases):
    art = compiled_cases["tpu_v5e_gemm_aligned"]
    _validate_mosaic(art, "tpu_v5e")
    assert "tpu_mxu_bf16_conformance" in art["premises"]

    rng = np.random.default_rng(25)
    a = (rng.standard_normal((128, 128)) * 0.25).astype(np.float32)
    b = (rng.standard_normal((128, 128)) * 0.25).astype(np.float32)
    c = np.zeros((128, 128), dtype=np.float32)
    arg_names = _mosaic_hbm_arg_names(art["code"])
    out, sim = execute_mosaic_mlir(art["code"], dict(zip(arg_names, [a, b, c])), tpu_arch="tpu_v5e")
    ref = round_to_bf16_fp32(a).astype(np.float64) @ round_to_bf16_fp32(b).astype(np.float64)
    assert np.max(np.abs(out[arg_names[2]].astype(np.float64) - ref)) < 1e-3
    assert sim.stats["mxu_ops"] == 1


def test_tpu_v5e_gemm_ragged(compiled_cases):
    art = compiled_cases["tpu_v5e_gemm_ragged"]
    _validate_mosaic(art, "tpu_v5e")

    rng = np.random.default_rng(26)
    a = (rng.standard_normal((96, 80)) * 0.25).astype(np.float32)
    b = (rng.standard_normal((80, 100)) * 0.25).astype(np.float32)
    c = np.zeros((96, 100), dtype=np.float32)
    arg_names = _mosaic_hbm_arg_names(art["code"])
    out, _ = execute_mosaic_mlir(art["code"], dict(zip(arg_names, [a, b, c])), tpu_arch="tpu_v5e")
    ref = round_to_bf16_fp32(a).astype(np.float64) @ round_to_bf16_fp32(b).astype(np.float64)
    assert np.max(np.abs(out[arg_names[2]].astype(np.float64) - ref)) < 1e-3


def test_tpu_v6e_gemm_aligned(compiled_cases):
    art = compiled_cases["tpu_v6e_gemm_aligned"]
    _validate_mosaic(art, "tpu_v6e")

    rng = np.random.default_rng(27)
    a = (rng.standard_normal((256, 256)) * 0.15).astype(np.float32)
    b = (rng.standard_normal((256, 256)) * 0.15).astype(np.float32)
    c = np.zeros((256, 256), dtype=np.float32)
    arg_names = _mosaic_hbm_arg_names(art["code"])
    out, sim = execute_mosaic_mlir(art["code"], dict(zip(arg_names, [a, b, c])), tpu_arch="tpu_v6e")
    ref = round_to_bf16_fp32(a).astype(np.float64) @ round_to_bf16_fp32(b).astype(np.float64)
    assert np.max(np.abs(out[arg_names[2]].astype(np.float64) - ref)) < 2e-3
    assert sim.stats["mxu_ops"] == 1


def test_tpu_v6e_gemm_ragged(compiled_cases):
    art = compiled_cases["tpu_v6e_gemm_ragged"]
    _validate_mosaic(art, "tpu_v6e")

    rng = np.random.default_rng(28)
    a = (rng.standard_normal((160, 140)) * 0.2).astype(np.float32)
    b = (rng.standard_normal((140, 200)) * 0.2).astype(np.float32)
    c = np.zeros((160, 200), dtype=np.float32)
    arg_names = _mosaic_hbm_arg_names(art["code"])
    out, _ = execute_mosaic_mlir(art["code"], dict(zip(arg_names, [a, b, c])), tpu_arch="tpu_v6e")
    ref = round_to_bf16_fp32(a).astype(np.float64) @ round_to_bf16_fp32(b).astype(np.float64)
    assert np.max(np.abs(out[arg_names[2]].astype(np.float64) - ref)) < 2e-3


def test_tpu_v5e_rmsnorm(compiled_cases):
    art = compiled_cases["tpu_v5e_rmsnorm"]
    _validate_mosaic(art, "tpu_v5e")
    assert "tpu_vpu_conformance" in art["premises"]

    rng = np.random.default_rng(29)
    x = rng.standard_normal((64, 256)).astype(np.float32)
    w = (rng.standard_normal((1, 256)) * 0.5 + 1.0).astype(np.float32)
    y = np.zeros((64, 256), dtype=np.float32)
    arg_names = _mosaic_hbm_arg_names(art["code"])
    out, _ = execute_mosaic_mlir(art["code"], dict(zip(arg_names, [x, w, y])), tpu_arch="tpu_v5e")
    ref = _ref_rmsnorm(x, w.reshape(-1))
    assert np.max(np.abs(out[arg_names[2]].astype(np.float64) - ref)) < 1e-4


def test_tpu_v5e_softmax(compiled_cases):
    art = compiled_cases["tpu_v5e_softmax"]
    _validate_mosaic(art, "tpu_v5e")

    rng = np.random.default_rng(30)
    x = rng.standard_normal((64, 256)).astype(np.float32)
    y = np.zeros((64, 256), dtype=np.float32)
    arg_names = _mosaic_hbm_arg_names(art["code"])
    out, _ = execute_mosaic_mlir(art["code"], dict(zip(arg_names, [x, y])), tpu_arch="tpu_v5e")
    ref = _ref_softmax(x)
    assert np.max(np.abs(out[arg_names[1]].astype(np.float64) - ref)) < 1e-4


def test_tpu_v5e_fused_sdpa(compiled_cases):
    art = compiled_cases["tpu_v5e_fused_sdpa"]
    _validate_mosaic(art, "tpu_v5e")
    assert set(art["discarded"]) == {4, 5}

    rng = np.random.default_rng(31)
    q = (rng.standard_normal((128, 64)) * 0.25).astype(np.float32)
    k = (rng.standard_normal((128, 64)) * 0.25).astype(np.float32)
    v = (rng.standard_normal((128, 64)) * 0.25).astype(np.float32)
    o = np.zeros((128, 64), dtype=np.float32)
    arg_names = _mosaic_hbm_arg_names(art["code"])
    out, _ = execute_mosaic_mlir(art["code"], dict(zip(arg_names, [q, k, v, o])), tpu_arch="tpu_v5e")
    q_bf = round_to_bf16_fp32(q).astype(np.float64)
    k_bf = round_to_bf16_fp32(k).astype(np.float64)
    v_bf = round_to_bf16_fp32(v).astype(np.float64)
    probs = _ref_softmax((q_bf @ k_bf.T) * 0.125)
    ref = round_to_bf16_fp32(probs.astype(np.float32)).astype(np.float64) @ v_bf
    assert np.max(np.abs(out[arg_names[3]].astype(np.float64) - ref)) < 5e-3


def test_tpu_v5e_unseen_axpy_tanh(compiled_cases):
    art = compiled_cases["tpu_v5e_unseen_axpy_tanh"]
    _validate_mosaic(art, "tpu_v5e")
    assert "tpu_vpu_conformance" in art["premises"]

    rng = np.random.default_rng(32)
    x = rng.standard_normal((64, 128)).astype(np.float32)
    b = rng.standard_normal((64, 128)).astype(np.float32) * 0.5
    y = np.zeros((64, 128), dtype=np.float32)
    arg_names = _mosaic_hbm_arg_names(art["code"])
    out, _ = execute_mosaic_mlir(art["code"], dict(zip(arg_names, [x, b, y])), tpu_arch="tpu_v5e")
    ref = np.tanh(0.5 * x.astype(np.float64) + b.astype(np.float64))
    assert np.max(np.abs(out[arg_names[2]].astype(np.float64) - ref)) < 1e-4


def test_tpu_v5e_exact_mul_add(compiled_cases):
    art = compiled_cases["tpu_v5e_exact_mul_add"]
    _validate_mosaic(art, "tpu_v5e")
    assert art["policy"] == "exact"
    assert art["premises"] == []

    rng = np.random.default_rng(33)
    x = rng.standard_normal((64, 128)).astype(np.float32)
    w = rng.standard_normal((64, 128)).astype(np.float32)
    b = rng.standard_normal((64, 128)).astype(np.float32)
    y = np.zeros((64, 128), dtype=np.float32)
    arg_names = _mosaic_hbm_arg_names(art["code"])
    out, _ = execute_mosaic_mlir(art["code"], dict(zip(arg_names, [x, w, b, y])), tpu_arch="tpu_v5e")
    ref = x.astype(np.float32) * w.astype(np.float32) + b.astype(np.float32)
    assert np.max(np.abs(out[arg_names[3]] - ref)) < 1e-6
