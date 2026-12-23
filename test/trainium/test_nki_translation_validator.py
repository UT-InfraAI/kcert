"""Tests for NKI Beta 2 AST-to-Manifest Translation Validator (kcert.nki-lifecycle-manifest/v1).

Covers:
- Positive NKI kernels (pinned BF16 GEMM, K-loop + transpose GEMM, unpinned SSA SBUF,
  dual-engine VE+SE PSUM drain, trn2 LNC=2 SPMD + core_barrier, trn2 FP8 double_row)
  including execution in the physical NeuronCore ISA simulator (`nki_isa_sim.py`).
- >= 10 tampered-AST negative controls verifying fail-closed rejection on any mismatch.
"""
from __future__ import annotations

import copy
import json
from pathlib import Path
import sys
import tempfile
from typing import Any
import numpy as np
import pytest

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
TRN_TEST_DIR = Path(__file__).resolve().parent
if str(TRN_TEST_DIR) not in sys.path:
    sys.path.insert(0, str(TRN_TEST_DIR))

from runtime.backend.neuron_nki import (
    NkiValidationError,
    compile_nki_source,
    validate_nki_source,
    verify_nki_lifecycle_manifest,
)
from nki_isa_sim import (
    FLOAT32,
    BFLOAT16,
    FLOAT8_E4M3FN,
    NeuronCoreSim,
    as_hbm_tensor,
    nisa,
    nki,
    nl,
    round_to_bf16_fp32,
    round_to_fp8_e4m3fn_fp32,
    to_numpy_fp32,
)


def _exec_nki_kernel(code: str, fn_name: str):
    """Execute a generated NKI source string against the nki_isa_sim shim modules."""
    ns: dict[str, Any] = {"nki": nki, "nl": nl, "nisa": nisa}
    # Strip top-level imports so the function binds to our simulator shims.
    body_lines = [
        ln for ln in code.splitlines()
        if not ln.startswith("import nki")
    ]
    exec("\n".join(body_lines), ns)  # noqa: S102
    return ns[fn_name]


# ---------------------------------------------------------------------------
# Reference Atomic-Printer-format Kernels + Manifests
# ---------------------------------------------------------------------------


def _pinned_gemm_tile() -> tuple[str, dict[str, Any]]:
    code = """import nki
import nki.language as nl
import nki.isa as nisa

@nki.jit
def gemm_tile(a_hbm, b_hbm):
    c_hbm = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.shared_hbm)
    a_sbuf = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 0))
    nisa.memset(a_sbuf, value=0.0)
    b_sbuf = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 256))
    nisa.memset(b_sbuf, value=0.0)
    c_sbuf = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 512))
    c_psum = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
    nisa.dma_copy(a_sbuf, a_hbm)
    nisa.dma_copy(b_sbuf, b_hbm)
    nisa.nc_matmul(c_psum, a_sbuf, b_sbuf, accumulate=False)
    nisa.tensor_copy(c_sbuf, c_psum, engine=nisa.engine.vector)
    nisa.dma_copy(c_hbm, c_sbuf)
    return c_hbm
"""
    manifest = {
        "schema": "kcert.nki-lifecycle-manifest/v1",
        "kernel_name": "gemm_tile",
        "nc_arch": "nc_v2",
        "lnc_cores": 1,
        "sbuf_ssa_unpin": False,
        "sbuf_allocs": [
            {
                "buf_id": 0, "var": "a_sbuf", "shape": [128, 128], "dtype": "bfloat16",
                "p_start": 0, "p_len": 128, "f_byte_start": 0, "f_byte_len": 256, "zeroed": True,
            },
            {
                "buf_id": 1, "var": "b_sbuf", "shape": [128, 128], "dtype": "bfloat16",
                "p_start": 0, "p_len": 128, "f_byte_start": 256, "f_byte_len": 256, "zeroed": True,
            },
            {
                "buf_id": 2, "var": "c_sbuf", "shape": [128, 128], "dtype": "float32",
                "p_start": 0, "p_len": 128, "f_byte_start": 512, "f_byte_len": 512, "zeroed": False,
            },
        ],
        "psum_allocs": [
            {"bank": 0, "var": "c_psum", "p_len": 128, "f_elems": 128, "address": [0, 0]},
        ],
        "psum_ops": [
            {"kind": "matmul", "bank": 0, "psum_var": "c_psum", "accumulate": False, "double_row": False},
            {"kind": "drain", "bank": 0, "psum_var": "c_psum", "dst_var": "c_sbuf", "engine": "vector", "op": "tensor_copy"},
        ],
        "engine_ports": [
            {"op": "memset", "engine": "vector"},
            {"op": "memset", "engine": "vector"},
            {"op": "dma_copy", "engine": "dma"},
            {"op": "dma_copy", "engine": "dma"},
            {"op": "nc_matmul", "engine": "tensor"},
            {"op": "tensor_copy", "engine": "vector"},
            {"op": "dma_copy", "engine": "dma"},
        ],
    }
    return code, manifest


def _kloop_transpose_gemm() -> tuple[str, dict[str, Any]]:
    code = """import nki
import nki.language as nl
import nki.isa as nisa

@nki.jit
def kloop_gemm(a_hbm, b_hbm):
    c_hbm = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.shared_hbm)
    a_raw = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 0))
    nisa.memset(a_raw, value=0.0)
    a_t = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 256))
    b_tile = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 512))
    nisa.memset(b_tile, value=0.0)
    c_sbuf = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 1024))
    c_psum = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
    t_psum = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 14336))
    for ki in nl.affine_range(2):
        k0 = (ki * 128)
        nisa.dma_copy(a_raw, a_hbm[0:128, k0:(k0 + 128)])
        nisa.dma_copy(b_tile, b_hbm[k0:(k0 + 128), 0:128])
        nisa.nc_transpose(dst=t_psum, data=a_raw, engine=nisa.engine.tensor)  # non-bit-exact
        nisa.tensor_copy(dst=a_t, src=t_psum, engine=nisa.engine.vector)
        if ki == 0:
            nisa.nc_matmul(c_psum, a_t, b_tile, accumulate=False)
        else:
            nisa.nc_matmul(c_psum, a_t, b_tile, accumulate=True)
    nisa.tensor_copy(c_sbuf, c_psum, engine=nisa.engine.vector)
    nisa.dma_copy(c_hbm, c_sbuf)
    return c_hbm
"""
    manifest = {
        "schema": "kcert.nki-lifecycle-manifest/v1",
        "kernel_name": "kloop_gemm",
        "nc_arch": "nc_v2",
        "lnc_cores": 1,
        "sbuf_ssa_unpin": False,
        "sbuf_allocs": [
            {
                "buf_id": 0, "var": "a_raw", "shape": [128, 128], "dtype": "bfloat16",
                "p_start": 0, "p_len": 128, "f_byte_start": 0, "f_byte_len": 256, "zeroed": True,
            },
            {
                "buf_id": 1, "var": "a_t", "shape": [128, 128], "dtype": "bfloat16",
                "p_start": 0, "p_len": 128, "f_byte_start": 256, "f_byte_len": 256, "zeroed": False,
            },
            {
                "buf_id": 2, "var": "b_tile", "shape": [128, 128], "dtype": "bfloat16",
                "p_start": 0, "p_len": 128, "f_byte_start": 512, "f_byte_len": 256, "zeroed": True,
            },
            {
                "buf_id": 3, "var": "c_sbuf", "shape": [128, 128], "dtype": "float32",
                "p_start": 0, "p_len": 128, "f_byte_start": 1024, "f_byte_len": 512, "zeroed": False,
            },
        ],
        "psum_allocs": [
            {"bank": 0, "var": "c_psum", "p_len": 128, "f_elems": 128, "address": [0, 0]},
            {"bank": 7, "var": "t_psum", "p_len": 128, "f_elems": 128, "address": [0, 14336]},
        ],
        "psum_ops": [
            {"kind": "transpose", "bank": 7, "psum_var": "t_psum", "engine": "tensor"},
            {"kind": "drain", "bank": 7, "psum_var": "t_psum", "dst_var": "a_t", "engine": "vector", "op": "tensor_copy"},
            {"kind": "matmul", "bank": 0, "psum_var": "c_psum", "accumulate": False, "double_row": False},
            {"kind": "matmul", "bank": 0, "psum_var": "c_psum", "accumulate": True, "double_row": False},
            {"kind": "drain", "bank": 0, "psum_var": "c_psum", "dst_var": "c_sbuf", "engine": "vector", "op": "tensor_copy"},
        ],
        "engine_ports": [
            {"op": "memset", "engine": "vector"},
            {"op": "memset", "engine": "vector"},
            {"op": "dma_copy", "engine": "dma"},
            {"op": "dma_copy", "engine": "dma"},
            {"op": "nc_transpose", "engine": "tensor"},
            {"op": "tensor_copy", "engine": "vector"},
            {"op": "nc_matmul", "engine": "tensor"},
            {"op": "nc_matmul", "engine": "tensor"},
            {"op": "tensor_copy", "engine": "vector"},
            {"op": "dma_copy", "engine": "dma"},
        ],
    }
    return code, manifest


def _unpinned_sbuf_kernel() -> tuple[str, dict[str, Any]]:
    code, manifest = _pinned_gemm_tile()
    unpinned_code = (
        code.replace(", address=(0, 0))\n    nisa.memset(a_sbuf", ")\n    nisa.memset(a_sbuf")
            .replace(", address=(0, 256))", ")")
            .replace(", address=(0, 512))", ")")
            .replace("buffer=nl.psum, address=(0, 0))", "buffer=nl.psum)")
    )
    unpinned_manifest = copy.deepcopy(manifest)
    unpinned_manifest["sbuf_ssa_unpin"] = True
    return unpinned_code, unpinned_manifest


def _unpinned_dual_engine_kernel() -> tuple[str, dict[str, Any]]:
    code, manifest = _dual_engine_drain_kernel()
    unpinned_code = (
        code.replace(", address=(0, 0))", ")")
            .replace(", address=(0, 256))", ")")
            .replace(", address=(0, 512))", ")")
            .replace(", address=(0, 1024))", ")")
            .replace(", address=(0, 1536))", ")")
            .replace(", address=(0, 2048))", ")")
    )
    unpinned_manifest = copy.deepcopy(manifest)
    unpinned_manifest["sbuf_ssa_unpin"] = True
    return unpinned_code, unpinned_manifest


def _dual_engine_drain_kernel() -> tuple[str, dict[str, Any]]:
    code = """import nki
import nki.language as nl
import nki.isa as nisa

@nki.jit
def dual_drain_gemm(a_hbm, b0_hbm, b1_hbm):
    c_hbm = nl.ndarray((128, 256), dtype=nl.float32, buffer=nl.shared_hbm)
    a_sbuf = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 0))
    b0_sbuf = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 256))
    b1_sbuf = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 512))
    c0_sbuf = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 1024))
    c1_sbuf = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 1536))
    p0 = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
    p1 = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 2048))
    nisa.dma_copy(a_sbuf, a_hbm)
    nisa.dma_copy(b0_sbuf, b0_hbm)
    nisa.dma_copy(b1_sbuf, b1_hbm)
    nisa.nc_matmul(p0, a_sbuf, b0_sbuf, accumulate=False)
    nisa.nc_matmul(p1, a_sbuf, b1_sbuf, accumulate=False)
    nisa.tensor_copy(c0_sbuf, p0, engine=nisa.engine.vector)
    nisa.activation(c1_sbuf, op=nl.copy, data=p1, scale=1.0, engine=nisa.engine.scalar)
    nisa.dma_copy(c_hbm[0:128, 0:128], c0_sbuf)
    nisa.dma_copy(c_hbm[0:128, 128:256], c1_sbuf)
    return c_hbm
"""
    manifest = {
        "schema": "kcert.nki-lifecycle-manifest/v1",
        "kernel_name": "dual_drain_gemm",
        "nc_arch": "nc_v2",
        "lnc_cores": 1,
        "sbuf_ssa_unpin": False,
        "sbuf_allocs": [
            {"buf_id": 0, "var": "a_sbuf", "shape": [128, 128], "dtype": "bfloat16", "p_start": 0, "p_len": 128, "f_byte_start": 0, "f_byte_len": 256, "zeroed": False},
            {"buf_id": 1, "var": "b0_sbuf", "shape": [128, 128], "dtype": "bfloat16", "p_start": 0, "p_len": 128, "f_byte_start": 256, "f_byte_len": 256, "zeroed": False},
            {"buf_id": 2, "var": "b1_sbuf", "shape": [128, 128], "dtype": "bfloat16", "p_start": 0, "p_len": 128, "f_byte_start": 512, "f_byte_len": 256, "zeroed": False},
            {"buf_id": 3, "var": "c0_sbuf", "shape": [128, 128], "dtype": "float32", "p_start": 0, "p_len": 128, "f_byte_start": 1024, "f_byte_len": 512, "zeroed": False},
            {"buf_id": 4, "var": "c1_sbuf", "shape": [128, 128], "dtype": "float32", "p_start": 0, "p_len": 128, "f_byte_start": 1536, "f_byte_len": 512, "zeroed": False},
        ],
        "psum_allocs": [
            {"bank": 0, "var": "p0", "p_len": 128, "f_elems": 128, "address": [0, 0]},
            {"bank": 1, "var": "p1", "p_len": 128, "f_elems": 128, "address": [0, 2048]},
        ],
        "psum_ops": [
            {"kind": "matmul", "bank": 0, "psum_var": "p0", "accumulate": False, "double_row": False},
            {"kind": "matmul", "bank": 1, "psum_var": "p1", "accumulate": False, "double_row": False},
            {"kind": "drain", "bank": 0, "psum_var": "p0", "dst_var": "c0_sbuf", "engine": "vector", "op": "tensor_copy"},
            {"kind": "drain", "bank": 1, "psum_var": "p1", "dst_var": "c1_sbuf", "engine": "scalar", "op": "activation_copy"},
        ],
        "engine_ports": [
            {"op": "dma_copy", "engine": "dma"},
            {"op": "dma_copy", "engine": "dma"},
            {"op": "dma_copy", "engine": "dma"},
            {"op": "nc_matmul", "engine": "tensor"},
            {"op": "nc_matmul", "engine": "tensor"},
            {"op": "tensor_copy", "engine": "vector"},
            {"op": "activation", "engine": "scalar"},
            {"op": "dma_copy", "engine": "dma"},
            {"op": "dma_copy", "engine": "dma"},
        ],
    }
    return code, manifest


def _trn2_lnc2_kernel() -> tuple[str, dict[str, Any]]:
    code = """import nki
import nki.language as nl
import nki.isa as nisa

@nki.jit
def lnc2_gemm(a_hbm, b_hbm):
    c_hbm = nl.ndarray((256, 128), dtype=nl.float32, buffer=nl.shared_hbm)
    cid = nl.program_id(0)
    m0 = (cid * 128)
    a_sbuf = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 0))
    b_sbuf = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 256))
    c_sbuf = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 512))
    c_psum = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
    nisa.dma_copy(a_sbuf, a_hbm[0:128, m0:(m0 + 128)])
    nisa.dma_copy(b_sbuf, b_hbm)
    nisa.nc_matmul(c_psum, a_sbuf, b_sbuf, accumulate=False)
    nisa.tensor_copy(c_sbuf, c_psum, engine=nisa.engine.vector)
    nisa.dma_copy(c_hbm[m0:(m0 + 128), 0:128], c_sbuf)
    nisa.core_barrier(data=c_sbuf, cores=(0, 1))
    return c_hbm
"""
    manifest = {
        "schema": "kcert.nki-lifecycle-manifest/v1",
        "kernel_name": "lnc2_gemm",
        "nc_arch": "nc_v3",
        "lnc_cores": 2,
        "sbuf_ssa_unpin": False,
        "sbuf_allocs": [
            {"buf_id": 0, "var": "a_sbuf", "shape": [128, 128], "dtype": "bfloat16", "p_start": 0, "p_len": 128, "f_byte_start": 0, "f_byte_len": 256, "zeroed": False},
            {"buf_id": 1, "var": "b_sbuf", "shape": [128, 128], "dtype": "bfloat16", "p_start": 0, "p_len": 128, "f_byte_start": 256, "f_byte_len": 256, "zeroed": False},
            {"buf_id": 2, "var": "c_sbuf", "shape": [128, 128], "dtype": "float32", "p_start": 0, "p_len": 128, "f_byte_start": 512, "f_byte_len": 512, "zeroed": False},
        ],
        "psum_allocs": [
            {"bank": 0, "var": "c_psum", "p_len": 128, "f_elems": 128, "address": [0, 0]},
        ],
        "psum_ops": [
            {"kind": "matmul", "bank": 0, "psum_var": "c_psum", "accumulate": False, "double_row": False},
            {"kind": "drain", "bank": 0, "psum_var": "c_psum", "dst_var": "c_sbuf", "engine": "vector", "op": "tensor_copy"},
        ],
        "engine_ports": [
            {"op": "dma_copy", "engine": "dma"},
            {"op": "dma_copy", "engine": "dma"},
            {"op": "nc_matmul", "engine": "tensor"},
            {"op": "tensor_copy", "engine": "vector"},
            {"op": "dma_copy", "engine": "dma"},
            {"op": "core_barrier", "engine": "collective"},
        ],
    }
    return code, manifest


def _trn2_fp8_double_row_kernel() -> tuple[str, dict[str, Any]]:
    code = """import nki
import nki.language as nl
import nki.isa as nisa

@nki.jit
def fp8_dr_gemm(a_hbm, b_hbm):
    c_hbm = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.shared_hbm)
    a_t = nl.ndarray((128, 2, 128), dtype=nl.float8_e4m3fn, buffer=nl.sbuf, address=(0, 0))
    nisa.memset(a_t, value=0.0)
    b_t = nl.ndarray((128, 2, 128), dtype=nl.float8_e4m3fn, buffer=nl.sbuf, address=(0, 512))
    nisa.memset(b_t, value=0.0)
    c_sbuf = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 1024))
    c_psum = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
    nisa.dma_copy(a_t[0:128, 0, 0:128], a_hbm[0:128, 0:128])
    nisa.dma_copy(a_t[0:128, 1, 0:128], a_hbm[128:256, 0:128])
    nisa.dma_copy(b_t[0:128, 0, 0:128], b_hbm[0:128, 0:128])
    nisa.dma_copy(b_t[0:128, 1, 0:128], b_hbm[128:256, 0:128])
    nisa.nc_matmul(c_psum, a_t, b_t, accumulate=False, perf_mode=nisa.matmul_perf_mode.double_row)
    nisa.tensor_copy(c_sbuf, c_psum, engine=nisa.engine.vector)
    nisa.dma_copy(c_hbm, c_sbuf)
    return c_hbm
"""
    manifest = {
        "schema": "kcert.nki-lifecycle-manifest/v1",
        "kernel_name": "fp8_dr_gemm",
        "nc_arch": "nc_v3",
        "lnc_cores": 1,
        "sbuf_ssa_unpin": False,
        "sbuf_allocs": [
            {"buf_id": 0, "var": "a_t", "shape": [128, 2, 128], "dtype": "float8_e4m3fn", "p_start": 0, "p_len": 128, "f_byte_start": 0, "f_byte_len": 256, "zeroed": True},
            {"buf_id": 1, "var": "b_t", "shape": [128, 2, 128], "dtype": "float8_e4m3fn", "p_start": 0, "p_len": 128, "f_byte_start": 512, "f_byte_len": 256, "zeroed": True},
            {"buf_id": 2, "var": "c_sbuf", "shape": [128, 128], "dtype": "float32", "p_start": 0, "p_len": 128, "f_byte_start": 1024, "f_byte_len": 512, "zeroed": False},
        ],
        "psum_allocs": [
            {"bank": 0, "var": "c_psum", "p_len": 128, "f_elems": 128, "address": [0, 0]},
        ],
        "psum_ops": [
            {"kind": "matmul", "bank": 0, "psum_var": "c_psum", "accumulate": False, "double_row": True},
            {"kind": "drain", "bank": 0, "psum_var": "c_psum", "dst_var": "c_sbuf", "engine": "vector", "op": "tensor_copy"},
        ],
        "engine_ports": [
            {"op": "memset", "engine": "vector"},
            {"op": "memset", "engine": "vector"},
            {"op": "dma_copy", "engine": "dma"},
            {"op": "dma_copy", "engine": "dma"},
            {"op": "dma_copy", "engine": "dma"},
            {"op": "dma_copy", "engine": "dma"},
            {"op": "nc_matmul", "engine": "tensor"},
            {"op": "tensor_copy", "engine": "vector"},
            {"op": "dma_copy", "engine": "dma"},
        ],
    }
    return code, manifest


# ---------------------------------------------------------------------------
# 1. Positive Tests (Validator + Simulator Execution)
# ---------------------------------------------------------------------------


def test_positive_pinned_gemm_and_sim():
    code, manifest = _pinned_gemm_tile()
    res = verify_nki_lifecycle_manifest(code, json.dumps(manifest), nc_arch="nc_v2")
    assert res["verified"] is True
    assert res["sbuf_allocs_checked"] == 3
    assert res["psum_allocs_checked"] == 1
    assert res["psum_ops_checked"] == 2
    assert res["engine_ports_checked"] == 7

    with tempfile.TemporaryDirectory() as tmp:
        receipt = compile_nki_source(code, profile="trn1@v0", out_dir=Path(tmp), manifest=manifest)
        assert receipt["validation"]["manifest_verification"]["verified"] is True

    rng = np.random.default_rng(42)
    a_np = (rng.standard_normal((128, 128)) * 0.25).astype(np.float32)
    b_np = (rng.standard_normal((128, 128)) * 0.25).astype(np.float32)
    sim = NeuronCoreSim(nc_arch="nc_v2")
    with sim.activate():
        fn = _exec_nki_kernel(code, "gemm_tile")
        out = fn(as_hbm_tensor(a_np, BFLOAT16), as_hbm_tensor(b_np, BFLOAT16))
        got = to_numpy_fp32(out)
    # nc_matmul computes stationary^T @ moving
    ref = round_to_bf16_fp32(a_np).T.astype(np.float64) @ round_to_bf16_fp32(b_np).astype(np.float64)
    assert np.max(np.abs(got.astype(np.float64) - ref)) < 1e-4


def test_positive_kloop_transpose_gemm_and_sim():
    code, manifest = _kloop_transpose_gemm()
    res = verify_nki_lifecycle_manifest(code, manifest, nc_arch="nc_v2")
    assert res["verified"] is True
    assert res["psum_ops_checked"] == 5

    rng = np.random.default_rng(7)
    a_np = (rng.standard_normal((128, 256)) * 0.2).astype(np.float32)
    b_np = (rng.standard_normal((256, 128)) * 0.2).astype(np.float32)
    sim = NeuronCoreSim(nc_arch="nc_v2")
    with sim.activate():
        fn = _exec_nki_kernel(code, "kloop_gemm")
        got = to_numpy_fp32(fn(as_hbm_tensor(a_np, BFLOAT16), as_hbm_tensor(b_np, BFLOAT16)))
    ref = round_to_bf16_fp32(a_np).astype(np.float64) @ round_to_bf16_fp32(b_np).astype(np.float64)
    assert np.max(np.abs(got.astype(np.float64) - ref)) < 1e-3


def test_positive_unpinned_sbuf_ssa_mode():
    code, manifest = _unpinned_sbuf_kernel()
    res = verify_nki_lifecycle_manifest(code, manifest, nc_arch="nc_v2")
    assert res["verified"] is True
    assert res["sbuf_ssa_unpin"] is True
    val = validate_nki_source(code, nc_arch="nc_v2", manifest=manifest)
    assert val["manifest_verification"]["verified"] is True
    assert all(a["address"] is None for a in val["sbuf_allocations"])
    assert all(a["address"] is None and a["bank_id"] is None for a in val["psum_allocations"])

    # Also verify explicit allow_unpinned_sbuf=True with multi-bank unpinned PSUM + dual-engine drain.
    dual_code, dual_manifest = _unpinned_dual_engine_kernel()
    dual_res = verify_nki_lifecycle_manifest(dual_code, dual_manifest, nc_arch="nc_v2")
    assert dual_res["verified"] is True
    assert dual_res["psum_allocs_checked"] == 2
    assert dual_res["psum_ops_checked"] == 4
    dual_val = validate_nki_source(
        dual_code, nc_arch="nc_v2", allow_unpinned_sbuf=True, manifest=dual_manifest
    )
    assert dual_val["manifest_verification"]["verified"] is True
    assert all(a["address"] is None for a in dual_val["sbuf_allocations"])
    assert all(a["address"] is None and a["bank_id"] is None for a in dual_val["psum_allocations"])


def test_positive_dual_engine_ve_se_drain_and_sim():
    code, manifest = _dual_engine_drain_kernel()
    res = verify_nki_lifecycle_manifest(code, manifest, nc_arch="nc_v2")
    assert res["verified"] is True
    assert res["psum_ops_checked"] == 4

    rng = np.random.default_rng(11)
    a_np = (rng.standard_normal((128, 128)) * 0.25).astype(np.float32)
    b0_np = (rng.standard_normal((128, 128)) * 0.25).astype(np.float32)
    b1_np = (rng.standard_normal((128, 128)) * 0.25).astype(np.float32)
    sim = NeuronCoreSim(nc_arch="nc_v2")
    with sim.activate():
        fn = _exec_nki_kernel(code, "dual_drain_gemm")
        got = to_numpy_fp32(fn(
            as_hbm_tensor(a_np, BFLOAT16),
            as_hbm_tensor(b0_np, BFLOAT16),
            as_hbm_tensor(b1_np, BFLOAT16),
        ))
    ref0 = round_to_bf16_fp32(a_np).T.astype(np.float64) @ round_to_bf16_fp32(b0_np).astype(np.float64)
    ref1 = round_to_bf16_fp32(a_np).T.astype(np.float64) @ round_to_bf16_fp32(b1_np).astype(np.float64)
    ref = np.concatenate([ref0, ref1], axis=1)
    assert np.max(np.abs(got.astype(np.float64) - ref)) < 1e-4


def test_positive_trn2_lnc2_spmd_and_sim():
    code, manifest = _trn2_lnc2_kernel()
    res = verify_nki_lifecycle_manifest(code, manifest, nc_arch="nc_v3")
    assert res["verified"] is True
    assert res["lnc_cores"] == 2

    rng = np.random.default_rng(19)
    a_np = (rng.standard_normal((128, 256)) * 0.25).astype(np.float32)
    b_np = (rng.standard_normal((128, 128)) * 0.25).astype(np.float32)
    sim = NeuronCoreSim(nc_arch="nc_v3", lnc=2)
    with sim.activate():
        fn = _exec_nki_kernel(code, "lnc2_gemm")
        got = to_numpy_fp32(fn(as_hbm_tensor(a_np, BFLOAT16), as_hbm_tensor(b_np, BFLOAT16)))
        assert sim.core_barrier_count == 2
    ref = round_to_bf16_fp32(a_np).T.astype(np.float64) @ round_to_bf16_fp32(b_np).astype(np.float64)
    assert np.max(np.abs(got.astype(np.float64) - ref)) < 1e-4


def test_positive_trn2_fp8_double_row_and_sim():
    code, manifest = _trn2_fp8_double_row_kernel()
    res = verify_nki_lifecycle_manifest(code, manifest, nc_arch="nc_v3")
    assert res["verified"] is True

    rng = np.random.default_rng(23)
    a_np = (rng.standard_normal((256, 128)) * 0.25).astype(np.float32)
    b_np = (rng.standard_normal((256, 128)) * 0.25).astype(np.float32)
    sim = NeuronCoreSim(nc_arch="nc_v3")
    with sim.activate():
        fn = _exec_nki_kernel(code, "fp8_dr_gemm")
        got = to_numpy_fp32(fn(as_hbm_tensor(a_np, FLOAT8_E4M3FN), as_hbm_tensor(b_np, FLOAT8_E4M3FN)))
    ref = round_to_fp8_e4m3fn_fp32(a_np).T.astype(np.float64) @ round_to_fp8_e4m3fn_fp32(b_np).astype(np.float64)
    assert np.max(np.abs(got.astype(np.float64) - ref)) < 1e-3


# ---------------------------------------------------------------------------
# 2. Tampered-AST Negative Controls (>= 10 distinct fail-closed checks)
# ---------------------------------------------------------------------------


def test_neg_extra_sbuf_alloc_rejected():
    code, manifest = _pinned_gemm_tile()
    tampered = code.replace(
        "    c_psum = ",
        "    rogue = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 4096))\n    c_psum = ",
    )
    with pytest.raises(NkiValidationError, match="SBUF allocation count mismatch"):
        verify_nki_lifecycle_manifest(tampered, manifest, nc_arch="nc_v2")


def test_neg_altered_sbuf_offset_rejected():
    code, manifest = _pinned_gemm_tile()
    tampered = code.replace("address=(0, 256)", "address=(0, 2048)")
    with pytest.raises(NkiValidationError, match="address mismatch"):
        verify_nki_lifecycle_manifest(tampered, manifest, nc_arch="nc_v2")


def test_neg_dropped_psum_drain_rejected():
    code, manifest = _pinned_gemm_tile()
    tampered = code.replace("    nisa.tensor_copy(c_sbuf, c_psum, engine=nisa.engine.vector)\n", "")
    with pytest.raises(NkiValidationError, match="PSUM operation sequence mismatch"):
        verify_nki_lifecycle_manifest(tampered, manifest, nc_arch="nc_v2")


def test_neg_wrong_engine_port_rejected():
    code, manifest = _dual_engine_drain_kernel()
    # Replace scalar activation drain with vector tensor_copy drain on bank 1
    tampered = code.replace(
        "nisa.activation(c1_sbuf, op=nl.copy, data=p1, scale=1.0, engine=nisa.engine.scalar)",
        "nisa.tensor_copy(c1_sbuf, p1, engine=nisa.engine.vector)",
    )
    with pytest.raises(NkiValidationError, match="PSUM operation sequence mismatch"):
        verify_nki_lifecycle_manifest(tampered, manifest, nc_arch="nc_v2")


def test_neg_unpinned_sbuf_when_manifest_pinned_rejected():
    code, manifest = _pinned_gemm_tile()
    tampered = code.replace(", address=(0, 512)", "")
    with pytest.raises(NkiValidationError, match="address"):
        verify_nki_lifecycle_manifest(tampered, manifest, nc_arch="nc_v2")


def test_neg_pinned_sbuf_when_manifest_unpinned_rejected():
    code, manifest = _unpinned_sbuf_kernel()
    tampered = code.replace(
        "c_sbuf = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf)",
        "c_sbuf = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 512))",
    )
    with pytest.raises(NkiValidationError, match="sbuf_ssa_unpin=True"):
        verify_nki_lifecycle_manifest(tampered, manifest, nc_arch="nc_v2")


def test_neg_mismatched_psum_bank_index_rejected():
    code, manifest = _pinned_gemm_tile()
    tampered = code.replace("buffer=nl.psum, address=(0, 0)", "buffer=nl.psum, address=(0, 2048)")
    with pytest.raises(NkiValidationError, match="PSUM allocation mismatch"):
        verify_nki_lifecycle_manifest(tampered, manifest, nc_arch="nc_v2")


def test_neg_tampered_accumulate_flag_rejected():
    code, manifest = _pinned_gemm_tile()
    tampered = code.replace("accumulate=False", "accumulate=True")
    with pytest.raises(NkiValidationError, match="PSUM operation sequence mismatch"):
        verify_nki_lifecycle_manifest(tampered, manifest, nc_arch="nc_v2")


def test_neg_tampered_kloop_accumulate_branch_rejected():
    code, manifest = _kloop_transpose_gemm()
    tampered = code.replace("accumulate=False", "accumulate=True", 1)
    with pytest.raises(NkiValidationError, match="PSUM operation sequence mismatch"):
        verify_nki_lifecycle_manifest(tampered, manifest, nc_arch="nc_v2")


def test_neg_dropped_zero_memset_rejected():
    code, manifest = _pinned_gemm_tile()
    tampered = code.replace("    nisa.memset(a_sbuf, value=0.0)\n", "")
    with pytest.raises(NkiValidationError, match="zeroed mismatch"):
        verify_nki_lifecycle_manifest(tampered, manifest, nc_arch="nc_v2")


def test_neg_trn2_features_rejected_on_trn1():
    lnc_code, lnc_manifest = _trn2_lnc2_kernel()
    lnc_m_v2 = copy.deepcopy(lnc_manifest)
    lnc_m_v2["nc_arch"] = "nc_v2"
    with pytest.raises(NkiValidationError):
        verify_nki_lifecycle_manifest(lnc_code, lnc_m_v2, nc_arch="nc_v2")

    fp8_code, fp8_manifest = _trn2_fp8_double_row_kernel()
    fp8_m_v2 = copy.deepcopy(fp8_manifest)
    fp8_m_v2["nc_arch"] = "nc_v2"
    with pytest.raises(NkiValidationError):
        verify_nki_lifecycle_manifest(fp8_code, fp8_m_v2, nc_arch="nc_v2")


# ---------------------------------------------------------------------------
# 3. Hardened Unpinned PSUM Validation & Sliced nisa.memset Tests
# ---------------------------------------------------------------------------


def test_neg_allow_unpinned_sbuf_false_conflicts_with_unpinned_manifest():
    code, manifest = _unpinned_sbuf_kernel()
    assert manifest["sbuf_ssa_unpin"] is True

    # Explicit allow_unpinned_sbuf=False must NOT be silently overridden by manifest.
    with pytest.raises(NkiValidationError, match="sbuf_ssa_unpin=True conflicts with.*allow_unpinned_sbuf=False"):
        validate_nki_source(code, nc_arch="nc_v2", allow_unpinned_sbuf=False, manifest=manifest)

    with pytest.raises(NkiValidationError, match="sbuf_ssa_unpin=True conflicts with.*allow_unpinned_sbuf=False"):
        compile_nki_source(code, profile="trn1@v0", allow_unpinned_sbuf=False, manifest=manifest)


def test_neg_mixed_pinned_and_unpinned_psum_rejected():
    dual_code, dual_manifest = _unpinned_dual_engine_kernel()

    # Mix one pinned PSUM (p0) with one unpinned PSUM (p1).
    mixed_code = dual_code.replace(
        "p0 = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum)",
        "p0 = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))",
    )
    # Rejected even without a manifest when allow_unpinned_sbuf=True.
    with pytest.raises(NkiValidationError, match="mixed pinned and unpinned nl.psum"):
        validate_nki_source(mixed_code, nc_arch="nc_v2", allow_unpinned_sbuf=True)

    # Rejected with manifest as well.
    with pytest.raises(NkiValidationError):
        verify_nki_lifecycle_manifest(mixed_code, dual_manifest, nc_arch="nc_v2")

    # Even if ALL PSUM allocs are pinned while manifest requires sbuf_ssa_unpin=True, reject.
    all_pinned_psum = mixed_code.replace(
        "p1 = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum)",
        "p1 = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 2048))",
    )
    with pytest.raises(NkiValidationError, match="sbuf_ssa_unpin=True"):
        verify_nki_lifecycle_manifest(all_pinned_psum, dual_manifest, nc_arch="nc_v2")


def _build_n_live_unpinned_psum_kernel(n_banks: int) -> tuple[str, dict[str, Any]]:
    lines = [
        "import nki",
        "import nki.language as nl",
        "import nki.isa as nisa",
        "",
        "@nki.jit",
        f"def k_{n_banks}_psums(a_hbm, b_hbm):",
        "    c_hbm = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.shared_hbm)",
        "    a_s = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf)",
        "    b_s = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf)",
        "    c_s = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf)",
        "    nisa.dma_copy(a_s, a_hbm)",
        "    nisa.dma_copy(b_s, b_hbm)",
    ]
    for i in range(n_banks):
        lines.append(f"    p{i} = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum)")
    for i in range(n_banks):
        lines.append(f"    nisa.nc_matmul(p{i}, a_s, b_s, accumulate=False)")
    for i in range(n_banks):
        lines.append(f"    nisa.tensor_copy(c_s, p{i}, engine=nisa.engine.vector)")
    lines.extend([
        "    nisa.dma_copy(c_hbm, c_s)",
        "    return c_hbm",
        "",
    ])
    code = "\n".join(lines)
    manifest: dict[str, Any] = {
        "schema": "kcert.nki-lifecycle-manifest/v1",
        "kernel_name": f"k_{n_banks}_psums",
        "nc_arch": "nc_v2",
        "lnc_cores": 1,
        "sbuf_ssa_unpin": True,
        "sbuf_allocs": [
            {"buf_id": 0, "var": "a_s", "shape": [128, 128], "dtype": "bfloat16", "p_start": 0, "p_len": 128, "f_byte_start": 0, "f_byte_len": 256, "zeroed": False},
            {"buf_id": 1, "var": "b_s", "shape": [128, 128], "dtype": "bfloat16", "p_start": 0, "p_len": 128, "f_byte_start": 256, "f_byte_len": 256, "zeroed": False},
            {"buf_id": 2, "var": "c_s", "shape": [128, 128], "dtype": "float32", "p_start": 0, "p_len": 128, "f_byte_start": 512, "f_byte_len": 512, "zeroed": False},
        ],
        "psum_allocs": [
            {"bank": i % 8, "var": f"p{i}", "p_len": 128, "f_elems": 128, "address": [0, (i % 8) * 2048]}
            for i in range(n_banks)
        ],
        "psum_ops": (
            [{"kind": "matmul", "bank": i % 8, "psum_var": f"p{i}", "accumulate": False, "double_row": False} for i in range(n_banks)]
            + [{"kind": "drain", "bank": i % 8, "psum_var": f"p{i}", "dst_var": "c_s", "engine": "vector", "op": "tensor_copy"} for i in range(n_banks)]
        ),
        "engine_ports": (
            [{"op": "dma_copy", "engine": "dma"}, {"op": "dma_copy", "engine": "dma"}]
            + [{"op": "nc_matmul", "engine": "tensor"} for _ in range(n_banks)]
            + [{"op": "tensor_copy", "engine": "vector"} for _ in range(n_banks)]
            + [{"op": "dma_copy", "engine": "dma"}]
        ),
    }
    return code, manifest


def test_neg_nine_simultaneous_unpinned_psum_allocs_rejected():
    # Positive boundary control: 8 simultaneous unpinned PSUM allocations pass with & without manifest.
    code8, manifest8 = _build_n_live_unpinned_psum_kernel(8)
    val8 = validate_nki_source(code8, nc_arch="nc_v2", allow_unpinned_sbuf=True)
    assert len(val8["psum_allocations"]) == 8
    assert verify_nki_lifecycle_manifest(code8, manifest8, nc_arch="nc_v2")["verified"] is True

    # 9 simultaneous unpinned PSUM allocations MUST be rejected with manifest=None.
    code9, manifest9 = _build_n_live_unpinned_psum_kernel(9)
    with pytest.raises(NkiValidationError, match="8-bank PSUM capacity"):
        validate_nki_source(code9, nc_arch="nc_v2", allow_unpinned_sbuf=True)

    # 9 simultaneous unpinned PSUM allocations MUST also be rejected with a manifest
    # (both if manifest assigns bank 8 or reuses bank 0 while p0 is still live).
    with pytest.raises(NkiValidationError, match="8-bank PSUM capacity|PSUM bank conflict"):
        verify_nki_lifecycle_manifest(code9, manifest9, nc_arch="nc_v2")

    manifest9_oob = copy.deepcopy(manifest9)
    manifest9_oob["psum_allocs"][8]["bank"] = 8
    manifest9_oob["psum_allocs"][8]["address"] = [0, 8 * 2048]
    with pytest.raises(NkiValidationError):
        verify_nki_lifecycle_manifest(code9, manifest9_oob, nc_arch="nc_v2")


def test_neg_unpinned_psum_op_var_or_bank_mismatch_rejected():
    dual_code, dual_manifest = _unpinned_dual_engine_kernel()

    # (a) Tamper AST so second matmul targets p0 instead of p1 under sbuf_ssa_unpin=True.
    tampered_matmul = dual_code.replace(
        "nisa.nc_matmul(p1, a_sbuf, b1_sbuf, accumulate=False)",
        "nisa.nc_matmul(p0, a_sbuf, b1_sbuf, accumulate=False)",
    )
    with pytest.raises(NkiValidationError, match="PSUM operation sequence mismatch"):
        verify_nki_lifecycle_manifest(tampered_matmul, dual_manifest, nc_arch="nc_v2")

    # (b) Tamper AST so scalar drain reads p0 instead of p1 under sbuf_ssa_unpin=True.
    tampered_drain = dual_code.replace(
        "nisa.activation(c1_sbuf, op=nl.copy, data=p1, scale=1.0, engine=nisa.engine.scalar)",
        "nisa.activation(c1_sbuf, op=nl.copy, data=p0, scale=1.0, engine=nisa.engine.scalar)",
    )
    with pytest.raises(NkiValidationError, match="PSUM operation sequence mismatch"):
        verify_nki_lifecycle_manifest(tampered_drain, dual_manifest, nc_arch="nc_v2")

    # (c) Tamper manifest so psum_ops bank disagrees with psum_allocs bank for p1.
    bad_op_bank = copy.deepcopy(dual_manifest)
    bad_op_bank["psum_ops"][1]["bank"] = 0
    with pytest.raises(NkiValidationError, match="PSUM operation sequence mismatch"):
        verify_nki_lifecycle_manifest(dual_code, bad_op_bank, nc_arch="nc_v2")

    # (d) Tamper manifest so simultaneously live p0 and p1 are both assigned bank 0.
    colliding_manifest = copy.deepcopy(dual_manifest)
    colliding_manifest["psum_allocs"][1]["bank"] = 0
    colliding_manifest["psum_allocs"][1]["address"] = [0, 0]
    colliding_manifest["psum_ops"][1]["bank"] = 0
    colliding_manifest["psum_ops"][3]["bank"] = 0
    with pytest.raises(NkiValidationError, match="PSUM bank conflict"):
        verify_nki_lifecycle_manifest(dual_code, colliding_manifest, nc_arch="nc_v2")


def test_sliced_sbuf_memset_validator_and_sim():
    code = """import nki
import nki.language as nl
import nki.isa as nisa

@nki.jit
def sliced_fill(x_hbm):
    out_hbm = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.shared_hbm)
    buf = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 0))
    nisa.memset(buf[0:128, 0:64], value=0.0)
    nisa.memset(buf[0:128, 64:128], value=(-8388608 / 4194304))
    nisa.dma_copy(buf[0:64, 0:64], x_hbm[0:64, 0:64])
    nisa.dma_copy(out_hbm, buf)
    return out_hbm
"""
    manifest = {
        "schema": "kcert.nki-lifecycle-manifest/v1",
        "kernel_name": "sliced_fill",
        "nc_arch": "nc_v2",
        "lnc_cores": 1,
        "sbuf_ssa_unpin": False,
        "sbuf_allocs": [
            {
                "buf_id": 0, "var": "buf", "shape": [128, 128], "dtype": "float32",
                "p_start": 0, "p_len": 128, "f_byte_start": 0, "f_byte_len": 512,
                # Sliced memset(buf[0:128, 0:64], value=0.0) must NOT mark buf zeroed=True.
                "zeroed": False,
            },
        ],
        "psum_allocs": [],
        "psum_ops": [],
        "engine_ports": [
            {"op": "memset", "engine": "vector"},
            {"op": "memset", "engine": "vector"},
            {"op": "dma_copy", "engine": "dma"},
            {"op": "dma_copy", "engine": "dma"},
        ],
    }
    res = verify_nki_lifecycle_manifest(code, manifest, nc_arch="nc_v2")
    assert res["verified"] is True

    # Execute in NaN-initialized NeuronCoreSim: sliced memset must overwrite NaN cleanly.
    x_np = np.full((64, 64), 3.25, dtype=np.float32)
    sim = NeuronCoreSim(nc_arch="nc_v2")
    with sim.activate():
        fn = _exec_nki_kernel(code, "sliced_fill")
        got = to_numpy_fp32(fn(as_hbm_tensor(x_np, FLOAT32)))
        # Also verify 3D sliced SBUF memset (both int middle index and slice middle range).
        buf3 = nl.ndarray((128, 2, 64), dtype=nl.float32, buffer=nl.sbuf, address=(0, 1024))
        nisa.memset(buf3[0:128, 0, 0:64], value=(3 / 2))
        nisa.memset(buf3[0:128, 1:2, 0:64], value=-4.5)
        got3 = buf3.read_fp32()
    assert np.all(np.isfinite(got))
    np.testing.assert_array_equal(got[0:64, 0:64], 3.25)
    np.testing.assert_array_equal(got[64:128, 0:64], 0.0)
    np.testing.assert_array_equal(got[:, 64:128], -2.0)
    np.testing.assert_array_equal(got3[:, 0, :], 1.5)
    np.testing.assert_array_equal(got3[:, 1, :], -4.5)
