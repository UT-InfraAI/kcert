#!/usr/bin/env python3
"""Tests for NKI Beta 2 AST-to-Manifest Translation Validator (kcert.nki-lifecycle-manifest/v1).

Covers:
- Positive NKI kernels (pinned BF16 GEMM, K-loop + transpose GEMM, unpinned SSA SBUF,
  dual-engine VE+SE PSUM drain, trn2 LNC=2 SPMD + core_barrier, trn2 FP8 double_row)
  including execution in the physical NeuronCore ISA simulator (`nki_isa_sim.py`).
- >= 10 tampered-AST negative controls verifying fail-closed rejection on any mismatch.
- H7 audit hardening tests:
  * H7.1a: PSUM aliasing & rebinding rejection (direct, slice, view, unpacking, duplicate alloc, reassignment).
  * H7.1b: Pinned PSUM bank collision rejection even when manifest=None.
  * H7.2: Zero-trip / dynamic `for` loop false-drain rejection vs. static-positive trip & intra-loop alloc+drain.
  * H7.3: `next_zeroed` manifest agreement (zeroed=True requires immediate zeroing; zeroed=False permits explicit memset).
"""
from __future__ import annotations

import copy
import json
from pathlib import Path
import sys
import tempfile
from typing import Any
import unittest
import numpy as np

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
TRN_TEST_DIR = Path(__file__).resolve().parent
if str(TRN_TEST_DIR) not in sys.path:
    sys.path.insert(0, str(TRN_TEST_DIR))

from runtime.backend.neuron_nki import (  # noqa: E402
    NkiValidationError,
    compile_nki_source,
    validate_nki_source,
    verify_nki_lifecycle_manifest,
)
from nki_isa_sim import (  # noqa: E402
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


class TestNkiTranslationValidator(unittest.TestCase):
    # -----------------------------------------------------------------------
    # 1. Positive Tests (Validator + Simulator Execution)
    # -----------------------------------------------------------------------

    def test_positive_pinned_gemm_and_sim(self):
        code, manifest = _pinned_gemm_tile()
        res = verify_nki_lifecycle_manifest(code, json.dumps(manifest), nc_arch="nc_v2")
        self.assertTrue(res["verified"])
        self.assertEqual(res["sbuf_allocs_checked"], 3)
        self.assertEqual(res["psum_allocs_checked"], 1)
        self.assertEqual(res["psum_ops_checked"], 2)
        self.assertEqual(res["engine_ports_checked"], 7)

        with tempfile.TemporaryDirectory() as tmp:
            receipt = compile_nki_source(code, profile="trn1@v0", out_dir=Path(tmp), manifest=manifest)
            self.assertTrue(receipt["validation"]["manifest_verification"]["verified"])

        rng = np.random.default_rng(42)
        a_np = (rng.standard_normal((128, 128)) * 0.25).astype(np.float32)
        b_np = (rng.standard_normal((128, 128)) * 0.25).astype(np.float32)
        sim = NeuronCoreSim(nc_arch="nc_v2")
        with sim.activate():
            fn = _exec_nki_kernel(code, "gemm_tile")
            out = fn(as_hbm_tensor(a_np, BFLOAT16), as_hbm_tensor(b_np, BFLOAT16))
            got = to_numpy_fp32(out)
        ref = round_to_bf16_fp32(a_np).T.astype(np.float64) @ round_to_bf16_fp32(b_np).astype(np.float64)
        self.assertLess(float(np.max(np.abs(got.astype(np.float64) - ref))), 1e-4)

    def test_positive_kloop_transpose_gemm_and_sim(self):
        code, manifest = _kloop_transpose_gemm()
        res = verify_nki_lifecycle_manifest(code, manifest, nc_arch="nc_v2")
        self.assertTrue(res["verified"])
        self.assertEqual(res["psum_ops_checked"], 5)

        rng = np.random.default_rng(7)
        a_np = (rng.standard_normal((128, 256)) * 0.2).astype(np.float32)
        b_np = (rng.standard_normal((256, 128)) * 0.2).astype(np.float32)
        sim = NeuronCoreSim(nc_arch="nc_v2")
        with sim.activate():
            fn = _exec_nki_kernel(code, "kloop_gemm")
            got = to_numpy_fp32(fn(as_hbm_tensor(a_np, BFLOAT16), as_hbm_tensor(b_np, BFLOAT16)))
        ref = round_to_bf16_fp32(a_np).astype(np.float64) @ round_to_bf16_fp32(b_np).astype(np.float64)
        self.assertLess(float(np.max(np.abs(got.astype(np.float64) - ref))), 1e-3)

    def test_positive_unpinned_sbuf_ssa_mode(self):
        code, manifest = _unpinned_sbuf_kernel()
        res = verify_nki_lifecycle_manifest(code, manifest, nc_arch="nc_v2")
        self.assertTrue(res["verified"])
        self.assertTrue(res["sbuf_ssa_unpin"])
        val = validate_nki_source(code, nc_arch="nc_v2", manifest=manifest)
        self.assertTrue(val["manifest_verification"]["verified"])
        self.assertTrue(all(a["address"] is None for a in val["sbuf_allocations"]))
        self.assertTrue(all(a["address"] is None and a["bank_id"] is None for a in val["psum_allocations"]))

        dual_code, dual_manifest = _unpinned_dual_engine_kernel()
        dual_res = verify_nki_lifecycle_manifest(dual_code, dual_manifest, nc_arch="nc_v2")
        self.assertTrue(dual_res["verified"])
        self.assertEqual(dual_res["psum_allocs_checked"], 2)
        self.assertEqual(dual_res["psum_ops_checked"], 4)
        dual_val = validate_nki_source(
            dual_code, nc_arch="nc_v2", allow_unpinned_sbuf=True, manifest=dual_manifest
        )
        self.assertTrue(dual_val["manifest_verification"]["verified"])
        self.assertTrue(all(a["address"] is None for a in dual_val["sbuf_allocations"]))
        self.assertTrue(all(a["address"] is None and a["bank_id"] is None for a in dual_val["psum_allocations"]))

    def test_positive_dual_engine_ve_se_drain_and_sim(self):
        code, manifest = _dual_engine_drain_kernel()
        res = verify_nki_lifecycle_manifest(code, manifest, nc_arch="nc_v2")
        self.assertTrue(res["verified"])
        self.assertEqual(res["psum_ops_checked"], 4)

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
        self.assertLess(float(np.max(np.abs(got.astype(np.float64) - ref))), 1e-4)

    def test_positive_trn2_lnc2_spmd_and_sim(self):
        code, manifest = _trn2_lnc2_kernel()
        res = verify_nki_lifecycle_manifest(code, manifest, nc_arch="nc_v3")
        self.assertTrue(res["verified"])
        self.assertEqual(res["lnc_cores"], 2)

        rng = np.random.default_rng(19)
        a_np = (rng.standard_normal((128, 256)) * 0.25).astype(np.float32)
        b_np = (rng.standard_normal((128, 128)) * 0.25).astype(np.float32)
        sim = NeuronCoreSim(nc_arch="nc_v3", lnc=2)
        with sim.activate():
            fn = _exec_nki_kernel(code, "lnc2_gemm")
            got = to_numpy_fp32(fn(as_hbm_tensor(a_np, BFLOAT16), as_hbm_tensor(b_np, BFLOAT16)))
            self.assertEqual(sim.core_barrier_count, 2)
        ref = round_to_bf16_fp32(a_np).T.astype(np.float64) @ round_to_bf16_fp32(b_np).astype(np.float64)
        self.assertLess(float(np.max(np.abs(got.astype(np.float64) - ref))), 1e-4)

    def test_positive_trn2_fp8_double_row_and_sim(self):
        code, manifest = _trn2_fp8_double_row_kernel()
        res = verify_nki_lifecycle_manifest(code, manifest, nc_arch="nc_v3")
        self.assertTrue(res["verified"])

        rng = np.random.default_rng(23)
        a_np = (rng.standard_normal((256, 128)) * 0.25).astype(np.float32)
        b_np = (rng.standard_normal((256, 128)) * 0.25).astype(np.float32)
        sim = NeuronCoreSim(nc_arch="nc_v3")
        with sim.activate():
            fn = _exec_nki_kernel(code, "fp8_dr_gemm")
            got = to_numpy_fp32(fn(as_hbm_tensor(a_np, FLOAT8_E4M3FN), as_hbm_tensor(b_np, FLOAT8_E4M3FN)))
        ref = round_to_fp8_e4m3fn_fp32(a_np).T.astype(np.float64) @ round_to_fp8_e4m3fn_fp32(b_np).astype(np.float64)
        self.assertLess(float(np.max(np.abs(got.astype(np.float64) - ref))), 1e-3)

    # -----------------------------------------------------------------------
    # 2. Tampered-AST Negative Controls (>= 10 distinct fail-closed checks)
    # -----------------------------------------------------------------------

    def test_neg_extra_sbuf_alloc_rejected(self):
        code, manifest = _pinned_gemm_tile()
        tampered = code.replace(
            "    c_psum = ",
            "    rogue = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 4096))\n    c_psum = ",
        )
        with self.assertRaisesRegex(NkiValidationError, "SBUF allocation count mismatch"):
            verify_nki_lifecycle_manifest(tampered, manifest, nc_arch="nc_v2")

    def test_neg_altered_sbuf_offset_rejected(self):
        code, manifest = _pinned_gemm_tile()
        tampered = code.replace("address=(0, 256)", "address=(0, 2048)")
        with self.assertRaisesRegex(NkiValidationError, "address mismatch"):
            verify_nki_lifecycle_manifest(tampered, manifest, nc_arch="nc_v2")

    def test_neg_dropped_psum_drain_rejected(self):
        code, manifest = _pinned_gemm_tile()
        tampered = code.replace("    nisa.tensor_copy(c_sbuf, c_psum, engine=nisa.engine.vector)\n", "")
        with self.assertRaisesRegex(NkiValidationError, "PSUM operation sequence mismatch"):
            verify_nki_lifecycle_manifest(tampered, manifest, nc_arch="nc_v2")

    def test_neg_wrong_engine_port_rejected(self):
        code, manifest = _dual_engine_drain_kernel()
        tampered = code.replace(
            "nisa.activation(c1_sbuf, op=nl.copy, data=p1, scale=1.0, engine=nisa.engine.scalar)",
            "nisa.tensor_copy(c1_sbuf, p1, engine=nisa.engine.vector)",
        )
        with self.assertRaisesRegex(NkiValidationError, "PSUM operation sequence mismatch"):
            verify_nki_lifecycle_manifest(tampered, manifest, nc_arch="nc_v2")

    def test_neg_unpinned_sbuf_when_manifest_pinned_rejected(self):
        code, manifest = _pinned_gemm_tile()
        tampered = code.replace(", address=(0, 512)", "")
        with self.assertRaisesRegex(NkiValidationError, "address"):
            verify_nki_lifecycle_manifest(tampered, manifest, nc_arch="nc_v2")

    def test_neg_pinned_sbuf_when_manifest_unpinned_rejected(self):
        code, manifest = _unpinned_sbuf_kernel()
        tampered = code.replace(
            "c_sbuf = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf)",
            "c_sbuf = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 512))",
        )
        with self.assertRaisesRegex(NkiValidationError, "sbuf_ssa_unpin=True"):
            verify_nki_lifecycle_manifest(tampered, manifest, nc_arch="nc_v2")

    def test_neg_mismatched_psum_bank_index_rejected(self):
        code, manifest = _pinned_gemm_tile()
        tampered = code.replace("buffer=nl.psum, address=(0, 0)", "buffer=nl.psum, address=(0, 2048)")
        with self.assertRaisesRegex(NkiValidationError, "PSUM allocation mismatch"):
            verify_nki_lifecycle_manifest(tampered, manifest, nc_arch="nc_v2")

    def test_neg_tampered_accumulate_flag_rejected(self):
        code, manifest = _pinned_gemm_tile()
        tampered = code.replace("accumulate=False", "accumulate=True")
        with self.assertRaisesRegex(NkiValidationError, "PSUM operation sequence mismatch"):
            verify_nki_lifecycle_manifest(tampered, manifest, nc_arch="nc_v2")

    def test_neg_tampered_kloop_accumulate_branch_rejected(self):
        code, manifest = _kloop_transpose_gemm()
        tampered = code.replace("accumulate=False", "accumulate=True", 1)
        with self.assertRaisesRegex(NkiValidationError, "PSUM operation sequence mismatch"):
            verify_nki_lifecycle_manifest(tampered, manifest, nc_arch="nc_v2")

    def test_neg_dropped_zero_memset_rejected(self):
        code, manifest = _pinned_gemm_tile()
        tampered = code.replace("    nisa.memset(a_sbuf, value=0.0)\n", "")
        with self.assertRaisesRegex(NkiValidationError, "zeroed mismatch"):
            verify_nki_lifecycle_manifest(tampered, manifest, nc_arch="nc_v2")

    def test_neg_trn2_features_rejected_on_trn1(self):
        lnc_code, lnc_manifest = _trn2_lnc2_kernel()
        lnc_m_v2 = copy.deepcopy(lnc_manifest)
        lnc_m_v2["nc_arch"] = "nc_v2"
        with self.assertRaises(NkiValidationError):
            verify_nki_lifecycle_manifest(lnc_code, lnc_m_v2, nc_arch="nc_v2")

        fp8_code, fp8_manifest = _trn2_fp8_double_row_kernel()
        fp8_m_v2 = copy.deepcopy(fp8_manifest)
        fp8_m_v2["nc_arch"] = "nc_v2"
        with self.assertRaises(NkiValidationError):
            verify_nki_lifecycle_manifest(fp8_code, fp8_m_v2, nc_arch="nc_v2")

    # -----------------------------------------------------------------------
    # 3. Hardened Unpinned PSUM Validation & Sliced nisa.memset Tests
    # -----------------------------------------------------------------------

    def test_neg_allow_unpinned_sbuf_false_conflicts_with_unpinned_manifest(self):
        code, manifest = _unpinned_sbuf_kernel()
        self.assertTrue(manifest["sbuf_ssa_unpin"])

        with self.assertRaisesRegex(NkiValidationError, "sbuf_ssa_unpin=True conflicts with.*allow_unpinned_sbuf=False"):
            validate_nki_source(code, nc_arch="nc_v2", allow_unpinned_sbuf=False, manifest=manifest)

        with self.assertRaisesRegex(NkiValidationError, "sbuf_ssa_unpin=True conflicts with.*allow_unpinned_sbuf=False"):
            compile_nki_source(code, profile="trn1@v0", allow_unpinned_sbuf=False, manifest=manifest)

    def test_neg_mixed_pinned_and_unpinned_psum_rejected(self):
        dual_code, dual_manifest = _unpinned_dual_engine_kernel()

        mixed_code = dual_code.replace(
            "p0 = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum)",
            "p0 = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))",
        )
        with self.assertRaisesRegex(NkiValidationError, "mixed pinned and unpinned nl.psum"):
            validate_nki_source(mixed_code, nc_arch="nc_v2", allow_unpinned_sbuf=True)

        with self.assertRaises(NkiValidationError):
            verify_nki_lifecycle_manifest(mixed_code, dual_manifest, nc_arch="nc_v2")

        all_pinned_psum = mixed_code.replace(
            "p1 = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum)",
            "p1 = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 2048))",
        )
        with self.assertRaisesRegex(NkiValidationError, "sbuf_ssa_unpin=True"):
            verify_nki_lifecycle_manifest(all_pinned_psum, dual_manifest, nc_arch="nc_v2")

    def test_neg_nine_simultaneous_unpinned_psum_allocs_rejected(self):
        code8, manifest8 = _build_n_live_unpinned_psum_kernel(8)
        val8 = validate_nki_source(code8, nc_arch="nc_v2", allow_unpinned_sbuf=True)
        self.assertEqual(len(val8["psum_allocations"]), 8)
        self.assertTrue(verify_nki_lifecycle_manifest(code8, manifest8, nc_arch="nc_v2")["verified"])

        code9, manifest9 = _build_n_live_unpinned_psum_kernel(9)
        with self.assertRaisesRegex(NkiValidationError, "8-bank PSUM capacity"):
            validate_nki_source(code9, nc_arch="nc_v2", allow_unpinned_sbuf=True)

        with self.assertRaisesRegex(NkiValidationError, "8-bank PSUM capacity|PSUM bank conflict"):
            verify_nki_lifecycle_manifest(code9, manifest9, nc_arch="nc_v2")

        manifest9_oob = copy.deepcopy(manifest9)
        manifest9_oob["psum_allocs"][8]["bank"] = 8
        manifest9_oob["psum_allocs"][8]["address"] = [0, 8 * 2048]
        with self.assertRaises(NkiValidationError):
            verify_nki_lifecycle_manifest(code9, manifest9_oob, nc_arch="nc_v2")

    def test_neg_unpinned_psum_op_var_or_bank_mismatch_rejected(self):
        dual_code, dual_manifest = _unpinned_dual_engine_kernel()

        tampered_matmul = dual_code.replace(
            "nisa.nc_matmul(p1, a_sbuf, b1_sbuf, accumulate=False)",
            "nisa.nc_matmul(p0, a_sbuf, b1_sbuf, accumulate=False)",
        )
        with self.assertRaisesRegex(NkiValidationError, "PSUM operation sequence mismatch"):
            verify_nki_lifecycle_manifest(tampered_matmul, dual_manifest, nc_arch="nc_v2")

        tampered_drain = dual_code.replace(
            "nisa.activation(c1_sbuf, op=nl.copy, data=p1, scale=1.0, engine=nisa.engine.scalar)",
            "nisa.activation(c1_sbuf, op=nl.copy, data=p0, scale=1.0, engine=nisa.engine.scalar)",
        )
        with self.assertRaisesRegex(NkiValidationError, "PSUM operation sequence mismatch"):
            verify_nki_lifecycle_manifest(tampered_drain, dual_manifest, nc_arch="nc_v2")

        bad_op_bank = copy.deepcopy(dual_manifest)
        bad_op_bank["psum_ops"][1]["bank"] = 0
        with self.assertRaisesRegex(NkiValidationError, "PSUM operation sequence mismatch"):
            verify_nki_lifecycle_manifest(dual_code, bad_op_bank, nc_arch="nc_v2")

        colliding_manifest = copy.deepcopy(dual_manifest)
        colliding_manifest["psum_allocs"][1]["bank"] = 0
        colliding_manifest["psum_allocs"][1]["address"] = [0, 0]
        colliding_manifest["psum_ops"][1]["bank"] = 0
        colliding_manifest["psum_ops"][3]["bank"] = 0
        with self.assertRaisesRegex(NkiValidationError, "PSUM bank conflict"):
            verify_nki_lifecycle_manifest(dual_code, colliding_manifest, nc_arch="nc_v2")

    def test_sliced_sbuf_memset_validator_and_sim(self):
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
        self.assertTrue(res["verified"])

        x_np = np.full((64, 64), 3.25, dtype=np.float32)
        sim = NeuronCoreSim(nc_arch="nc_v2")
        with sim.activate():
            fn = _exec_nki_kernel(code, "sliced_fill")
            got = to_numpy_fp32(fn(as_hbm_tensor(x_np, FLOAT32)))
            buf3 = nl.ndarray((128, 2, 64), dtype=nl.float32, buffer=nl.sbuf, address=(0, 1024))
            nisa.memset(buf3[0:128, 0, 0:64], value=(3 / 2))
            nisa.memset(buf3[0:128, 1:2, 0:64], value=-4.5)
            got3 = buf3.read_fp32()
        self.assertTrue(np.all(np.isfinite(got)))
        np.testing.assert_array_equal(got[0:64, 0:64], 3.25)
        np.testing.assert_array_equal(got[64:128, 0:64], 0.0)
        np.testing.assert_array_equal(got[:, 64:128], -2.0)
        np.testing.assert_array_equal(got3[:, 0, :], 1.5)
        np.testing.assert_array_equal(got3[:, 1, :], -4.5)

    # -----------------------------------------------------------------------
    # 4. H7 Audit Hardening Tests (H7.1a, H7.1b, H7.2, H7.3)
    # -----------------------------------------------------------------------

    def test_h7_1a_psum_aliasing_rejected(self):
        # Direct alias q = p trying to bypass nisa.memset(..., engine=gpsimd) check.
        direct_alias = """import nki
import nki.language as nl
import nki.isa as nisa

@nki.jit
def bad_alias():
    p = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
    q = p
    nisa.memset(q, value=0.0, engine=nisa.engine.gpsimd)
"""
        with self.assertRaisesRegex(NkiValidationError, "aliasing PSUM variable"):
            validate_nki_source(direct_alias, nc_arch="nc_v2")

        # Subscript alias q = p[0:128, 0:128] trying to bypass tensor_scalar vector-engine rule.
        slice_alias = """import nki
import nki.language as nl
import nki.isa as nisa

@nki.jit
def bad_slice_alias():
    c = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 0))
    p = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
    q = p[0:128, 0:128]
    nisa.tensor_scalar(c, q, op0=nl.multiply, operand0=1.0, engine=nisa.engine.scalar)
"""
        with self.assertRaisesRegex(NkiValidationError, "aliasing PSUM variable"):
            validate_nki_source(slice_alias, nc_arch="nc_v2")

        # View/reshape alias q = p.reshape((128, 128)) and inline list subscript q = [p][0].
        for label, alias_stmt in (
            ("reshape", "q = p.reshape((128, 128))"),
            ("inline_list", "q = [p][0]"),
            ("unpack", "q, r = p, c"),
        ):
            src = f"""import nki
import nki.language as nl
import nki.isa as nisa

@nki.jit
def bad_{label}():
    c = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 0))
    p = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
    {alias_stmt}
    nisa.tensor_copy(c, p, engine=nisa.engine.vector)
"""
            with self.subTest(label=label), self.assertRaisesRegex(NkiValidationError, "aliasing PSUM variable"):
                validate_nki_source(src, nc_arch="nc_v2")

        # Chained assignment p = q = nl.ndarray(..., buffer=nl.psum).
        chained = """import nki
import nki.language as nl

@nki.jit
def bad_chained():
    p = q = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
"""
        with self.assertRaisesRegex(NkiValidationError, "single variable name"):
            validate_nki_source(chained, nc_arch="nc_v2")

        # Legacy TrainiumNkiPrinter container indexing (psum_banks = [p0, p1]; c_psum = psum_banks[i])
        # remains valid for legitimate vector drains, while STILL enforcing gpsimd/scalar engine bans!
        legacy_ok = """import nki
import nki.language as nl
import nki.isa as nisa

@nki.jit
def legacy_banks(a_hbm, b_hbm):
    c_hbm = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.shared_hbm)
    a_s = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 0))
    b_s = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 256))
    c_s = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 512))
    p0 = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
    p1 = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 2048))
    psum_banks = [p0, p1]
    c_psum = psum_banks[0]
    nisa.dma_copy(a_s, a_hbm)
    nisa.dma_copy(b_s, b_hbm)
    nisa.nc_matmul(c_psum, a_s, b_s, accumulate=False)
    nisa.tensor_copy(c_s, c_psum, engine=nisa.engine.vector)
    nisa.dma_copy(c_hbm, c_s)
    return c_hbm
"""
        self.assertEqual(validate_nki_source(legacy_ok, nc_arch="nc_v2")["psum_banks_used"], [0, 1])

        legacy_bad_engine = legacy_ok.replace(
            "nisa.tensor_copy(c_s, c_psum, engine=nisa.engine.vector)",
            "nisa.tensor_scalar(c_s, c_psum, op0=nl.multiply, operand0=1.0, engine=nisa.engine.scalar)",
        )
        with self.assertRaisesRegex(NkiValidationError, "requires engine=nisa.engine.vector"):
            validate_nki_source(legacy_bad_engine, nc_arch="nc_v2")

    def test_h7_1a_psum_rebinding_rejected(self):
        # Allocating nl.ndarray(..., buffer=nl.psum) twice with the same variable name (bypass attempt).
        dup_unpinned = """import nki
import nki.language as nl
import nki.isa as nisa

@nki.jit
def bad_dup_psum():
    p = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum)
    p = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum)
"""
        with self.assertRaisesRegex(NkiValidationError, "rebinding PSUM variable"):
            validate_nki_source(dup_unpinned, nc_arch="nc_v2", allow_unpinned_sbuf=True)

        dup_pinned = """import nki
import nki.language as nl

@nki.jit
def bad_dup_pinned():
    p = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
    p = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 2048))
"""
        with self.assertRaisesRegex(NkiValidationError, "rebinding PSUM variable"):
            validate_nki_source(dup_pinned, nc_arch="nc_v2")

        # Reassigning an already-declared PSUM variable name to an SBUF tensor or scalar.
        reassign_after = """import nki
import nki.language as nl

@nki.jit
def bad_reassign():
    s = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 0))
    p = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
    p = s
"""
        with self.assertRaisesRegex(NkiValidationError, "rebinding PSUM variable"):
            validate_nki_source(reassign_after, nc_arch="nc_v2")

        # Binding name first to SBUF, then rebinding to PSUM.
        reassign_before = """import nki
import nki.language as nl

@nki.jit
def bad_reassign_before():
    p = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 0))
    p = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
"""
        with self.assertRaisesRegex(NkiValidationError, "rebinding PSUM variable"):
            validate_nki_source(reassign_before, nc_arch="nc_v2")

        # Loop variable rebinding a declared PSUM variable.
        loop_rebind = """import nki
import nki.language as nl

@nki.jit
def bad_loop_rebind():
    p = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
    for p in range(2):
        pass
"""
        with self.assertRaisesRegex(NkiValidationError, "cannot rebind PSUM variable"):
            validate_nki_source(loop_rebind, nc_arch="nc_v2")

    def test_h7_1b_pinned_psum_bank_collision_without_manifest(self):
        # Negative 1: Two simultaneously live pinned PSUMs at identical address=(0, 0) (manifest=None).
        collide_same_addr = """import nki
import nki.language as nl
import nki.isa as nisa

@nki.jit
def collide_bank0(a_hbm, b_hbm):
    a_s = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 0))
    b_s = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 256))
    c_s = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 512))
    p0 = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
    p1 = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
    nisa.nc_matmul(p0, a_s, b_s, accumulate=False)
    nisa.nc_matmul(p1, a_s, b_s, accumulate=False)
    nisa.tensor_copy(c_s, p0, engine=nisa.engine.vector)
    nisa.tensor_copy(c_s, p1, engine=nisa.engine.vector)
"""
        with self.assertRaisesRegex(NkiValidationError, "PSUM bank conflict on bank 0"):
            validate_nki_source(collide_same_addr, nc_arch="nc_v2")

        # Negative 2: Two simultaneously live pinned PSUMs in the same bank (0, 0) & (0, 512) -> both bank 0.
        collide_subbank = collide_same_addr.replace(
            "p1 = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))",
            "p1 = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 512))",
        )
        with self.assertRaisesRegex(NkiValidationError, "PSUM bank conflict on bank 0"):
            validate_nki_source(collide_subbank, nc_arch="nc_v2")

        # Positive: Sequential reuse of pinned bank 0 AFTER draining p0 passes with manifest=None.
        sequential_reuse = """import nki
import nki.language as nl
import nki.isa as nisa

@nki.jit
def seq_reuse_bank0(a_hbm, b_hbm):
    a_s = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 0))
    b_s = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 256))
    c_s = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 512))
    p0 = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
    nisa.nc_matmul(p0, a_s, b_s, accumulate=False)
    nisa.tensor_copy(c_s, p0, engine=nisa.engine.vector)
    p1 = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
    nisa.nc_matmul(p1, a_s, b_s, accumulate=False)
    nisa.tensor_copy(c_s, p1, engine=nisa.engine.vector)
"""
        val = validate_nki_source(sequential_reuse, nc_arch="nc_v2")
        self.assertEqual(val["psum_banks_used"], [0])

        # Negative 3: Writing back to drained p0 while p1 is currently live on bank 0 is rejected.
        clobber_after_reuse = sequential_reuse.replace(
            "    nisa.tensor_copy(c_s, p1, engine=nisa.engine.vector)",
            "    nisa.nc_matmul(p0, a_s, b_s, accumulate=False)\n    nisa.tensor_copy(c_s, p1, engine=nisa.engine.vector)",
        )
        with self.assertRaisesRegex(NkiValidationError, "PSUM bank conflict on bank 0"):
            validate_nki_source(clobber_after_reuse, nc_arch="nc_v2")

    def test_h7_2_zero_trip_for_loop_false_drain(self):
        # Negative 1: Pre-loop pinned p0 drained only inside a dynamic (potentially 0-trip) loop
        # must remain live after the loop and reject reusing bank 0!
        dyn_loop_drain = """import nki
import nki.language as nl
import nki.isa as nisa

@nki.jit
def dyn_drain(a_hbm, b_hbm, n):
    a_s = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 0))
    b_s = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 256))
    c_s = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 512))
    p0 = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
    nisa.nc_matmul(p0, a_s, b_s, accumulate=False)
    for i in nl.affine_range(n):
        nisa.tensor_copy(c_s, p0, engine=nisa.engine.vector)
    p1 = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
    nisa.nc_matmul(p1, a_s, b_s, accumulate=False)
    nisa.tensor_copy(c_s, p1, engine=nisa.engine.vector)
"""
        with self.assertRaisesRegex(NkiValidationError, "PSUM bank conflict on bank 0"):
            validate_nki_source(dyn_loop_drain, nc_arch="nc_v2")

        # Negative 2: Static zero-trip loop range(0) must NOT drain p0.
        zero_trip_drain = dyn_loop_drain.replace("nl.affine_range(n)", "range(0)")
        with self.assertRaisesRegex(NkiValidationError, "PSUM bank conflict on bank 0"):
            validate_nki_source(zero_trip_drain, nc_arch="nc_v2")

        # Negative 3: Early break inside static-positive loop must NOT guarantee drain.
        break_drain = dyn_loop_drain.replace(
            "    for i in nl.affine_range(n):\n        nisa.tensor_copy(c_s, p0, engine=nisa.engine.vector)",
            "    for i in nl.affine_range(2):\n        if n == 0:\n            break\n        nisa.tensor_copy(c_s, p0, engine=nisa.engine.vector)",
        )
        with self.assertRaisesRegex(NkiValidationError, "PSUM bank conflict on bank 0"):
            validate_nki_source(break_drain, nc_arch="nc_v2")

        # Positive 1: Statically guaranteed positive trip count (nl.affine_range(2) / range(1)) DOES drain p0.
        for loop_hdr in ("nl.affine_range(2)", "range(1)"):
            pos_loop = dyn_loop_drain.replace("nl.affine_range(n)", loop_hdr)
            with self.subTest(loop_hdr=loop_hdr):
                val = validate_nki_source(pos_loop, nc_arch="nc_v2")
                self.assertEqual(val["psum_banks_used"], [0])

        # Negative 4: Unpinned 0-trip loop false-drain bypass (both manifest=None AND with manifest).
        unpinned_lines = [
            "import nki",
            "import nki.language as nl",
            "import nki.isa as nisa",
            "",
            "@nki.jit",
            "def unpinned_dyn_drain(a_hbm, b_hbm, n):",
            "    a_s = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf)",
            "    b_s = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf)",
            "    c_s = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf)",
            "    p0 = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum)",
            "    nisa.nc_matmul(p0, a_s, b_s, accumulate=False)",
            "    for i in range(n):",
            "        nisa.tensor_copy(c_s, p0, engine=nisa.engine.vector)",
        ]
        for i in range(1, 9):
            unpinned_lines.append(f"    p{i} = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum)")
        for i in range(1, 9):
            unpinned_lines.append(f"    nisa.nc_matmul(p{i}, a_s, b_s, accumulate=False)")
        for i in range(1, 9):
            unpinned_lines.append(f"    nisa.tensor_copy(c_s, p{i}, engine=nisa.engine.vector)")
        unpinned_dyn = "\n".join(unpinned_lines) + "\n"
        with self.assertRaisesRegex(NkiValidationError, "8-bank PSUM capacity"):
            validate_nki_source(unpinned_dyn, nc_arch="nc_v2", allow_unpinned_sbuf=True)

        # Also verify manifest path rejects the same dynamic-loop false drain while accepting static range(1)!
        unpinned_manifest: dict[str, Any] = {
            "schema": "kcert.nki-lifecycle-manifest/v1",
            "kernel_name": "unpinned_dyn_drain",
            "nc_arch": "nc_v2",
            "lnc_cores": 1,
            "sbuf_ssa_unpin": True,
            "sbuf_allocs": [
                {"buf_id": 0, "var": "a_s", "shape": [128, 128], "dtype": "bfloat16", "p_start": 0, "p_len": 128, "f_byte_start": 0, "f_byte_len": 256, "zeroed": False},
                {"buf_id": 1, "var": "b_s", "shape": [128, 128], "dtype": "bfloat16", "p_start": 0, "p_len": 128, "f_byte_start": 256, "f_byte_len": 256, "zeroed": False},
                {"buf_id": 2, "var": "c_s", "shape": [128, 128], "dtype": "float32", "p_start": 0, "p_len": 128, "f_byte_start": 512, "f_byte_len": 512, "zeroed": False},
            ],
            "psum_allocs": [
                {"bank": 0, "var": "p0", "p_len": 128, "f_elems": 128, "address": [0, 0]},
                *[{"bank": (i - 1) % 8, "var": f"p{i}", "p_len": 128, "f_elems": 128, "address": [0, ((i - 1) % 8) * 2048]} for i in range(1, 9)],
            ],
            "psum_ops": (
                [
                    {"kind": "matmul", "bank": 0, "psum_var": "p0", "accumulate": False, "double_row": False},
                    {"kind": "drain", "bank": 0, "psum_var": "p0", "dst_var": "c_s", "engine": "vector", "op": "tensor_copy"},
                ]
                + [{"kind": "matmul", "bank": (i - 1) % 8, "psum_var": f"p{i}", "accumulate": False, "double_row": False} for i in range(1, 9)]
                + [{"kind": "drain", "bank": (i - 1) % 8, "psum_var": f"p{i}", "dst_var": "c_s", "engine": "vector", "op": "tensor_copy"} for i in range(1, 9)]
            ),
            "engine_ports": (
                [{"op": "nc_matmul", "engine": "tensor"}, {"op": "tensor_copy", "engine": "vector"}]
                + [{"op": "nc_matmul", "engine": "tensor"} for _ in range(8)]
                + [{"op": "tensor_copy", "engine": "vector"} for _ in range(8)]
            ),
        }
        with self.assertRaisesRegex(NkiValidationError, "8-bank PSUM capacity|PSUM bank conflict"):
            verify_nki_lifecycle_manifest(unpinned_dyn, unpinned_manifest, nc_arch="nc_v2")

        # With static positive trip count range(1), both validator and manifest verifier accept!
        unpinned_static = unpinned_dyn.replace("for i in range(n):", "for i in range(1):")
        self.assertTrue(verify_nki_lifecycle_manifest(unpinned_static, unpinned_manifest, nc_arch="nc_v2")["verified"])

        # Positive 2: Intra-loop alloc + write + drain inside dynamic loop passes cleanly.
        intra_loop_ok = """import nki
import nki.language as nl
import nki.isa as nisa

@nki.jit
def intra_loop(a_hbm, b_hbm, n):
    a_s = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf)
    b_s = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf)
    c_s = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf)
    for i in nl.affine_range(n):
        p_tmp = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum)
        nisa.nc_matmul(p_tmp, a_s, b_s, accumulate=False)
        nisa.tensor_copy(c_s, p_tmp, engine=nisa.engine.vector)
"""
        self.assertEqual(
            len(validate_nki_source(intra_loop_ok, nc_arch="nc_v2", allow_unpinned_sbuf=True)["psum_allocations"]),
            1,
        )

        # Negative 5: Intra-loop alloc WITHOUT drain leaks across iterations and is rejected.
        intra_loop_leak = intra_loop_ok.replace(
            "        nisa.tensor_copy(c_s, p_tmp, engine=nisa.engine.vector)\n", ""
        )
        with self.assertRaisesRegex(NkiValidationError, "re-allocated while still live"):
            validate_nki_source(intra_loop_leak, nc_arch="nc_v2", allow_unpinned_sbuf=True)

    def test_h7_3_next_zeroed_manifest_agreement(self):
        # Positive: manifest specifies zeroed=False on t, and the very next statement is an explicit
        # nisa.memset(t, value=0.0) that IS accounted for in manifest["engine_ports"].
        code = """import nki
import nki.language as nl
import nki.isa as nisa

@nki.jit
def explicit_memset_after_unzeroed_alloc(x_hbm):
    out_hbm = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.shared_hbm)
    a_sbuf = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 0))
    nisa.memset(a_sbuf, value=0.0)
    t_sbuf = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 512))
    nisa.memset(t_sbuf, value=0.0)
    nisa.dma_copy(a_sbuf, x_hbm)
    nisa.tensor_tensor(t_sbuf, a_sbuf, t_sbuf, op=nl.add)
    nisa.dma_copy(out_hbm, t_sbuf)
    return out_hbm
"""
        manifest = {
            "schema": "kcert.nki-lifecycle-manifest/v1",
            "kernel_name": "explicit_memset_after_unzeroed_alloc",
            "nc_arch": "nc_v2",
            "lnc_cores": 1,
            "sbuf_ssa_unpin": False,
            "sbuf_allocs": [
                {
                    "buf_id": 0, "var": "a_sbuf", "shape": [128, 128], "dtype": "float32",
                    "p_start": 0, "p_len": 128, "f_byte_start": 0, "f_byte_len": 512, "zeroed": True,
                },
                {
                    "buf_id": 1, "var": "t_sbuf", "shape": [128, 128], "dtype": "float32",
                    "p_start": 0, "p_len": 128, "f_byte_start": 512, "f_byte_len": 512, "zeroed": False,
                },
            ],
            "psum_allocs": [],
            "psum_ops": [],
            "engine_ports": [
                {"op": "memset", "engine": "vector"},
                {"op": "memset", "engine": "vector"},
                {"op": "dma_copy", "engine": "dma"},
                {"op": "tensor_tensor", "engine": "vector"},
                {"op": "dma_copy", "engine": "dma"},
            ],
        }
        res = verify_nki_lifecycle_manifest(code, manifest, nc_arch="nc_v2")
        self.assertTrue(res["verified"])

        # Negative 1: If manifest has zeroed=False and does NOT record that memset in engine_ports,
        # engine_ports check MUST still reject the unrecorded memset.
        manifest_no_memset_port = copy.deepcopy(manifest)
        manifest_no_memset_port["engine_ports"] = manifest["engine_ports"][1:]
        with self.assertRaisesRegex(NkiValidationError, "engine port sequence mismatch"):
            verify_nki_lifecycle_manifest(code, manifest_no_memset_port, nc_arch="nc_v2")

        # Negative 2: If manifest has zeroed=True on a_sbuf, dropping or slicing or changing
        # the memset value to non-zero MUST raise zeroed mismatch.
        for bad_memset in (
            "",
            "    nisa.memset(a_sbuf[0:64, 0:64], value=0.0)\n",
            "    nisa.memset(a_sbuf, value=1.0)\n",
        ):
            tampered = code.replace("    nisa.memset(a_sbuf, value=0.0)\n", bad_memset, 1)
            with self.subTest(bad_memset=bad_memset), self.assertRaisesRegex(NkiValidationError, "zeroed mismatch"):
                verify_nki_lifecycle_manifest(tampered, manifest, nc_arch="nc_v2")

    # -----------------------------------------------------------------------
    # 5. Adversarial Audit Regression Tests (H-4.1 .. H-4.5)
    # -----------------------------------------------------------------------

    def test_h4_1_psum_container_direct_subscript_and_manifest_ban(self):
        # Direct container subscript trying to bypass nisa.memset(..., engine=gpsimd) check.
        direct_memset = """import nki
import nki.language as nl
import nki.isa as nisa

@nki.jit
def bad_container_memset():
    p0 = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
    banks = [p0]
    nisa.memset(banks[0], value=0.0, engine=nisa.engine.gpsimd)
"""
        with self.assertRaisesRegex(NkiValidationError, "cannot use nisa.engine.gpsimd"):
            validate_nki_source(direct_memset, nc_arch="nc_v2")

        # Direct container subscript trying to bypass nisa.tensor_scalar(..., engine=scalar) check.
        direct_scalar = """import nki
import nki.language as nl
import nki.isa as nisa

@nki.jit
def bad_container_scalar():
    c = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 0))
    p0 = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
    banks = [p0]
    nisa.tensor_scalar(c, banks[0], op0=nl.multiply, operand0=1.0, engine=nisa.engine.scalar)
"""
        with self.assertRaisesRegex(NkiValidationError, "requires engine=nisa.engine.vector"):
            validate_nki_source(direct_scalar, nc_arch="nc_v2")

        # Inline list literal subscript [p0][0] also rejected by engine check.
        inline_memset = """import nki
import nki.language as nl
import nki.isa as nisa

@nki.jit
def bad_inline_memset():
    p0 = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
    nisa.memset([p0][0], value=0.0, engine=nisa.engine.gpsimd)
"""
        with self.assertRaisesRegex(NkiValidationError, "cannot use nisa.engine.gpsimd"):
            validate_nki_source(inline_memset, nc_arch="nc_v2")

        # PSUM containers are completely forbidden when verifying a manifest.
        code, manifest = _pinned_gemm_tile()
        with_container = code.replace(
            "    nisa.nc_matmul(c_psum, a_sbuf, b_sbuf, accumulate=False)",
            "    banks = [c_psum]\n    nisa.nc_matmul(c_psum, a_sbuf, b_sbuf, accumulate=False)",
        )
        with self.assertRaisesRegex(NkiValidationError, "forbidden when verifying a manifest"):
            verify_nki_lifecycle_manifest(with_container, manifest, nc_arch="nc_v2")

    def test_h4_2_nested_psum_containers_and_for_iter_aliasing_rejected(self):
        cases = [
            (
                "nested_list",
                """    grid = [[p0]]
    alias = grid[0][0]
    nisa.memset(alias, value=0.0, engine=nisa.engine.gpsimd)""",
                "aliasing PSUM variable",
            ),
            (
                "dict_container",
                """    d = {"a": p0}
    nisa.memset(d["a"], value=0.0, engine=nisa.engine.gpsimd)""",
                "aliasing PSUM variable",
            ),
            (
                "nested_container_var",
                """    banks = [p0]
    nested = [banks]""",
                "aliasing or nesting PSUM container",
            ),
            (
                "for_over_list_literal",
                """    for alias in [p0]:
        nisa.memset(alias, value=0.0, engine=nisa.engine.gpsimd)""",
                "iterating over PSUM variable or container",
            ),
            (
                "for_over_container",
                """    banks = [p0]
    for alias in banks:
        nisa.tensor_scalar(c, alias, op0=nl.multiply, operand0=1.0, engine=nisa.engine.scalar)""",
                "iterating over PSUM variable or container",
            ),
            (
                "list_comprehension",
                """    xs = [p0 for _ in range(1)]""",
                "aliasing PSUM variable|comprehension referencing PSUM",
            ),
            (
                "realias_derived",
                """    banks = [p0]
    alias = banks[0]
    alias2 = alias""",
                "re-aliasing PSUM reference",
            ),
        ]
        for label, snippet, pat in cases:
            src = f"""import nki
import nki.language as nl
import nki.isa as nisa

@nki.jit
def bad_{label}():
    c = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 0))
    p0 = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
{snippet}
"""
            with self.subTest(label=label), self.assertRaisesRegex(NkiValidationError, pat):
                validate_nki_source(src, nc_arch="nc_v2")

    def test_h4_3_psum_container_alias_bank_collision_without_manifest(self):
        # Negative 1: Const-indexed container alias colliding with bank 0 after p0 drained.
        const_alias_collide = """import nki
import nki.language as nl
import nki.isa as nisa

@nki.jit
def collide_via_alias(a_hbm, b_hbm):
    a_s = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 0))
    b_s = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 256))
    c_s = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 512))
    p0 = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
    banks = [p0]
    alias = banks[0]
    nisa.nc_matmul(p0, a_s, b_s, accumulate=False)
    nisa.tensor_copy(c_s, p0, engine=nisa.engine.vector)
    p1 = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
    nisa.nc_matmul(alias, a_s, b_s, accumulate=False)
    nisa.tensor_copy(c_s, p1, engine=nisa.engine.vector)
"""
        with self.assertRaisesRegex(NkiValidationError, "PSUM bank conflict on bank 0"):
            validate_nki_source(const_alias_collide, nc_arch="nc_v2")

        # Negative 2: Dynamic-indexed container alias touching bank 0 while p2 is live on bank 0.
        dyn_alias_collide = """import nki
import nki.language as nl
import nki.isa as nisa

@nki.jit
def collide_via_dyn_alias(a_hbm, b_hbm, idx):
    a_s = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 0))
    b_s = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 256))
    c_s = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 512))
    p0 = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
    p1 = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 2048))
    banks = [p0, p1]
    nisa.nc_matmul(p0, a_s, b_s, accumulate=False)
    nisa.tensor_copy(c_s, p0, engine=nisa.engine.vector)
    nisa.nc_matmul(p1, a_s, b_s, accumulate=False)
    nisa.tensor_copy(c_s, p1, engine=nisa.engine.vector)
    p2 = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
    alias = banks[idx]
    nisa.nc_matmul(alias, a_s, b_s, accumulate=False)
    nisa.tensor_copy(c_s, p2, engine=nisa.engine.vector)
"""
        with self.assertRaisesRegex(NkiValidationError, "PSUM bank conflict on bank 0"):
            validate_nki_source(dyn_alias_collide, nc_arch="nc_v2")

        # Negative 3: Direct container subscript banks[0] colliding with bank 0.
        direct_sub_collide = const_alias_collide.replace(
            "    alias = banks[0]\n", ""
        ).replace(
            "nisa.nc_matmul(alias, a_s, b_s, accumulate=False)",
            "nisa.nc_matmul(banks[0], a_s, b_s, accumulate=False)",
        )
        with self.assertRaisesRegex(NkiValidationError, "PSUM bank conflict on bank 0"):
            validate_nki_source(direct_sub_collide, nc_arch="nc_v2")

        # Negative 4: Inline obfuscated [p0][0] expression in nc_matmul rejected.
        inline_obf_collide = const_alias_collide.replace(
            "    banks = [p0]\n    alias = banks[0]\n", ""
        ).replace(
            "nisa.nc_matmul(alias, a_s, b_s, accumulate=False)",
            "nisa.nc_matmul([p0][0], a_s, b_s, accumulate=False)",
        )
        with self.assertRaisesRegex(NkiValidationError, "indirect or obfuscated PSUM expression"):
            validate_nki_source(inline_obf_collide, nc_arch="nc_v2")

        # Positive: Legacy TrainiumNkiPrinter rotating distinct banks passes cleanly.
        legacy_rotate = """import nki
import nki.language as nl
import nki.isa as nisa

@nki.jit
def legacy_rotate_banks(a_hbm, b_hbm):
    a_s = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 0))
    b_s = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 256))
    c_s = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 512))
    p0 = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
    p1 = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 2048))
    psum_banks = [p0, p1]
    for tile_idx in nl.affine_range(4):
        c_psum = psum_banks[tile_idx % 2]
        nisa.nc_matmul(c_psum, a_s, b_s, accumulate=False)
        nisa.tensor_copy(c_s, c_psum, engine=nisa.engine.vector)
"""
        self.assertEqual(validate_nki_source(legacy_rotate, nc_arch="nc_v2")["psum_banks_used"], [0, 1])

    def test_h4_4_try_block_and_nested_def_rejected(self):
        # try/except hiding colliding pinned PSUMs on bank 0.
        try_collide = """import nki
import nki.language as nl
import nki.isa as nisa

@nki.jit
def hidden_try_collide(a_hbm, b_hbm):
    a_s = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 0))
    b_s = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 256))
    try:
        p0 = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
        p1 = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
        nisa.nc_matmul(p0, a_s, b_s, accumulate=False)
        nisa.nc_matmul(p1, a_s, b_s, accumulate=False)
    except Exception:
        pass
"""
        with self.assertRaisesRegex(NkiValidationError, "Try is forbidden"):
            validate_nki_source(try_collide, nc_arch="nc_v2")

        # try/except hiding 9 live unpinned PSUMs.
        alloc9 = "\n".join(
            f"        p{i} = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum)"
            for i in range(9)
        )
        try_9 = f"""import nki
import nki.language as nl

@nki.jit
def hidden_try_9():
    try:
{alloc9}
    finally:
        pass
"""
        with self.assertRaisesRegex(NkiValidationError, "Try is forbidden"):
            validate_nki_source(try_9, nc_arch="nc_v2", allow_unpinned_sbuf=True)

        # Nested def hiding colliding PSUMs.
        nested_def = """import nki
import nki.language as nl

@nki.jit
def hidden_nested_def():
    def inner():
        p0 = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
        p1 = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
        return p0, p1
    return inner()
"""
        with self.assertRaisesRegex(NkiValidationError, "FunctionDef is forbidden"):
            validate_nki_source(nested_def, nc_arch="nc_v2")

        # Nested class and lambda inside @nki.jit are also rejected.
        nested_cls = """import nki

@nki.jit
def hidden_class():
    class Box:
        pass
"""
        with self.assertRaisesRegex(NkiValidationError, "ClassDef is forbidden"):
            validate_nki_source(nested_cls, nc_arch="nc_v2")

        nested_lambda = """import nki

@nki.jit
def hidden_lambda(x):
    f = lambda v: v
    return f(x)
"""
        with self.assertRaisesRegex(NkiValidationError, "Lambda is forbidden"):
            validate_nki_source(nested_lambda, nc_arch="nc_v2")

    def test_h4_5_for_else_with_break_false_drain_rejected(self):
        # Negative 1: break skips for-else drain -> p0 must remain live on bank 0!
        for_else_break = """import nki
import nki.language as nl
import nki.isa as nisa

@nki.jit
def bad_for_else_break(a_hbm, b_hbm, n):
    a_s = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 0))
    b_s = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 256))
    c_s = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 512))
    p0 = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
    nisa.nc_matmul(p0, a_s, b_s, accumulate=False)
    for i in nl.affine_range(2):
        if n == 0:
            break
    else:
        nisa.tensor_copy(c_s, p0, engine=nisa.engine.vector)
    p1 = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
    nisa.nc_matmul(p1, a_s, b_s, accumulate=False)
    nisa.tensor_copy(c_s, p1, engine=nisa.engine.vector)
"""
        with self.assertRaisesRegex(NkiValidationError, "PSUM bank conflict on bank 0"):
            validate_nki_source(for_else_break, nc_arch="nc_v2")

        # Negative 2: Same break + for-else false drain with 9 unpinned PSUMs.
        unpinned_lines = [
            "import nki",
            "import nki.language as nl",
            "import nki.isa as nisa",
            "",
            "@nki.jit",
            "def bad_unpinned_for_else_break(a_hbm, b_hbm, n):",
            "    a_s = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf)",
            "    b_s = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf)",
            "    c_s = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf)",
            "    p0 = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum)",
            "    nisa.nc_matmul(p0, a_s, b_s, accumulate=False)",
            "    for i in nl.affine_range(2):",
            "        if n == 0:",
            "            break",
            "    else:",
            "        nisa.tensor_copy(c_s, p0, engine=nisa.engine.vector)",
        ]
        for i in range(1, 9):
            unpinned_lines.append(f"    p{i} = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum)")
        for i in range(1, 9):
            unpinned_lines.append(f"    nisa.nc_matmul(p{i}, a_s, b_s, accumulate=False)")
        for i in range(1, 9):
            unpinned_lines.append(f"    nisa.tensor_copy(c_s, p{i}, engine=nisa.engine.vector)")
        with self.assertRaisesRegex(NkiValidationError, "8-bank PSUM capacity"):
            validate_nki_source("\n".join(unpinned_lines) + "\n", nc_arch="nc_v2", allow_unpinned_sbuf=True)

        # Negative 3: Intra-loop allocation before break skips both body drain and else drain.
        intra_break = """import nki
import nki.language as nl
import nki.isa as nisa

@nki.jit
def bad_intra_loop_break(a_hbm, b_hbm, n):
    a_s = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 0))
    b_s = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 256))
    c_s = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 512))
    for i in nl.affine_range(2):
        p0 = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
        nisa.nc_matmul(p0, a_s, b_s, accumulate=False)
        if n == 0:
            break
        nisa.tensor_copy(c_s, p0, engine=nisa.engine.vector)
    p1 = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
    nisa.nc_matmul(p1, a_s, b_s, accumulate=False)
    nisa.tensor_copy(c_s, p1, engine=nisa.engine.vector)
"""
        with self.assertRaisesRegex(NkiValidationError, "PSUM bank conflict on bank 0"):
            validate_nki_source(intra_break, nc_arch="nc_v2")

        # Positive: for-else WITHOUT break always runs orelse and drains p0 cleanly.
        for_else_no_break = for_else_break.replace(
            "        if n == 0:\n            break",
            "        pass",
        )
        self.assertEqual(validate_nki_source(for_else_no_break, nc_arch="nc_v2")["psum_banks_used"], [0])


if __name__ == "__main__":
    unittest.main()
