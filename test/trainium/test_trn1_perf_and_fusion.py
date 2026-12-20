#!/usr/bin/env python3
"""End-to-end Track P3 tests for Trainium (trn1@v0):
- 2-stage SBUF ping-pong 2x2 blocked BF16 GEMM (f32 and bf16 output)
- BF16 I/O on RMSNorm and Online Softmax
- 512-wide K/V tile Online SDPA (f32 and bf16 output, trn1_sdpa_512_emit_refined)
- Fused Add + RMSNorm + BF16 Matmul (aligned + ragged, f32 and bf16 output)
- Fused 3D BatchMatmul + Online Softmax (aligned + ragged + multi-tile, f32 and bf16 output)
- Fail-closed negative controls (explicit policy='exact', out_dtype/memref mismatch,
  wrong target a100@v0 / tpu_v5e@v0, bogus MLIR body).
"""
from __future__ import annotations

import math
from pathlib import Path
import sys
import tempfile
import types
from typing import Any
import numpy as np
import pytest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "test" / "trainium"))

from kcert import Session  # noqa: E402
from kcert.diagnostics import Rejected  # noqa: E402
from runtime.backend.neuron_nki import validate_nki_source  # noqa: E402
import nki_isa_sim as sim  # noqa: E402

EXECUTABLE = ROOT / "outputs/public/source_core"

ALL_TRN_PERF_POLICIES = (
    "exact",
    "trn1-bf16-matmul/v1",
    "trn1-rmsnorm-lut/v1",
    "trn1-online-softmax-lut/v1",
    "trn1-fused-sdpa/v1",
    "trn1-add-rmsnorm-matmul/v1",
    "trn1-bmm-softmax/v1",
)


def _contract_for_roles(roles: list[str]) -> dict[str, Any]:
    inputs = [i for i, r in enumerate(roles) if r == "input"]
    outputs = [i for i, r in enumerate(roles) if r == "output"]
    seps = [[i, o] for i in inputs for o in outputs]
    for idx_a in range(len(outputs)):
        for idx_b in range(idx_a + 1, len(outputs)):
            seps.append([outputs[idx_a], outputs[idx_b]])
    return {
        "schema": "kcert.program-contract/v1",
        "buffers": [{"argument": i, "role": r, "alignment": 16} for i, r in enumerate(roles)],
        "scalars": [],
        "separations": seps,
    }


def _store_stmt(val: str, buf: str, idx: str, extent: int, out_dtype: str) -> str:
    if out_dtype == "bf16":
        return (
            f"          %out_bf = arith.truncf {val} : f32 to bf16\n"
            f"          memref.store %out_bf, {buf}[{idx}] : memref<{extent}xbf16>"
        )
    return f"          memref.store {val}, {buf}[{idx}] : memref<{extent}xf32>"


def _bf16_gemm_mlir(m: int, n: int, k: int, out_dtype: str = "f32", sym: str = "gemm_stage") -> bytes:
    mk, kn, mn = m * k, k * n, m * n
    store = _store_stmt("%acc", "%c", "%ic", mn, out_dtype)
    return f"""module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @{sym}(%a: memref<{mk}xf32>, %b: memref<{kn}xf32>, %c: memref<{mn}x{out_dtype}>) kernel {{
      %c0 = arith.constant 0 : index
      %c1 = arith.constant 1 : index
      %cm = arith.constant {m} : index
      %cn = arith.constant {n} : index
      %ck = arith.constant {k} : index
      %zero = arith.constant 0.0 : f32
      scf.for %i = %c0 to %cm step %c1 {{
        %row_a = arith.muli %i, %ck : index
        %row_c = arith.muli %i, %cn : index
        scf.for %j = %c0 to %cn step %c1 {{
          %acc = scf.for %p = %c0 to %ck step %c1 iter_args(%s = %zero) -> (f32) {{
            %ia = arith.addi %row_a, %p : index
            %pk = arith.muli %p, %cn : index
            %ib = arith.addi %pk, %j : index
            %va = memref.load %a[%ia] : memref<{mk}xf32>
            %vb = memref.load %b[%ib] : memref<{kn}xf32>
            %prod = arith.mulf %va, %vb : f32
            %next = arith.addf %s, %prod : f32
            scf.yield %next : f32
          }}
          %ic = arith.addi %row_c, %j : index
{store}
        }}
      }}
      gpu.return
    }}
  }}
}}""".encode("utf-8")


def _rmsnorm_mlir(m: int, n: int, out_dtype: str = "f32", sym: str = "rms_stage") -> bytes:
    mn = m * n
    inv_n = 1.0 / float(n)
    store = _store_stmt("%res", "%out", "%idx", mn, out_dtype)
    return f"""module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @{sym}(%x: memref<{mn}xf32>, %w: memref<{n}xf32>, %out: memref<{mn}x{out_dtype}>) kernel {{
      %c0 = arith.constant 0 : index
      %c1 = arith.constant 1 : index
      %cm = arith.constant {m} : index
      %cn = arith.constant {n} : index
      %zero = arith.constant 0.0 : f32
      %one = arith.constant 1.0 : f32
      %inv_n = arith.constant {inv_n:.12e} : f32
      %eps = arith.constant 1.0e-06 : f32
      scf.for %i = %c0 to %cm step %c1 {{
        %row = arith.muli %i, %cn : index
        %ss = scf.for %j = %c0 to %cn step %c1 iter_args(%s = %zero) -> (f32) {{
          %idx = arith.addi %row, %j : index
          %vx = memref.load %x[%idx] : memref<{mn}xf32>
          %sq = arith.mulf %vx, %vx : f32
          %next = arith.addf %s, %sq : f32
          scf.yield %next : f32
        }}
        %mean = arith.mulf %ss, %inv_n : f32
        %var = arith.addf %mean, %eps : f32
        %rms = math.sqrt %var : f32
        %inv_rms = arith.divf %one, %rms : f32
        scf.for %j = %c0 to %cn step %c1 {{
          %idx = arith.addi %row, %j : index
          %vx = memref.load %x[%idx] : memref<{mn}xf32>
          %vw = memref.load %w[%j] : memref<{n}xf32>
          %scaled = arith.mulf %vx, %inv_rms : f32
          %res = arith.mulf %scaled, %vw : f32
{store}
        }}
      }}
      gpu.return
    }}
  }}
}}""".encode("utf-8")


def _online_softmax_mlir(m: int, n: int, out_dtype: str = "f32", sym: str = "sm_stage") -> bytes:
    mn = m * n
    store = _store_stmt("%p", "%out", "%idx", mn, out_dtype)
    return f"""module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @{sym}(%x: memref<{mn}xf32>, %out: memref<{mn}x{out_dtype}>) kernel {{
      %c0 = arith.constant 0 : index
      %c1 = arith.constant 1 : index
      %cm = arith.constant {m} : index
      %cn = arith.constant {n} : index
      %zero = arith.constant 0.0 : f32
      scf.for %i = %c0 to %cm step %c1 {{
        %row = arith.muli %i, %cn : index
        %x0 = memref.load %x[%row] : memref<{mn}xf32>
        %rmax = scf.for %j = %c0 to %cn step %c1 iter_args(%cur = %x0) -> (f32) {{
          %idx = arith.addi %row, %j : index
          %v = memref.load %x[%idx] : memref<{mn}xf32>
          %gt = arith.cmpf ogt, %v, %cur : f32
          %nx = arith.select %gt, %v, %cur : f32
          scf.yield %nx : f32
        }}
        %rsum = scf.for %j = %c0 to %cn step %c1 iter_args(%s = %zero) -> (f32) {{
          %idx = arith.addi %row, %j : index
          %v = memref.load %x[%idx] : memref<{mn}xf32>
          %d = arith.subf %v, %rmax : f32
          %e = math.exp %d {{kcert.arithmetic = "fp32-exp-approx/v1"}} : f32
          %ns = arith.addf %s, %e : f32
          scf.yield %ns : f32
        }}
        scf.for %j = %c0 to %cn step %c1 {{
          %idx = arith.addi %row, %j : index
          %v = memref.load %x[%idx] : memref<{mn}xf32>
          %d = arith.subf %v, %rmax : f32
          %e = math.exp %d {{kcert.arithmetic = "fp32-exp-approx/v1"}} : f32
          %p = arith.divf %e, %rsum : f32
{store}
        }}
      }}
      gpu.return
    }}
  }}
}}""".encode("utf-8")


def _fused_online_sdpa_mlir(
    m: int, n: int, d: int, scale: float, out_dtype: str = "f32", sym: str = "sdpa_stage"
) -> bytes:
    md, nd = m * d, n * d
    store = _store_stmt("%norm", "%out", "%io", md, out_dtype)
    return f"""module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @{sym}(%q: memref<{md}xf32>, %k: memref<{nd}xf32>, %v: memref<{nd}xf32>, %out: memref<{md}x{out_dtype}>) kernel {{
      %c0 = arith.constant 0 : index
      %c1 = arith.constant 1 : index
      %cm = arith.constant {m} : index
      %cn = arith.constant {n} : index
      %cd = arith.constant {d} : index
      %zero = arith.constant 0.0 : f32
      %sc = arith.constant {scale:.12e} : f32
      scf.for %i = %c0 to %cm step %c1 {{
        %row_q = arith.muli %i, %cd : index
        %denom = scf.for %j = %c0 to %cn step %c1 iter_args(%lsum = %zero) -> (f32) {{
          %row_k = arith.muli %j, %cd : index
          %dot = scf.for %p = %c0 to %cd step %c1 iter_args(%s = %zero) -> (f32) {{
            %iq = arith.addi %row_q, %p : index
            %ik = arith.addi %row_k, %p : index
            %vq = memref.load %q[%iq] : memref<{md}xf32>
            %vk = memref.load %k[%ik] : memref<{nd}xf32>
            %pr = arith.mulf %vq, %vk : f32
            %nx = arith.addf %s, %pr : f32
            scf.yield %nx : f32
          }}
          %sd = arith.mulf %dot, %sc : f32
          %ew = math.exp %sd {{kcert.arithmetic = "fp32-exp-approx/v1"}} : f32
          %nl = arith.addf %lsum, %ew : f32
          scf.yield %nl : f32
        }}
        scf.for %p = %c0 to %cd step %c1 {{
          %acc = scf.for %j = %c0 to %cn step %c1 iter_args(%ov = %zero) -> (f32) {{
            %row_k = arith.muli %j, %cd : index
            %dot = scf.for %t = %c0 to %cd step %c1 iter_args(%s = %zero) -> (f32) {{
              %iq = arith.addi %row_q, %t : index
              %ik = arith.addi %row_k, %t : index
              %vq = memref.load %q[%iq] : memref<{md}xf32>
              %vk = memref.load %k[%ik] : memref<{nd}xf32>
              %pr = arith.mulf %vq, %vk : f32
              %nx = arith.addf %s, %pr : f32
              scf.yield %nx : f32
            }}
            %sd = arith.mulf %dot, %sc : f32
            %ew = math.exp %sd {{kcert.arithmetic = "fp32-exp-approx/v1"}} : f32
            %iv = arith.addi %row_k, %p : index
            %vv = memref.load %v[%iv] : memref<{nd}xf32>
            %pv = arith.mulf %ew, %vv : f32
            %nov = arith.addf %ov, %pv : f32
            scf.yield %nov : f32
          }}
          %norm = arith.divf %acc, %denom : f32
          %io = arith.addi %row_q, %p : index
{store}
        }}
      }}
      gpu.return
    }}
  }}
}}""".encode("utf-8")


def _add_rmsnorm_gemm_mlir(
    m: int, n: int, k: int, out_dtype: str = "f32", sym: str = "arm_stage"
) -> bytes:
    mk, kn, mn = m * k, k * n, m * n
    inv_k = 1.0 / float(k)
    store = _store_stmt("%acc", "%out", "%io", mn, out_dtype)
    return f"""module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @{sym}(%a: memref<{mk}xf32>, %b: memref<{mk}xf32>, %w_rms: memref<{k}xf32>, %w_mat: memref<{kn}xf32>, %out: memref<{mn}x{out_dtype}>) kernel {{
      %c0 = arith.constant 0 : index
      %c1 = arith.constant 1 : index
      %cm = arith.constant {m} : index
      %cn = arith.constant {n} : index
      %ck = arith.constant {k} : index
      %zero = arith.constant 0.0 : f32
      %one = arith.constant 1.0 : f32
      %inv_k = arith.constant {inv_k:.12e} : f32
      %eps = arith.constant 1.0e-06 : f32
      scf.for %i = %c0 to %cm step %c1 {{
        %row_k = arith.muli %i, %ck : index
        %row_n = arith.muli %i, %cn : index
        %ss = scf.for %p = %c0 to %ck step %c1 iter_args(%s = %zero) -> (f32) {{
          %ik = arith.addi %row_k, %p : index
          %va = memref.load %a[%ik] : memref<{mk}xf32>
          %vb = memref.load %b[%ik] : memref<{mk}xf32>
          %vh = arith.addf %va, %vb : f32
          %sq = arith.mulf %vh, %vh : f32
          %next = arith.addf %s, %sq : f32
          scf.yield %next : f32
        }}
        %mean = arith.mulf %ss, %inv_k : f32
        %var = arith.addf %mean, %eps : f32
        %rms = math.sqrt %var : f32
        %inv_rms = arith.divf %one, %rms : f32
        scf.for %j = %c0 to %cn step %c1 {{
          %acc = scf.for %p = %c0 to %ck step %c1 iter_args(%s = %zero) -> (f32) {{
            %ik = arith.addi %row_k, %p : index
            %va = memref.load %a[%ik] : memref<{mk}xf32>
            %vb = memref.load %b[%ik] : memref<{mk}xf32>
            %vh = arith.addf %va, %vb : f32
            %vg = memref.load %w_rms[%p] : memref<{k}xf32>
            %vn1 = arith.mulf %vh, %inv_rms : f32
            %vn = arith.mulf %vn1, %vg : f32
            %pn = arith.muli %p, %cn : index
            %iw = arith.addi %pn, %j : index
            %vw = memref.load %w_mat[%iw] : memref<{kn}xf32>
            %pr = arith.mulf %vn, %vw : f32
            %nx = arith.addf %s, %pr : f32
            scf.yield %nx : f32
          }}
          %io = arith.addi %row_n, %j : index
{store}
        }}
      }}
      gpu.return
    }}
  }}
}}""".encode("utf-8")


def _bmm_softmax_mlir(
    batch: int, m: int, n: int, k: int, scale: float = 1.0, out_dtype: str = "f32", sym: str = "bmms_stage"
) -> bytes:
    bmk, bkn, bmn = batch * m * k, batch * k * n, batch * m * n
    mk, kn, mn = m * k, k * n, m * n
    store = _store_stmt("%prob", "%out", "%io", bmn, out_dtype)
    return f"""module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @{sym}(%q: memref<{bmk}xf32>, %k_mat: memref<{bkn}xf32>, %out: memref<{bmn}x{out_dtype}>) kernel {{
      %c0 = arith.constant 0 : index
      %c1 = arith.constant 1 : index
      %cb = arith.constant {batch} : index
      %cm = arith.constant {m} : index
      %cn = arith.constant {n} : index
      %ck = arith.constant {k} : index
      %cmk = arith.constant {mk} : index
      %ckn = arith.constant {kn} : index
      %cmn = arith.constant {mn} : index
      %zero = arith.constant 0.0 : f32
      %sc = arith.constant {scale:.12e} : f32
      scf.for %bi = %c0 to %cb step %c1 {{
        %bq = arith.muli %bi, %cmk : index
        %bk = arith.muli %bi, %ckn : index
        %bo = arith.muli %bi, %cmn : index
        scf.for %i = %c0 to %cm step %c1 {{
          %rq = arith.muli %i, %ck : index
          %ro = arith.muli %i, %cn : index
          %q_row = arith.addi %bq, %rq : index
          %o_row = arith.addi %bo, %ro : index
          %denom = scf.for %j = %c0 to %cn step %c1 iter_args(%lsum = %zero) -> (f32) {{
            %dot = scf.for %p = %c0 to %ck step %c1 iter_args(%s = %zero) -> (f32) {{
              %iq = arith.addi %q_row, %p : index
              %pn = arith.muli %p, %cn : index
              %kp = arith.addi %bk, %pn : index
              %ik = arith.addi %kp, %j : index
              %vq = memref.load %q[%iq] : memref<{bmk}xf32>
              %vk = memref.load %k_mat[%ik] : memref<{bkn}xf32>
              %pr = arith.mulf %vq, %vk : f32
              %nx = arith.addf %s, %pr : f32
              scf.yield %nx : f32
            }}
            %sd = arith.mulf %dot, %sc : f32
            %ew = math.exp %sd {{kcert.arithmetic = "fp32-exp-approx/v1"}} : f32
            %nl = arith.addf %lsum, %ew : f32
            scf.yield %nl : f32
          }}
          scf.for %j = %c0 to %cn step %c1 {{
            %dot = scf.for %p = %c0 to %ck step %c1 iter_args(%s = %zero) -> (f32) {{
              %iq = arith.addi %q_row, %p : index
              %pn = arith.muli %p, %cn : index
              %kp = arith.addi %bk, %pn : index
              %ik = arith.addi %kp, %j : index
              %vq = memref.load %q[%iq] : memref<{bmk}xf32>
              %vk = memref.load %k_mat[%ik] : memref<{bkn}xf32>
              %pr = arith.mulf %vq, %vk : f32
              %nx = arith.addf %s, %pr : f32
              scf.yield %nx : f32
            }}
            %sd = arith.mulf %dot, %sc : f32
            %ew = math.exp %sd {{kcert.arithmetic = "fp32-exp-approx/v1"}} : f32
            %prob = arith.divf %ew, %denom : f32
            %io = arith.addi %o_row, %j : index
{store}
          }}
        }}
      }}
      gpu.return
    }}
  }}
}}""".encode("utf-8")


def _copy_stage_mlir(sym: str = "copy_stage", size: int = 16) -> bytes:
    return f"""module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @{sym}(%a: memref<{size}xf32>, %b: memref<{size}xf32>) kernel {{
      %c0 = arith.constant 0 : index
      %c1 = arith.constant 1 : index
      %cn = arith.constant {size} : index
      scf.for %i = %c0 to %cn step %c1 {{
        %v = memref.load %a[%i] : memref<{size}xf32>
        memref.store %v, %b[%i] : memref<{size}xf32>
      }}
      gpu.return
    }}
  }}
}}""".encode("utf-8")


def _exec_nki_kernel(code: str, fn_name: str):
    """Execute Coq-emitted NKI Beta 2 source bound to nki_isa_sim."""
    nki_mod = types.ModuleType("nki")
    nki_mod.jit = sim.nki.jit  # type: ignore[attr-defined]
    nki_lang_mod = types.ModuleType("nki.language")
    for attr in dir(sim.nl):
        if not attr.startswith("_"):
            setattr(nki_lang_mod, attr, getattr(sim.nl, attr))
    nki_isa_mod = types.ModuleType("nki.isa")
    for attr in dir(sim.nisa):
        if not attr.startswith("_"):
            setattr(nki_isa_mod, attr, getattr(sim.nisa, attr))

    saved = {k: sys.modules.get(k) for k in ("nki", "nki.language", "nki.isa")}
    sys.modules["nki"] = nki_mod
    sys.modules["nki.language"] = nki_lang_mod
    sys.modules["nki.isa"] = nki_isa_mod
    ns: dict[str, Any] = {}
    try:
        exec(compile(code, f"<kcert:{fn_name}>", "exec"), ns)
    finally:
        for k, v in saved.items():
            if v is None:
                sys.modules.pop(k, None)
            else:
                sys.modules[k] = v
    return ns[fn_name]


# ---------------------------------------------------------------------------
# 1. 2-Stage Ping-Pong 2x2 Blocked BF16 GEMM (f32 and bf16 output)
# ---------------------------------------------------------------------------


@pytest.mark.parametrize("out_dtype", ["f32", "bf16"])
def test_trn1_bf16_gemm_2x2_pingpong(out_dtype: str) -> None:
    m, n, k = 256, 1024, 256
    s = Session(
        _bf16_gemm_mlir(m, n, k, out_dtype=out_dtype, sym="gemm2x2"),
        _contract_for_roles(["input", "input", "output"]),
        target="trn1@v0",
        device="trn1:0",
        allowed_policies=ALL_TRN_PERF_POLICIES,
        executable=EXECUTABLE,
    )
    s2 = s.lower_subgraph(
        "trn.bf16_gemm", m=m, n=n, k=k, out_dtype=out_dtype, symbol="kcert_gemm_2x2_pp"
    )

    with tempfile.TemporaryDirectory() as tmp:
        receipt = s2.build(Path(tmp))
        st = receipt.stages[0]
        assert st["backend"] == "neuron-nki"
        assert st["emission_assurance"]["label"] == "proved"
        assert st["emission_assurance"]["theorem"] == "Kcert.Numerics.output.TrnNativeRefinement.trn1_bf16_gemm_emit_refined"
        code = st["nki_source"]
        assert "stage = ki % 2" in code
        assert "address=(0, 3072)" in code
        if out_dtype == "bf16":
            assert "dtype=nl.bfloat16, buffer=nl.shared_hbm" in code
        else:
            assert "dtype=nl.float32, buffer=nl.shared_hbm" in code
        val = validate_nki_source(code, nc_arch="nc_v2")
        assert val["kernel_name"] == "kcert_gemm_2x2_pp"

    rng = np.random.default_rng(101)
    a_np = rng.uniform(-1.0, 1.0, size=(m, k)).astype(np.float32)
    b_np = rng.uniform(-1.0, 1.0, size=(k, n)).astype(np.float32)
    kernel = _exec_nki_kernel(code, "kcert_gemm_2x2_pp")

    core = sim.NeuronCoreSim(nc_arch="nc_v2")
    with core.activate():
        out_hbm = kernel(
            sim.as_hbm_tensor(a_np, sim.nl.bfloat16),
            sim.as_hbm_tensor(b_np, sim.nl.bfloat16),
        )
        assert out_hbm.dtype is (sim.nl.bfloat16 if out_dtype == "bf16" else sim.nl.float32)
        got = sim.to_numpy_fp32(out_hbm)

    ref = (
        sim.round_to_bf16_fp32(a_np).astype(np.float64)
        @ sim.round_to_bf16_fp32(b_np).astype(np.float64)
    )
    assert not np.any(np.isnan(got))
    if out_dtype == "bf16":
        # Proved BF16 output rounding bound: <= (257/256)*eps + (1/256)*|ref| (<= 1 BF16 ULP)
        assert np.all(np.abs(got.astype(np.float64) - ref) <= (1.0 / 128.0) * np.abs(ref) + 1e-3)
    else:
        assert float(np.max(np.abs(got.astype(np.float64) - ref))) < 1e-4


# ---------------------------------------------------------------------------
# 2. BF16 I/O on RMSNorm and Online Softmax
# ---------------------------------------------------------------------------


def test_trn1_rmsnorm_bf16_io() -> None:
    m, n = 130, 140
    s = Session(
        _rmsnorm_mlir(m, n, out_dtype="bf16", sym="rms_bf16"),
        _contract_for_roles(["input", "input", "output"]),
        target="trn1@v0",
        device="trn1:0",
        allowed_policies=ALL_TRN_PERF_POLICIES,
        executable=EXECUTABLE,
    )
    s2 = s.lower_subgraph(
        "trn.rmsnorm", m=m, n=n, eps_num=1, eps_den=1000000, out_dtype="bf16", symbol="kcert_rms_bf16"
    )
    with tempfile.TemporaryDirectory() as tmp:
        receipt = s2.build(Path(tmp))
        code = receipt.stages[0]["nki_source"]
        assert "dtype=nl.bfloat16, buffer=nl.shared_hbm" in code
        validate_nki_source(code, nc_arch="nc_v2")

    rng = np.random.default_rng(102)
    x_np = rng.uniform(-2.0, 2.0, size=(m, n)).astype(np.float32)
    w_np = rng.uniform(0.5, 1.5, size=(1, n)).astype(np.float32)
    kernel = _exec_nki_kernel(code, "kcert_rms_bf16")

    core = sim.NeuronCoreSim(nc_arch="nc_v2", enforce_lut_domains=True)
    with core.activate():
        out_hbm = kernel(
            sim.as_hbm_tensor(x_np, sim.nl.float32),
            sim.as_hbm_tensor(w_np, sim.nl.float32),
        )
        assert out_hbm.dtype is sim.nl.bfloat16
        got = sim.to_numpy_fp32(out_hbm)

    x64 = x_np.astype(np.float64)
    ref = x64 / np.sqrt(np.mean(x64 * x64, axis=1, keepdims=True) + 1e-6) * w_np.astype(np.float64)
    assert not np.any(np.isnan(got))
    assert float(np.max(np.abs(got.astype(np.float64) - ref))) < 3e-2


def test_trn1_online_softmax_bf16_io() -> None:
    m, n = 70, 200
    s = Session(
        _online_softmax_mlir(m, n, out_dtype="bf16", sym="sm_bf16"),
        _contract_for_roles(["input", "output"]),
        target="trn1@v0",
        device="trn1:0",
        allowed_policies=ALL_TRN_PERF_POLICIES,
        executable=EXECUTABLE,
    )
    s2 = s.lower_subgraph(
        "trn.online_softmax", m=m, n=n, out_dtype="bf16", symbol="kcert_sm_bf16"
    )
    with tempfile.TemporaryDirectory() as tmp:
        receipt = s2.build(Path(tmp))
        code = receipt.stages[0]["nki_source"]
        assert "dtype=nl.bfloat16, buffer=nl.shared_hbm" in code
        validate_nki_source(code, nc_arch="nc_v2")

    rng = np.random.default_rng(103)
    x_np = rng.uniform(-4.0, 4.0, size=(m, n)).astype(np.float32)
    kernel = _exec_nki_kernel(code, "kcert_sm_bf16")

    core = sim.NeuronCoreSim(nc_arch="nc_v2")
    with core.activate():
        out_hbm = kernel(sim.as_hbm_tensor(x_np, sim.nl.float32))
        assert out_hbm.dtype is sim.nl.bfloat16
        got = sim.to_numpy_fp32(out_hbm)

    x64 = x_np.astype(np.float64)
    ex = np.exp(x64 - np.max(x64, axis=1, keepdims=True))
    ref = ex / np.sum(ex, axis=1, keepdims=True)
    assert not np.any(np.isnan(got))
    assert float(np.max(np.abs(got.astype(np.float64) - ref))) < 1e-2


# ---------------------------------------------------------------------------
# 3. 512-Wide K/V Tile Online SDPA (512x512x128, f32 and bf16 output)
# ---------------------------------------------------------------------------


@pytest.mark.parametrize("out_dtype", ["f32", "bf16"])
def test_trn1_sdpa_512_tile(out_dtype: str) -> None:
    m, n, d = 512, 512, 128
    scale_num, scale_den = 1, 11  # ~1/sqrt(128)
    scale = scale_num / scale_den
    s = Session(
        _fused_online_sdpa_mlir(m, n, d, scale, out_dtype=out_dtype, sym="sdpa512"),
        _contract_for_roles(["input", "input", "input", "output"]),
        target="trn1@v0",
        device="trn1:0",
        allowed_policies=ALL_TRN_PERF_POLICIES,
        executable=EXECUTABLE,
    )
    s2 = s.lower_subgraph(
        "trn.fused_online_sdpa",
        m=m,
        n=n,
        k=d,
        scale_num=scale_num,
        scale_den=scale_den,
        out_dtype=out_dtype,
        symbol="kcert_sdpa_512",
    )
    with tempfile.TemporaryDirectory() as tmp:
        receipt = s2.build(Path(tmp))
        st = receipt.stages[0]
        assert st["emission_assurance"]["theorem"] == "Kcert.Numerics.output.TrnNativeRefinement.trn1_sdpa_512_emit_refined"
        code = st["nki_source"]
        assert "tile_n = 512" in code
        validate_nki_source(code, nc_arch="nc_v2")

    rng = np.random.default_rng(104)
    q_np = rng.uniform(-0.8, 0.8, size=(m, d)).astype(np.float32)
    k_np = rng.uniform(-0.8, 0.8, size=(n, d)).astype(np.float32)
    v_np = rng.uniform(-0.8, 0.8, size=(n, d)).astype(np.float32)
    kernel = _exec_nki_kernel(code, "kcert_sdpa_512")

    core = sim.NeuronCoreSim(nc_arch="nc_v2")
    with core.activate():
        out_hbm = kernel(
            sim.as_hbm_tensor(q_np, sim.nl.bfloat16),
            sim.as_hbm_tensor(k_np, sim.nl.bfloat16),
            sim.as_hbm_tensor(v_np, sim.nl.bfloat16),
        )
        assert out_hbm.dtype is (sim.nl.bfloat16 if out_dtype == "bf16" else sim.nl.float32)
        got = sim.to_numpy_fp32(out_hbm)

    q64 = sim.round_to_bf16_fp32(q_np).astype(np.float64)
    k64 = sim.round_to_bf16_fp32(k_np).astype(np.float64)
    v64 = sim.round_to_bf16_fp32(v_np).astype(np.float64)
    scores = (q64 @ k64.T) * scale
    ex = np.exp(scores - np.max(scores, axis=1, keepdims=True))
    ref = (ex / np.sum(ex, axis=1, keepdims=True)) @ v64
    assert not np.any(np.isnan(got))
    assert float(np.max(np.abs(got.astype(np.float64) - ref))) < (2e-2 if out_dtype == "bf16" else 1e-2)


# ---------------------------------------------------------------------------
# 4. Fused Add + RMSNorm + BF16 Matmul (aligned + ragged, f32 and bf16 output)
# ---------------------------------------------------------------------------


@pytest.mark.parametrize("shape", [(128, 512, 128), (70, 140, 130)])
@pytest.mark.parametrize("out_dtype", ["f32", "bf16"])
def test_trn1_fused_add_rmsnorm_gemm(shape: tuple[int, int, int], out_dtype: str) -> None:
    m, n, k = shape
    s = Session(
        _add_rmsnorm_gemm_mlir(m, n, k, out_dtype=out_dtype, sym="arm_stage"),
        _contract_for_roles(["input", "input", "input", "input", "output"]),
        target="trn1@v0",
        device="trn1:0",
        allowed_policies=ALL_TRN_PERF_POLICIES,
        executable=EXECUTABLE,
    )
    s2 = s.lower_subgraph(
        "trn.add_rmsnorm_gemm",
        m=m,
        n=n,
        k=k,
        eps_num=1,
        eps_den=1000000,
        out_dtype=out_dtype,
        symbol="kcert_add_rms_gemm",
    )
    with tempfile.TemporaryDirectory() as tmp:
        receipt = s2.build(Path(tmp))
        st = receipt.stages[0]
        assert st["backend"] == "neuron-nki"
        assert st["emission_assurance"]["label"] == "proved"
        assert st["emission_assurance"]["theorem"] == "Kcert.Numerics.output.TrnNativeRefinement.trn1_add_rmsnorm_gemm_emit_refined"
        code = st["nki_source"]
        assert "w_stages = [w_stage_0, w_stage_1]" in code
        validate_nki_source(code, nc_arch="nc_v2")

    rng = np.random.default_rng(105 + m)
    a_np = rng.uniform(-1.0, 1.0, size=(m, k)).astype(np.float32)
    b_np = rng.uniform(-1.0, 1.0, size=(m, k)).astype(np.float32)
    w_rms_np = rng.uniform(0.5, 1.5, size=(1, k)).astype(np.float32)
    w_mat_np = rng.uniform(-0.5, 0.5, size=(k, n)).astype(np.float32)
    kernel = _exec_nki_kernel(code, "kcert_add_rms_gemm")

    core = sim.NeuronCoreSim(nc_arch="nc_v2", enforce_lut_domains=True)
    with core.activate():
        out_hbm = kernel(
            sim.as_hbm_tensor(a_np, sim.nl.float32),
            sim.as_hbm_tensor(b_np, sim.nl.float32),
            sim.as_hbm_tensor(w_rms_np, sim.nl.float32),
            sim.as_hbm_tensor(w_mat_np, sim.nl.bfloat16),
        )
        assert out_hbm.dtype is (sim.nl.bfloat16 if out_dtype == "bf16" else sim.nl.float32)
        got = sim.to_numpy_fp32(out_hbm)

    h64 = a_np.astype(np.float64) + b_np.astype(np.float64)
    xnorm64 = h64 / np.sqrt(np.mean(h64 * h64, axis=1, keepdims=True) + 1e-6) * w_rms_np.astype(np.float64)
    ref = (
        sim.round_to_bf16_fp32(xnorm64.astype(np.float32)).astype(np.float64)
        @ sim.round_to_bf16_fp32(w_mat_np).astype(np.float64)
    )
    assert not np.any(np.isnan(got))
    # BF16 cast on xnorm + BF16 matmul + optional BF16 output
    assert float(np.max(np.abs(got.astype(np.float64) - ref))) < (0.15 if out_dtype == "bf16" else 0.05)


# ---------------------------------------------------------------------------
# 5. Fused 3D BatchMatmul + Online Softmax (aligned + ragged + multi-tile)
# ---------------------------------------------------------------------------


@pytest.mark.parametrize("shape", [(2, 128, 512, 64), (2, 70, 200, 64), (2, 70, 600, 64)])
@pytest.mark.parametrize("out_dtype", ["f32", "bf16"])
def test_trn1_fused_bmm_softmax(shape: tuple[int, int, int, int], out_dtype: str) -> None:
    batch, m, n, k = shape
    scale_num, scale_den = 1, 8
    scale = scale_num / scale_den
    s = Session(
        _bmm_softmax_mlir(batch, m, n, k, scale=scale, out_dtype=out_dtype, sym="bmms_stage"),
        _contract_for_roles(["input", "input", "output"]),
        target="trn1@v0",
        device="trn1:0",
        allowed_policies=ALL_TRN_PERF_POLICIES,
        executable=EXECUTABLE,
    )
    s2 = s.lower_subgraph(
        "trn.bmm_softmax",
        batch=batch,
        m=m,
        n=n,
        k=k,
        scale_num=scale_num,
        scale_den=scale_den,
        out_dtype=out_dtype,
        symbol="kcert_bmm_softmax",
    )
    with tempfile.TemporaryDirectory() as tmp:
        receipt = s2.build(Path(tmp))
        st = receipt.stages[0]
        assert st["backend"] == "neuron-nki"
        assert st["emission_assurance"]["label"] == "proved"
        assert st["emission_assurance"]["theorem"] == "Kcert.Numerics.output.TrnNativeRefinement.trn1_bmm_softmax_emit_refined"
        code = st["nki_source"]
        validate_nki_source(code, nc_arch="nc_v2")

    rng = np.random.default_rng(106 + n)
    q_np = rng.uniform(-0.8, 0.8, size=(batch, m, k)).astype(np.float32)
    k_np = rng.uniform(-0.8, 0.8, size=(batch, k, n)).astype(np.float32)
    kernel = _exec_nki_kernel(code, "kcert_bmm_softmax")

    core = sim.NeuronCoreSim(nc_arch="nc_v2")
    with core.activate():
        out_hbm = kernel(
            sim.as_hbm_tensor(q_np, sim.nl.bfloat16),
            sim.as_hbm_tensor(k_np, sim.nl.bfloat16),
        )
        assert out_hbm.dtype is (sim.nl.bfloat16 if out_dtype == "bf16" else sim.nl.float32)
        got = sim.to_numpy_fp32(out_hbm)

    q64 = sim.round_to_bf16_fp32(q_np).astype(np.float64)
    k64 = sim.round_to_bf16_fp32(k_np).astype(np.float64)
    scores = np.matmul(q64, k64) * scale
    ex = np.exp(scores - np.max(scores, axis=-1, keepdims=True))
    ref = ex / np.sum(ex, axis=-1, keepdims=True)
    assert not np.any(np.isnan(got))
    assert float(np.max(np.abs(got.astype(np.float64) - ref))) < (1e-2 if out_dtype == "bf16" else 1e-4)


# ---------------------------------------------------------------------------
# 6. Fail-Closed Negative Controls
# ---------------------------------------------------------------------------


def test_trn1_perf_negative_controls() -> None:
    # (a) Explicit policy="exact" is rejected on trn.bf16_gemm, trn.add_rmsnorm_gemm, trn.bmm_softmax
    s_gemm = Session(
        _bf16_gemm_mlir(128, 128, 128),
        _contract_for_roles(["input", "input", "output"]),
        target="trn1@v0",
        device="trn1:0",
        allowed_policies=ALL_TRN_PERF_POLICIES,
        executable=EXECUTABLE,
    )
    with pytest.raises(Rejected):
        s_gemm.lower_subgraph("trn.bf16_gemm", m=128, n=128, k=128, policy="exact")

    s_arm = Session(
        _add_rmsnorm_gemm_mlir(64, 64, 64),
        _contract_for_roles(["input", "input", "input", "input", "output"]),
        target="trn1@v0",
        device="trn1:0",
        allowed_policies=ALL_TRN_PERF_POLICIES,
        executable=EXECUTABLE,
    )
    with pytest.raises(Rejected):
        s_arm.lower_subgraph("trn.add_rmsnorm_gemm", m=64, n=64, k=64, policy="exact")

    s_bmm = Session(
        _bmm_softmax_mlir(2, 64, 64, 64),
        _contract_for_roles(["input", "input", "output"]),
        target="trn1@v0",
        device="trn1:0",
        allowed_policies=ALL_TRN_PERF_POLICIES,
        executable=EXECUTABLE,
    )
    with pytest.raises(Rejected):
        s_bmm.lower_subgraph("trn.bmm_softmax", batch=2, m=64, n=64, k=64, policy="exact")

    # (b) out_dtype="bf16" with f32 output memref is rejected (and vice versa)
    with pytest.raises(Rejected):
        s_gemm.lower_subgraph("trn.bf16_gemm", m=128, n=128, k=128, out_dtype="bf16")
    with pytest.raises(Rejected):
        s_arm.lower_subgraph("trn.add_rmsnorm_gemm", m=64, n=64, k=64, out_dtype="bf16")
    with pytest.raises(Rejected):
        s_bmm.lower_subgraph("trn.bmm_softmax", batch=2, m=64, n=64, k=64, out_dtype="bf16")

    s_gemm_bf16 = Session(
        _bf16_gemm_mlir(128, 128, 128, out_dtype="bf16"),
        _contract_for_roles(["input", "input", "output"]),
        target="trn1@v0",
        device="trn1:0",
        allowed_policies=ALL_TRN_PERF_POLICIES,
        executable=EXECUTABLE,
    )
    with pytest.raises(Rejected):
        s_gemm_bf16.lower_subgraph("trn.bf16_gemm", m=128, n=128, k=128, out_dtype="f32")

    # (c) Wrong target (a100@v0 and tpu_v5e@v0) rejected for new fused families
    for bad_target, bad_dev in [("a100@v0", "cuda:0"), ("tpu_v5e@v0", "tpu:0")]:
        s_bad_arm = Session(
            _add_rmsnorm_gemm_mlir(64, 64, 64),
            _contract_for_roles(["input", "input", "input", "input", "output"]),
            target=bad_target,
            device=bad_dev,
            allowed_policies=ALL_TRN_PERF_POLICIES,
            executable=EXECUTABLE,
        )
        with pytest.raises(Rejected):
            s_bad_arm.lower_subgraph("trn.add_rmsnorm_gemm", m=64, n=64, k=64)

        s_bad_bmm = Session(
            _bmm_softmax_mlir(2, 64, 64, 64),
            _contract_for_roles(["input", "input", "output"]),
            target=bad_target,
            device=bad_dev,
            allowed_policies=ALL_TRN_PERF_POLICIES,
            executable=EXECUTABLE,
        )
        with pytest.raises(Rejected):
            s_bad_bmm.lower_subgraph("trn.bmm_softmax", batch=2, m=64, n=64, k=64)

    # (d) Bogus MLIR body (1D copy loop) rejected
    s_copy = Session(
        _copy_stage_mlir("copy_stage", size=16),
        _contract_for_roles(["input", "output"]),
        target="trn1@v0",
        device="trn1:0",
        allowed_policies=ALL_TRN_PERF_POLICIES,
        executable=EXECUTABLE,
    )
    with pytest.raises(Rejected):
        s_copy.lower_subgraph("trn.bmm_softmax", batch=1, m=4, n=4, k=4)
    with pytest.raises(Rejected):
        s_copy.lower_subgraph("trn.add_rmsnorm_gemm", m=4, n=4, k=4)


# ---------------------------------------------------------------------------
# 7. trn2@v0 BF16 Output Regression Tests (LNC=2 GEMM and FP8 double_row GEMM)
# ---------------------------------------------------------------------------


def test_trn2_lnc2_and_fp8_bf16_out_regression() -> None:
    trn2_policies = (
        "exact",
        "trn2-lnc2-bf16-matmul/v1",
        "trn2-fp8-double-row/v1",
    )

    # (a) trn.lnc2_bf16_gemm with out_dtype="bf16"
    m, n, k = 256, 256, 128
    s_lnc2 = Session(
        _bf16_gemm_mlir(m, n, k, out_dtype="bf16", sym="lnc2_bf16"),
        _contract_for_roles(["input", "input", "output"]),
        target="trn2@v0",
        device="trn2:0",
        allowed_policies=trn2_policies,
        executable=EXECUTABLE,
    )
    s_lnc2_low = s_lnc2.lower_subgraph(
        "trn.lnc2_bf16_gemm", m=m, n=n, k=k, out_dtype="bf16", symbol="kcert_lnc2_bf16_out"
    )
    with tempfile.TemporaryDirectory() as tmp:
        receipt = s_lnc2_low.build(Path(tmp))
        code = receipt.stages[0]["nki_source"]
        assert "dtype=nl.bfloat16, buffer=nl.shared_hbm" in code
        assert "c_sbuf = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf" in code
        validate_nki_source(code, nc_arch="nc_v3")

    rng = np.random.default_rng(201)
    a_np = rng.uniform(-1.0, 1.0, size=(m, k)).astype(np.float32)
    b_np = rng.uniform(-1.0, 1.0, size=(k, n)).astype(np.float32)
    lnc2_kernel = _exec_nki_kernel(code, "kcert_lnc2_bf16_out")
    core_lnc2 = sim.NeuronCoreSim(nc_arch="nc_v3", lnc=2)
    with core_lnc2.activate():
        out_hbm = lnc2_kernel(
            sim.as_hbm_tensor(a_np, sim.nl.bfloat16),
            sim.as_hbm_tensor(b_np, sim.nl.bfloat16),
        )
        assert out_hbm.dtype is sim.nl.bfloat16
        got = sim.to_numpy_fp32(out_hbm)
    ref = (
        sim.round_to_bf16_fp32(a_np).astype(np.float64)
        @ sim.round_to_bf16_fp32(b_np).astype(np.float64)
    )
    assert not np.any(np.isnan(got))
    assert np.all(np.abs(got.astype(np.float64) - ref) <= (1.0 / 128.0) * np.abs(ref) + 1e-3)

    # (b) trn.fp8_double_row_gemm with out_dtype="bf16"
    m2, n2, k2 = 128, 256, 256
    s_fp8 = Session(
        _bf16_gemm_mlir(m2, n2, k2, out_dtype="bf16", sym="fp8_bf16"),
        _contract_for_roles(["input", "input", "output"]),
        target="trn2@v0",
        device="trn2:0",
        allowed_policies=trn2_policies,
        executable=EXECUTABLE,
    )
    s_fp8_low = s_fp8.lower_subgraph(
        "trn.fp8_double_row_gemm", m=m2, n=n2, k=k2, out_dtype="bf16", symbol="kcert_fp8_bf16_out"
    )
    with tempfile.TemporaryDirectory() as tmp:
        receipt = s_fp8_low.build(Path(tmp))
        code = receipt.stages[0]["nki_source"]
        assert "dtype=nl.bfloat16, buffer=nl.shared_hbm" in code
        assert "c_sbuf = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf" in code
        validate_nki_source(code, nc_arch="nc_v3")

    a2_np = rng.uniform(-1.0, 1.0, size=(m2, k2)).astype(np.float32)
    b2_np = rng.uniform(-1.0, 1.0, size=(k2, n2)).astype(np.float32)
    fp8_kernel = _exec_nki_kernel(code, "kcert_fp8_bf16_out")
    core_fp8 = sim.NeuronCoreSim(nc_arch="nc_v3", lnc=1)
    with core_fp8.activate():
        out_hbm2 = fp8_kernel(
            sim.as_hbm_tensor(a2_np, sim.nl.float8_e4m3fn),
            sim.as_hbm_tensor(b2_np, sim.nl.float8_e4m3fn),
        )
        assert out_hbm2.dtype is sim.nl.bfloat16
        got2 = sim.to_numpy_fp32(out_hbm2)
    ref2 = (
        sim.round_to_fp8_e4m3fn_fp32(a2_np).astype(np.float64)
        @ sim.round_to_fp8_e4m3fn_fp32(b2_np).astype(np.float64)
    )
    assert not np.any(np.isnan(got2))
    assert np.all(np.abs(got2.astype(np.float64) - ref2) <= (1.0 / 128.0) * np.abs(ref2) + 1e-3)

