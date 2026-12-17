#!/usr/bin/env python3
"""End-to-end KCert Session(..., target="trn1@v0") and NKI ISA simulator execution tests.

Verifies:
1. Real `Session(mlir_src, contract, target="trn1@v0", allowed_policies=...)` admission,
   Layer-1 rewrites (`prune_dead`, `reorder`), and `lower_subgraph` for all 4 Trainium
   anchor kernels using real MLIR kernels matching each family's exact buffer counts,
   `(m, n, k)` extents, ABI, and operations:
   - `trn.bf16_gemm` (`policy="trn1-bf16-matmul/v1"`)
   - `trn.rmsnorm` (`policy="trn1-rmsnorm-lut/v1"`)
   - `trn.online_softmax` (`policy="trn1-online-softmax-lut/v1"`)
   - `trn.fused_online_sdpa` (`policy="trn1-fused-sdpa/v1"`)
2. AST validation of every KCert-emitted `.nki.py` kernel via
   `runtime.backend.neuron_nki.validate_nki_source(..., nc_arch="nc_v2")`.
3. `Session.build()` receipt metadata (`backend="neuron-nki"`, `artifact_ext=".nki.py"`,
   `nki_source`, `nki_sha256`, `validation`, `emission_assurance.label == "proved"`,
   and `Kcert.Numerics.output.TrnNativeRefinement.*` theorem).
4. Live execution of the EXACT KCert-emitted `.nki.py` source inside
   `test/trainium/nki_isa_sim.py` on both aligned and ragged shapes, compared
   against exact FP64 NumPy references (with `enforce_lut_domains=True` where applicable).
5. Fail-closed negative controls:
   - `a100@v0` and `h100@v0` reject `trn.*` subgraph lowerings;
   - `trn1@v0` rejects CUDA/Hopper passes (`contraction.tf32_wgmma`, `emit_hopper_wgmma`,
     `contraction.tf32_mma_bmm`);
   - lowering a 1D copy loop, mismatched buffer extents, wrong buffer count/ABI, or
     missing numerical policy in `allowed_policies` is REJECTED;
   - zero/invalid dimensions and invalid symbols are REJECTED.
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
from kcert.hopper import emit_hopper_wgmma  # noqa: E402
from runtime.backend.neuron_nki import validate_nki_source  # noqa: E402
import nki_isa_sim as sim  # noqa: E402

EXECUTABLE = ROOT / "outputs/public/source_core"

ALL_TRN_POLICIES = (
    "exact",
    "trn1-bf16-matmul/v1",
    "trn1-rmsnorm-lut/v1",
    "trn1-online-softmax-lut/v1",
    "trn1-fused-sdpa/v1",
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


def _copy_stage_mlir(sym: str = "copy_stage", size: int = 16) -> bytes:
    """Deliberately non-matching 1D copy kernel used for negative-control rejection tests."""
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


def _bf16_gemm_mlir(m: int, n: int, k: int, sym: str = "gemm_stage") -> bytes:
    mk, kn, mn = m * k, k * n, m * n
    return f"""module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @{sym}(%a: memref<{mk}xf32>, %b: memref<{kn}xf32>, %c: memref<{mn}xf32>) kernel {{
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
          memref.store %acc, %c[%ic] : memref<{mn}xf32>
        }}
      }}
      gpu.return
    }}
  }}
}}""".encode("utf-8")


def _rmsnorm_mlir(m: int, n: int, sym: str = "rms_stage") -> bytes:
    mn = m * n
    inv_n = 1.0 / float(n)
    return f"""module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @{sym}(%x: memref<{mn}xf32>, %w: memref<{n}xf32>, %out: memref<{mn}xf32>) kernel {{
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
          memref.store %res, %out[%idx] : memref<{mn}xf32>
        }}
      }}
      gpu.return
    }}
  }}
}}""".encode("utf-8")


def _online_softmax_mlir(m: int, n: int, sym: str = "sm_stage") -> bytes:
    mn = m * n
    return f"""module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @{sym}(%x: memref<{mn}xf32>, %out: memref<{mn}xf32>) kernel {{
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
          memref.store %p, %out[%idx] : memref<{mn}xf32>
        }}
      }}
      gpu.return
    }}
  }}
}}""".encode("utf-8")


def _fused_online_sdpa_mlir(m: int, n: int, d: int, scale: float, sym: str = "sdpa_stage") -> bytes:
    md, nd = m * d, n * d
    return f"""module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @{sym}(%q: memref<{md}xf32>, %k: memref<{nd}xf32>, %v: memref<{nd}xf32>, %out: memref<{md}xf32>) kernel {{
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
          memref.store %norm, %out[%io] : memref<{md}xf32>
        }}
      }}
      gpu.return
    }}
  }}
}}""".encode("utf-8")


def _multistage_gemm_rmsnorm_mlir() -> bytes:
    """Multi-stage pipeline: dead stage + independent GEMM (128x128x128) + RMSNorm (128x256)."""
    return b"""module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(
      %a: memref<16384xf32>, %b: memref<16384xf32>, %c: memref<16384xf32>,
      %x: memref<32768xf32>, %w: memref<256xf32>, %y: memref<32768xf32>) {
    %dead = memref.alloc() : memref<16384xf32>
    func.call @copy_dead(%a, %dead) {kcert.stage = "dead_stage"} : (memref<16384xf32>, memref<16384xf32>) -> ()
    func.call @rms_body(%x, %w, %y) {kcert.stage = "stage_rms"} : (memref<32768xf32>, memref<256xf32>, memref<32768xf32>) -> ()
    func.call @gemm_body(%a, %b, %c) {kcert.stage = "stage_gemm"} : (memref<16384xf32>, memref<16384xf32>, memref<16384xf32>) -> ()
    return
  }
  func.func @copy_dead(%src: memref<16384xf32>, %dst: memref<16384xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %cn = arith.constant 16384 : index
    scf.for %i = %c0 to %cn step %c1 {
      %v = memref.load %src[%i] : memref<16384xf32>
      memref.store %v, %dst[%i] : memref<16384xf32>
    }
    return
  }
  func.func @gemm_body(%a: memref<16384xf32>, %b: memref<16384xf32>, %c: memref<16384xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c128 = arith.constant 128 : index
    %zero = arith.constant 0.0 : f32
    scf.for %i = %c0 to %c128 step %c1 {
      %row = arith.muli %i, %c128 : index
      scf.for %j = %c0 to %c128 step %c1 {
        %acc = scf.for %p = %c0 to %c128 step %c1 iter_args(%s = %zero) -> (f32) {
          %ia = arith.addi %row, %p : index
          %pk = arith.muli %p, %c128 : index
          %ib = arith.addi %pk, %j : index
          %va = memref.load %a[%ia] : memref<16384xf32>
          %vb = memref.load %b[%ib] : memref<16384xf32>
          %pr = arith.mulf %va, %vb : f32
          %nx = arith.addf %s, %pr : f32
          scf.yield %nx : f32
        }
        %ic = arith.addi %row, %j : index
        memref.store %acc, %c[%ic] : memref<16384xf32>
      }
    }
    return
  }
  func.func @rms_body(%x: memref<32768xf32>, %w: memref<256xf32>, %out: memref<32768xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c128 = arith.constant 128 : index
    %c256 = arith.constant 256 : index
    %zero = arith.constant 0.0 : f32
    %one = arith.constant 1.0 : f32
    %inv_n = arith.constant 3.90625e-03 : f32
    %eps = arith.constant 1.0e-06 : f32
    scf.for %i = %c0 to %c128 step %c1 {
      %row = arith.muli %i, %c256 : index
      %ss = scf.for %j = %c0 to %c256 step %c1 iter_args(%s = %zero) -> (f32) {
        %idx = arith.addi %row, %j : index
        %vx = memref.load %x[%idx] : memref<32768xf32>
        %sq = arith.mulf %vx, %vx : f32
        %nx = arith.addf %s, %sq : f32
        scf.yield %nx : f32
      }
      %mean = arith.mulf %ss, %inv_n : f32
      %var = arith.addf %mean, %eps : f32
      %rms = math.sqrt %var : f32
      %inv_rms = arith.divf %one, %rms : f32
      scf.for %j = %c0 to %c256 step %c1 {
        %idx = arith.addi %row, %j : index
        %vx = memref.load %x[%idx] : memref<32768xf32>
        %vw = memref.load %w[%j] : memref<256xf32>
        %sc = arith.mulf %vx, %inv_rms : f32
        %res = arith.mulf %sc, %vw : f32
        memref.store %res, %out[%idx] : memref<32768xf32>
      }
    }
    return
  }
}"""


def _load_nki_kernel_in_sim(code: str, fn_name: str):
    """Execute emitted NKI Beta 2 source against the pure-Python NKI ISA simulator."""
    nki_mod = types.ModuleType("nki")
    nki_mod.jit = sim.nki.jit  # type: ignore[attr-defined]
    nki_lang = types.ModuleType("nki.language")
    for k, v in vars(sim.nl).items():
        setattr(nki_lang, k, v)
    nki_isa = types.ModuleType("nki.isa")
    for k, v in vars(sim.nisa).items():
        setattr(nki_isa, k, v)
    nki_mod.language = nki_lang  # type: ignore[attr-defined]
    nki_mod.isa = nki_isa  # type: ignore[attr-defined]

    saved = {name: sys.modules.get(name) for name in ("nki", "nki.language", "nki.isa")}
    sys.modules["nki"] = nki_mod
    sys.modules["nki.language"] = nki_lang
    sys.modules["nki.isa"] = nki_isa
    ns: dict[str, Any] = {}
    try:
        exec(compile(code, f"<kcert:{fn_name}>", "exec"), ns)
    finally:
        for name, old in saved.items():
            if old is None:
                sys.modules.pop(name, None)
            else:
                sys.modules[name] = old
    return ns[fn_name]


@pytest.mark.parametrize("shape", [(128, 128, 128), (130, 140, 135), (70, 200, 90)])
def test_trn1_session_bf16_gemm_e2e(shape: tuple[int, int, int]) -> None:
    m, n, k = shape
    s = Session(
        _bf16_gemm_mlir(m, n, k, "gemm_stage"),
        _contract_for_roles(["input", "input", "output"]),
        target="trn1@v0",
        device="trn1:0",
        allowed_policies=ALL_TRN_POLICIES,
        executable=EXECUTABLE,
    )
    assert s.target == "trn1@v0"
    s2 = s.lower_subgraph("trn.bf16_gemm", m=m, n=n, k=k, symbol="kcert_bf16_gemm")

    with tempfile.TemporaryDirectory() as tmp:
        receipt = s2.build(Path(tmp))
        assert len(receipt.stages) == 1
        st = receipt.stages[0]
        assert st["backend"] == "neuron-nki"
        assert st["artifact_ext"] == ".nki.py"
        assert st["policy"] == "trn1-bf16-matmul/v1"
        assert st["emission_assurance"]["label"] == "proved"
        assert st["emission_assurance"]["theorem"] == "Kcert.Numerics.output.TrnNativeRefinement.trn1_bf16_gemm_emit_refined"
        assert Path(st["artifact"]).is_file()
        assert st["compile_status"] in ("compile_only_host", "compiled")
        code = st["nki_source"]

    val = validate_nki_source(code, nc_arch="nc_v2")
    assert val["kernel_name"] == "kcert_bf16_gemm"
    assert val["psum_banks_used"] == list(range(8))

    rng = np.random.default_rng(100 + m + n + k)
    a_np = (rng.standard_normal((m, k)) * 0.5).astype(np.float32)
    b_np = (rng.standard_normal((k, n)) * 0.5).astype(np.float32)
    core = sim.NeuronCoreSim(nc_arch="nc_v2")
    with core.activate():
        kernel = _load_nki_kernel_in_sim(code, "kcert_bf16_gemm")
        a_hbm = sim.as_hbm_tensor(a_np, sim.nl.bfloat16)
        b_hbm = sim.as_hbm_tensor(b_np, sim.nl.bfloat16)
        c_hbm = sim.as_hbm_tensor(np.zeros((m, n), dtype=np.float32), sim.nl.float32)
        kernel(a_hbm, b_hbm, c_hbm)
        got = sim.to_numpy_fp32(c_hbm)

    ref = sim.round_to_bf16_fp32(a_np).astype(np.float64) @ sim.round_to_bf16_fp32(b_np).astype(np.float64)
    assert not np.any(np.isnan(got))
    assert float(np.max(np.abs(got.astype(np.float64) - ref))) < 1e-3


@pytest.mark.parametrize("shape", [(128, 256), (70, 200), (130, 530)])
def test_trn1_session_rmsnorm_e2e(shape: tuple[int, int]) -> None:
    m, n = shape
    s = Session(
        _rmsnorm_mlir(m, n, "rms_stage"),
        _contract_for_roles(["input", "input", "output"]),
        target="trn1@v0",
        device="trn1:0",
        allowed_policies=ALL_TRN_POLICIES,
        executable=EXECUTABLE,
    )
    s2 = s.lower_subgraph("trn.rmsnorm", m=m, n=n, eps_num=1, eps_den=1000000, symbol="kcert_rmsnorm")

    with tempfile.TemporaryDirectory() as tmp:
        receipt = s2.build(Path(tmp))
        st = receipt.stages[0]
        assert st["backend"] == "neuron-nki"
        assert st["policy"] == "trn1-rmsnorm-lut/v1"
        assert st["emission_assurance"]["label"] == "proved"
        assert st["emission_assurance"]["theorem"] == "Kcert.Numerics.output.TrnNativeRefinement.trn1_rmsnorm_emit_refined"
        code = st["nki_source"]

    val = validate_nki_source(code, nc_arch="nc_v2")
    assert val["kernel_name"] == "kcert_rmsnorm"

    rng = np.random.default_rng(200 + m + n)
    x_np = rng.standard_normal((m, n)).astype(np.float32)
    w_np = rng.uniform(0.5, 1.5, size=(1, n)).astype(np.float32)
    core = sim.NeuronCoreSim(nc_arch="nc_v2", enforce_lut_domains=True)
    with core.activate():
        kernel = _load_nki_kernel_in_sim(code, "kcert_rmsnorm")
        x_hbm = sim.as_hbm_tensor(x_np, sim.nl.float32)
        w_hbm = sim.as_hbm_tensor(w_np, sim.nl.float32)
        out_hbm = sim.as_hbm_tensor(np.zeros((m, n), dtype=np.float32), sim.nl.float32)
        kernel(x_hbm, w_hbm, out_hbm)
        got = sim.to_numpy_fp32(out_hbm)

    x64 = x_np.astype(np.float64)
    ref = x64 / np.sqrt(np.mean(x64 * x64, axis=1, keepdims=True) + 1e-6) * w_np.astype(np.float64)
    assert not np.any(np.isnan(got))
    assert float(np.max(np.abs(got.astype(np.float64) - ref))) < 1e-5


@pytest.mark.parametrize("shape", [(128, 256), (70, 200), (130, 140)])
def test_trn1_session_online_softmax_e2e(shape: tuple[int, int]) -> None:
    m, n = shape
    s = Session(
        _online_softmax_mlir(m, n, "sm_stage"),
        _contract_for_roles(["input", "output"]),
        target="trn1@v0",
        device="trn1:0",
        allowed_policies=ALL_TRN_POLICIES,
        executable=EXECUTABLE,
    )
    s2 = s.lower_subgraph("trn.online_softmax", m=m, n=n, symbol="kcert_online_softmax")

    with tempfile.TemporaryDirectory() as tmp:
        receipt = s2.build(Path(tmp))
        st = receipt.stages[0]
        assert st["backend"] == "neuron-nki"
        assert st["policy"] == "trn1-online-softmax-lut/v1"
        assert st["emission_assurance"]["label"] == "proved"
        assert st["emission_assurance"]["theorem"] == "Kcert.Numerics.output.TrnNativeRefinement.trn1_online_softmax_emit_refined"
        code = st["nki_source"]

    val = validate_nki_source(code, nc_arch="nc_v2")
    assert val["kernel_name"] == "kcert_online_softmax"

    rng = np.random.default_rng(300 + m + n)
    x_np = (rng.standard_normal((m, n)) * 2.0).astype(np.float32)
    core = sim.NeuronCoreSim(nc_arch="nc_v2")
    with core.activate():
        kernel = _load_nki_kernel_in_sim(code, "kcert_online_softmax")
        x_hbm = sim.as_hbm_tensor(x_np, sim.nl.float32)
        out_hbm = sim.as_hbm_tensor(np.zeros((m, n), dtype=np.float32), sim.nl.float32)
        kernel(x_hbm, out_hbm)
        got = sim.to_numpy_fp32(out_hbm)

    x64 = x_np.astype(np.float64)
    x64 = x64 - np.max(x64, axis=1, keepdims=True)
    ref = np.exp(x64) / np.sum(np.exp(x64), axis=1, keepdims=True)
    assert not np.any(np.isnan(got))
    assert float(np.max(np.abs(got.astype(np.float64) - ref))) < 1e-5


@pytest.mark.parametrize("shape", [(128, 128, 64), (70, 140, 64), (130, 140, 48)])
def test_trn1_session_fused_online_sdpa_e2e(shape: tuple[int, int, int]) -> None:
    m, n, d = shape
    scale_den = 10000
    scale_num = int(round(scale_den / math.sqrt(float(d))))
    scale_f = float(scale_num) / float(scale_den)
    s = Session(
        _fused_online_sdpa_mlir(m, n, d, scale_f, "sdpa_stage"),
        _contract_for_roles(["input", "input", "input", "output"]),
        target="trn1@v0",
        device="trn1:0",
        allowed_policies=ALL_TRN_POLICIES,
        executable=EXECUTABLE,
    )
    s2 = s.lower_subgraph(
        "trn.fused_online_sdpa",
        m=m,
        n=n,
        k=d,
        scale_num=scale_num,
        scale_den=scale_den,
        symbol="kcert_fused_sdpa",
    )

    with tempfile.TemporaryDirectory() as tmp:
        receipt = s2.build(Path(tmp))
        st = receipt.stages[0]
        assert st["backend"] == "neuron-nki"
        assert st["policy"] == "trn1-fused-sdpa/v1"
        assert st["emission_assurance"]["label"] == "proved"
        assert st["emission_assurance"]["theorem"] == "Kcert.Numerics.output.TrnNativeRefinement.trn1_fused_online_sdpa_emit_refined"
        code = st["nki_source"]

    val = validate_nki_source(code, nc_arch="nc_v2")
    assert val["kernel_name"] == "kcert_fused_sdpa"
    assert val["psum_banks_used"] == [0, 1]

    rng = np.random.default_rng(400 + m + n + d)
    q_np = (rng.standard_normal((m, d)) * 0.5).astype(np.float32)
    k_np = (rng.standard_normal((n, d)) * 0.5).astype(np.float32)
    v_np = (rng.standard_normal((n, d)) * 0.5).astype(np.float32)
    core = sim.NeuronCoreSim(nc_arch="nc_v2")
    with core.activate():
        kernel = _load_nki_kernel_in_sim(code, "kcert_fused_sdpa")
        q_hbm = sim.as_hbm_tensor(q_np, sim.nl.bfloat16)
        k_hbm = sim.as_hbm_tensor(k_np, sim.nl.bfloat16)
        v_hbm = sim.as_hbm_tensor(v_np, sim.nl.bfloat16)
        out_hbm = sim.as_hbm_tensor(np.zeros((m, d), dtype=np.float32), sim.nl.float32)
        kernel(q_hbm, k_hbm, v_hbm, out_hbm)
        got = sim.to_numpy_fp32(out_hbm)

    q64 = sim.round_to_bf16_fp32(q_np).astype(np.float64)
    k64 = sim.round_to_bf16_fp32(k_np).astype(np.float64)
    v64 = sim.round_to_bf16_fp32(v_np).astype(np.float64)
    scores = (q64 @ k64.T) * scale_f
    scores -= np.max(scores, axis=1, keepdims=True)
    probs = np.exp(scores) / np.sum(np.exp(scores), axis=1, keepdims=True)
    ref = probs @ v64
    assert not np.any(np.isnan(got))
    assert float(np.max(np.abs(got.astype(np.float64) - ref))) < 5e-3


def test_trn1_multistage_layer1_rewrites_then_lower() -> None:
    """Layer-1 exact graph rewrites (prune_dead + reorder) work cleanly on trn1@v0 before NKI lowering."""
    s = Session(
        _multistage_gemm_rmsnorm_mlir(),
        _contract_for_roles(["input", "input", "output", "input", "input", "output"]),
        target="trn1@v0",
        device="trn1:0",
        allowed_policies=ALL_TRN_POLICIES,
        executable=EXECUTABLE,
    )
    stage_ids = [st.id for st in s.stages()]
    assert stage_ids == ["dead_stage", "stage_rms", "stage_gemm"]

    s_pruned = s.prune_dead(["dead_stage"])
    rem = [st.id for st in s_pruned.stages()]
    assert rem == ["stage_rms", "stage_gemm"]
    s_reordered = s_pruned.reorder("stage_rms", "stage_gemm")
    reord = [st.id for st in s_reordered.stages()]
    assert reord == ["stage_gemm", "stage_rms"]

    s_low1 = s_reordered.lower_subgraph("trn.bf16_gemm", stages=["stage_gemm"], m=128, n=128, k=128, symbol="stage_gemm")
    s_low2 = s_low1.lower_subgraph("trn.rmsnorm", stages=["stage_rms"], m=128, n=256, eps_num=1, eps_den=1000000, symbol="stage_rms")
    with tempfile.TemporaryDirectory() as tmp:
        receipt = s_low2.build(Path(tmp))
        assert len(receipt.stages) == 2
        assert [st["policy"] for st in receipt.stages] == ["trn1-bf16-matmul/v1", "trn1-rmsnorm-lut/v1"]
        assert all(st["backend"] == "neuron-nki" for st in receipt.stages)
        assert all(st["emission_assurance"]["label"] == "proved" for st in receipt.stages)


def test_fail_closed_semantic_abi_extent_and_policy_controls() -> None:
    """Reject dummy 1D copy loops, mismatched buffer extents/counts/ABI, and disallowed numerical policies."""
    # 1. Dummy 1D copy loop rejected by ALL 4 trn.* families (even with matching buffer size for softmax)
    s_copy = Session(
        _copy_stage_mlir("copy_stage", size=128 * 128),
        _contract_for_roles(["input", "output"]),
        target="trn1@v0",
        device="trn1:0",
        allowed_policies=ALL_TRN_POLICIES,
        executable=EXECUTABLE,
    )
    with pytest.raises(Rejected):
        s_copy.lower_subgraph("trn.bf16_gemm", m=128, n=128, k=128)
    with pytest.raises(Rejected):
        s_copy.lower_subgraph("trn.rmsnorm", m=128, n=128, eps_num=1, eps_den=1000000)
    with pytest.raises(Rejected):
        s_copy.lower_subgraph("trn.online_softmax", m=128, n=128)
    with pytest.raises(Rejected):
        s_copy.lower_subgraph("trn.fused_online_sdpa", m=128, n=128, k=64, scale_num=1, scale_den=8)

    # 2. Mismatched buffer extents rejected (GEMM buffers sized for 128x128x128, requested 64x128x128)
    s_gemm = Session(
        _bf16_gemm_mlir(128, 128, 128, "g"),
        _contract_for_roles(["input", "input", "output"]),
        target="trn1@v0",
        device="trn1:0",
        allowed_policies=ALL_TRN_POLICIES,
        executable=EXECUTABLE,
    )
    with pytest.raises(Rejected):
        s_gemm.lower_subgraph("trn.bf16_gemm", m=64, n=128, k=128)
    # Cross-family mismatch: GEMM body rejected by trn.rmsnorm (missing sqrt/rsqrt + wrong extents)
    with pytest.raises(Rejected):
        s_gemm.lower_subgraph("trn.rmsnorm", m=128, n=128, eps_num=1, eps_den=1000000)

    # 3. Missing numerical policy in allowed_policies=("exact",) is REJECTED
    s_exact_only = Session(
        _bf16_gemm_mlir(128, 128, 128, "g"),
        _contract_for_roles(["input", "input", "output"]),
        target="trn1@v0",
        device="trn1:0",
        allowed_policies=("exact",),
        executable=EXECUTABLE,
    )
    with pytest.raises(Rejected) as exc_pol:
        s_exact_only.lower_subgraph("trn.bf16_gemm", m=128, n=128, k=128)
    assert "trn1-bf16-matmul/v1" in str(exc_pol.value)


def test_fail_closed_target_and_dimension_controls() -> None:
    """Fail-closed target isolation and parameter validation."""
    gemm_src = _bf16_gemm_mlir(128, 128, 128, "g")
    gemm_contract = _contract_for_roles(["input", "input", "output"])

    # 1. a100@v0 rejects trn.bf16_gemm
    s_a100 = Session(
        gemm_src, gemm_contract, target="a100@v0", device="cuda:0",
        allowed_policies=ALL_TRN_POLICIES, executable=EXECUTABLE,
    )
    with pytest.raises(Rejected) as exc_a100:
        s_a100.lower_subgraph("trn.bf16_gemm", m=128, n=128, k=128)
    assert "trn1@v0" in str(exc_a100.value)

    # 2. h100@v0 rejects trn.bf16_gemm
    s_h100 = Session(
        gemm_src, gemm_contract, target="h100@v0", device="cuda:0",
        allowed_policies=ALL_TRN_POLICIES, executable=EXECUTABLE,
    )
    with pytest.raises(Rejected) as exc_h100:
        s_h100.lower_subgraph("trn.bf16_gemm", m=128, n=128, k=128)
    assert "trn1@v0" in str(exc_h100.value)

    # 3. trn1@v0 rejects CUDA/Hopper passes
    s_trn = Session(
        gemm_src,
        gemm_contract,
        target="trn1@v0",
        device="trn1:0",
        allowed_policies=ALL_TRN_POLICIES + ("a100-tf32-mma/v1", "tf32-rna/v1"),
        executable=EXECUTABLE,
    )
    with pytest.raises(Rejected):
        s_trn.lower("g", "contraction.tf32_wgmma")
    with pytest.raises(Rejected):
        s_trn.lower("g", "contraction.tf32_mma_bmm")
    with pytest.raises(Rejected):
        emit_hopper_wgmma("fp16-ss", 64, 16, 16, target="trn1@v0", symbol="bad_wgmma", executable=EXECUTABLE)

    # 4. Invalid / zero dimensions and invalid symbols rejected on trn1@v0
    for kwargs in (
        {"m": 0, "n": 128, "k": 128},
        {"m": 128, "n": 0, "k": 128},
        {"m": 128, "n": 128, "k": 0},
        {"m": -1, "n": 128, "k": 128},
        {"m": 128, "n": 128, "k": 128, "symbol": "123_invalid"},
    ):
        with pytest.raises(Rejected):
            s_trn.lower_subgraph("trn.bf16_gemm", **kwargs)

    # SDPA rejects d_head (k) > 128 and zero scale
    s_sdpa = Session(
        _fused_online_sdpa_mlir(128, 128, 64, 0.125, "sd"),
        _contract_for_roles(["input", "input", "input", "output"]),
        target="trn1@v0",
        device="trn1:0",
        allowed_policies=ALL_TRN_POLICIES,
        executable=EXECUTABLE,
    )
    with pytest.raises(Rejected):
        s_sdpa.lower_subgraph("trn.fused_online_sdpa", m=128, n=128, k=256, scale_num=1, scale_den=8)
    with pytest.raises(Rejected):
        s_sdpa.lower_subgraph("trn.fused_online_sdpa", m=128, n=128, k=64, scale_num=0, scale_den=8)

    # RMSNorm rejects zero eps
    s_rms = Session(
        _rmsnorm_mlir(128, 128, "rm"),
        _contract_for_roles(["input", "input", "output"]),
        target="trn1@v0",
        device="trn1:0",
        allowed_policies=ALL_TRN_POLICIES,
        executable=EXECUTABLE,
    )
    with pytest.raises(Rejected):
        s_rms.lower_subgraph("trn.rmsnorm", m=128, n=128, eps_num=0, eps_den=1000000)
