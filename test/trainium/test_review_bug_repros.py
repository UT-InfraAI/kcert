"""Regression tests reproducing EVERY miscompile & proof-gap bug reported in review.

Covers:
  1. In-place exact-mode `x = x + 1` (x = 5 -> 6, NOT 1): NKI passes `x` as a parameter
     with zero `nl.shared_hbm` shadowing allocation and emits `label == "proved"`.
  2. Accumulating Mamba scan (`zero_init=False`, starting `y = 5` -> `5 + sum(h*c)`,
     NOT `sum(h*c)`), plus UB-free zero-initialized 5-arg Mamba (`zero_init=True`).
  3. Discarded intermediate aliased as fused input (`gemm_up` reading `t_gate` as weight
     in SwiGLU, and `rmsnorm -> t; gemm(t, t)`) rejected fail-closed on Trainium & TPU.
  4. Fused RMSNorm + matmul with FP32 weights (`1 + 2^-8`) rejected fail-closed instead
     of silently truncating weights to BF16.
  5. Unsupported data types (`f16` elementwise, `f8e5m2` on `trn2@v0`, mixed-format Mamba)
     rejected fail-closed instead of silently remapping formats.
  6. Receipt labels: `"exact"` -> `"proved"`, `"bounded"` -> `"backend-proved"`.
  7. RMSNorm `eps = 1e-12` and `eps = 0.0` rejected fail-closed (standalone & fused).
  8. TPU exact-mode 2D row broadcast preserves `-0.0` (`0x80000000`) bit-for-bit via
     `tpu.vpu_unary(..., {op = "copy"})` (zero `+ 0.0` arithmetic).
"""
from __future__ import annotations

import pathlib
import re
import sys
import tempfile

import numpy as np
import pytest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]
for _p in (REPO_ROOT, REPO_ROOT / "test" / "tile", REPO_ROOT / "test" / "trainium", REPO_ROOT / "test" / "tpu"):
    if str(_p) not in sys.path:
        sys.path.insert(0, str(_p))

from kcert import Rejected, Session, TileSchedule, lower_tile
from runtime.backend.mosaic_tpu import validate_mosaic_mlir, verify_mosaic_dma_manifest
from runtime.backend.neuron_nki import validate_nki_source, verify_nki_lifecycle_manifest
import mosaic_sim as msim
import nki_isa_sim as nsim
import scf_workloads as sw
from test_trn1_session import _load_nki_kernel_in_sim

TILE_POLICIES = ("exact", "bounded")


def _mosaic_hbm_args(src: str) -> list[str]:
    m = re.search(r"func\.func\s+@\w+\(([^)]*)\)", src)
    assert m is not None
    return re.findall(r"%([A-Za-z_][A-Za-z0-9_]*)\s*:", m.group(1))


# ---------------------------------------------------------------------------
# Bug 1: In-place exact-mode `x = x + 1` (x = 5 -> 6, NOT 1)
# ---------------------------------------------------------------------------

def _make_inplace_add_one_mlir(m: int = 16, n: int = 16) -> tuple[str, dict]:
    sz = m * n
    mlir = f"""module attributes {{kcert.schema = "kcert.program/v1"}} {{
  func.func @pipeline(%x: memref<{sz}xf32>) {{
    func.call @add1(%x) {{kcert.stage = "add1"}} : (memref<{sz}xf32>) -> ()
    return
  }}
  func.func @add1(%x: memref<{sz}xf32>) {{
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %cm = arith.constant {m} : index
    %cn = arith.constant {n} : index
    %one = arith.constant 1.0 : f32
    scf.for %i = %c0 to %cm step %c1 {{
      %row = arith.muli %i, %cn : index
      scf.for %j = %c0 to %cn step %c1 {{
        %idx = arith.addi %row, %j : index
        %v = memref.load %x[%idx] : memref<{sz}xf32>
        %r = arith.addf %v, %one : f32
        memref.store %r, %x[%idx] : memref<{sz}xf32>
      }}
    }}
    return
  }}
}}
"""
    return mlir, sw.make_program_contract(["state"])


def test_bug1_inplace_exact_add_one_trainium_and_tpu() -> None:
    m, n = 16, 16
    mlir, contract = _make_inplace_add_one_mlir(m, n)

    # Trainium NKI exact mode: MUST pass x as parameter, NOT def k():, and return 6.0!
    s_trn = Session(mlir, contract, target="trn1@v0", device="trn1:0", allowed_policies=("exact",))
    s_trn2 = lower_tile(s_trn, "add1", policy="exact", symbol="kcert_inplace_add1")
    with tempfile.TemporaryDirectory() as td:
        rec = s_trn2.build(pathlib.Path(td))
        st = rec.stages[0]
        assert st["policy"] == "exact"
        assert st["emission_assurance"]["label"] == "proved"
        code = st["nki_source"]
        mf = st["lifecycle_manifest"]
        assert verify_nki_lifecycle_manifest(code, mf, nc_arch="nc_v2")["verified"] is True
        validate_nki_source(code, nc_arch="nc_v2", manifest=mf)
    assert "def kcert_inplace_add1():" not in code, f"Bug 1 regression: dropped in-place param!\n{code}"
    assert "nl.shared_hbm" not in code, f"Bug 1 regression: shadowed in-place param with fresh HBM alloc!\n{code}"

    x_in = np.full((m, n), 5.0, dtype=np.float32)
    core = nsim.NeuronCoreSim(nc_arch="nc_v2")
    with core.activate():
        fn = _load_nki_kernel_in_sim(code, "kcert_inplace_add1")
        got = nsim.to_numpy_fp32(fn(nsim.as_hbm_tensor(x_in.copy(), nsim.nl.float32)))
    np.testing.assert_array_equal(got.view(np.uint32), np.full((m, n), 6.0, dtype=np.float32).view(np.uint32))

    # TPU Mosaic exact mode: MUST also preserve bit-exact 5.0 -> 6.0 and emit label == "proved"
    s_tpu = Session(mlir, contract, target="tpu_v5e@v0", device="tpu_v5e:0", allowed_policies=("exact",))
    s_tpu2 = lower_tile(s_tpu, "add1", policy="exact", symbol="tpu_inplace_add1")
    with tempfile.TemporaryDirectory() as td:
        rec_t = s_tpu2.build(pathlib.Path(td))
        st_t = rec_t.stages[0]
        assert st_t["policy"] == "exact"
        assert st_t["emission_assurance"]["label"] == "proved"
        msrc = st_t["mosaic_source"]
        validate_mosaic_mlir(msrc, tpu_arch="tpu_v5e", manifest=st_t["lifecycle_manifest"])
        verify_mosaic_dma_manifest(msrc, st_t["lifecycle_manifest"], tpu_arch="tpu_v5e")
    arg_nms = _mosaic_hbm_args(msrc)
    assert len(arg_nms) == 1
    outs, _ = msim.execute_mosaic_mlir(msrc, {arg_nms[0]: x_in.copy()}, tpu_arch="tpu_v5e", validate=True)
    np.testing.assert_array_equal(
        outs[arg_nms[0]].view(np.uint32),
        np.full((m, n), 6.0, dtype=np.float32).view(np.uint32),
    )


# ---------------------------------------------------------------------------
# Bug 2: Mamba scan initial y = 5.0 -> 5.0 + sum(h*c) (NOT 0 + sum(h*c))
# ---------------------------------------------------------------------------

def test_bug2_mamba_accumulating_initial_y_and_zero_init() -> None:
    d_dim, seq_len, state_dim = 16, 32, 2
    delta = np.full((d_dim, seq_len), 0.1, dtype=np.float32)
    u = np.full((d_dim, seq_len), 0.5, dtype=np.float32)
    a_state = np.full((d_dim, state_dim), -0.5, dtype=np.float32)
    b_mat = np.full((state_dim, seq_len), 0.4, dtype=np.float32)
    c_mat = np.full((state_dim, seq_len), 0.6, dtype=np.float32)
    y_init = np.full((d_dim, seq_len), 5.0, dtype=np.float32)

    ref_delta = np.zeros((d_dim, seq_len), dtype=np.float64)
    for si in range(state_dim):
        dA = np.exp(delta.astype(np.float64) * a_state[:, si : si + 1].astype(np.float64))
        dBu = delta.astype(np.float64) * b_mat[si : si + 1, :].astype(np.float64) * u.astype(np.float64)
        h = np.zeros((d_dim,), dtype=np.float64)
        for t in range(seq_len):
            h = dA[:, t] * h + dBu[:, t]
            ref_delta[:, t] += h * c_mat[si, t]

    # (a) Accumulating Mamba (zero_init=False): MUST pass y as 6th arg and add to y_init=5.0!
    mlir_acc, contract_acc = sw.make_mamba_scan_program(
        d_dim, seq_len, state_dim, dtype="f32", out_dtype="f32", zero_init=False
    )
    s_acc = Session(mlir_acc, contract_acc, target="trn1@v0", device="trn1:0", allowed_policies=TILE_POLICIES)
    s_acc2 = lower_tile(s_acc, "mamba_scan", symbol="mamba_accum_y5")
    with tempfile.TemporaryDirectory() as td:
        rec = s_acc2.build(pathlib.Path(td))
        st = rec.stages[0]
        assert st["emission_assurance"]["label"] == "backend-proved"
        code_acc = st["nki_source"]
        validate_nki_source(code_acc, nc_arch="nc_v2", manifest=st["lifecycle_manifest"])
    assert "nl.shared_hbm" not in code_acc, f"Accumulating Mamba must not shadow y:\n{code_acc}"

    core = nsim.NeuronCoreSim(nc_arch="nc_v2")
    with core.activate():
        fn = _load_nki_kernel_in_sim(code_acc, "mamba_accum_y5")
        got_acc = nsim.to_numpy_fp32(
            fn(
                nsim.as_hbm_tensor(delta, nsim.nl.float32),
                nsim.as_hbm_tensor(u, nsim.nl.float32),
                nsim.as_hbm_tensor(a_state, nsim.nl.float32),
                nsim.as_hbm_tensor(b_mat, nsim.nl.float32),
                nsim.as_hbm_tensor(c_mat, nsim.nl.float32),
                nsim.as_hbm_tensor(y_init.copy(), nsim.nl.float32),
            )
        )
    ref_acc = y_init.astype(np.float64) + ref_delta
    assert float(np.max(np.abs(got_acc.astype(np.float64) - ref_acc))) < 1e-3
    assert float(np.min(got_acc)) > 5.0

    # (b) Explicitly zero-initialized Mamba (zero_init=True): 5-arg pure output matches ref_delta
    mlir_z, contract_z = sw.make_mamba_scan_program(
        d_dim, seq_len, state_dim, dtype="f32", out_dtype="f32", zero_init=True
    )
    s_z = Session(mlir_z, contract_z, target="trn1@v0", device="trn1:0", allowed_policies=TILE_POLICIES)
    s_z2 = lower_tile(s_z, "mamba_scan", symbol="mamba_zero_init")
    with tempfile.TemporaryDirectory() as td:
        rec_z = s_z2.build(pathlib.Path(td))
        code_z = rec_z.stages[0]["nki_source"]
        validate_nki_source(code_z, nc_arch="nc_v2", manifest=rec_z.stages[0]["lifecycle_manifest"])
    core2 = nsim.NeuronCoreSim(nc_arch="nc_v2")
    with core2.activate():
        fn_z = _load_nki_kernel_in_sim(code_z, "mamba_zero_init")
        got_z = nsim.to_numpy_fp32(
            fn_z(
                nsim.as_hbm_tensor(delta, nsim.nl.float32),
                nsim.as_hbm_tensor(u, nsim.nl.float32),
                nsim.as_hbm_tensor(a_state, nsim.nl.float32),
                nsim.as_hbm_tensor(b_mat, nsim.nl.float32),
                nsim.as_hbm_tensor(c_mat, nsim.nl.float32),
            )
        )
    assert float(np.max(np.abs(got_z.astype(np.float64) - ref_delta))) < 1e-3


# ---------------------------------------------------------------------------
# Bug 3: Discarded intermediate aliased as fused kernel input MUST be rejected
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("target,device", [("trn1@v0", "trn1:0"), ("tpu_v5e@v0", "tpu_v5e:0")])
def test_bug3_rejects_discarded_intermediate_in_fused_inputs(target: str, device: str) -> None:
    # (a) Fused SwiGLU where gemm_up uses gate output %t_gate as its weight!
    m, k, n = 64, 64, 64
    bf_ty = f"memref<{m * n}xbf16>"
    mlir_sw_alias = sw._wrap_pipeline(
        [("%x", bf_ty), ("%w_gate", bf_ty), ("%out", bf_ty)],
        [("%t_gate", bf_ty), ("%t_up", bf_ty)],
        [
            ("gemm_gate", "stage_gemm_gate", [("%x", bf_ty), ("%w_gate", bf_ty), ("%t_gate", bf_ty)]),
            ("gemm_up", "stage_gemm_up", [("%x", bf_ty), ("%t_gate", bf_ty), ("%t_up", bf_ty)]),
            ("silu_mul", "stage_silu_mul", [("%t_gate", bf_ty), ("%t_up", bf_ty), ("%out", bf_ty)]),
        ],
        [
            sw._gemm_stage_fn("stage_gemm_gate", m, n, k, in_dtype="bf16", out_dtype="bf16"),
            sw._gemm_stage_fn("stage_gemm_up", m, n, k, in_dtype="bf16", out_dtype="bf16"),
            sw._silu_mul_stage_fn("stage_silu_mul", m, n, in_dtype="bf16", out_dtype="bf16"),
        ],
    )
    contract_sw = sw.make_program_contract(["input", "input", "output"])
    s_sw = Session(mlir_sw_alias, contract_sw, target=target, device=device, allowed_policies=TILE_POLICIES)
    with pytest.raises(Rejected):
        lower_tile(s_sw, ["gemm_gate", "gemm_up", "silu_mul"], symbol="bad_swiglu_disc_arg")

    # (b) Fused rmsnorm -> %t_norm; gemm(%t_norm, %t_norm) MUST be rejected!
    mlir_rm, contract_rm = sw.make_rmsnorm_matmul_pipeline(
        64, 64, 64, has_residual_add=False, eps=1e-6, in_dtype="bf16", out_dtype="bf16"
    )
    mlir_rm_alias = mlir_rm.replace(
        '(%t_norm, %w_mat, %out) {kcert.stage = "gemm"}',
        '(%t_norm, %t_norm, %out) {kcert.stage = "gemm"}',
    )
    assert mlir_rm_alias != mlir_rm
    s_rm = Session(mlir_rm_alias, contract_rm, target=target, device=device, allowed_policies=TILE_POLICIES)
    with pytest.raises(Rejected):
        lower_tile(s_rm, ["rmsnorm", "gemm"], symbol="bad_rm_disc_arg")


# ---------------------------------------------------------------------------
# Bug 4: Fused RMSNorm+matmul with FP32 weights MUST fail closed (no BF16 truncation)
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("target,device", [("trn1@v0", "trn1:0"), ("tpu_v5e@v0", "tpu_v5e:0")])
def test_bug4_rejects_f32_weights_in_bf16_rmsnorm_matmul_and_gemm(target: str, device: str) -> None:
    # (a) Fused RMSNorm+matmul with weight_dtype="f32" (e.g. 1 + 2^-8) MUST be rejected!
    mlir_rm_f32w, contract_rm_f32w = sw.make_rmsnorm_matmul_pipeline(
        64, 64, 64, has_residual_add=False, eps=1e-6, in_dtype="f32", weight_dtype="f32", out_dtype="f32"
    )
    s_rm = Session(mlir_rm_f32w, contract_rm_f32w, target=target, device=device, allowed_policies=TILE_POLICIES)
    with pytest.raises(Rejected):
        lower_tile(s_rm, ["rmsnorm", "gemm"], symbol="bad_f32_weight_rm_mm")

    # (b) Standalone GEMM with f32 inputs/weights MUST also be rejected fail-closed!
    mlir_gemm_f32, contract_gemm_f32 = sw.make_gemm_program(64, 64, 64, in_dtype="f32", out_dtype="f32")
    s_g = Session(mlir_gemm_f32, contract_gemm_f32, target=target, device=device, allowed_policies=TILE_POLICIES)
    with pytest.raises(Rejected):
        lower_tile(s_g, "gemm", symbol="bad_f32_gemm")


# ---------------------------------------------------------------------------
# Bug 5: Unsupported data types (`f16`, `f8e5m2`, mixed-format Mamba) MUST fail closed
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("target,device", [("trn1@v0", "trn1:0"), ("tpu_v5e@v0", "tpu_v5e:0")])
def test_bug5_rejects_f16_elementwise(target: str, device: str) -> None:
    mlir_f16 = """module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<256xf16>, %y: memref<256xf16>) {
    func.call @add1(%x, %y) {kcert.stage = "add1"} : (memref<256xf16>, memref<256xf16>) -> ()
    return
  }
  func.func @add1(%x: memref<256xf16>, %y: memref<256xf16>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    %one = arith.constant 1.0 : f32
    scf.for %i = %c0 to %c16 step %c1 {
      %row = arith.muli %i, %c16 : index
      scf.for %j = %c0 to %c16 step %c1 {
        %idx = arith.addi %row, %j : index
        %vh = memref.load %x[%idx] : memref<256xf16>
        %vf = arith.extf %vh : f16 to f32
        %rf = arith.addf %vf, %one : f32
        %rh = arith.truncf %rf : f32 to f16
        memref.store %rh, %y[%idx] : memref<256xf16>
      }
    }
    return
  }
}
"""
    if target.startswith("trn"):
        s = Session(mlir_f16, sw.make_program_contract(["input", "output"]), target=target, device=device, allowed_policies=TILE_POLICIES)
        with pytest.raises(Rejected):
            lower_tile(s, "add1", symbol="bad_f16_elemwise")
    else:
        with pytest.raises(Rejected):
            s = Session(mlir_f16, sw.make_program_contract(["input", "output"]), target=target, device=device, allowed_policies=TILE_POLICIES)
            lower_tile(s, "add1", symbol="bad_f16_elemwise")


def test_bug5_rejects_f8e5m2_on_trn2() -> None:
    mlir_e5m2 = """module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%a: memref<4096xf8E5M2>, %b: memref<4096xf8E5M2>, %c: memref<4096xf32>) {
    func.call @gemm(%a, %b, %c) {kcert.stage = "gemm"} : (memref<4096xf8E5M2>, memref<4096xf8E5M2>, memref<4096xf32>) -> ()
    return
  }
  func.func @gemm(%a: memref<4096xf8E5M2>, %b: memref<4096xf8E5M2>, %c: memref<4096xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %z = arith.constant 0.0 : f32
    scf.for %i = %c0 to %c64 step %c1 {
      %row = arith.muli %i, %c64 : index
      scf.for %j = %c0 to %c64 step %c1 {
        %acc = scf.for %k = %c0 to %c64 step %c1 iter_args(%s = %z) -> (f32) {
          %ia = arith.addi %row, %k : index
          %kb = arith.muli %k, %c64 : index
          %ib = arith.addi %kb, %j : index
          %va8 = memref.load %a[%ia] : memref<4096xf8E5M2>
          %vb8 = memref.load %b[%ib] : memref<4096xf8E5M2>
          %va = arith.extf %va8 : f8E5M2 to f32
          %vb = arith.extf %vb8 : f8E5M2 to f32
          %pr = arith.mulf %va, %vb : f32
          %nx = arith.addf %s, %pr : f32
          scf.yield %nx : f32
        }
        %ic = arith.addi %row, %j : index
        memref.store %acc, %c[%ic] : memref<4096xf32>
      }
    }
    return
  }
}
"""
    s = Session(mlir_e5m2, sw.make_program_contract(["input", "input", "output"]), target="trn2@v0", device="trn2:0", allowed_policies=TILE_POLICIES)
    with pytest.raises(Rejected):
        lower_tile(s, "gemm", symbol="bad_f8e5m2_gemm")


def test_bug5_rejects_mixed_format_mamba() -> None:
    mlir_bf, contract_bf = sw.make_mamba_scan_program(16, 32, 4, dtype="bf16", out_dtype="f32", zero_init=False)
    # Change only `%a` from bf16 to f32 (leaving delta/u/b/c as bf16)
    mlir_mixed = mlir_bf.replace("%a: memref<64xbf16>", "%a: memref<64xf32>")
    mlir_mixed = mlir_mixed.replace(
        "(memref<512xbf16>, memref<512xbf16>, memref<64xbf16>, memref<128xbf16>, memref<128xbf16>, memref<512xf32>)",
        "(memref<512xbf16>, memref<512xbf16>, memref<64xf32>, memref<128xbf16>, memref<128xbf16>, memref<512xf32>)",
    )
    mlir_mixed = mlir_mixed.replace(
        "        %va_raw = memref.load %a[%idx_a] : memref<64xbf16>\n        %va = arith.extf %va_raw : bf16 to f32",
        "        %va = memref.load %a[%idx_a] : memref<64xf32>",
    )
    assert mlir_mixed != mlir_bf
    s = Session(mlir_mixed, contract_bf, target="trn1@v0", device="trn1:0", allowed_policies=TILE_POLICIES)
    with pytest.raises(Rejected):
        lower_tile(s, "mamba_scan", symbol="bad_mixed_mamba")


# ---------------------------------------------------------------------------
# Proof-gap fix: TPU exact-mode 2D row broadcast preserves `-0.0` bit-for-bit
# ---------------------------------------------------------------------------

def test_tpu_exact_row_broadcast_preserves_neg_zero_without_add_zero() -> None:
    m, n = 16, 16
    mlir = f"""module attributes {{kcert.schema = "kcert.program/v1"}} {{
  func.func @pipeline(%row: memref<{n}xf32>, %out: memref<{m * n}xf32>) {{
    func.call @bcast(%row, %out) {{kcert.stage = "bcast"}} : (memref<{n}xf32>, memref<{m * n}xf32>) -> ()
    return
  }}
  func.func @bcast(%row: memref<{n}xf32>, %out: memref<{m * n}xf32>) {{
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %cm = arith.constant {m} : index
    %cn = arith.constant {n} : index
    scf.for %i = %c0 to %cm step %c1 {{
      %r0 = arith.muli %i, %cn : index
      scf.for %j = %c0 to %cn step %c1 {{
        %v = memref.load %row[%j] : memref<{n}xf32>
        %idx = arith.addi %r0, %j : index
        memref.store %v, %out[%idx] : memref<{m * n}xf32>
      }}
    }}
    return
  }}
}}
"""
    s = Session(mlir, sw.make_program_contract(["input", "output"]), target="tpu_v5e@v0", device="tpu_v5e:0", allowed_policies=("exact",))
    s2 = lower_tile(s, "bcast", policy="exact", symbol="tpu_exact_bcast_neg0")
    with tempfile.TemporaryDirectory() as td:
        rec = s2.build(pathlib.Path(td))
        st = rec.stages[0]
        assert st["policy"] == "exact"
        assert st["emission_assurance"]["label"] == "proved"
        msrc = st["mosaic_source"]
        validate_mosaic_mlir(msrc, tpu_arch="tpu_v5e", manifest=st["lifecycle_manifest"])
        verify_mosaic_dma_manifest(msrc, st["lifecycle_manifest"], tpu_arch="tpu_v5e")
    assert 'op = "copy"' in msrc
    assert 'op = "add"' not in msrc

    arg_nms = _mosaic_hbm_args(msrc)
    row_in = np.array([-0.0 if j % 2 == 0 else float(j) for j in range(n)], dtype=np.float32).reshape(1, n)
    out_init = np.zeros((m, n), dtype=np.float32)
    outs, _ = msim.execute_mosaic_mlir(
        msrc, {arg_nms[0]: row_in, arg_nms[1]: out_init}, tpu_arch="tpu_v5e", validate=True
    )
    expected = np.broadcast_to(row_in, (m, n)).copy()
    np.testing.assert_array_equal(outs[arg_nms[1]].view(np.uint32), expected.view(np.uint32))


# ---------------------------------------------------------------------------
# Adversarial Blocking #1 & #2 + Item 7 regressions
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("target,device", [("trn1@v0", "trn1:0"), ("tpu_v5e@v0", "tpu_v5e:0")])
def test_bug3_rejects_overwritten_intermediate_in_4stage_swiglu(target: str, device: str) -> None:
    """Overwritten intermediate `%out` written by stage 0, read by stage 1 as w_up,
    and overwritten by stage 3 MUST be rejected (closes compute_slice_discarded_bufs bypass)."""
    m, k, n = 64, 64, 64
    bf_ty = f"memref<{m * n}xbf16>"
    mlir = sw._wrap_pipeline(
        [("%x", bf_ty), ("%w_gate", bf_ty), ("%w_down", bf_ty), ("%out", bf_ty)],
        [("%t_up", bf_ty), ("%t_act", bf_ty)],
        [
            ("gemm_gate", "stage_gemm_gate", [("%x", bf_ty), ("%w_gate", bf_ty), ("%out", bf_ty)]),
            ("gemm_up", "stage_gemm_up", [("%x", bf_ty), ("%out", bf_ty), ("%t_up", bf_ty)]),
            ("silu_mul", "stage_silu_mul", [("%out", bf_ty), ("%t_up", bf_ty), ("%t_act", bf_ty)]),
            ("gemm_down", "stage_gemm_down", [("%t_act", bf_ty), ("%w_down", bf_ty), ("%out", bf_ty)]),
        ],
        [
            sw._gemm_stage_fn("stage_gemm_gate", m, n, k, in_dtype="bf16", out_dtype="bf16"),
            sw._gemm_stage_fn("stage_gemm_up", m, n, k, in_dtype="bf16", out_dtype="bf16"),
            sw._silu_mul_stage_fn("stage_silu_mul", m, n, in_dtype="bf16", out_dtype="bf16"),
            sw._gemm_stage_fn("stage_gemm_down", m, n, k, in_dtype="bf16", out_dtype="bf16"),
        ],
    )
    contract = sw.make_program_contract(["input", "input", "input", "output"])
    s = Session(mlir, contract, target=target, device=device, allowed_policies=TILE_POLICIES)
    with pytest.raises(Rejected):
        lower_tile(s, ["gemm_gate", "gemm_up", "silu_mul", "gemm_down"], symbol="bad_4stage_swiglu_overwrite")


@pytest.mark.parametrize("target,device", [("trn1@v0", "trn1:0"), ("tpu_v5e@v0", "tpu_v5e:0")])
def test_bug1_bounded_inplace_add_one_fails_closed(target: str, device: str) -> None:
    """In-place `x = x + 1` in bounded mode MUST NOT emit duplicate arg_bufs / fresh HBM alloc."""
    mlir, contract = _make_inplace_add_one_mlir(16, 16)
    s = Session(mlir, contract, target=target, device=device, allowed_policies=TILE_POLICIES)
    with pytest.raises(Rejected):
        lower_tile(s, "add1", policy="bounded", symbol="bad_bounded_inplace_add1")


@pytest.mark.parametrize("target,device", [("trn1@v0", "trn1:0"), ("tpu_v5e@v0", "tpu_v5e:0")])
def test_bug5_rejects_f16_intermediate_in_fused_add_rmsnorm_pipelines(target: str, device: str) -> None:
    """Fused add+rmsnorm+matmul and matmul+add+rmsnorm with f16 intermediate MUST fail closed."""
    m, k, n = 64, 64, 64
    bf_mk = f"memref<{m * k}xbf16>"
    f16_mk = f"memref<{m * k}xf16>"
    bf_kn = f"memref<{k * n}xbf16>"
    f32_mn = f"memref<{m * n}xf32>"
    bf_k = f"memref<{k}xbf16>"

    # (a) add(bf16, bf16) -> f16; rmsnorm(f16, w=bf16) -> bf16; gemm(bf16, bf16) -> f32
    rms_f16_wbf16 = sw._rmsnorm_stage_fn("stage_rmsnorm", m, k, eps=1e-6, in_dtype="f16", out_dtype="bf16")
    rms_f16_wbf16 = rms_f16_wbf16.replace(
        f"%w: memref<{k}xf16>", f"%w: memref<{k}xbf16>"
    ).replace(
        f"memref.load %w[%j2] : memref<{k}xf16>\n        %vw = arith.extf %vw_raw : f16 to f32",
        f"memref.load %w[%j2] : memref<{k}xbf16>\n        %vw = arith.extf %vw_raw : bf16 to f32",
    )
    assert f"memref<{k}xf16>" not in rms_f16_wbf16
    mlir_arm = sw._wrap_pipeline(
        [("%a", bf_mk), ("%b", bf_mk), ("%w_rms", bf_k), ("%w_mat", bf_kn), ("%out", f32_mn)],
        [("%t_add", f16_mk), ("%t_norm", bf_mk)],
        [
            ("add", "stage_add", [("%a", bf_mk), ("%b", bf_mk), ("%t_add", f16_mk)]),
            ("rmsnorm", "stage_rmsnorm", [("%t_add", f16_mk), ("%w_rms", bf_k), ("%t_norm", bf_mk)]),
            ("gemm", "stage_gemm", [("%t_norm", bf_mk), ("%w_mat", bf_kn), ("%out", f32_mn)]),
        ],
        [
            sw._add_stage_fn("stage_add", m, k, lhs_dtype="bf16", rhs_dtype="bf16", out_dtype="f16"),
            rms_f16_wbf16,
            sw._gemm_stage_fn("stage_gemm", m, n, k, in_dtype="bf16", out_dtype="f32"),
        ],
    )
    if target.startswith("trn"):
        s1 = Session(
            mlir_arm,
            sw.make_program_contract(["input", "input", "input", "input", "output"]),
            target=target,
            device=device,
            allowed_policies=TILE_POLICIES,
        )
        with pytest.raises(Rejected):
            lower_tile(s1, ["add", "rmsnorm", "gemm"], symbol="bad_f16_arm")
    else:
        with pytest.raises(Rejected):
            s1 = Session(
                mlir_arm,
                sw.make_program_contract(["input", "input", "input", "input", "output"]),
                target=target,
                device=device,
                allowed_policies=TILE_POLICIES,
            )
            lower_tile(s1, ["add", "rmsnorm", "gemm"], symbol="bad_f16_arm")

    # (b) gemm(bf16, bf16) -> f32; add(f32, f32) -> f16; rmsnorm(f16, w=f32) -> f32
    f32_n = f"memref<{n}xf32>"
    f16_mn = f"memref<{m * n}xf16>"
    rms_f16_wf32 = sw._rmsnorm_stage_fn("stage_rmsnorm", m, n, eps=1e-6, in_dtype="f16", out_dtype="f32")
    rms_f16_wf32 = rms_f16_wf32.replace(
        f"%w: memref<{n}xf16>", f"%w: memref<{n}xf32>"
    ).replace(
        f"%vw_raw = memref.load %w[%j2] : memref<{n}xf16>\n        %vw = arith.extf %vw_raw : f16 to f32",
        f"%vw = memref.load %w[%j2] : memref<{n}xf32>",
    )
    assert f"memref<{n}xf16>" not in rms_f16_wf32
    mlir_mar = sw._wrap_pipeline(
        [("%x", bf_mk), ("%w_mat", bf_kn), ("%res", f32_mn), ("%w_rms", f32_n), ("%out", f32_mn)],
        [("%t_mm", f32_mn), ("%t_add", f16_mn)],
        [
            ("gemm", "stage_gemm", [("%x", bf_mk), ("%w_mat", bf_kn), ("%t_mm", f32_mn)]),
            ("add", "stage_add", [("%t_mm", f32_mn), ("%res", f32_mn), ("%t_add", f16_mn)]),
            ("rmsnorm", "stage_rmsnorm", [("%t_add", f16_mn), ("%w_rms", f32_n), ("%out", f32_mn)]),
        ],
        [
            sw._gemm_stage_fn("stage_gemm", m, n, k, in_dtype="bf16", out_dtype="f32"),
            sw._add_stage_fn("stage_add", m, n, lhs_dtype="f32", rhs_dtype="f32", out_dtype="f16"),
            rms_f16_wf32,
        ],
    )
    if target.startswith("trn"):
        s2 = Session(
            mlir_mar,
            sw.make_program_contract(["input", "input", "input", "input", "output"]),
            target=target,
            device=device,
            allowed_policies=TILE_POLICIES,
        )
        with pytest.raises(Rejected):
            lower_tile(s2, ["gemm", "add", "rmsnorm"], symbol="bad_f16_mar")
    else:
        with pytest.raises(Rejected):
            s2 = Session(
                mlir_mar,
                sw.make_program_contract(["input", "input", "input", "input", "output"]),
                target=target,
                device=device,
                allowed_policies=TILE_POLICIES,
            )
            lower_tile(s2, ["gemm", "add", "rmsnorm"], symbol="bad_f16_mar")


@pytest.mark.parametrize("target,device", [("trn1@v0", "trn1:0"), ("tpu_v5e@v0", "tpu_v5e:0")])
def test_bug3_rejects_inplace_final_contraction_and_lora_sibling_clobber(target: str, device: str) -> None:
    """Trigger 1A (`rmsnorm -> %out; gemm(%out, %w, %out)`) and Trigger 1B
    (LoRA `gemm_w -> %t; gemm_a -> %t; lora_b(%t, %b, %t, %out)`) MUST fail closed."""
    m, k, n = 64, 64, 64
    bf_mn = f"memref<{m * n}xbf16>"
    bf_k = f"memref<{k}xbf16>"

    # Trigger 1A: rmsnorm writes %out, then gemm reads %out AND writes %out in-place
    mlir_1a = sw._wrap_pipeline(
        [("%x", bf_mn), ("%w_rms", bf_k), ("%w_mat", bf_mn), ("%out", bf_mn)],
        [],
        [
            ("rmsnorm", "stage_rmsnorm", [("%x", bf_mn), ("%w_rms", bf_k), ("%out", bf_mn)]),
            ("gemm", "stage_gemm", [("%out", bf_mn), ("%w_mat", bf_mn), ("%out", bf_mn)]),
        ],
        [
            sw._rmsnorm_stage_fn("stage_rmsnorm", m, k, eps=1e-6, in_dtype="bf16", out_dtype="bf16"),
            sw._gemm_stage_fn("stage_gemm", m, n, k, in_dtype="bf16", out_dtype="bf16"),
        ],
    )
    s_1a = Session(
        mlir_1a,
        sw.make_program_contract(["input", "input", "input", "output"]),
        target=target,
        device=device,
        allowed_policies=TILE_POLICIES,
    )
    with pytest.raises(Rejected):
        lower_tile(s_1a, ["rmsnorm", "gemm"], symbol="bad_inplace_final_gemm")

    # Trigger 1B: LoRA where gemm_w and gemm_a both write the same intermediate %t (all bf16)
    mlir_1b = sw._wrap_pipeline(
        [("%x", bf_mn), ("%w", bf_mn), ("%a", bf_mn), ("%b", bf_mn), ("%out", bf_mn)],
        [("%t", bf_mn)],
        [
            ("gemm_w", "stage_gemm_w", [("%x", bf_mn), ("%w", bf_mn), ("%t", bf_mn)]),
            ("gemm_a", "stage_gemm_a", [("%x", bf_mn), ("%a", bf_mn), ("%t", bf_mn)]),
            ("gemm_b_add", "stage_gemm_b_add", [("%t", bf_mn), ("%b", bf_mn), ("%t", bf_mn), ("%out", bf_mn)]),
        ],
        [
            sw._gemm_stage_fn("stage_gemm_w", m, n, k, in_dtype="bf16", out_dtype="bf16"),
            sw._gemm_stage_fn("stage_gemm_a", m, n, k, in_dtype="bf16", out_dtype="bf16"),
            sw._gemm_stage_fn(
                "stage_gemm_b_add", m, n, k, in_dtype="bf16", out_dtype="bf16",
                extra_add_buf=True, extra_add_dtype="bf16",
            ),
        ],
    )
    s_1b = Session(
        mlir_1b,
        sw.make_program_contract(["input", "input", "input", "input", "output"]),
        target=target,
        device=device,
        allowed_policies=TILE_POLICIES,
    )
    with pytest.raises(Rejected):
        lower_tile(s_1b, ["gemm_w", "gemm_a", "gemm_b_add"], symbol="bad_lora_sibling_clobber")


@pytest.mark.parametrize("target,device", [("trn1@v0", "trn1:0"), ("tpu_v5e@v0", "tpu_v5e:0")])
@pytest.mark.parametrize("bad_eps_str", ["1.0e-12", "0.0"])
def test_item7_rejects_too_small_rmsnorm_eps_standalone_and_fused(
    target: str, device: str, bad_eps_str: str
) -> None:
    eps_str = sw._fmt_f32(1e-6)
    mlir_s, contract_s = sw.make_rmsnorm_program(64, 64, eps=1e-6, in_dtype="f32", out_dtype="f32")
    bad_s = mlir_s.replace(f"%eps = arith.constant {eps_str} : f32", f"%eps = arith.constant {bad_eps_str} : f32")
    assert bad_s != mlir_s
    s1 = Session(bad_s, contract_s, target=target, device=device, allowed_policies=TILE_POLICIES)
    with pytest.raises(Rejected):
        lower_tile(s1, "rmsnorm", symbol="bad_eps_standalone")

    mlir_f, contract_f = sw.make_rmsnorm_matmul_pipeline(
        64, 64, 64, has_residual_add=False, eps=1e-6, in_dtype="bf16", out_dtype="f32"
    )
    bad_f = mlir_f.replace(f"%eps = arith.constant {eps_str} : f32", f"%eps = arith.constant {bad_eps_str} : f32")
    assert bad_f != mlir_f
    s2 = Session(bad_f, contract_f, target=target, device=device, allowed_policies=TILE_POLICIES)
    with pytest.raises(Rejected):
        lower_tile(s2, ["rmsnorm", "gemm"], symbol="bad_eps_fused")
