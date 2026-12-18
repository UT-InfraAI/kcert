"""Focused CPU-only tests for registered passes, numerical policies, admission, and emission metadata."""
from __future__ import annotations

import copy
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
SESSION_TEST_DIR = Path(__file__).resolve().parent
L3_DIR = ROOT / "bench/kernelbench/l3"
for p in (ROOT, SESSION_TEST_DIR, L3_DIR):
    if str(p) not in sys.path:
        sys.path.insert(0, str(p))

from kcert import Rejected, Session
from kcert.launch import prepare_launch_plan
from bench.export.l1 import export_l1_kernel
from bench.export.quant import export_quant_problem
from bench.kernelbench.l1.gemm.gemm_layouts.workload import LayoutShape
from bench.kernelbench.l1.gemm.tf32_wgmma.workload import Tf32Shape
import gemv_warp
import warp_row_layernorm_cases as wln_cases
import warp_row_softmax_cases as wsm_cases
from test_phase3_subgraphs_and_expand import (
    BN_STATS_CONTRACT,
    BN_STATS_MLIR,
    DIRECT_RNE_CONTRACT,
    DIRECT_RNE_GEMM_MLIR,
    NHWC_CONTRACT,
    NHWC_CONV_ACT_MLIR,
    S2D_CONTRACT,
    S2D_CONV_MLIR,
    SPLIT_K_CONTRACT,
    SPLIT_K_GEMM_MLIR,
    WINOGRAD_CONTRACT,
    WINOGRAD_CONV_MLIR,
)
from test_session_ops import TWO_STAGE_CONTRACT, TWO_STAGE_MLIR

EXE = Path(os.environ.get("KCERT_SOURCE_CORE", ROOT / "outputs/public-native/source_core")).resolve()
if not EXE.is_file():
    EXE = (ROOT / "outputs/public/source_core").resolve()


def _simple_contract(roles: list[str], *, seps: list[list[int]] | None = None) -> dict:
    if seps is None:
        inputs = [i for i, r in enumerate(roles) if r == "input"]
        outputs = [i for i, r in enumerate(roles) if r == "output"]
        seps = [[i, o] for i in inputs for o in outputs]
    return {
        "schema": "kcert.program-contract/v1",
        "buffers": [{"argument": i, "role": r, "alignment": 16} for i, r in enumerate(roles)],
        "scalars": [],
        "separations": seps,
    }


SWAP_MLIR = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%a: memref<16xi32>, %b: memref<16xi32>, %out: memref<16xi32>) {
    func.call @k(%a, %b, %out) {kcert.stage = "k"} : (memref<16xi32>, memref<16xi32>, memref<16xi32>) -> ()
    return
  }
  func.func @k(%a: memref<16xi32>, %b: memref<16xi32>, %out: memref<16xi32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    scf.for %i = %c0 to %c16 step %c1 {
      %va = memref.load %a[%i] : memref<16xi32>
      %vb = memref.load %b[%i] : memref<16xi32>
      %s = arith.addi %va, %vb {kcert.id = "add_op"} : i32
      %p = arith.muli %s, %vb {kcert.id = "mul_op"} : i32
      memref.store %p, %out[%i] : memref<16xi32>
    } {kcert.id = "loop0"}
    return
  }
}
"""

ONLINE_SOFTMAX_ROW_MLIR = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<1024xf32>, %out: memref<1024xf32>) {
    %mx = memref.alloc() : memref<16xf32>
    %sm = memref.alloc() : memref<16xf32>
    func.call @s_max(%x, %mx) {kcert.stage = "s_max"} : (memref<1024xf32>, memref<16xf32>) -> ()
    func.call @s_sum(%x, %mx, %sm) {kcert.stage = "s_sum"} : (memref<1024xf32>, memref<16xf32>, memref<16xf32>) -> ()
    func.call @s_norm(%x, %mx, %sm, %out) {kcert.stage = "s_norm"} : (memref<1024xf32>, memref<16xf32>, memref<16xf32>, memref<1024xf32>) -> ()
    return
  }
  func.func @s_max(%x: memref<1024xf32>, %mx: memref<16xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    %c64 = arith.constant 64 : index
    %ninf = arith.constant 0xFF800000 : f32
    scf.for %r = %c0 to %c16 step %c1 {
      %m = scf.for %c = %c0 to %c64 step %c1 iter_args(%acc = %ninf) -> (f32) {
        %r64 = arith.muli %r, %c64 : index
        %idx = arith.addi %r64, %c : index
        %v = memref.load %x[%idx] : memref<1024xf32>
        %gt = arith.cmpf ogt, %v, %acc : f32
        %uno = arith.cmpf uno, %v, %v : f32
        %mx1 = arith.select %gt, %v, %acc : f32
        %mx2 = arith.select %uno, %v, %mx1 : f32
        scf.yield %mx2 : f32
      }
      memref.store %m, %mx[%r] : memref<16xf32>
    }
    return
  }
  func.func @s_sum(%x: memref<1024xf32>, %mx: memref<16xf32>, %sm: memref<16xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    %c64 = arith.constant 64 : index
    %z = arith.constant 0.0 : f32
    scf.for %r = %c0 to %c16 step %c1 {
      %m = memref.load %mx[%r] : memref<16xf32>
      %s = scf.for %c = %c0 to %c64 step %c1 iter_args(%acc = %z) -> (f32) {
        %r64 = arith.muli %r, %c64 : index
        %idx = arith.addi %r64, %c : index
        %v = memref.load %x[%idx] : memref<1024xf32>
        %d = arith.subf %v, %m : f32
        %e = math.exp %d {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %na = arith.addf %acc, %e : f32
        scf.yield %na : f32
      }
      memref.store %s, %sm[%r] : memref<16xf32>
    }
    return
  }
  func.func @s_norm(%x: memref<1024xf32>, %mx: memref<16xf32>, %sm: memref<16xf32>, %out: memref<1024xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    %c64 = arith.constant 64 : index
    scf.for %r = %c0 to %c16 step %c1 {
      %m = memref.load %mx[%r] : memref<16xf32>
      %s = memref.load %sm[%r] : memref<16xf32>
      scf.for %c = %c0 to %c64 step %c1 {
        %r64 = arith.muli %r, %c64 : index
        %idx = arith.addi %r64, %c : index
        %v = memref.load %x[%idx] : memref<1024xf32>
        %d = arith.subf %v, %m : f32
        %e = math.exp %d {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %y = arith.divf %e, %s {kcert.arithmetic = "fp32-div-approx/v1"} : f32
        memref.store %y, %out[%idx] : memref<1024xf32>
      }
    }
    return
  }
}
"""


def ordered_conv_mlir(in_channels: int, kernel: int) -> str:
    """A 2-batch, 8-output-channel convolution with an 8x8 output, as an implicit-GEMM source."""
    width = 7 + kernel
    plane, taps = width * width, kernel * kernel
    x, w = f"memref<{2 * in_channels * plane}xf32>", f"memref<{8 * in_channels * taps}xf32>"
    return f"""
module attributes {{kcert.schema = "kcert.program/v1"}} {{
  func.func @pipeline(%input: {x}, %weight: {w}, %output: memref<1024xf32>) {{
    %c16 = arith.constant 16 : index
    func.call @conv2d(%input, %weight, %output, %c16) {{kcert.stage = "conv"}} : ({x}, {w}, memref<1024xf32>, index) -> ()
    return
  }}
  func.func @conv2d(%input: {x}, %weight: {w}, %output: memref<1024xf32>, %rows: index) {{
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 8 : index
    %plane = arith.constant {plane} : index
    %batch_stride = arith.constant {in_channels * plane} : index
    %out_length = arith.constant 64 : index
    %terms = arith.constant {in_channels * taps} : index
    %taps = arith.constant {taps} : index
    %kernel_w = arith.constant {kernel} : index
    %out_w = arith.constant 8 : index
    %stride_h = arith.constant {width} : index
    %zero_float = arith.constant 0.0 : f32
    scf.for %r = %zero to %rows step %one {{
      %batch = arith.divui %r, %out_channels : index
      %channel = arith.remui %r, %out_channels : index
      %base = arith.muli %batch, %batch_stride : index
      %weight_base = arith.muli %channel, %terms : index
      %out_base = arith.muli %r, %out_length : index
      scf.for %position = %zero to %out_length step %one {{
        %sum = scf.for %t = %zero to %terms step %one iter_args(%acc = %zero_float) -> (f32) {{
          %ic = arith.divui %t, %taps : index
          %tap = arith.remui %t, %taps : index
          %row = arith.muli %ic, %plane : index
          %kw = arith.remui %tap, %kernel_w : index
          %kh = arith.divui %tap, %kernel_w : index
          %ow = arith.remui %position, %out_w : index
          %oh = arith.divui %position, %out_w : index
          %ch = arith.addi %oh, %kh : index
          %cw = arith.addi %ow, %kw : index
          %offset_h = arith.muli %ch, %stride_h : index
          %column = arith.addi %offset_h, %cw : index
          %local = arith.addi %row, %column : index
          %address = arith.addi %base, %local : index
          %x = memref.load %input[%address] : {x}
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : {w}
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        }}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<1024xf32>
      }}
    }}
    return
  }}
}}
"""



def ordered_conv_epilogue_mlir(in_channels: int, kernel: int) -> str:
    """[ordered_conv_mlir] with a channel bias and a leaky epilogue: (acc + bias) / 2, times 0.01 where not positive."""
    width = 7 + kernel
    plane, taps = width * width, kernel * kernel
    x, w = f"memref<{2 * in_channels * plane}xf32>", f"memref<{8 * in_channels * taps}xf32>"
    return f"""
module attributes {{kcert.schema = "kcert.program/v1"}} {{
  func.func @pipeline(%input: {x}, %weight: {w}, %bias: memref<8xf32>, %output: memref<1024xf32>) {{
    %c16 = arith.constant 16 : index
    func.call @conv2d(%input, %weight, %bias, %output, %c16) {{kcert.stage = "conv"}} : ({x}, {w}, memref<8xf32>, memref<1024xf32>, index) -> ()
    return
  }}
  func.func @conv2d(%input: {x}, %weight: {w}, %bias: memref<8xf32>, %output: memref<1024xf32>, %rows: index) {{
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 8 : index
    %plane = arith.constant {plane} : index
    %batch_stride = arith.constant {in_channels * plane} : index
    %out_length = arith.constant 64 : index
    %terms = arith.constant {in_channels * taps} : index
    %taps = arith.constant {taps} : index
    %kernel_w = arith.constant {kernel} : index
    %out_w = arith.constant 8 : index
    %stride_h = arith.constant {width} : index
    %zero_float = arith.constant 0.0 : f32
    %ep_divisor = arith.constant 2.0 : f32
    %ep_slope = arith.constant 0x3C23D70A : f32
    scf.for %r = %zero to %rows step %one {{
      %batch = arith.divui %r, %out_channels : index
      %channel = arith.remui %r, %out_channels : index
      %base = arith.muli %batch, %batch_stride : index
      %weight_base = arith.muli %channel, %terms : index
      %out_base = arith.muli %r, %out_length : index
      scf.for %position = %zero to %out_length step %one {{
        %sum = scf.for %t = %zero to %terms step %one iter_args(%acc = %zero_float) -> (f32) {{
          %ic = arith.divui %t, %taps : index
          %tap = arith.remui %t, %taps : index
          %row = arith.muli %ic, %plane : index
          %kw = arith.remui %tap, %kernel_w : index
          %kh = arith.divui %tap, %kernel_w : index
          %ow = arith.remui %position, %out_w : index
          %oh = arith.divui %position, %out_w : index
          %ch = arith.addi %oh, %kh : index
          %cw = arith.addi %ow, %kw : index
          %offset_h = arith.muli %ch, %stride_h : index
          %column = arith.addi %offset_h, %cw : index
          %local = arith.addi %row, %column : index
          %address = arith.addi %base, %local : index
          %x = memref.load %input[%address] : {x}
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : {w}
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        }}
        %bias_value = memref.load %bias[%channel] : memref<8xf32>
        %ep_bias = arith.addf %sum, %bias_value : f32
        %ep_div = arith.divf %ep_bias, %ep_divisor : f32
        %ep_pos = arith.cmpf ogt, %ep_div, %zero_float : f32
        %ep_neg = arith.mulf %ep_div, %ep_slope : f32
        %ep_out = arith.select %ep_pos, %ep_div, %ep_neg : f32
        %out_index = arith.addi %out_base, %position : index
        memref.store %ep_out, %output[%out_index] : memref<1024xf32>
      }}
    }}
    return
  }}
}}
"""

class RegisteredPassesTests(unittest.TestCase):
    def test_registry_reports_passes_profiles_and_admission(self):
        s = Session(TWO_STAGE_MLIR, TWO_STAGE_CONTRACT, target="h100@v0", executable=EXE)
        reg = s.registry()
        pass_names = {p["name"] for p in reg["passes"]}
        expected = {
            "integer.add.swap",
            "integer.multiply.swap",
            "loop.parallelize",
            "loop.vectorize",
            "loop.unroll_hint",
            "loop.tile_serial",
            "loop.map_rectangular",
            "loop.map_output_folds",
            "loop.map_output_folds_tiled",
            "loop.map_output_folds_lanes",
            "loop.output-group",
            "memory.store.sink",
            "memory.load.hoist",
            "sequence.readonly.swap",
            "source.transform_sequence",
            "floating.half-dot.fma",
            "loop.warp_fold_tree",
            "loop.warp_row_softmax",
            "loop.warp_row_layernorm",
            "contraction.ordered_fp32_tiles",
            "contraction.ordered_fp32_tiles_balanced",
            "contraction.tf32_mma_gemm",
            "contraction.tf32_wgmma",
        }
        self.assertTrue(expected.issubset(pass_names), f"Missing passes: {sorted(expected - pass_names)}")
        profiles = {p["profile"]: p for p in reg["profiles"]}
        self.assertEqual(set(profiles), {"a100@v0", "h100@v0"})
        self.assertEqual(profiles["a100@v0"]["mma_budget_definition"], "a100-sequential-mma-output-budget/v1")
        self.assertEqual(profiles["h100@v0"]["mma_budget_definition"], "h100-sequential-mma-output-budget/v1")
        self.assertEqual(reg["admission"]["guarantee"], "total-contract-domain/v1")
        self.assertEqual(len(reg["admission"]["rules"]), 14)
        rule_names = {r["name"] for r in reg["admission"]["rules"]}
        self.assertIn("region.float-guarded-serial", rule_names)
        self.assertIn("integer.constant-divrem", rule_names)

    def test_ordered_conv_assurance(self):
        """contraction.ordered_fp32_conv is never plain "proved" when nvvm.minctasm is printed (#1700)."""
        theorem = "Kcert.Core.OrderedTileConvSyncEmission.tracked_ocs_emit_sound"
        hinted = {"label": "proved+occupancy-hint", "theorem": theorem}
        for in_channels, kernel, window, expected in (
            (2, 3, 8, hinted),
            # A 1x1 kernel with one full window: the recipe prints no hint.
            (40, 1, 32, {"label": "proved", "theorem": theorem}),
            # 25 taps and 200 terms: routed through the proved sync-SMEM composite (#1706 W4).
            (8, 5, 8, {"label": "async-sync-proved", "theorem": "Kcert.Core.OrderedTileSmemCompositeEmission.tracked_otsc_conv_emit_proved"}),
        ):
            with self.subTest(kernel=kernel):
                base = Session(ordered_conv_mlir(in_channels, kernel), contract=_simple_contract(["input", "input", "output"]), executable=EXE)
                conv = base.lower("conv", "contraction.ordered_fp32_conv", integers=[8, 64, window, 8, 64, 2, 1])
                self.assertEqual(conv.emission_assurance("conv"), expected)
                text = conv.emit_one("conv")
                self.assertEqual(b"nvvm.minctasm" in text, expected["label"] != "proved")
                with tempfile.TemporaryDirectory() as directory:
                    for cached in (False, True):
                        receipt = conv.build(Path(directory) / "out", cache_dir=Path(directory) / "cache")
                        self.assertEqual(receipt.stages[0]["cached"], cached)
                        self.assertEqual(receipt.stages[0]["emission_assurance"], expected)
                        self.assertNotIn("stage0_assurance", receipt.stages[0])
                if expected["label"] == "proved":
                    # A requested hint changes the text, so it changes the label.
                    self.assertEqual(conv.emission_assurance("conv", min_blocks_per_sm=2), hinted)
                else:
                    with self.assertRaises(Rejected):
                        conv.emit_one("conv", min_blocks_per_sm=2)

    def test_ordered_conv_epilogue_assurance(self):
        """contraction.ordered_fp32_conv_epilogue prints the proved OTS candidate with its epilogue (#1700)."""
        theorem = "Kcert.Core.OrderedTileConvEpilogueSyncEmission.tracked_ces_emit_sound"
        hinted = {"label": "proved+occupancy-hint", "theorem": theorem}
        for in_channels, kernel, window, expected in (
            (2, 3, 8, hinted),
            (40, 1, 32, {"label": "proved", "theorem": theorem}),
            # 25 taps and 200 terms: the proved candidate declines, and the legacy printer was deleted (#1701),
            # so the native emission is refused (ces_emit_refused).
            (8, 5, 8, None),
        ):
            with self.subTest(kernel=kernel):
                base = Session(ordered_conv_epilogue_mlir(in_channels, kernel),
                               contract=_simple_contract(["input", "input", "input", "output"]), executable=EXE)
                conv = base.lower("conv", "contraction.ordered_fp32_conv_epilogue", integers=[8, 64, window, 8, 64, 2, 1])
                if expected is None:
                    with self.assertRaises(Rejected) as refused:
                        conv.emit_one("conv")
                    self.assertIn("native-argument-metadata-unavailable", str(refused.exception))
                    continue
                self.assertEqual(conv.emission_assurance("conv"), expected)
                text = conv.emit_one("conv")
                self.assertEqual(b"nvvm.minctasm" in text, expected["label"] != "proved")
                # The bias is the read-only view at parameter 2, read once per row.
                self.assertIn(b'"memref.load"(%v2, ', text)

    def test_exact_passes_and_transform_sequence(self):
        sk = Session(SWAP_MLIR, _simple_contract(["input", "input", "output"]), target="h100@v0", executable=EXE)
        sk_add = sk.lower("k", "integer.add.swap", at="add_op")
        self.assertIn('"arith.addi"(%v8, %v7)', sk_add.mlir())
        sk_mul = sk_add.lower("k", "integer.multiply.swap", at=[3, 3])
        self.assertIn('"arith.muli"(%v8, %v9)', sk_mul.mlir())
        sk_ro = sk_mul.lower("k", "sequence.readonly.swap", at=[3, 0])
        sk_par = sk_ro.lower("k", "loop.parallelize", at=[3], grid=1, block=16)
        self.assertEqual(sk_par.stages()[0].state, "lowered")
        rep = Session.replay(
            SWAP_MLIR, _simple_contract(["input", "input", "output"]), sk_par.recipe(), executable=EXE
        )
        self.assertEqual(rep.candidate_identity, sk_par.candidate_identity)

        # loop.unroll_hint and source.transform_sequence on TWO_STAGE_MLIR
        s = Session(TWO_STAGE_MLIR, TWO_STAGE_CONTRACT, target="h100@v0", executable=EXE)
        s_unroll = s.lower("inc", "loop.unroll_hint", at="outer", count=4)
        self.assertEqual(s_unroll.stages()[0].state, "lowered")

        seq_ints = [1, 1, 1, 2, 0, 3, 1, 16]
        seq_strs = ["loop.parallelize"]
        s_seq = s.lower("inc", "source.transform_sequence", at=[], integers=seq_ints, strings=seq_strs)
        self.assertEqual(s_seq.stages()[0].state, "lowered")

    def test_round_tf32_rna_then_tf32_mma_gemm(self):
        """#1618: a strict-FP32 GEMM opts into tf32-rna/v1 per stage, then lowers under a100-tf32-mma/v1."""
        sh = LayoutShape(256, 256, 64, "l1_fp32_nn")
        ct = copy.deepcopy(sh.contract())
        ct["schema"] = "kcert.source-contract/v2"
        ct["values"] = [
            {"argument": 0, "kind": "finite-magnitude", "format": "f32", "magnitude_below_power": 54},
            {"argument": 1, "kind": "finite-magnitude", "format": "f32", "magnitude_below_power": 54},
        ]
        exp = export_l1_kernel(sh.source(), ct, name="fp32_gemm_rna")
        sid = exp.stage_hints[0].stage_id
        policies = ("exact", "tf32-rna/v1", "a100-tf32-mma/v1")
        base = Session(exp.mlir, exp.contract, target="a100@v0", allowed_policies=policies, executable=EXE)

        # The canonical FP32 stage is refused by tf32_mma_gemm until it opts into rounding.
        with self.assertRaises(Rejected):
            base.lower(sid, "contraction.tf32_mma_gemm", at=[], integers=[4], policy="a100-tf32-mma/v1")
        # The exact FP32 route stays available on the same pipeline.
        exact = base.lower(sid, "contraction.ordered_fp32_tiles", at=[], integers=[64, 128, 8, 32, 64, 4, 1])
        self.assertEqual(exact.stages()[0].policy, "exact")

        rounded = base.expand(sid, via="round_tf32_rna")
        self.assertEqual(len(rounded.stages()), 1)
        rid = rounded.stages()[0].id
        self.assertEqual(rounded.stages()[0].policy, "tf32-rna/v1")
        lowered = rounded.lower(rid, "contraction.tf32_mma_gemm", at=[], integers=[4], policy="a100-tf32-mma/v1")
        self.assertEqual(lowered.stages()[0].state, "lowered")
        self.assertEqual(lowered.stages()[0].policy, "a100-tf32-mma/v1")
        summary = lowered.summary()["stages"][0]
        self.assertEqual(summary["relation"].split("+")[0], "tf32-rna/v1")
        self.assertIn(b"gpu.func", lowered.emit_one(rid, argument_metadata="none"))
        rep = Session.replay(exp.mlir, exp.contract, lowered.recipe(), executable=EXE)
        self.assertEqual(rep.candidate_identity, lowered.candidate_identity)

        # Both steps are recorded: the tf32-rna/v1 step with its caller input domain, then a100-tf32-mma/v1.
        self.assertEqual(summary["relation"], "tf32-rna/v1+a100-tf32-mma/v1")
        (step,) = summary["numerical_steps"]
        self.assertEqual(step["policy"], "tf32-rna/v1")
        domain = step["input_domain"]
        self.assertEqual(domain["arguments"], [0, 1])
        self.assertEqual(domain["finite_magnitude_below_power"], 54)
        self.assertEqual(domain["condition_status"], "caller-precondition")
        self.assertEqual(rep.summary()["stages"][0]["numerical_steps"], summary["numerical_steps"])
        self.assertEqual(rep.summary()["stages"][0]["relation"], summary["relation"])
        with tempfile.TemporaryDirectory() as out:
            receipt = lowered.build(out)
            manifest = json.loads(Path(receipt.manifest_path).read_text())
            (rec,) = manifest["stages"]
            emitted_text = Path(rec["artifact"]).read_text(encoding="ascii")
            self.assertEqual(rec["id"], f"{sid}_tf32_rna")
            self.assertEqual(rec["symbol"], "l1_fp32_nn")
            self.assertIn(f'sym_name = "{rec["symbol"]}"', emitted_text)
            self.assertIn(f"gpu.launch_func @device::@{rec['symbol']}", lowered.mlir())
            from kcert.launch import compile_stage_mlir_to_cubin, prepare_launch_plan
            from runtime import profiles, toolchain
            plan = prepare_launch_plan(receipt.manifest_path)
            self.assertEqual(plan.stages[0].symbol, rec["symbol"])
            resolved = profiles.resolve_pins(json.loads(toolchain.PINS.read_text(encoding="utf-8")), "a100@v0")
            if toolchain.locate("mlir_opt", resolved) and toolchain.locate("ptxas", resolved):
                cubin_dir = Path(out) / "cubin"
                compile_stage_mlir_to_cubin(plan.stages[0], cubin_dir, target="a100@v0")
                ptx_text = (cubin_dir / f"{plan.stages[0].stage_id}.ptx").read_text(encoding="ascii")
                self.assertIn(f".visible .entry {rec['symbol']}(", ptx_text)
        self.assertEqual(rec["policy"], "a100-tf32-mma/v1")
        self.assertEqual(rec["relation"], "tf32-rna/v1+a100-tf32-mma/v1")
        self.assertEqual(rec["numerical_steps"][0]["input_domain"], domain)

        # Without the operand premises the rounding step is refused.
        bare = export_l1_kernel(sh.source(), sh.contract(), name="fp32_gemm_bare")
        with self.assertRaises(Rejected) as ctx:
            Session(bare.mlir, bare.contract, target="a100@v0", allowed_policies=policies, executable=EXE).expand(
                bare.stage_hints[0].stage_id, via="round_tf32_rna"
            )
        self.assertEqual(ctx.exception.code, "template_refused")
        # tf32-rna/v1 must be allowed explicitly.
        with self.assertRaises(Rejected) as ctx:
            Session(exp.mlir, exp.contract, target="a100@v0", executable=EXE).expand(sid, via="round_tf32_rna")
        self.assertEqual(ctx.exception.code, "policy_not_allowed")

    def test_ordered_tiles_receipt_records_assurance(self):
        """Receipts name the kernel contraction.ordered_fp32_tiles printed, fresh and cached (#1649)."""
        shape = LayoutShape(64, 128, 8, "l1_gemm")
        exported = export_l1_kernel(shape.source(), shape.contract(), name="assurance")
        sid = exported.stage_hints[0].stage_id
        base = exported.open_session(target="a100@v0", executable=EXE)
        tiles = base.lower(sid, "contraction.ordered_fp32_tiles", at=[], integers=[64, 128, 8, 32, 64, 4, 1])
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for metadata, label in (
                ("contract-facts", "ots-proved+occupancy-hint"),
                ("contract-bounds", "generic-serial"),
                ("contract-noalias", "generic-serial"),
                ("none", "generic-serial"),
            ):
                self.assertEqual(tiles.stage0_assurance(sid, argument_metadata=metadata), label)
                for cached in (False, True):
                    receipt = tiles.build(root / metadata, cache_dir=root / "cache", argument_metadata=metadata)
                    self.assertEqual(receipt.stages[0]["cached"], cached)
                    self.assertEqual(receipt.stages[0]["stage0_assurance"], label)
            # A cached emission whose label record is gone is emitted again, never left unlabelled.
            for record in (root / "cache").glob("*.assurance.json"):
                record.unlink()
            receipt = tiles.build(root / "again", cache_dir=root / "cache")
            self.assertFalse(receipt.stages[0]["cached"])
            self.assertEqual(receipt.stages[0]["stage0_assurance"], "ots-proved+occupancy-hint")
            # The proved text carries the request's own occupancy hint (#1698), so a second hint is refused.
            hinted = tiles.emit_one(sid)
            self.assertEqual(hinted.count(b", nvvm.minctasm = 1 : i32"), 1)
            with self.assertRaises(Rejected):
                tiles.emit_one(sid, min_blocks_per_sm=2)
            serial = base.build(root / "serial", allow_serial=True)
            self.assertNotIn("stage0_assurance", serial.stages[0])

    def test_ordered_tiles_refuse_retired_cp_async_ring(self):
        """The cp.async ring strings are refused, never aliased to the stage-0 default (#1697)."""
        shape = LayoutShape(64, 128, 8, "l1_gemm")
        exported = export_l1_kernel(shape.source(), shape.contract(), name="retired_ring")
        sid = exported.stage_hints[0].stage_id
        base = exported.open_session(target="a100@v0", executable=EXE)
        tile = [64, 128, 8, 32, 64, 4, 1]
        for strings in (["cp-async"], ["cp-async", "2"], ["cp-async", "3"]):
            with self.assertRaises(Rejected) as ctx:
                base.lower(sid, "contraction.ordered_fp32_tiles", at=[], integers=tile, strings=strings)
            self.assertIn("retired-schedule", str(ctx.exception))
            self.assertIn("stage-0 default", str(ctx.exception))
        with self.assertRaises(Rejected) as ctx:
            base.lower(sid, "contraction.ordered_fp32_tiles", at=[], tile=tile, variant="cp-async")
        self.assertIn("retired-schedule", str(ctx.exception))
        # The default request is unchanged.
        tiles = base.lower(sid, "contraction.ordered_fp32_tiles", at=[], integers=tile)
        self.assertEqual(tiles.stage0_assurance(sid), "ots-proved+occupancy-hint")

    def test_every_emission_has_an_assurance_label(self):
        """Emissions and receipts name who vouches for the text; no label is a test failure (#1704)."""
        shape = LayoutShape(64, 128, 8, "l1_gemm")
        exported = export_l1_kernel(shape.source(), shape.contract(), name="assurance")
        sid = exported.stage_hints[0].stage_id
        serial = exported.open_session(target="a100@v0", executable=EXE)
        tiles = serial.lower(sid, "contraction.ordered_fp32_tiles", at=[], integers=[64, 128, 8, 32, 64, 4, 1])
        native = Session(
            DIRECT_RNE_GEMM_MLIR, DIRECT_RNE_CONTRACT, allowed_policies=("exact", "tf32-rne/v1"), executable=EXE
        ).lower("gemm", "contraction.ordered_fp32_tiles", integers=[128, 128, 16, 32, 64, 4, 2]).lower(
            "gemm", "contraction.strided_leaf", variant="direct_rne", grid=16)
        tf32_shape = Tf32Shape(256, 256, 64, "assurance_tf32")
        tf32 = export_l1_kernel(tf32_shape.source(), tf32_shape.contract(), name="assurance_tf32", policy="a100-tf32-mma/v1")
        tf32_sid = tf32.stage_hints[0].stage_id
        mma = tf32.open_session(target="a100@v0", executable=EXE).lower(
            tf32_sid, "contraction.tf32_mma_gemm", at=[], integers=[4], policy="a100-tf32-mma/v1")
        theorem = "Kcert.Core.OrderedTileSyncEmission.tracked_ots_emit_proved_sound"
        # The no-premise guarded TF32 GEMM prints the guarded composite, labelled on the wgmma route (#1706, review 054).
        guarded = {"label": "async-sync-proved",
                   "theorem": "Kcert.Core.WgmmaTf32CompositeEmission.tracked_wgcs_emit_guarded_proved"}
        # Hopper direct_rne prints the S3 phased composite (#1706 Wave 3 Slice 2).
        direct_rne_proved = {"label": "async-sync-proved",
                             "theorem": "Kcert.Core.WgmmaDirectRneCompositeEmission.drg_labelled_native_with_store_proved"}
        with tempfile.TemporaryDirectory() as directory:
            for number, (session, stage, options, expected) in enumerate((
                (serial, sid, {}, {"label": "general"}),
                (serial, sid, {"argument_metadata": "none"}, {"label": "general"}),
                (serial, sid, {"min_blocks_per_sm": 2}, {"label": "general+occupancy-hint"}),
                (tiles, sid, {}, {"label": "proved+occupancy-hint", "theorem": theorem}),
                # These modes print the stage's generic serial text, not its tile kernel.
                (tiles, sid, {"argument_metadata": "contract-bounds"}, {"label": "general"}),
                (tiles, sid, {"argument_metadata": "none"}, {"label": "general"}),
                (mma, tf32_sid, {}, guarded),
                (mma, tf32_sid, {"min_blocks_per_sm": 2}, dict(guarded, label="async-sync-proved+occupancy-hint")),
                (native, "gemm", {}, direct_rne_proved),
            )):
                with self.subTest(number=number, options=options):
                    self.assertEqual(session.emission_assurance(stage, **options), expected)
                    for cached in (False, True):
                        receipt = session.build(Path(directory) / str(number), cache_dir=Path(directory) / f"c{number}",
                                                allow_serial=True, **options)
                        self.assertEqual([s["emission_assurance"] for s in receipt.stages], [expected])

    def test_refuse_unverified(self):
        """Session unconditionally refuses any unverified emission label, fresh, cached, derived or replayed."""
        from unittest.mock import patch

        shape = Tf32Shape(256, 256, 64, "assurance_tf32")
        exported = export_l1_kernel(shape.source(), shape.contract(), name="assurance_tf32", policy="a100-tf32-mma/v1")
        sid = exported.stage_hints[0].stage_id
        options = {"target": "h100@v0", "allowed_policies": ("exact", "a100-tf32-mma/v1"), "executable": EXE}

        # All legacy printers have been removed, so exercise the unconditional assurance
        # gate against a synthetic "unverified" assurance label across Session(), derived
        # sessions, and Session.replay().
        def lowered():
            return Session(
                DIRECT_RNE_GEMM_MLIR, DIRECT_RNE_CONTRACT, allowed_policies=("exact", "tf32-rne/v1"),
                executable=EXE,
            ).lower("gemm", "contraction.ordered_fp32_tiles", integers=[128, 128, 16, 32, 64, 4, 2]).lower(
                "gemm", "contraction.strided_leaf", variant="direct_rne", grid=16)

        def refused(call):
            with self.assertRaises(Rejected) as caught:
                call()
            self.assertEqual(caught.exception.code, "unverified_emission")

        orig_request = Session._request_emission

        def fake_unverified_request(self_sess, stage, *, argument_metadata, min_blocks_per_sm):
            ans = dict(orig_request(self_sess, stage, argument_metadata=argument_metadata, min_blocks_per_sm=min_blocks_per_sm))
            ans["emission_assurance"] = {"label": "unverified"}
            return ans

        default_sess = lowered()
        replayed_default = Session.replay(
            DIRECT_RNE_GEMM_MLIR, DIRECT_RNE_CONTRACT, default_sess.recipe(), executable=EXE)

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            with patch.object(Session, "_request_emission", fake_unverified_request):
                for session in (default_sess, replayed_default):
                    self.assertEqual(session.emission_assurance("gemm"), {"label": "unverified"})
                    refused(lambda: session.emit_one("gemm"))
                    refused(session.emit)
                    refused(session.mlir)
                    refused(lambda: session.build(root / "fresh"))
            # Generic normalized-printer text (argument_metadata="none") passes.
            gen = Session(exported.mlir, exported.contract, **options).lower(
                sid, "contraction.tf32_wgmma", at=[], integers=[16], strings=["wide"], policy="a100-tf32-mma/v1")
            self.assertEqual(gen.emission_assurance(sid, argument_metadata="none"), {"label": "general"})
            self.assertTrue(gen.emit_one(sid, argument_metadata="none"))
            gen.build(root / "general", argument_metadata="none")
        # Hopper direct_rne prints the S3 phased composite, so it passes.
        native = lowered()
        self.assertEqual(native.emission_assurance("gemm")["label"], "async-sync-proved")
        self.assertIn("drg_labelled_native_with_store_proved", native.emission_assurance("gemm")["theorem"])
        self.assertTrue(native.emit_one("gemm"))
        # The no-premise guarded TF32 GEMM prints a proved text, so it passes.
        tf32 = Session(exported.mlir, exported.contract, target="a100@v0", allowed_policies=("exact", "a100-tf32-mma/v1"),
                       executable=EXE).lower(
            sid, "contraction.tf32_mma_gemm", at=[], integers=[4], policy="a100-tf32-mma/v1")
        self.assertEqual(tf32.emission_assurance(sid)["label"], "async-sync-proved")
        self.assertTrue(tf32.emit_one(sid))
        # Hopper tf32_wgmma ["tma"] prints a proved Option S composite (#1706 Wave 3), so it passes by default.
        tma = Session(exported.mlir, exported.contract, **options).lower(
            sid, "contraction.tf32_wgmma", at=[], integers=[16], strings=["tma"], policy="a100-tf32-mma/v1")
        self.assertEqual(tma.emission_assurance(sid)["label"], "async-sync-proved")
        self.assertIn("wgcs_emit_tma_proved", tma.emission_assurance(sid)["theorem"])
        self.assertTrue(tma.emit_one(sid))
        # Hopper tf32_wgmma ["wide"] prints a proved two-ring composite (#1706 Wave 3 Slice 4), so it passes by default.
        wide = Session(exported.mlir, exported.contract, **options).lower(
            sid, "contraction.tf32_wgmma", at=[], integers=[16], strings=["wide"], policy="a100-tf32-mma/v1")
        self.assertEqual(wide.emission_assurance(sid)["label"], "async-sync-proved")
        self.assertIn("wgcs_emit_wide_proved", wide.emission_assurance(sid)["theorem"])
        self.assertTrue(wide.emit_one(sid))

    def test_contraction_passes_exact_and_tf32(self):
        sh = LayoutShape(128, 128, 16, "l1_fp32_nn")
        exp = export_l1_kernel(sh.source(), sh.contract(), name="fp32_gemm")
        sid = exp.stage_hints[0].stage_id

        # ordered_fp32_tiles (exact) on a100 and h100
        for profile in ("a100@v0", "h100@v0"):
            s = exp.open_session(target=profile, executable=EXE)
            s2 = s.lower(sid, "contraction.ordered_fp32_tiles", at=[], integers=[64, 128, 8, 32, 64, 4, 1])
            self.assertEqual(s2.stages()[0].state, "lowered")
            self.assertIn(b"gpu.func", s2.emit_one(sid, argument_metadata="none"))
            rep = Session.replay(exp.mlir, exp.contract, s2.recipe(), executable=EXE)
            self.assertEqual(rep.candidate_identity, s2.candidate_identity)

        # ordered_fp32_tiles_balanced (exact)
        s_bal = exp.open_session(target="h100@v0", executable=EXE).lower(
            sid,
            "contraction.ordered_fp32_tiles_balanced",
            at=[],
            integers=[64, 128, 8, 32, 64, 4, 3, 1, 64, 64, 32, 32, 4],
        )
        self.assertEqual(s_bal.stages()[0].state, "lowered")

        # tf32_mma_gemm (a100 and h100) and tf32_wgmma (h100 only, rejected on a100)
        sh_tf = Tf32Shape(256, 256, 64, "l1_tf32_nn")
        exp_tf = export_l1_kernel(sh_tf.source(), sh_tf.contract(), name="tf32_gemm", policy="a100-tf32-mma/v1")
        sid_tf = exp_tf.stage_hints[0].stage_id
        for profile in ("a100@v0", "h100@v0"):
            stf = exp_tf.open_session(target=profile, executable=EXE)
            stf2 = stf.lower(sid_tf, "contraction.tf32_mma_gemm", at=[], integers=[4], policy="a100-tf32-mma/v1")
            self.assertEqual(stf2.stages()[0].state, "lowered")

        s_wg = exp_tf.open_session(target="h100@v0", executable=EXE).lower(
            sid_tf, "contraction.tf32_wgmma", at=[], integers=[16], strings=["tma"], policy="a100-tf32-mma/v1"
        )
        self.assertEqual(s_wg.stages()[0].state, "lowered")
        with self.assertRaises(Rejected) as ctx:
            exp_tf.open_session(target="a100@v0", executable=EXE).lower(
                sid_tf, "contraction.tf32_wgmma", at=[], integers=[16], strings=["tma"], policy="a100-tf32-mma/v1"
            )
        self.assertEqual(ctx.exception.code, "template_refused")

    def test_warp_passes_and_persistent_rnn(self):
        # 1. loop.warp_fold_tree
        gw_src = gemv_warp.source(4, 8, 1024, 1024, 1, False, (), name="gemv_w")
        gw_ct = gemv_warp.contract(4, 8, 1024, 1024, False)
        exp_gw = export_l1_kernel(gw_src, gw_ct, name="gemv_w")
        sid_gw = exp_gw.stage_hints[0].stage_id
        sgw = exp_gw.open_session(target="h100@v0", executable=EXE).lower(
            sid_gw, "loop.warp_fold_tree", at=[], integers=[32, 2]
        )
        self.assertEqual(sgw.stages()[0].state, "lowered")
        self.assertIn(b"gpu.func", sgw.emit_one(sid_gw, argument_metadata="none"))
        self.assertEqual(sgw.recipe()["steps"][0]["pass"], "loop.warp_fold_tree")

        # 2. loop.warp_row_softmax
        wsm_src = wsm_cases.source(4, 32, 8, 4, 1)
        wsm_ct = {
            "schema": "kcert.source-contract/v1",
            "buffers": [
                {
                    "argument": 0,
                    "alignment": 4,
                    "readable": True,
                    "writable": False,
                    "initialized": [{"start": ["view_offset", 0], "length": ["constant", 4 * 4 * 32]}],
                },
                {"argument": 1, "alignment": 4, "readable": False, "writable": True, "initialized": []},
            ],
            "scalars": [{"argument": 2, "lower": 0, "upper": 4}],
            "separations": [[0, 1]],
        }
        exp_wsm = export_l1_kernel(wsm_src, wsm_ct, name="wsm")
        sid_wsm = exp_wsm.stage_hints[0].stage_id
        swsm = exp_wsm.open_session(target="h100@v0", executable=EXE).lower(
            sid_wsm, "loop.warp_row_softmax", at=[], integers=[8, 2], strings=["tree"]
        )
        self.assertEqual(swsm.stages()[0].state, "lowered")
        self.assertIn(b"gpu.func", swsm.emit_one(sid_wsm, argument_metadata="none"))

        # 3. loop.warp_row_layernorm
        wln_src = wln_cases.source(4, 32, 8)
        wln_ct = {
            "schema": "kcert.source-contract/v1",
            "buffers": [
                {
                    "argument": 0,
                    "alignment": 4,
                    "readable": True,
                    "writable": False,
                    "initialized": [{"start": ["view_offset", 0], "length": ["constant", 4 * 4 * 32]}],
                },
                {
                    "argument": 1,
                    "alignment": 4,
                    "readable": True,
                    "writable": False,
                    "initialized": [{"start": ["view_offset", 1], "length": ["constant", 4 * 32]}],
                },
                {
                    "argument": 2,
                    "alignment": 4,
                    "readable": True,
                    "writable": False,
                    "initialized": [{"start": ["view_offset", 2], "length": ["constant", 4 * 32]}],
                },
                {"argument": 3, "alignment": 4, "readable": False, "writable": True, "initialized": []},
            ],
            "scalars": [{"argument": 4, "lower": 0, "upper": 4}],
            "separations": [[0, 3], [1, 3], [2, 3]],
        }
        exp_wln = export_l1_kernel(wln_src, wln_ct, name="wln")
        sid_wln = exp_wln.stage_hints[0].stage_id
        swln = exp_wln.open_session(target="h100@v0", executable=EXE).lower(
            sid_wln, "loop.warp_row_layernorm", at=[], integers=[8, 2]
        )
        self.assertEqual(swln.stages()[0].state, "lowered")
        self.assertIn(b"gpu.func", swln.emit_one(sid_wln, argument_metadata="none"))

        # The recurrent loop reads back its sequence. The final hidden state only writes.
        from bench.kernelbench.l3.b3_source import b3_source

        for kind in ("lstm", "gru"):
            with self.subTest(kind=kind):
                src, contract, caller = b3_source(2, 4, 16, 1, 1, kind=kind)
                for buffer in contract["buffers"]:
                    buffer["alignment"] = 256
                contract["buffers"][7].update(readable=False, initialized=[])
                if kind == "gru":
                    for slot in (4, 6):
                        contract["buffers"][slot].update(readable=False, writable=False, initialized=[])
                exp = export_l1_kernel(src, contract, name="rnn")
                session = exp.open_session(target="h100@v0", executable=EXE)
                stage = session.stages()[0].id
                lowered = session.lower(stage, "loop.persistent_rnn", at=[], integers=[1, 1, 32])
                self.assertEqual(lowered.stages()[0].state, "lowered")
                replay = Session.replay(exp.mlir, exp.contract, lowered.recipe(), executable=EXE)
                self.assertEqual(replay.candidate_identity, lowered.candidate_identity)
                emission = lowered.emit_one(stage)
                self.assertEqual(emission, lowered.emit_one(stage, argument_metadata="none"))
                self.assertIn(b"gpu.barrier", emission)
                self.assertIn(b"atom.add.release.gpu.global.u32", emission)
                self.assertEqual(emission.count(b"%kgrid_counter: memref<1xi32>"), 1)
                self.assertIn(b"nvvm.minctasm = 1 : i32", lowered.emit_one(stage, min_blocks_per_sm=1))
                # The grid barrier is the proved term of emit/GridBarrierPrinter.v (#1705).
                proved = {"label": "proved", "theorem": "Kcert.Analyses.grid.GridBarrierProtocol.grid_barrier_term_launch",
                          "supporting": "Kcert.Analyses.grid.GridBarrierProtocol.grid_barrier_term_premise, "
                                        "Kcert.Spec.target.GridBarrierTerm.bar_sync_releases_block"}
                for metadata in ("contract-facts", "none"):
                    self.assertEqual(lowered.emission_assurance(stage, argument_metadata=metadata), proved)
                self.assertEqual(lowered.emission_assurance(stage, min_blocks_per_sm=1),
                                 dict(proved, label="proved+occupancy-hint"))
                self.assertEqual(session.emission_assurance(stage)["label"], "general")
                self.assertTrue(lowered.validate_caller(caller))
                aliased = copy.deepcopy(caller)
                aliased["arguments"][7] = aliased["arguments"][3]
                self.assertFalse(lowered.validate_caller(aliased))
                with tempfile.TemporaryDirectory() as directory:
                    receipt = lowered.build(directory)
                    launch, = prepare_launch_plan(receipt.manifest_path).stages
                    self.assertTrue(launch.cooperative)
                    self.assertEqual(launch.argument_abi, ("pointer",) * 8)
                    self.assertEqual(len(launch.bound_arguments), 8)


class ParameterValidationTests(unittest.TestCase):
    def test_parameter_and_target_rejections(self):
        s = Session(TWO_STAGE_MLIR, TWO_STAGE_CONTRACT, target="h100@v0", executable=EXE)

        # Invalid ergonomic kwargs
        with self.assertRaises(Rejected) as ctx:
            s.lower("inc", "loop.parallelize", at="outer", unknown_param=1)
        self.assertEqual(ctx.exception.code, "invalid_params")

        # Mutually exclusive tile= / size= on loop.tile_serial
        with self.assertRaises(Rejected) as ctx:
            s.lower("inc", "loop.tile_serial", at="outer", tile=4, size=4)
        self.assertEqual(ctx.exception.code, "invalid_params")

        # Unknown pass
        with self.assertRaises(Rejected) as ctx:
            s.lower("inc", "loop.nonexistent_pass", at="outer")
        self.assertEqual(ctx.exception.code, "pass_rejected")

        # Unknown stage ID
        with self.assertRaises(Rejected) as ctx:
            s.lower("missing_stage", "loop.parallelize", at="outer", grid=1, block=16)
        self.assertEqual(ctx.exception.code, "unknown_stage")

        # Unknown label
        with self.assertRaises(Rejected) as ctx:
            s.lower("inc", "loop.parallelize", at="missing_label", grid=1, block=16)
        self.assertEqual(ctx.exception.code, "unknown_target")

        # Missing at= on stage with nested loops is rejected as ambiguous_target
        s_nest = Session(
            ONLINE_SOFTMAX_ROW_MLIR,
            _simple_contract(["input", "output"]),
            target="h100@v0",
            executable=EXE,
        )
        with self.assertRaises(Rejected) as ctx:
            s_nest.lower("s_max", "loop.parallelize", grid=1, block=16)
        self.assertEqual(ctx.exception.code, "ambiguous_target")

        # Policy not in allowed_policies
        with self.assertRaises(Rejected) as ctx:
            s.lower("inc", "loop.parallelize", at="outer", grid=1, block=16, policy="fp16-rounded-dot/v1")
        self.assertEqual(ctx.exception.code, "policy_not_allowed")

        # Unproved grid/block dimensions
        with self.assertRaises(Rejected) as ctx:
            s.lower("inc", "loop.parallelize", at="outer", grid=0, block=16)
        self.assertEqual(ctx.exception.code, "premise_missing")


class NumericalPoliciesTests(unittest.TestCase):
    def test_all_twelve_numerical_policies_and_target_gates(self):
        # 1. exact + exact-storage-bytes/v1 alias
        s_ex = Session(
            TWO_STAGE_MLIR,
            TWO_STAGE_CONTRACT,
            target="h100@v0",
            allowed_policies=("exact", "exact-storage-bytes/v1"),
            executable=EXE,
        ).lower("inc", "loop.parallelize", at="outer", grid=1, block=16, policy="exact")
        self.assertEqual(s_ex.stages()[0].policy, "exact")

        # 2. fp16-rounded-dot/v1 (parallel-half-dot-fp16 and tree variant)
        exp_q16 = export_quant_problem("awq_gemv", M=1, N=128, K=128, policy="fp16-rounded-dot/v1")
        gid16 = exp_q16.stage_hints[0].stage_id
        for p in ("parallel-half-dot-fp16", "parallel-half-dot-fp16-tree"):
            sq16 = exp_q16.open_session(target="h100@v0", executable=EXE).lower(
                gid16, p, at=[13, 2, 8], integers=[32], policy="fp16-rounded-dot/v1"
            )
            self.assertEqual(sq16.stages()[0].policy, "fp16-rounded-dot/v1")

        # 3. fp32-rounded-dot/v1
        exp_q32 = export_quant_problem("awq_gemv", variant="f16", M=1, N=128, K=128, policy="fp32-rounded-dot/v1")
        gid32 = exp_q32.stage_hints[0].stage_id
        sq32 = exp_q32.open_session(target="a100@v0", executable=EXE).lower(
            gid32, "loop.map_output_folds", at=[13], integers=[1, 32], policy="fp32-rounded-dot/v1"
        )
        self.assertEqual(sq32.stages()[0].policy, "fp32-rounded-dot/v1")

        # 4. fp32-reassociated-fma/v1 allowed_policies gate
        s_fma = Session(
            TWO_STAGE_MLIR,
            TWO_STAGE_CONTRACT,
            target="h100@v0",
            allowed_policies=("exact", "fp32-reassociated-fma/v1"),
            executable=EXE,
        )
        self.assertIn("fp32-reassociated-fma/v1", s_fma._allowed_policies)
        with self.assertRaises(Rejected) as ctx:
            Session(TWO_STAGE_MLIR, TWO_STAGE_CONTRACT, target="h100@v0", executable=EXE).lower(
                "inc", "loop.parallelize", at="outer", grid=1, block=16, policy="fp32-reassociated-fma/v1"
            )
        self.assertEqual(ctx.exception.code, "policy_not_allowed")

        # 5. a100-mma-fp16/v1 accepted on a100@v0, rejected on h100@v0
        exp_mma16 = export_quant_problem("awq_gemv", variant="f16", M=1, N=128, K=128, policy="a100-mma-fp16/v1")
        gid_m16 = exp_mma16.stage_hints[0].stage_id
        s_a100 = exp_mma16.open_session(target="a100@v0", executable=EXE).lower(
            gid_m16, "loop.map_output_folds", at=[13], integers=[1, 32], policy="a100-mma-fp16/v1"
        )
        self.assertEqual(s_a100.stages()[0].policy, "a100-mma-fp16/v1")
        with self.assertRaises(Rejected) as ctx:
            exp_mma16.open_session(target="h100@v0", executable=EXE).lower(
                gid_m16, "floating.half-dot.fma", at=[13, 2, 8], integers=[32], policy="a100-mma-fp16/v1"
            )
        self.assertEqual(ctx.exception.code, "stage_admission_rejected")

        # 6. a100-tf32-mma/v1 (contraction.tf32_mma_gemm on a100/h100; tf32_wgmma on h100 only)
        sh_tf = Tf32Shape(256, 256, 64, "l1_tf32_nn")
        exp_tf = export_l1_kernel(sh_tf.source(), sh_tf.contract(), name="tf32_pol", policy="a100-tf32-mma/v1")
        sid_tf = exp_tf.stage_hints[0].stage_id
        s_tf = exp_tf.open_session(target="a100@v0", executable=EXE).lower(
            sid_tf, "contraction.tf32_mma_gemm", at=[], integers=[4], policy="a100-tf32-mma/v1"
        )
        self.assertEqual(s_tf.stages()[0].policy, "a100-tf32-mma/v1")

        # 7. tf32-rne/v1 (direct_rne on h100@v0, rejected on a100@v0)
        s_rne = (
            Session(
                DIRECT_RNE_GEMM_MLIR,
                DIRECT_RNE_CONTRACT,
                target="h100@v0",
                allowed_policies=("exact", "tf32-rne/v1"),
                executable=EXE,
            )
            .lower("gemm", "contraction.ordered_fp32_tiles", integers=[128, 128, 16, 32, 64, 4, 2])
            .lower("gemm", "contraction.strided_leaf", variant="direct_rne", grid=16, policy="tf32-rne/v1")
        )
        self.assertEqual(s_rne.stages()[0].policy, "tf32-rne/v1")
        with self.assertRaises(Rejected) as ctx:
            (
                Session(
                    DIRECT_RNE_GEMM_MLIR,
                    DIRECT_RNE_CONTRACT,
                    target="a100@v0",
                    allowed_policies=("exact", "tf32-rne/v1"),
                    executable=EXE,
                )
                .lower("gemm", "contraction.ordered_fp32_tiles", integers=[128, 128, 16, 32, 64, 4, 2])
                .lower("gemm", "contraction.strided_leaf", variant="direct_rne", grid=16, policy="tf32-rne/v1")
            )
        self.assertEqual(ctx.exception.code, "template_refused")

        # 8. fp32-split-k/v1
        s_sk = Session(
            SPLIT_K_GEMM_MLIR,
            SPLIT_K_CONTRACT,
            target="h100@v0",
            allowed_policies=("exact", "fp32-split-k/v1"),
            executable=EXE,
        ).expand("gemm", via="split_k", slices=2, m=4, n=4, k=8, policy="fp32-split-k/v1")
        self.assertEqual(len(s_sk.stages()), 2)

        # 9. fp32-reassociated-conv/v1 (nhwc_layout + space_to_depth)
        s_nhwc = Session(
            NHWC_CONV_ACT_MLIR,
            NHWC_CONTRACT,
            target="h100@v0",
            allowed_policies=("exact", "fp32-reassociated-conv/v1"),
            executable=EXE,
        ).expand("conv", via="nhwc_layout", b=1, ic=2, oc=2, h=4, w=4, kh=3, kw=3, policy="fp32-reassociated-conv/v1")
        self.assertGreaterEqual(len(s_nhwc.stages()), 2)
        s_s2d = Session(
            S2D_CONV_MLIR,
            S2D_CONTRACT,
            target="h100@v0",
            allowed_policies=("exact", "fp32-reassociated-conv/v1"),
            executable=EXE,
        ).expand(
            "conv",
            via="space_to_depth",
            b=1,
            ic=1,
            oc=2,
            h=4,
            w=4,
            kh=2,
            kw=2,
            s=2,
            policy="fp32-reassociated-conv/v1",
        )
        self.assertEqual(len(s_s2d.stages()), 3)

        # 10. fp32-reassociated-stats/v1
        s_bn = Session(
            BN_STATS_MLIR,
            BN_STATS_CONTRACT,
            target="h100@v0",
            allowed_policies=("exact", "fp32-reassociated-stats/v1"),
            executable=EXE,
        ).expand(
            "stats",
            via="bn_split_stats",
            split=2,
            c=2,
            d=8,
            chunking="contiguous",
            moments="two_pass",
            policy="fp32-reassociated-stats/v1",
        )
        self.assertEqual(len(s_bn.stages()), 4)

        # 11. fp32-winograd-f2x2/v1
        s_wg = Session(
            WINOGRAD_CONV_MLIR,
            WINOGRAD_CONTRACT,
            target="h100@v0",
            allowed_policies=("exact", "fp32-winograd-f2x2/v1"),
            executable=EXE,
        ).expand("conv", via="winograd_f2x2", mode="gemm", b=1, ic=1, oc=1, h=4, w=4, policy="fp32-winograd-f2x2/v1")
        self.assertEqual(len(s_wg.stages()), 4)

        # 12. fp32-online-softmax/v1
        s_osm = Session(
            ONLINE_SOFTMAX_ROW_MLIR,
            _simple_contract(["input", "output"]),
            target="h100@v0",
            allowed_policies=("exact", "fp32-online-softmax/v1"),
            executable=EXE,
        ).lower(["s_max", "s_sum", "s_norm"], "attention.online_softmax", mode="row", policy="fp32-online-softmax/v1")
        self.assertEqual(s_osm.stages()[0].policy, "fp32-online-softmax/v1")


class AdmissionCapabilitiesTests(unittest.TestCase):
    def _admit(self, mlir: str, roles: list[str], *, target: str = "h100@v0") -> Session:
        return Session(mlir, _simple_contract(roles), target=target, executable=EXE)

    def test_shifts_and_out_of_range_rejection(self):
        ok_mlir = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%in: memref<16xi32>, %out: memref<16xi32>) {
    func.call @s(%in, %out) {kcert.stage = "s"} : (memref<16xi32>, memref<16xi32>) -> ()
    return
  }
  func.func @s(%in: memref<16xi32>, %out: memref<16xi32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    %k1 = arith.constant 1 : i32
    scf.for %i = %c0 to %c16 step %c1 {
      %v = memref.load %in[%i] : memref<16xi32>
      %s1 = arith.shli %v, %k1 : i32
      %s2 = arith.shrui %s1, %k1 : i32
      %s3 = arith.shrsi %s2, %k1 : i32
      memref.store %s3, %out[%i] : memref<16xi32>
    }
    return
  }
}"""
        self.assertEqual(self._admit(ok_mlir, ["input", "output"]).stages()[0].id, "s")
        bad_mlir = ok_mlir.replace("%k1 = arith.constant 1 : i32", "%k1 = arith.constant 32 : i32")
        with self.assertRaises(Rejected) as ctx:
            self._admit(bad_mlir, ["input", "output"])
        self.assertEqual(ctx.exception.code, "stage_admission_rejected")

    def test_int_to_float_and_unsigned_index_and_rejections(self):
        i2f_mlir = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%in: memref<16xi32>, %out: memref<16xf32>) {
    func.call @s(%in, %out) {kcert.stage = "s"} : (memref<16xi32>, memref<16xf32>) -> ()
    return
  }
  func.func @s(%in: memref<16xi32>, %out: memref<16xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    scf.for %i = %c0 to %c16 step %c1 {
      %v = memref.load %in[%i] : memref<16xi32>
      %sf = arith.sitofp %v : i32 to f32
      %idx_i32 = arith.index_cast %i : index to i32
      %uf = arith.uitofp %idx_i32 : i32 to f32
      %sum = arith.addf %sf, %uf : f32
      memref.store %sum, %out[%i] : memref<16xf32>
    }
    return
  }
}"""
        self.assertEqual(self._admit(i2f_mlir, ["input", "output"]).stages()[0].id, "s")

        u_mlir = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%in: memref<16xi32>, %out: memref<16xi32>) {
    func.call @s(%in, %out) {kcert.stage = "s"} : (memref<16xi32>, memref<16xi32>) -> ()
    return
  }
  func.func @s(%in: memref<16xi32>, %out: memref<16xi32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c3 = arith.constant 3 : index
    %c5 = arith.constant 5 : index
    %c16 = arith.constant 16 : index
    scf.for %i = %c0 to %c16 step %c1 {
      %q = arith.divui %i, %c3 : index
      %r = arith.remui %q, %c5 : index
      %v = memref.load %in[%r] : memref<16xi32>
      memref.store %v, %out[%i] : memref<16xi32>
    }
    return
  }
}"""
        self.assertEqual(self._admit(u_mlir, ["input", "output"]).stages()[0].id, "s")
        bad_div0 = u_mlir.replace("%c3 = arith.constant 3 : index", "%c3 = arith.constant 0 : index")
        with self.assertRaises(Rejected) as ctx:
            self._admit(bad_div0, ["input", "output"])
        self.assertEqual(ctx.exception.code, "stage_admission_rejected")

    def test_multi_carry_for_and_multi_result_if(self):
        mc_mlir = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%in: memref<16xf32>, %out: memref<16xf16>) {
    func.call @s(%in, %out) {kcert.stage = "s"} : (memref<16xf32>, memref<16xf16>) -> ()
    return
  }
  func.func @s(%in: memref<16xf32>, %out: memref<16xf16>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c4 = arith.constant 4 : index
    %c16 = arith.constant 16 : index
    %zf16 = arith.constant 0.0 : f16
    %zf32 = arith.constant 0.0 : f32
    %false = arith.constant false
    %true = arith.constant true
    scf.for %i = %c0 to %c16 step %c1 {
      %v = memref.load %in[%i] : memref<16xf32>
      %cond = arith.cmpi ult, %i, %c4 : index
      %rf, %rb = scf.if %cond -> (f32, i1) {
        scf.yield %zf32, %false : f32, i1
      } else {
        scf.yield %v, %true : f32, i1
      }
      %ch, %cb = scf.for %j = %c0 to %c2 step %c1 iter_args(%ah = %zf16, %ab = %rb) -> (f16, i1) {
        %h = arith.truncf %rf : f32 to f16
        %nh = arith.addf %ah, %h : f16
        %nb = arith.xori %ab, %true : i1
        scf.yield %nh, %nb : f16, i1
      }
      %sel = arith.select %cb, %ch, %zf16 : f16
      memref.store %sel, %out[%i] : memref<16xf16>
    }
    return
  }
}"""
        self.assertEqual(self._admit(mc_mlir, ["input", "output"]).stages()[0].id, "s")

    def test_fp32_math_profiles_and_fastmath_rejection(self):
        def mk(op_line: str) -> str:
            return f"""
module attributes {{kcert.schema = "kcert.program/v1"}} {{
  func.func @pipeline(%in: memref<16xf32>, %out: memref<16xf32>) {{
    func.call @s(%in, %out) {{kcert.stage = "s"}} : (memref<16xf32>, memref<16xf32>) -> ()
    return
  }}
  func.func @s(%in: memref<16xf32>, %out: memref<16xf32>) {{
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    scf.for %i = %c0 to %c16 step %c1 {{
      %v = memref.load %in[%i] : memref<16xf32>
      {op_line}
      memref.store %y, %out[%i] : memref<16xf32>
    }}
    return
  }}
}}"""

        self._admit(mk('%y = math.exp %v {kcert.arithmetic = "fp32-exp-software/v2"} : f32'), ["input", "output"])
        self._admit(mk('%y = math.exp %v {kcert.arithmetic = "fp32-exp-approx/v1"} : f32'), ["input", "output"])
        self._admit(
            mk('%y = math.tanh %v {kcert.arithmetic = "h100-tanh-fp32/v1"} : f32'),
            ["input", "output"],
            target="h100@v0",
        )
        with self.assertRaises(Rejected) as ctx:
            self._admit(
                mk('%y = math.tanh %v {kcert.arithmetic = "h100-tanh-fp32/v1"} : f32'),
                ["input", "output"],
                target="a100@v0",
            )
        self.assertEqual(ctx.exception.code, "stage_admission_rejected")

        with self.assertRaises(Rejected):
            self._admit(
                mk('%y = math.exp %v fastmath<afn> {kcert.arithmetic = "fp32-exp-approx/v1"} : f32'),
                ["input", "output"],
            )


class MetadataAndOccupancyTests(unittest.TestCase):
    def test_argument_metadata_modes_and_min_blocks_per_sm(self):
        s = Session(TWO_STAGE_MLIR, TWO_STAGE_CONTRACT, target="h100@v0", executable=EXE)
        s_low = s.lower("inc", "loop.parallelize", at="outer", grid=1, block=16)

        # Invalid metadata rejected before emission
        with self.assertRaises(Rejected) as ctx:
            s_low.emit_one("inc", argument_metadata="bogus-mode")
        self.assertEqual(ctx.exception.code, "invalid_metadata")

        # Valid metadata recipes and nvvm.minctasm interaction
        ir_none = s_low.emit_one("inc", argument_metadata="none", min_blocks_per_sm=2)
        self.assertNotIn(b"nvvm.minctasm", ir_none)
        self.assertNotIn(b"llvm.noalias", ir_none)

        ir_noalias = s_low.emit_one("inc", argument_metadata="contract-noalias", min_blocks_per_sm=2)
        self.assertIn(b"nvvm.minctasm = 2 : i32", ir_noalias)
        self.assertIn(b"llvm.noalias", ir_noalias)

        ir_bounds = s_low.emit_one("inc", argument_metadata="contract-bounds", min_blocks_per_sm=1)
        self.assertIn(b"nvvm.minctasm = 1 : i32", ir_bounds)
        self.assertNotIn(b"llvm.noalias", ir_bounds)

        ir_facts = s_low.emit_one("inc", argument_metadata="contract-facts", min_blocks_per_sm=32)
        self.assertIn(b"nvvm.minctasm = 32 : i32", ir_facts)
        self.assertIn(b"llvm.noalias", ir_facts)

        # Out-of-range occupancy bounds rejected cleanly
        for bad_mb in (0, -1, 33):
            with self.assertRaises(Rejected) as ctx:
                s_low.emit_one("inc", argument_metadata="contract-facts", min_blocks_per_sm=bad_mb)
            self.assertEqual(ctx.exception.code, "emission_rejected")

        # Session.build records argument_metadata and emitted files
        s_both = s_low.lower("dbl", "loop.parallelize", at="outer", grid=1, block=16)
        with tempfile.TemporaryDirectory() as td:
            receipt = s_both.build(Path(td), argument_metadata="contract-bounds", min_blocks_per_sm=4)
            manifest = json.loads(receipt.manifest_path.read_text())
            self.assertEqual(manifest["argument_metadata"], "contract-bounds")
            self.assertEqual(len(manifest["stages"]), 2)
            for st in manifest["stages"]:
                self.assertIn(b"nvvm.minctasm = 4 : i32", Path(st["artifact"]).read_bytes())


if __name__ == "__main__":
    unittest.main()
