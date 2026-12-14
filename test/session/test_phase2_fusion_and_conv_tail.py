"""Phase 2 end-to-end CPU tests (#1551/#1553):
1. Multi-load T[i] same-index fusion + dead internal scratch parameter pruning (+ execute & replay).
2. Horizontal sibling loop fusion via="horizontal" (2-way, 3-way chaining, conflict refusal, execute & replay).
3. Conv2D + affine channel-indexed epilogue:
   - fused from 2 stages via SameIndexPrune nest fusion + scratch pruning, AND
   - lowered via contraction.ordered_fp32_conv_tail (verifying hoisted channel loads in emitted MLIR,
     execute bitwise equivalence, and Session.replay).
"""
from __future__ import annotations

import os
from pathlib import Path
import struct
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from kcert import Rejected, Session

EXE = Path(os.environ.get("KCERT_SOURCE_CORE", ROOT / "outputs/public-native/source_core"))


def _alloc(identity: int, raw: bytes, *, readable: bool, writable: bool) -> dict:
    base = (identity + 1) << 36
    return {
        "identity": identity,
        "base": base,
        "virtual_base": base,
        "size": len(raw),
        "live": True,
        "readable": readable,
        "writable": writable,
        "bytes": list(raw),
    }


def _pack_f32(vals: list[float]) -> bytes:
    return struct.pack(f"<{len(vals)}f", *vals)


def _unpack_f32(raw: list[int] | bytes) -> list[float]:
    b = bytes(raw)
    return list(struct.unpack(f"<{len(b) // 4}f", b))


def _pack_i32(vals: list[int]) -> bytes:
    return struct.pack(f"<{len(vals)}i", *vals)


def _unpack_i32(raw: list[int] | bytes) -> list[int]:
    b = bytes(raw)
    return list(struct.unpack(f"<{len(b) // 4}i", b))


# ---------------------------------------------------------------------------
# 1. Multi-load T[i] producer-consumer pipeline (loads T[i] 3 times!)
# ---------------------------------------------------------------------------
MULTILOAD_MLIR = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<16xf32>, %out: memref<16xf32>) {
    %c16 = arith.constant 16 : index
    %t0 = memref.alloc() : memref<16xf32>
    func.call @shift(%x, %t0, %c16) {kcert.stage = "shift"} : (memref<16xf32>, memref<16xf32>, index) -> ()
    func.call @poly(%t0, %out, %c16) {kcert.stage = "poly"} : (memref<16xf32>, memref<16xf32>, index) -> ()
    return
  }

  func.func @shift(%a: memref<16xf32>, %t: memref<16xf32>, %n: index) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %k = arith.constant 1.5 : f32
    scf.for %i = %c0 to %n step %c1 {
      %v = memref.load %a[%i] : memref<16xf32>
      %r = arith.addf %v, %k : f32
      memref.store %r, %t[%i] : memref<16xf32>
    } {kcert.id = "outer"}
    return
  }

  func.func @poly(%t: memref<16xf32>, %y: memref<16xf32>, %n: index) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    scf.for %i = %c0 to %n step %c1 {
      %v1 = memref.load %t[%i] : memref<16xf32>
      %v2 = memref.load %t[%i] : memref<16xf32>
      %sq = arith.mulf %v1, %v2 : f32
      %v3 = memref.load %t[%i] : memref<16xf32>
      %res = arith.addf %sq, %v3 : f32
      memref.store %res, %y[%i] : memref<16xf32>
    } {kcert.id = "outer"}
    return
  }
}
"""

MULTILOAD_CONTRACT = {
    "schema": "kcert.program-contract/v1",
    "buffers": [
        {"argument": 0, "role": "input", "alignment": 16},
        {"argument": 1, "role": "output", "alignment": 16},
    ],
    "scalars": [],
    "separations": [[0, 1]],
}


# ---------------------------------------------------------------------------
# 2. Horizontal sibling pipeline (3 independent branches sharing %x)
# ---------------------------------------------------------------------------
HORIZONTAL_MLIR = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<16xi32>, %y0: memref<16xi32>, %y1: memref<16xi32>, %y2: memref<16xi32>) {
    %c16 = arith.constant 16 : index
    func.call @add1(%x, %y0, %c16) {kcert.stage = "b0"} : (memref<16xi32>, memref<16xi32>, index) -> ()
    func.call @mul2(%x, %y1, %c16) {kcert.stage = "b1"} : (memref<16xi32>, memref<16xi32>, index) -> ()
    func.call @add3(%x, %y2, %c16) {kcert.stage = "b2"} : (memref<16xi32>, memref<16xi32>, index) -> ()
    return
  }

  func.func @add1(%a: memref<16xi32>, %b: memref<16xi32>, %n: index) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %k1 = arith.constant 1 : i32
    scf.for %i = %c0 to %n step %c1 {
      %v = memref.load %a[%i] : memref<16xi32>
      %r = arith.addi %v, %k1 : i32
      memref.store %r, %b[%i] : memref<16xi32>
    }
    return
  }

  func.func @mul2(%a: memref<16xi32>, %b: memref<16xi32>, %n: index) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %k2 = arith.constant 2 : i32
    scf.for %i = %c0 to %n step %c1 {
      %v = memref.load %a[%i] : memref<16xi32>
      %r = arith.muli %v, %k2 : i32
      memref.store %r, %b[%i] : memref<16xi32>
    }
    return
  }

  func.func @add3(%a: memref<16xi32>, %b: memref<16xi32>, %n: index) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %k3 = arith.constant 3 : i32
    scf.for %i = %c0 to %n step %c1 {
      %v = memref.load %a[%i] : memref<16xi32>
      %r = arith.addi %v, %k3 : i32
      memref.store %r, %b[%i] : memref<16xi32>
    }
    return
  }
}
"""

HORIZONTAL_CONTRACT = {
    "schema": "kcert.program-contract/v1",
    "buffers": [
        {"argument": 0, "role": "input", "alignment": 16},
        {"argument": 1, "role": "output", "alignment": 16},
        {"argument": 2, "role": "output", "alignment": 16},
        {"argument": 3, "role": "output", "alignment": 16},
    ],
    "scalars": [],
    "separations": [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]],
}


# ---------------------------------------------------------------------------
# 3. Conv2D (16 rows, 8 OC, 2 IC, 10x10 -> 8x8, 3x3) + affine channel epilogue
# ---------------------------------------------------------------------------
CONV_TAIL_FUSE_MLIR = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(
      %input: memref<400xf32>,
      %weight: memref<144xf32>,
      %scale: memref<8xf32>,
      %bias: memref<8xf32>,
      %output: memref<1024xf32>) {
    %c16 = arith.constant 16 : index
    %c1024 = arith.constant 1024 : index
    %t0 = memref.alloc() : memref<1024xf32>
    func.call @conv2d(%input, %weight, %t0, %c16) {kcert.stage = "conv"} :
      (memref<400xf32>, memref<144xf32>, memref<1024xf32>, index) -> ()
    func.call @affine_ep(%t0, %scale, %bias, %output, %c1024) {kcert.stage = "ep"} :
      (memref<1024xf32>, memref<8xf32>, memref<8xf32>, memref<1024xf32>, index) -> ()
    return
  }

  func.func @conv2d(%input: memref<400xf32>, %weight: memref<144xf32>, %output: memref<1024xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 8 : index
    %plane = arith.constant 100 : index
    %batch_stride = arith.constant 200 : index
    %out_length = arith.constant 64 : index
    %terms = arith.constant 18 : index
    %taps = arith.constant 9 : index
    %kernel_w = arith.constant 3 : index
    %out_w = arith.constant 8 : index
    %stride_h = arith.constant 10 : index
    %zero_float = arith.constant 0.0 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %out_channels : index
      %channel = arith.remui %r, %out_channels : index
      %base = arith.muli %batch, %batch_stride : index
      %weight_base = arith.muli %channel, %terms : index
      %out_base = arith.muli %r, %out_length : index
      scf.for %position = %zero to %out_length step %one {
        %sum = scf.for %t = %zero to %terms step %one iter_args(%acc = %zero_float) -> (f32) {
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
          %x = memref.load %input[%address] : memref<400xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<144xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        }
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<1024xf32>
      }
    }
    return
  }

  func.func @affine_ep(%t: memref<1024xf32>, %scale: memref<8xf32>, %bias: memref<8xf32>, %out: memref<1024xf32>, %n: index) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c8 = arith.constant 8 : index
    %f0 = arith.constant 0.0 : f32
    scf.for %i = %c0 to %n step %c1 {
      %v = memref.load %t[%i] : memref<1024xf32>
      %row = arith.divui %i, %c64 : index
      %ch = arith.remui %row, %c8 : index
      %sc = memref.load %scale[%ch] : memref<8xf32>
      %bi = memref.load %bias[%ch] : memref<8xf32>
      %scaled = arith.mulf %v, %sc : f32
      %shifted = arith.addf %scaled, %bi : f32
      %pos = arith.cmpf ogt, %shifted, %f0 : f32
      %relu = arith.select %pos, %shifted, %f0 : f32
      memref.store %relu, %out[%i] : memref<1024xf32>
    }
    return
  }
}
"""

CONV_TAIL_FUSE_CONTRACT = {
    "schema": "kcert.program-contract/v1",
    "buffers": [
        {"argument": 0, "role": "input", "alignment": 16},
        {"argument": 1, "role": "input", "alignment": 16},
        {"argument": 2, "role": "input", "alignment": 16},
        {"argument": 3, "role": "input", "alignment": 16},
        {"argument": 4, "role": "output", "alignment": 16},
    ],
    "scalars": [],
    "separations": [
        [0, 4], [1, 4], [2, 4], [3, 4],
    ],
}

# Dynamic-rows single-stage conv + affine epilogue (for fast CPU execute with rows=2)
CONV_TAIL_DYNAMIC_MLIR = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @conv_bn_relu(
      %input: memref<400xf32>,
      %weight: memref<144xf32>,
      %scale: memref<8xf32>,
      %bias: memref<8xf32>,
      %output: memref<1024xf32>,
      %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 8 : index
    %plane = arith.constant 100 : index
    %batch_stride = arith.constant 200 : index
    %out_length = arith.constant 64 : index
    %terms = arith.constant 18 : index
    %taps = arith.constant 9 : index
    %kernel_w = arith.constant 3 : index
    %out_w = arith.constant 8 : index
    %stride_h = arith.constant 10 : index
    %zero_float = arith.constant 0.0 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %out_channels : index
      %channel = arith.remui %r, %out_channels : index
      %base = arith.muli %batch, %batch_stride : index
      %weight_base = arith.muli %channel, %terms : index
      %out_base = arith.muli %r, %out_length : index
      scf.for %position = %zero to %out_length step %one {
        %sum = scf.for %t = %zero to %terms step %one iter_args(%acc = %zero_float) -> (f32) {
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
          %x = memref.load %input[%address] : memref<400xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<144xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        }
        %out_index = arith.addi %out_base, %position : index
        %row_idx = arith.divui %out_index, %out_length : index
        %ch_idx = arith.remui %row_idx, %out_channels : index
        %sc = memref.load %scale[%ch_idx] : memref<8xf32>
        %bi = memref.load %bias[%ch_idx] : memref<8xf32>
        %scaled = arith.mulf %sum, %sc : f32
        %shifted = arith.addf %scaled, %bi : f32
        %pos = arith.cmpf ogt, %shifted, %zero_float : f32
        %relu = arith.select %pos, %shifted, %zero_float : f32
        memref.store %relu, %output[%out_index] : memref<1024xf32>
      }
    }
    return
  }
}
"""

CONV_TAIL_DYNAMIC_CONTRACT = {
    "schema": "kcert.program-contract/v1",
    "buffers": [
        {"argument": 0, "role": "input", "alignment": 16},
        {"argument": 1, "role": "input", "alignment": 16},
        {"argument": 2, "role": "input", "alignment": 16},
        {"argument": 3, "role": "input", "alignment": 16},
        {"argument": 4, "role": "output", "alignment": 16},
    ],
    "scalars": [
        {"argument": 5, "lower": 0, "upper": 16},
    ],
    "separations": [
        [0, 4], [1, 4], [2, 4], [3, 4],
    ],
}

CONV_TILE = [8, 64, 8, 8, 64, 2, 1]


class Phase2FusionAndConvTailTests(unittest.TestCase):
    def test_multiload_same_index_fusion_and_scratch_pruning(self) -> None:
        s0 = Session(MULTILOAD_MLIR, contract=MULTILOAD_CONTRACT, executable=EXE)
        s1 = s0.fuse(["shift", "poly"], mode="drop", name="shift_poly")
        self.assertEqual([st.id for st in s1.stages()], ["shift_poly"])
        # Dead internal scratch %t0 was pruned from fused kernel parameters: only (%x, %n, %out) remain!
        fused_sym = s1._program["symbols"]["shift_poly"]
        self.assertEqual(len(fused_sym["parameters"]), 3)
        fused_stage = s1._program["stages"][0]
        self.assertNotIn(2, [a["buf"] for a in fused_stage["args"] if a["kind"] == "buffer"])

        x_vals = [float(i - 6) * 0.25 for i in range(16)]
        caller = {
            "arguments": [
                {"allocation": 0, "offset": 0, "extent": 16, "stride": 1},
                {"allocation": 1, "offset": 0, "extent": 16, "stride": 1},
            ],
            "allocations": [
                _alloc(0, _pack_f32(x_vals), readable=True, writable=False),
                _alloc(1, _pack_f32([0.0] * 16), readable=False, writable=True),
            ],
        }
        ref = s0.execute(caller, original=True)["allocations"]
        got = s1.execute(caller)["allocations"]
        self.assertEqual(got, ref)
        expected = [((v + 1.5) * (v + 1.5) + (v + 1.5)) for v in x_vals]
        for a, b in zip(_unpack_f32(got[1]["bytes"]), expected):
            self.assertAlmostEqual(a, b, places=5)

        replayed = Session.replay(
            MULTILOAD_MLIR,
            MULTILOAD_CONTRACT,
            s1.recipe(),
            executable=EXE,
        )
        self.assertEqual(replayed.stages()[0].stage_identity, s1.stages()[0].stage_identity)
        self.assertEqual(replayed.execute(caller)["allocations"], ref)

    def test_horizontal_fusion_two_way_three_way_and_conflict_rejection(self) -> None:
        s0 = Session(HORIZONTAL_MLIR, contract=HORIZONTAL_CONTRACT, executable=EXE)
        s2 = s0.fuse(["b0", "b1"], via="horizontal", name="b01")
        self.assertEqual([st.id for st in s2.stages()], ["b01", "b2"])
        # Shared %x and %n are deduplicated: (%x, %y0, %n, %y1) -> 4 params instead of 6!
        self.assertEqual(len(s2._program["symbols"]["b01"]["parameters"]), 4)

        # Chain 3-way horizontal fusion on multi-store body
        s3 = s0.fuse(["b0", "b1", "b2"], via="horizontal", name="all3")
        self.assertEqual([st.id for st in s3.stages()], ["all3"])
        self.assertEqual(len(s3._program["symbols"]["all3"]["parameters"]), 5)

        x_vals = [i * 3 - 5 for i in range(16)]
        caller = {
            "arguments": [
                {"allocation": 0, "offset": 0, "extent": 16, "stride": 1},
                {"allocation": 1, "offset": 0, "extent": 16, "stride": 1},
                {"allocation": 2, "offset": 0, "extent": 16, "stride": 1},
                {"allocation": 3, "offset": 0, "extent": 16, "stride": 1},
            ],
            "allocations": [
                _alloc(0, _pack_i32(x_vals), readable=True, writable=False),
                _alloc(1, _pack_i32([0] * 16), readable=False, writable=True),
                _alloc(2, _pack_i32([0] * 16), readable=False, writable=True),
                _alloc(3, _pack_i32([0] * 16), readable=False, writable=True),
            ],
        }
        ref = s0.execute(caller, original=True)["allocations"]
        got3 = s3.execute(caller)["allocations"]
        self.assertEqual(got3, ref)
        self.assertEqual(_unpack_i32(got3[1]["bytes"]), [v + 1 for v in x_vals])
        self.assertEqual(_unpack_i32(got3[2]["bytes"]), [v * 2 for v in x_vals])
        self.assertEqual(_unpack_i32(got3[3]["bytes"]), [v + 3 for v in x_vals])

        replayed = Session.replay(
            HORIZONTAL_MLIR,
            HORIZONTAL_CONTRACT,
            s3.recipe(),
            executable=EXE,
        )
        self.assertEqual(replayed.stages()[0].stage_identity, s3.stages()[0].stage_identity)
        self.assertEqual(replayed.execute(caller)["allocations"], ref)

        # Producer-consumer pair (RAW dependency on %t0) must be rejected by horizontal fusion
        s_dep = Session(MULTILOAD_MLIR, contract=MULTILOAD_CONTRACT, executable=EXE)
        with self.assertRaises(Rejected) as ctx:
            s_dep.fuse(["shift", "poly"], via="horizontal", name="bad_horiz")
        self.assertEqual(ctx.exception.code, "template_refused")

    def test_conv_tail_fusion_lowering_hoisted_emission_execute_and_replay(self) -> None:
        # Part A: Fuse 2-stage conv + affine channel-indexed epilogue via SameIndexPrune,
        # then lower via contraction.ordered_fp32_conv_tail and verify hoisted channel loads!
        s0 = Session(CONV_TAIL_FUSE_MLIR, contract=CONV_TAIL_FUSE_CONTRACT, executable=EXE)
        s1 = s0.fuse(["conv", "ep"], mode="drop", name="conv_bn_relu")
        self.assertEqual([st.id for st in s1.stages()], ["conv_bn_relu"])
        # Dead internal %t0 and dead %c1024 pruned -> only (%input, %weight, %c16, %scale, %bias, %output)
        self.assertEqual(len(s1._program["symbols"]["conv_bn_relu"]["parameters"]), 6)

        s2 = s1.lower("conv_bn_relu", "contraction.ordered_fp32_conv_tail", integers=CONV_TILE)
        self.assertEqual(s2.emission_assurance("conv_bn_relu")["label"], "async-sync-proved")
        emitted = s2.emit_one("conv_bn_relu", argument_metadata="contract-facts").decode("utf-8")
        # Verify hoisted channel-indexed memref.load (2 loads of memref<8xf32>) appears
        # inside row_setup BEFORE the column guard scf.if, and per-output epilogue ops inside it
        row_load_pos = emitted.index("memref<8xf32>, index) -> (f32)")
        ch_pos = emitted.rindex("arith.remui", 0, row_load_pos)
        sc_pos = emitted.index("scf.if", row_load_pos)
        row_setup_slice = emitted[ch_pos:sc_pos]
        self.assertEqual(row_setup_slice.count("memref.load"), 2)
        self.assertIn("memref<8xf32>", row_setup_slice)
        # Verify per-output epilogue ops appear inside column guard
        self.assertIn("arith.mulf", emitted[sc_pos:])
        self.assertIn("arith.addf", emitted[sc_pos:])
        self.assertIn("arith.cmpf", emitted[sc_pos:])
        self.assertIn("arith.select", emitted[sc_pos:])

        replayed_fuse = Session.replay(
            CONV_TAIL_FUSE_MLIR,
            CONV_TAIL_FUSE_CONTRACT,
            s2.recipe(),
            executable=EXE,
        )
        self.assertEqual(replayed_fuse.emit_one("conv_bn_relu", argument_metadata="contract-facts").decode("utf-8"), emitted)

        # Part B: Dynamic-rows conv + affine epilogue -> lower + CPU execute (rows=2) + replay!
        sd0 = Session(CONV_TAIL_DYNAMIC_MLIR, contract=CONV_TAIL_DYNAMIC_CONTRACT, executable=EXE)
        sd1 = sd0.lower("conv_bn_relu", "contraction.ordered_fp32_conv_tail", integers=CONV_TILE)
        self.assertEqual(sd1.emission_assurance("conv_bn_relu")["label"], "async-sync-proved")
        emitted_dyn = sd1.emit_one("conv_bn_relu", argument_metadata="contract-facts").decode("utf-8")
        self.assertIn("memref<8xf32>, index) -> (f32)", emitted_dyn)
        self.assertIn("arith.remui", emitted_dyn)

        x_vals = [float((i % 7) - 3) * 0.25 for i in range(400)]
        w_vals = [float((i % 5) - 2) * 0.5 for i in range(144)]
        scale_vals = [0.5 + 0.125 * c for c in range(8)]
        bias_vals = [-0.5 + 0.25 * c for c in range(8)]
        caller = {
            "arguments": [
                {"allocation": 0, "offset": 0, "extent": 400, "stride": 1},
                {"allocation": 1, "offset": 0, "extent": 144, "stride": 1},
                {"allocation": 2, "offset": 0, "extent": 8, "stride": 1},
                {"allocation": 3, "offset": 0, "extent": 8, "stride": 1},
                {"allocation": 4, "offset": 0, "extent": 1024, "stride": 1},
                {"integer": 2},
            ],
            "allocations": [
                _alloc(0, _pack_f32(x_vals), readable=True, writable=False),
                _alloc(1, _pack_f32(w_vals), readable=True, writable=False),
                _alloc(2, _pack_f32(scale_vals), readable=True, writable=False),
                _alloc(3, _pack_f32(bias_vals), readable=True, writable=False),
                _alloc(4, _pack_f32([0.0] * 1024), readable=False, writable=True),
            ],
        }
        ref_dyn = sd0.execute(caller, original=True)["allocations"]
        got_dyn = sd1.execute(caller)["allocations"]
        self.assertEqual(got_dyn, ref_dyn)
        out_vals = _unpack_f32(got_dyn[4]["bytes"])[: 2 * 64]
        self.assertTrue(all(v >= 0.0 for v in out_vals))
        self.assertTrue(any(v > 0.0 for v in out_vals))

        replayed_dyn = Session.replay(
            CONV_TAIL_DYNAMIC_MLIR,
            CONV_TAIL_DYNAMIC_CONTRACT,
            sd1.recipe(),
            executable=EXE,
        )
        self.assertEqual(replayed_dyn.emit_one("conv_bn_relu", argument_metadata="contract-facts").decode("utf-8"), emitted_dyn)


if __name__ == "__main__":
    unittest.main()
