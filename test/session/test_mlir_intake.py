"""Phase 1 intake tests: @pipeline, memref.alloc, memref.subview, PScaledArg, L1 shorthand, auto-witness."""
from __future__ import annotations

import os
from pathlib import Path
import struct
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

import kcert
from kcert import Rejected, Session

EXE = Path(os.environ.get("KCERT_SOURCE_CORE", ROOT / "outputs/public/source_core"))


PIPELINE_BASIC_MLIR = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<8xi32>, %out: memref<8xi32>, %rows: index) {
    %c4 = arith.constant 4 : index
    %count = arith.muli %rows, %c4 : index
    %t0 = memref.alloc() : memref<8xi32>
    func.call @inc(%x, %t0, %count) {kcert.stage = "inc"} : (memref<8xi32>, memref<8xi32>, index) -> ()
    func.call @dbl(%t0, %out, %count) {kcert.stage = "dbl"} : (memref<8xi32>, memref<8xi32>, index) -> ()
    return
  }

  func.func @inc(%a: memref<8xi32>, %b: memref<8xi32>, %n: index) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %k1 = arith.constant 1 : i32
    scf.for %i = %c0 to %n step %c1 {
      %v = memref.load %a[%i] : memref<8xi32>
      %r = arith.addi %v, %k1 : i32
      memref.store %r, %b[%i] : memref<8xi32>
    } {kcert.id = "elem"}
    return
  }

  func.func @dbl(%a: memref<8xi32>, %b: memref<8xi32>, %n: index) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %k2 = arith.constant 2 : i32
    scf.for %i = %c0 to %n step %c1 {
      %v = memref.load %a[%i] : memref<8xi32>
      %r = arith.muli %v, %k2 : i32
      memref.store %r, %b[%i] : memref<8xi32>
    } {kcert.id = "elem"}
    return
  }
}
"""

PIPELINE_BASIC_CONTRACT = {
    "schema": "kcert.program-contract/v1",
    "buffers": [
        {"argument": 0, "role": "input", "alignment": 16},
        {"argument": 1, "role": "output", "alignment": 16},
    ],
    "scalars": [
        {"argument": 2, "lower": 0, "upper": 2},
    ],
    "separations": [[0, 1]],
}


class MlirIntakeTests(unittest.TestCase):
    def test_multistage_pipeline_with_alloc_scaled_arg_and_auto_witness(self):
        s = Session(PIPELINE_BASIC_MLIR, PIPELINE_BASIC_CONTRACT, target="h100@v0", executable=EXE)
        self.assertEqual(s.generation, 0)
        self.assertTrue(len(s.problem_identity) == 32 or len(s.problem_identity) == 64)
        stages = s.stages()
        self.assertEqual([st.id for st in stages], ["inc", "dbl"])
        self.assertEqual([st.state for st in stages], ["serial", "serial"])
        self.assertEqual(stages[0].reads, ("x",))
        self.assertEqual(stages[0].writes, ("t0",))
        self.assertEqual(stages[1].reads, ("t0",))
        self.assertEqual(stages[1].writes, ("out",))
        # Producer provenance automatically derived: dbl reads t0 produced by inc
        summary = s.summary()
        self.assertEqual(summary["stages"][0]["producers"][0]["producer"], "caller")
        self.assertEqual(summary["stages"][1]["producers"][0]["producer"]["stage"], "inc")

        # Pretty-printed MLIR preserves kcert.program/v1 structure and labels
        printed = s.mlir()
        self.assertIn("func.func @pipeline", printed)
        self.assertIn("memref.alloc()", printed)
        self.assertIn("arith.muli", printed)
        self.assertIn('{kcert.id = "elem"}', printed)
        self.assertIn("func.func @inc", s.mlir("inc"))

        # Execute end-to-end on a concrete caller (rows=2 -> count=8)
        inp = list(struct.pack("<8i", 1, 2, 3, 4, 5, 6, 7, 8))
        caller = {
            "arguments": [
                {"allocation": 0, "offset": 0, "extent": 8, "stride": 1},
                {"allocation": 1, "offset": 0, "extent": 8, "stride": 1},
                {"integer": 2},
            ],
            "allocations": [
                {"identity": 0, "base": 1 << 36, "virtual_base": 1 << 36, "size": 32,
                 "live": True, "readable": True, "writable": False, "bytes": inp},
                {"identity": 1, "base": 2 << 36, "virtual_base": 2 << 36, "size": 32,
                 "live": True, "readable": False, "writable": True, "bytes": [0] * 32},
            ],
        }
        self.assertTrue(s.validate_caller(caller))
        obs = s.execute(caller)
        out_words = list(struct.unpack("<8i", bytes(obs["allocations"][1]["bytes"])))
        self.assertEqual(out_words, [(v + 1) * 2 for v in range(1, 9)])

    def test_scaled_arg_overflow_refused(self):
        # upper = 2^62, stride = 4 -> upper * stride = 2^64 >= 2^64 -> overflow!
        bad_contract = {
            "schema": "kcert.program-contract/v1",
            "buffers": [
                {"argument": 0, "role": "input", "alignment": 16},
                {"argument": 1, "role": "output", "alignment": 16},
            ],
            "scalars": [
                {"argument": 2, "lower": 0, "upper": (1 << 62)},
            ],
            "separations": [[0, 1]],
        }
        with self.assertRaises(Rejected) as ctx:
            Session(PIPELINE_BASIC_MLIR, bad_contract, target="h100@v0", executable=EXE)
        self.assertEqual(ctx.exception.code, "index_overflow")

    def test_subview_disjoint_vs_overlapping(self):
        disjoint_mlir = """
        module attributes {kcert.schema = "kcert.program/v1"} {
          func.func @pipeline(%x: memref<8xi32>, %out: memref<8xi32>) {
            %c4 = arith.constant 4 : index
            %t = memref.alloc() : memref<8xi32>
            %s0 = memref.subview %t[0][4][1] : memref<8xi32> to memref<4xi32, strided<[1], offset: 0>>
            %s1 = memref.subview %t[4][4][1] : memref<8xi32> to memref<4xi32, strided<[1], offset: 4>>
            %x0 = memref.subview %x[0][4][1] : memref<8xi32> to memref<4xi32, strided<[1], offset: 0>>
            %x1 = memref.subview %x[4][4][1] : memref<8xi32> to memref<4xi32, strided<[1], offset: 4>>
            func.call @copy4(%x0, %s0, %c4) {kcert.stage = "left"} : (memref<4xi32, strided<[1], offset: 0>>, memref<4xi32, strided<[1], offset: 0>>, index) -> ()
            func.call @copy4(%x1, %s1, %c4) {kcert.stage = "right"} : (memref<4xi32, strided<[1], offset: 4>>, memref<4xi32, strided<[1], offset: 4>>, index) -> ()
            func.call @copy8(%t, %out) {kcert.stage = "finish"} : (memref<8xi32>, memref<8xi32>) -> ()
            return
          }
          func.func @copy4(%a: memref<4xi32, strided<[1], offset: 0>>, %b: memref<4xi32, strided<[1], offset: 0>>, %n: index) {
            %c0 = arith.constant 0 : index
            %c1 = arith.constant 1 : index
            scf.for %i = %c0 to %n step %c1 {
              %v = memref.load %a[%i] : memref<4xi32, strided<[1], offset: 0>>
              memref.store %v, %b[%i] : memref<4xi32, strided<[1], offset: 0>>
            }
            return
          }
          func.func @copy8(%a: memref<8xi32>, %b: memref<8xi32>) {
            %c0 = arith.constant 0 : index
            %c1 = arith.constant 1 : index
            %c8 = arith.constant 8 : index
            scf.for %i = %c0 to %c8 step %c1 {
              %v = memref.load %a[%i] : memref<8xi32>
              memref.store %v, %b[%i] : memref<8xi32>
            }
            return
          }
        }
        """
        contract = {
            "schema": "kcert.program-contract/v1",
            "buffers": [
                {"argument": 0, "role": "input", "alignment": 16},
                {"argument": 1, "role": "output", "alignment": 16},
            ],
            "scalars": [],
            "separations": [[0, 1]],
        }
        # Note: @copy4 uses strided<[1], offset: 4> at call site; make two distinct typed helpers for mlir-opt type matching
        disjoint_mlir = disjoint_mlir.replace(
            'func.call @copy4(%x1, %s1, %c4) {kcert.stage = "right"} : (memref<4xi32, strided<[1], offset: 4>>, memref<4xi32, strided<[1], offset: 4>>, index) -> ()',
            'func.call @copy4_off4(%x1, %s1, %c4) {kcert.stage = "right"} : (memref<4xi32, strided<[1], offset: 4>>, memref<4xi32, strided<[1], offset: 4>>, index) -> ()',
        ).replace(
            "  func.func @copy8",
            """  func.func @copy4_off4(%a: memref<4xi32, strided<[1], offset: 4>>, %b: memref<4xi32, strided<[1], offset: 4>>, %n: index) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    scf.for %i = %c0 to %n step %c1 {
      %v = memref.load %a[%i] : memref<4xi32, strided<[1], offset: 4>>
      memref.store %v, %b[%i] : memref<4xi32, strided<[1], offset: 4>>
    }
    return
  }
  func.func @copy8""",
        )
        s = Session(disjoint_mlir, contract, target="h100@v0", executable=EXE)
        # Disjoint slices [0,4) and [4,8) of %t CAN be reordered!
        s_swapped = s.reorder("left", "right")
        self.assertEqual([st.id for st in s_swapped.stages()], ["right", "left", "finish"])

        # Overlapping slices [0,4) and [2,6) of %t MUST refuse reorder!
        overlap_mlir = disjoint_mlir.replace("offset: 4", "offset: 2").replace("%t[4][4][1]", "%t[2][4][1]").replace("%x[4][4][1]", "%x[2][4][1]")
        s_ov = Session(overlap_mlir, contract, target="h100@v0", executable=EXE)
        with self.assertRaises(Rejected) as ctx:
            s_ov.reorder("left", "right")
        self.assertEqual(ctx.exception.code, "aliasing_conflict")

    def test_single_func_and_legacy_gpu_func_shorthands(self):
        single_func = """
        module {
          func.func @add1(%x: memref<4xi32>, %y: memref<4xi32>, %n: index) {
            %c0 = arith.constant 0 : index
            %c1 = arith.constant 1 : index
            %k1 = arith.constant 1 : i32
            scf.for %i = %c0 to %n step %c1 {
              %v = memref.load %x[%i] : memref<4xi32>
              %r = arith.addi %v, %k1 : i32
              memref.store %r, %y[%i] : memref<4xi32>
            } {kcert.id = "main"}
            return
          }
        }
        """
        contract = {
            "schema": "kcert.program-contract/v1",
            "buffers": [
                {"argument": 0, "role": "input", "alignment": 4},
                {"argument": 1, "role": "output", "alignment": 4},
            ],
            "scalars": [{"argument": 2, "lower": 0, "upper": 4}],
            "separations": [[0, 1]],
        }
        s1 = Session(single_func, contract, target="a100@v0", executable=EXE)
        self.assertEqual([st.id for st in s1.stages()], ["add1"])

        legacy_gpu = """
        module attributes {gpu.container_module} {
          gpu.module @device {
            gpu.func @add1(%x: memref<4xi32>, %y: memref<4xi32>, %n: index) kernel {
              %c0 = arith.constant 0 : index
              %c1 = arith.constant 1 : index
              %k1 = arith.constant 1 : i32
              scf.for %i = %c0 to %n step %c1 {
                %v = memref.load %x[%i] : memref<4xi32>
                %r = arith.addi %v, %k1 : i32
                memref.store %r, %y[%i] : memref<4xi32>
              }
              gpu.return
            }
          }
        }
        """
        s2 = Session(legacy_gpu, contract, target="a100@v0", executable=EXE)
        self.assertEqual([st.id for st in s2.stages()], ["add1"])
        s2_low = s2.lower("add1", "loop.parallelize", grid=1, block=4)
        self.assertEqual(s2_low.stages()[0].state, "lowered")


if __name__ == "__main__":
    unittest.main()
