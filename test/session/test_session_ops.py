"""Phase 1 session operations: immutability/branching, reorder, prune_dead, same_index fuse (flat+nest),
lower with at=None/label/path, label propagation, execute() equality, and mixed exact+TF32 provenance."""
from __future__ import annotations

import os
from pathlib import Path
import random
import struct
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from kcert import Rejected, Session

EXE = Path(os.environ.get("KCERT_SOURCE_CORE", ROOT / "outputs/public/source_core"))


TWO_STAGE_MLIR = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<16xi32>, %out: memref<16xi32>) {
    %c16 = arith.constant 16 : index
    %t0 = memref.alloc() : memref<16xi32>
    func.call @inc(%x, %t0, %c16) {kcert.stage = "inc"} : (memref<16xi32>, memref<16xi32>, index) -> ()
    func.call @dbl(%t0, %out, %c16) {kcert.stage = "dbl"} : (memref<16xi32>, memref<16xi32>, index) -> ()
    return
  }

  func.func @inc(%a: memref<16xi32>, %b: memref<16xi32>, %n: index) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %k1 = arith.constant 1 : i32
    scf.for %i = %c0 to %n step %c1 {
      %v = memref.load %a[%i] : memref<16xi32>
      %r = arith.addi %v, %k1 : i32
      memref.store %r, %b[%i] : memref<16xi32>
    } {kcert.id = "outer"}
    return
  }

  func.func @dbl(%a: memref<16xi32>, %b: memref<16xi32>, %n: index) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %k2 = arith.constant 2 : i32
    scf.for %i = %c0 to %n step %c1 {
      %v = memref.load %a[%i] : memref<16xi32>
      %r = arith.muli %v, %k2 : i32
      memref.store %r, %b[%i] : memref<16xi32>
    } {kcert.id = "outer"}
    return
  }
}
"""

TWO_STAGE_CONTRACT = {
    "schema": "kcert.program-contract/v1",
    "buffers": [
        {"argument": 0, "role": "input", "alignment": 16},
        {"argument": 1, "role": "output", "alignment": 16},
    ],
    "scalars": [],
    "separations": [[0, 1]],
}

DEAD_AND_INDEP_MLIR = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<4xi32>, %y: memref<4xi32>, %out1: memref<4xi32>, %out2: memref<4xi32>) {
    %c4 = arith.constant 4 : index
    %dead_buf = memref.alloc() : memref<4xi32>
    func.call @inc(%x, %out1, %c4) {kcert.stage = "branch_a"} : (memref<4xi32>, memref<4xi32>, index) -> ()
    func.call @inc(%y, %out2, %c4) {kcert.stage = "branch_b"} : (memref<4xi32>, memref<4xi32>, index) -> ()
    func.call @inc(%x, %dead_buf, %c4) {kcert.stage = "unused"} : (memref<4xi32>, memref<4xi32>, index) -> ()
    return
  }

  func.func @inc(%a: memref<4xi32>, %b: memref<4xi32>, %n: index) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %k1 = arith.constant 1 : i32
    scf.for %i = %c0 to %n step %c1 {
      %v = memref.load %a[%i] : memref<4xi32>
      %r = arith.addi %v, %k1 : i32
      memref.store %r, %b[%i] : memref<4xi32>
    } {kcert.id = "loop"}
    return
  }
}
"""

DEAD_AND_INDEP_CONTRACT = {
    "schema": "kcert.program-contract/v1",
    "buffers": [
        {"argument": 0, "role": "input", "alignment": 16},
        {"argument": 1, "role": "input", "alignment": 16},
        {"argument": 2, "role": "output", "alignment": 16},
        {"argument": 3, "role": "output", "alignment": 16},
    ],
    "scalars": [],
    "separations": [[0, 2], [0, 3], [1, 2], [1, 3], [2, 3]],
}


NEST_FUSION_MLIR = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<8xi32>, %out: memref<4xi32>) {
    %c2 = arith.constant 2 : index
    %c4 = arith.constant 4 : index
    %t = memref.alloc() : memref<4xi32>
    func.call @rowsum(%x, %t, %c2) {kcert.stage = "prod"} : (memref<8xi32>, memref<4xi32>, index) -> ()
    func.call @add1(%t, %out, %c4) {kcert.stage = "cons"} : (memref<4xi32>, memref<4xi32>, index) -> ()
    return
  }

  func.func @rowsum(%x: memref<8xi32>, %t: memref<4xi32>, %rows: index) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c4 = arith.constant 4 : index
    %z = arith.constant 0 : i32
    scf.for %r = %c0 to %rows step %c1 {
      %rbase = arith.muli %r, %c2 : index
      scf.for %c = %c0 to %c2 step %c1 {
        %acc = scf.for %k = %c0 to %c2 step %c1 iter_args(%s = %z) -> (i32) {
          %ko = arith.muli %k, %c4 : index
          %kb = arith.addi %ko, %rbase : index
          %xi = arith.addi %kb, %c : index
          %v = memref.load %x[%xi] : memref<8xi32>
          %ns = arith.addi %s, %v : i32
          scf.yield %ns : i32
        } {kcert.id = "k"}
        %oidx = arith.addi %rbase, %c : index
        memref.store %acc, %t[%oidx] : memref<4xi32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @add1(%a: memref<4xi32>, %b: memref<4xi32>, %n: index) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %k1 = arith.constant 1 : i32
    scf.for %i = %c0 to %n step %c1 {
      %v = memref.load %a[%i] : memref<4xi32>
      %r = arith.addi %v, %k1 : i32
      memref.store %r, %b[%i] : memref<4xi32>
    }
    return
  }
}
"""

NEST_FUSION_CONTRACT = {
    "schema": "kcert.program-contract/v1",
    "buffers": [
        {"argument": 0, "role": "input", "alignment": 16},
        {"argument": 1, "role": "output", "alignment": 16},
    ],
    "scalars": [],
    "separations": [[0, 1]],
}


def make_i32_caller(words: list[int]) -> dict:
    n = len(words)
    sz = n * 4
    return {
        "arguments": [
            {"allocation": 0, "offset": 0, "extent": n, "stride": 1},
            {"allocation": 1, "offset": 0, "extent": n, "stride": 1},
        ],
        "allocations": [
            {"identity": 0, "base": 1 << 36, "virtual_base": 1 << 36, "size": max(32, sz),
             "live": True, "readable": True, "writable": False,
             "bytes": list(struct.pack(f"<{n}i", *words)) + [0] * (max(32, sz) - sz)},
            {"identity": 1, "base": 2 << 36, "virtual_base": 2 << 36, "size": max(32, sz),
             "live": True, "readable": False, "writable": True, "bytes": [0] * max(32, sz)},
        ],
    }


class SessionOpsTests(unittest.TestCase):
    def test_immutability_and_branching_without_fork(self):
        s0 = Session(TWO_STAGE_MLIR, TWO_STAGE_CONTRACT, target="a100@v0", executable=EXE)
        # Branch A: fuse + parallelize
        s_a = s0.fuse(["inc", "dbl"], name="fused").lower("fused", "loop.parallelize", grid=1, block=16)
        # Branch B: lower unfused stages independently from the SAME s0 (no fork()!)
        s_b = (
            s0.lower("inc", "loop.parallelize", grid=1, block=16)
              .lower("dbl", "loop.parallelize", grid=1, block=16)
        )
        # Parent s0 is completely untouched
        self.assertEqual(s0.generation, 0)
        self.assertEqual([st.id for st in s0.stages()], ["inc", "dbl"])
        self.assertEqual([st.state for st in s0.stages()], ["serial", "serial"])
        # Branches diverged cleanly
        self.assertEqual([st.id for st in s_a.stages()], ["fused"])
        self.assertEqual(s_a.stages()[0].state, "lowered")
        self.assertEqual([st.id for st in s_b.stages()], ["inc", "dbl"])
        self.assertEqual([st.state for st in s_b.stages()], ["lowered", "lowered"])

        # Both branches match original generation-0 semantics bitwise on public buffers
        rng = random.Random(1551)
        for _ in range(4):
            caller = make_i32_caller([rng.randint(-1000, 1000) for _ in range(16)])
            ref = s0.execute(caller, original=True)["allocations"]
            self.assertEqual(s_a.execute(caller)["allocations"], ref)
            self.assertEqual(s_b.execute(caller)["allocations"], ref)

    def test_reorder_and_prune_dead(self):
        s0 = Session(DEAD_AND_INDEP_MLIR, DEAD_AND_INDEP_CONTRACT, target="a100@v0", executable=EXE)
        self.assertTrue(s0.stages()[2].dead)
        self.assertFalse(s0.stages()[0].dead)

        # Reorder independent stages branch_a and branch_b
        s1 = s0.reorder("branch_a", "branch_b")
        self.assertEqual([st.id for st in s1.stages()], ["branch_b", "branch_a", "unused"])

        # Automatic prune_dead drops `unused` (internal unread output)
        s2 = s1.prune_dead()
        self.assertEqual([st.id for st in s2.stages()], ["branch_b", "branch_a"])

        # Explicit prune_dead on a public-writing stage is refused
        with self.assertRaises(Rejected) as ctx:
            s2.prune_dead(["branch_a"])
        self.assertEqual(ctx.exception.code, "live_intermediate")

        # Reorder on RAW hazard is refused
        s_raw = Session(TWO_STAGE_MLIR, TWO_STAGE_CONTRACT, target="a100@v0", executable=EXE)
        with self.assertRaises(Rejected) as ctx2:
            s_raw.reorder("inc", "dbl")
        self.assertEqual(ctx2.exception.code, "aliasing_conflict")
        self.assertEqual(ctx2.exception.diagnostic["hazard"], "RAW")

    def test_fuse_drop_keep_inplace_and_custom_candidate(self):
        s0 = Session(TWO_STAGE_MLIR, TWO_STAGE_CONTRACT, target="a100@v0", executable=EXE)
        # Auto-inferred mode on dead internal t0 is "drop"
        s_drop = s0.fuse(["inc", "dbl"], name="fused_drop")
        self.assertEqual(s_drop.recipe()["steps"][0]["modes"], ["drop"])
        # Explicit keep
        s_keep = s0.fuse(["inc", "dbl"], name="fused_keep", mode="keep")
        self.assertEqual(s_keep.recipe()["steps"][0]["modes"], ["keep"])
        caller = make_i32_caller(list(range(16)))
        ref = s0.execute(caller, original=True)["allocations"]
        self.assertEqual(s_drop.execute(caller)["allocations"], ref)
        self.assertEqual(s_keep.execute(caller)["allocations"], ref)

        # In-place fusion: consumer overwrites %t0 in-place before final copy
        inplace_mlir = """
        module attributes {kcert.schema = "kcert.program/v1"} {
          func.func @pipeline(%x: memref<4xi32>, %out: memref<4xi32>) {
            %c4 = arith.constant 4 : index
            %t0 = memref.alloc() : memref<4xi32>
            func.call @inc(%x, %t0, %c4) {kcert.stage = "inc"} : (memref<4xi32>, memref<4xi32>, index) -> ()
            func.call @dbl_inplace(%t0, %c4) {kcert.stage = "dbl_ip"} : (memref<4xi32>, index) -> ()
            func.call @copy(%t0, %out, %c4) {kcert.stage = "copy"} : (memref<4xi32>, memref<4xi32>, index) -> ()
            return
          }
          func.func @inc(%a: memref<4xi32>, %b: memref<4xi32>, %n: index) {
            %c0 = arith.constant 0 : index
            %c1 = arith.constant 1 : index
            %k1 = arith.constant 1 : i32
            scf.for %i = %c0 to %n step %c1 {
              %v = memref.load %a[%i] : memref<4xi32>
              %r = arith.addi %v, %k1 : i32
              memref.store %r, %b[%i] : memref<4xi32>
            }
            return
          }
          func.func @dbl_inplace(%a: memref<4xi32>, %n: index) {
            %c0 = arith.constant 0 : index
            %c1 = arith.constant 1 : index
            %k2 = arith.constant 2 : i32
            scf.for %i = %c0 to %n step %c1 {
              %v = memref.load %a[%i] : memref<4xi32>
              %r = arith.muli %v, %k2 : i32
              memref.store %r, %a[%i] : memref<4xi32>
            }
            return
          }
          func.func @copy(%a: memref<4xi32>, %b: memref<4xi32>, %n: index) {
            %c0 = arith.constant 0 : index
            %c1 = arith.constant 1 : index
            scf.for %i = %c0 to %n step %c1 {
              %v = memref.load %a[%i] : memref<4xi32>
              memref.store %v, %b[%i] : memref<4xi32>
            }
            return
          }
        }
        """
        ip_contract = {
            "schema": "kcert.program-contract/v1",
            "buffers": [
                {"argument": 0, "role": "input", "alignment": 16},
                {"argument": 1, "role": "output", "alignment": 16},
            ],
            "scalars": [],
            "separations": [[0, 1]],
        }
        s_ip0 = Session(inplace_mlir, ip_contract, target="a100@v0", executable=EXE)
        s_ip1 = s_ip0.fuse(["inc", "dbl_ip"], name="inc_dbl_ip")
        self.assertEqual(s_ip1.recipe()["steps"][0]["modes"], ["inplace"])
        c4 = make_i32_caller([1, 2, 3, 4])
        self.assertEqual(s_ip1.execute(c4)["allocations"], s_ip0.execute(c4, original=True)["allocations"])

        # Custom candidate= MLIR: valid accepted, tampered body refused!
        good_cand = """
        module {
          func.func @custom_fused(%a: memref<16xi32>, %t: memref<16xi32>, %n1: index,
                                  %t2: memref<16xi32>, %out: memref<16xi32>, %n2: index) {
            %c0 = arith.constant 0 : index
            %c1 = arith.constant 1 : index
            %k1 = arith.constant 1 : i32
            %c0_b = arith.constant 0 : index
            %c1_b = arith.constant 1 : index
            %k2 = arith.constant 2 : i32
            scf.for %i = %c0 to %n1 step %c1 {
              %v = memref.load %a[%i] : memref<16xi32>
              %r1 = arith.addi %v, %k1 : i32
              %r2 = arith.muli %r1, %k2 : i32
              memref.store %r2, %out[%i] : memref<16xi32>
            }
            return
          }
        }
        """
        s_cust = s0.fuse(["inc", "dbl"], name="custom_fused", mode="drop", candidate=good_cand)
        self.assertEqual(s_cust.execute(caller)["allocations"], ref)

        bad_cand = good_cand.replace("arith.muli", "arith.addi")
        with self.assertRaises(Rejected):
            s0.fuse(["inc", "dbl"], name="bad_fused", mode="drop", candidate=bad_cand)

    def test_nest_same_index_fusion(self):
        s0 = Session(NEST_FUSION_MLIR, NEST_FUSION_CONTRACT, target="a100@v0", executable=EXE)
        s_fused = s0.fuse(["prod", "cons"], name="rowsum_add1")
        self.assertEqual([st.id for st in s_fused.stages()], ["rowsum_add1"])
        self.assertEqual(s_fused.recipe()["steps"][0]["modes"], ["drop"])
        caller = {
            "arguments": [
                {"allocation": 0, "offset": 0, "extent": 8, "stride": 1},
                {"allocation": 1, "offset": 0, "extent": 4, "stride": 1},
            ],
            "allocations": [
                {"identity": 0, "base": 1 << 36, "virtual_base": 1 << 36, "size": 32,
                 "live": True, "readable": True, "writable": False,
                 "bytes": list(struct.pack("<8i", 1, 2, 3, 4, 5, 6, 7, 8))},
                {"identity": 1, "base": 2 << 36, "virtual_base": 2 << 36, "size": 32,
                 "live": True, "readable": False, "writable": True, "bytes": [0] * 32},
            ],
        }
        ref = s0.execute(caller, original=True)["allocations"]
        got = s_fused.execute(caller)["allocations"]
        self.assertEqual(got, ref)
        out_words = list(struct.unpack("<4i", bytes(got[1]["bytes"][:16])))
        self.assertEqual(out_words, [7, 9, 11, 13])

    def test_lower_target_resolution_and_label_propagation(self):
        s0 = Session(TWO_STAGE_MLIR, TWO_STAGE_CONTRACT, target="a100@v0", executable=EXE)
        # 1. at=None resolves unambiguous single loop
        s1 = s0.lower("inc", "loop.parallelize", grid=1, block=4)
        # Label "outer" survived loop.parallelize (even though gpu.block_id/thread_id shifted its path!)
        lbls_after_par = s1.labels("inc")
        self.assertIn("outer", lbls_after_par)
        # 2. Target by label "outer" for loop.vectorize
        s2 = s1.lower("inc", "loop.vectorize", at="outer", width=4)
        lbls_after_vec = s2.labels("inc")
        self.assertIn("outer", lbls_after_vec)
        # 3. Target by raw path [3] on dbl
        s3 = s2.lower("dbl", "loop.parallelize", at=[3], grid=1, block=16)
        self.assertEqual(s3.stages()[1].state, "lowered")

        # Verify modeled execution still matches original
        caller = make_i32_caller(list(range(16)))
        self.assertEqual(s3.execute(caller)["allocations"], s0.execute(caller, original=True)["allocations"])

    def test_mixed_exact_and_tf32_policy_gate_and_provenance(self):
        f32_mlir = """
        module attributes {kcert.schema = "kcert.program/v1"} {
          func.func @pipeline(%x: memref<16xf32>, %out: memref<16xf32>) {
            %c16 = arith.constant 16 : index
            %t = memref.alloc() : memref<16xf32>
            func.call @prep(%x, %t, %c16) {kcert.stage = "prep"} : (memref<16xf32>, memref<16xf32>, index) -> ()
            func.call @work(%t, %out, %c16) {kcert.stage = "work"} : (memref<16xf32>, memref<16xf32>, index) -> ()
            return
          }
          func.func @prep(%a: memref<16xf32>, %b: memref<16xf32>, %n: index) {
            %c0 = arith.constant 0 : index
            %c1 = arith.constant 1 : index
            scf.for %i = %c0 to %n step %c1 {
              %v = memref.load %a[%i] : memref<16xf32>
              memref.store %v, %b[%i] : memref<16xf32>
            }
            return
          }
          func.func @work(%a: memref<16xf32>, %b: memref<16xf32>, %n: index) {
            %c0 = arith.constant 0 : index
            %c1 = arith.constant 1 : index
            scf.for %i = %c0 to %n step %c1 {
              %v = memref.load %a[%i] : memref<16xf32>
              memref.store %v, %b[%i] : memref<16xf32>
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
        # Default allowed_policies=("exact",) refuses a100-tf32-mma/v1
        s_strict = Session(f32_mlir, contract, target="h100@v0", executable=EXE)
        with self.assertRaises(Rejected) as ctx:
            s_strict.lower("work", "loop.parallelize", grid=1, block=16, policy="a100-tf32-mma/v1")
        self.assertEqual(ctx.exception.code, "policy_not_allowed")

        # Opting into allowed_policies=("exact", "a100-tf32-mma/v1") succeeds and tracks provenance + premises
        s_mixed = Session(
            f32_mlir,
            contract,
            target="h100@v0",
            allowed_policies=("exact", "a100-tf32-mma/v1"),
            executable=EXE,
        )
        s_mixed2 = s_mixed.lower("work", "loop.parallelize", grid=1, block=16, policy="a100-tf32-mma/v1")
        summary = s_mixed2.summary()
        self.assertEqual(summary["public_relation"], "mixed-budget/v1")
        self.assertEqual(summary["stages"][0]["policy"], "exact")
        self.assertEqual(summary["stages"][1]["policy"], "a100-tf32-mma/v1")
        self.assertEqual(summary["stages"][1]["producers"][0]["producer"]["stage"], "prep")
        self.assertIn("h100_mma_tf32_numerical_conformance", summary["device_premises"])


if __name__ == "__main__":
    unittest.main()
