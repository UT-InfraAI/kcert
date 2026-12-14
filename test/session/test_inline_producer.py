"""fuse.inline_producer (#1638): guarded producer inlining (form F3g) through Session.fuse(via="inline_producer").

1. A flat elementwise producer with a *runtime* bound inlined into a stencil consumer that reads each produced word
   twice (pairwise window): accepted, executes bitwise-equal to the pipeline, and replays.
2. Refusals: mode "keep", a producer that is not one flat loop, a consumer that does not read the intermediate.
3. The L2_3 normalize -> pool link (runtime bound rows*131072, 8-tap pooling window) is accepted.
4. Multi-consumer drop (part 2): one producer inlined into two consumers with a kept stage between them, in one
   checked step (fuse([producer, c1, c2])); refusals when a kept stage reads the intermediate or writes the
   producer's input; L2_3 bias -> {stats, norm_pool}.
5. Unguarded multi-consumer drop (part 2, form F3 at a runtime bound): every inlined index is proved below the
   producer's bound from the scaled-argument table, so the fused stages have no branch and no load of the
   intermediate, and the step records the slot facts as value_premises. A window with one unprovable consumer
   falls back to the guarded form.
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import struct
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from kcert import Rejected, Session  # noqa: E402

EXE = Path(os.environ.get("KCERT_SOURCE_CORE", ROOT / "outputs/public-native/source_core"))

STENCIL_MLIR = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<16xf32>, %out: memref<8xf32>, %n: index) {
    %t0 = memref.alloc() : memref<16xf32>
    func.call @affine(%x, %t0, %n) {kcert.stage = "affine"} : (memref<16xf32>, memref<16xf32>, index) -> ()
    func.call @pairs(%t0, %out, %n) {kcert.stage = "pairs"} : (memref<16xf32>, memref<8xf32>, index) -> ()
    return
  }

  func.func @affine(%a: memref<16xf32>, %t: memref<16xf32>, %n: index) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %k = arith.constant 1.5 : f32
    %h = arith.constant 0.5 : f32
    scf.for %i = %c0 to %n step %c1 {
      %v = memref.load %a[%i] : memref<16xf32>
      %m = arith.mulf %v, %h : f32
      %r = arith.addf %m, %k : f32
      memref.store %r, %t[%i] : memref<16xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @pairs(%t: memref<16xf32>, %o: memref<8xf32>, %n: index) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %half = arith.divui %n, %c2 : index
    scf.for %j = %c0 to %half step %c1 {
      %e = arith.muli %j, %c2 : index
      %f = arith.addi %e, %c1 : index
      %p = memref.load %t[%e] : memref<16xf32>
      %q = memref.load %t[%f] : memref<16xf32>
      %s = arith.addf %p, %q : f32
      memref.store %s, %o[%j] : memref<8xf32>
    } {kcert.id = "pair"}
    return
  }
}
"""

STENCIL_CONTRACT = {
    "schema": "kcert.program-contract/v1",
    "buffers": [
        {"argument": 0, "role": "input", "alignment": 16},
        {"argument": 1, "role": "output", "alignment": 16},
    ],
    "scalars": [{"argument": 2, "lower": 0, "upper": 16}],
    "separations": [[0, 1]],
}


def _alloc(identity: int, raw: bytes, *, readable: bool, writable: bool) -> dict:
    base = (identity + 1) << 36
    return {"identity": identity, "base": base, "virtual_base": base, "size": len(raw), "live": True,
            "readable": readable, "writable": writable, "bytes": list(raw)}


def _caller(n: int) -> dict:
    x = [float(i - 5) * 0.75 for i in range(16)]
    return {
        "arguments": [
            {"allocation": 0, "offset": 0, "extent": 16, "stride": 1},
            {"allocation": 1, "offset": 0, "extent": 8, "stride": 1},
            {"integer": n},
        ],
        "allocations": [
            _alloc(0, struct.pack("<16f", *x), readable=True, writable=False),
            _alloc(1, struct.pack("<8f", *([0.0] * 8)), readable=False, writable=True),
        ],
    }


MULTI_MLIR = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<16xf32>, %out: memref<8xf32>, %acc: memref<16xf32>, %n: index) {
    %u = memref.alloc() : memref<16xf32>
    %t0 = memref.alloc() : memref<16xf32>
    func.call @copy(%x, %u, %n) {kcert.stage = "copy"} : (memref<16xf32>, memref<16xf32>, index) -> ()
    func.call @affine(%u, %t0, %n) {kcert.stage = "affine"} : (memref<16xf32>, memref<16xf32>, index) -> ()
    func.call @pairs(%t0, %out, %n) {kcert.stage = "pairs"} : (memref<16xf32>, memref<8xf32>, index) -> ()
    func.call @KEPT(%x, %KEPT_OUT, %n) {kcert.stage = "kept"} : (memref<16xf32>, memref<16xf32>, index) -> ()
    func.call @shift(%t0, %acc, %n) {kcert.stage = "shift"} : (memref<16xf32>, memref<16xf32>, index) -> ()
    return
  }

  func.func @copy(%a: memref<16xf32>, %b: memref<16xf32>, %n: index) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    scf.for %i = %c0 to %n step %c1 {
      %v = memref.load %a[%i] : memref<16xf32>
      memref.store %v, %b[%i] : memref<16xf32>
    } {kcert.id = "copy"}
    return
  }

  func.func @twice(%a: memref<16xf32>, %b: memref<16xf32>, %n: index) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    scf.for %i = %c0 to %n step %c1 {
      %v = memref.load %a[%i] : memref<16xf32>
      %w = arith.addf %v, %v : f32
      memref.store %w, %b[%i] : memref<16xf32>
    } {kcert.id = "twice"}
    return
  }

  func.func @affine(%a: memref<16xf32>, %t: memref<16xf32>, %n: index) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %k = arith.constant 1.5 : f32
    %h = arith.constant 0.5 : f32
    scf.for %i = %c0 to %n step %c1 {
      %v = memref.load %a[%i] : memref<16xf32>
      %m = arith.mulf %v, %h : f32
      %r = arith.addf %m, %k : f32
      memref.store %r, %t[%i] : memref<16xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @pairs(%t: memref<16xf32>, %o: memref<8xf32>, %n: index) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %half = arith.divui %n, %c2 : index
    scf.for %j = %c0 to %half step %c1 {
      %e = arith.muli %j, %c2 : index
      %f = arith.addi %e, %c1 : index
      %p = memref.load %t[%e] : memref<16xf32>
      %q = memref.load %t[%f] : memref<16xf32>
      %s = arith.addf %p, %q : f32
      memref.store %s, %o[%j] : memref<8xf32>
    } {kcert.id = "pair"}
    return
  }

  func.func @shift(%t: memref<16xf32>, %o: memref<16xf32>, %n: index) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    scf.for %j = %c1 to %n step %c1 {
      %e = arith.subi %j, %c1 : index
      %p = memref.load %t[%e] : memref<16xf32>
      %q = memref.load %t[%j] : memref<16xf32>
      %s = arith.subf %q, %p : f32
      memref.store %s, %o[%j] : memref<16xf32>
    } {kcert.id = "shift"}
    return
  }
}
"""

# The kept stage between the two consumers: harmless (reads x, writes a fresh internal buffer), reads the
# intermediate, or overwrites the producer's input.
MULTI_OK = MULTI_MLIR.replace("@KEPT(%x, %KEPT_OUT", "@twice(%x, %v").replace(
    "%t0 = memref.alloc()", "%t0 = memref.alloc() : memref<16xf32>\n    %v = memref.alloc()", 1)
MULTI_READS_T = MULTI_MLIR.replace("@KEPT(%x, %KEPT_OUT", "@twice(%t0, %v").replace(
    "%t0 = memref.alloc()", "%t0 = memref.alloc() : memref<16xf32>\n    %v = memref.alloc()", 1)
MULTI_CLOBBERS_INPUT = MULTI_MLIR.replace("@KEPT(%x, %KEPT_OUT", "@twice(%x, %u")

# Both consumers read t0[j] for j < n only: provable against the producer's bound n.
RANGE_OK = MULTI_OK.replace("@pairs(%t0, %out, %n) {kcert.stage = \"pairs\"}", "@head(%t0, %out, %n) {kcert.stage = \"head\"}").replace(
    "  func.func @shift(", """  func.func @head(%t: memref<16xf32>, %o: memref<8xf32>, %n: index) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %m = arith.divui %n, %c2 : index
    scf.for %j = %c0 to %m step %c1 {
      %p = memref.load %t[%j] : memref<16xf32>
      %s = arith.addf %p, %p : f32
      memref.store %s, %o[%j] : memref<8xf32>
    } {kcert.id = "head"}
    return
  }

  func.func @scale(%t: memref<16xf32>, %o: memref<16xf32>, %n: index) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %k = arith.constant 3.0 : f32
    scf.for %j = %c0 to %n step %c1 {
      %m = arith.muli %j, %c1 : index
      %i = arith.addi %m, %c0 : index
      %p = memref.load %t[%i] : memref<16xf32>
      %s = arith.mulf %p, %k : f32
      memref.store %s, %o[%j] : memref<16xf32>
    } {kcert.id = "scale"}
    return
  }

  func.func @shift(""", 1).replace("@shift(%t0, %acc, %n) {kcert.stage = \"shift\"}", "@scale(%t0, %acc, %n) {kcert.stage = \"scale\"}")

MULTI_CONTRACT = {
    "schema": "kcert.program-contract/v1",
    "buffers": [
        {"argument": 0, "role": "input", "alignment": 16},
        {"argument": 1, "role": "output", "alignment": 16},
        {"argument": 2, "role": "output", "alignment": 16},
    ],
    "scalars": [{"argument": 3, "lower": 0, "upper": 16}],
    "separations": [[0, 1], [0, 2], [1, 2]],
}


def _multi_caller(n: int) -> dict:
    x = [float(i - 5) * 0.75 for i in range(16)]
    return {
        "arguments": [
            {"allocation": 0, "offset": 0, "extent": 16, "stride": 1},
            {"allocation": 1, "offset": 0, "extent": 8, "stride": 1},
            {"allocation": 2, "offset": 0, "extent": 16, "stride": 1},
            {"integer": n},
        ],
        "allocations": [
            _alloc(0, struct.pack("<16f", *x), readable=True, writable=False),
            _alloc(1, struct.pack("<8f", *([0.0] * 8)), readable=False, writable=True),
            _alloc(2, struct.pack("<16f", *([0.25] * 16)), readable=False, writable=True),
        ],
    }


class InlineProducerTests(unittest.TestCase):
    def test_runtime_bound_stencil_inline_execute_and_replay(self) -> None:
        s0 = Session(STENCIL_MLIR, contract=STENCIL_CONTRACT, executable=EXE)
        # The stencil consumer is not a same-index shape.
        with self.assertRaises(Rejected):
            s0.fuse(["affine", "pairs"], mode="drop", name="bad")
        s1 = s0.fuse(["affine", "pairs"], via="inline_producer", name="affine_pairs")
        self.assertEqual([st.id for st in s1.stages()], ["affine_pairs"])
        fused = s1._program["symbols"]["affine_pairs"]
        names = json.dumps(fused["body"])
        self.assertEqual(names.count('"scf.if"'), 2)          # one guarded site per load of T
        self.assertEqual(names.count('"arith.cmpi"'), 2)
        step = s1.recipe()["steps"][-1]
        self.assertEqual((step["op"], step["via"], step["modes"]), ("fuse", "inline_producer", ["drop"]))
        for n in (16, 10, 0):
            caller = _caller(n)
            ref = s0.execute(caller, original=True)["allocations"]
            got = s1.execute(caller)["allocations"]
            self.assertEqual(got[1]["bytes"], ref[1]["bytes"], n)
        replayed = Session.replay(STENCIL_MLIR, STENCIL_CONTRACT, s1.recipe(), executable=EXE)
        self.assertEqual(replayed.stages()[0].stage_identity, s1.stages()[0].stage_identity)

    def test_refusals(self) -> None:
        s0 = Session(STENCIL_MLIR, contract=STENCIL_CONTRACT, executable=EXE)
        with self.assertRaises(Rejected) as keep:
            s0.fuse(["affine", "pairs"], via="inline_producer", mode="keep", name="k")
        self.assertEqual(keep.exception.code, "invalid_mode")
        with self.assertRaises(Rejected) as backwards:
            s0.fuse(["pairs", "affine"], via="inline_producer", name="b")
        self.assertIn(backwards.exception.code, ("non_adjacent", "template_refused", "invalid_mode", "invalid_stage_order"))

    def test_multi_consumer_drop_execute_and_replay(self) -> None:
        s0 = Session(MULTI_OK, contract=MULTI_CONTRACT, executable=EXE)
        self.assertEqual([st.id for st in s0.stages()], ["copy", "affine", "pairs", "kept", "shift"])
        # Two readers of the intermediate: the pair fuse cannot drop it.
        with self.assertRaises(Rejected) as pair:
            s0.fuse(["affine", "pairs"], via="inline_producer", name="p")
        self.assertEqual(pair.exception.code, "template_refused")
        s1 = s0.fuse(["affine", "pairs", "shift"], via="inline_producer")
        self.assertEqual([st.id for st in s1.stages()], ["copy", "affine_pairs", "kept", "affine_shift"])
        step = s1.recipe()["steps"][-1]
        self.assertEqual((step["op"], step["via"], step["stages"], step["names"], step["modes"]),
                         ("fuse", "inline_producer", ["affine", "pairs", "shift"], ["affine_pairs", "affine_shift"],
                          ["drop"]))
        self.assertEqual(len(step["candidate_blobs"]), 2)
        for n in (16, 10, 1, 0):
            caller = _multi_caller(n)
            ref = s0.execute(caller, original=True)["allocations"]
            got = s1.execute(caller)["allocations"]
            self.assertEqual(got[1]["bytes"], ref[1]["bytes"], n)
            self.assertEqual(got[2]["bytes"], ref[2]["bytes"], n)
        replayed = Session.replay(MULTI_OK, MULTI_CONTRACT, s1.recipe(), executable=EXE)
        self.assertEqual([st.stage_identity for st in replayed.stages()], [st.stage_identity for st in s1.stages()])

    def test_multi_consumer_refusals(self) -> None:
        # A kept stage between the consumers reads the intermediate: it must be listed as a consumer.
        s_reads = Session(MULTI_READS_T, contract=MULTI_CONTRACT, executable=EXE)
        with self.assertRaises(Rejected) as reads:
            s_reads.fuse(["affine", "pairs", "shift"], via="inline_producer")
        self.assertEqual(reads.exception.code, "template_refused")
        # A kept stage overwrites the producer's input before the second consumer recomputes it.
        s_clobber = Session(MULTI_CLOBBERS_INPUT, contract=MULTI_CONTRACT, executable=EXE)
        with self.assertRaises(Rejected) as clobber:
            s_clobber.fuse(["affine", "pairs", "shift"], via="inline_producer")
        self.assertEqual(clobber.exception.code, "template_refused")
        # An unlisted reader of the intermediate inside the window (pairs) keeps it live.
        s0 = Session(MULTI_OK, contract=MULTI_CONTRACT, executable=EXE)
        with self.assertRaises(Rejected) as live:
            s0.fuse(["affine", "shift"], via="inline_producer")
        self.assertEqual(live.exception.code, "template_refused")
        with self.assertRaises(Rejected) as order:
            s0.fuse(["affine", "shift", "pairs"], via="inline_producer")
        self.assertEqual(order.exception.code, "invalid_stage_order")

    def test_multi_consumer_unguarded(self) -> None:
        s0 = Session(RANGE_OK, contract=MULTI_CONTRACT, executable=EXE)
        s1 = s0.fuse(["affine", "head", "scale"], via="inline_producer")
        self.assertEqual([st.id for st in s1.stages()], ["copy", "affine_head", "kept", "affine_scale"])
        for name in ("affine_head", "affine_scale"):
            body = json.dumps(s1._program["symbols"][name]["body"])
            self.assertNotIn('"scf.if"', body, name)
            self.assertEqual(body.count('"memref.load"'), 1, name)   # the producer's load of u only
        step = s1.recipe()["steps"][-1]
        self.assertEqual(step["value_premises"],
                         [{"kind": "scaled-slot", "slot": step["value_premises"][0]["slot"], "param": 3,
                           "stride": 1, "upper": 16}] * len(step["value_premises"]))
        for n in (16, 10, 1, 0):
            caller = _multi_caller(n)
            ref = s0.execute(caller, original=True)["allocations"]
            got = s1.execute(caller)["allocations"]
            self.assertEqual(got[1]["bytes"], ref[1]["bytes"], n)
            self.assertEqual(got[2]["bytes"], ref[2]["bytes"], n)
        replayed = Session.replay(RANGE_OK, MULTI_CONTRACT, s1.recipe(), executable=EXE)
        self.assertEqual([st.stage_identity for st in replayed.stages()], [st.stage_identity for st in s1.stages()])
        # pairs reads t0[2j + 1] with j < n / 2: not provable in the affine domain, so the guarded form is used.
        g = Session(MULTI_OK, contract=MULTI_CONTRACT, executable=EXE).fuse(["affine", "pairs", "shift"],
                                                                          via="inline_producer")
        self.assertIn('"scf.if"', json.dumps(g._program["symbols"]["affine_pairs"]["body"]))
        self.assertNotIn("value_premises", g.recipe()["steps"][-1])

    def test_drop_param_after_unguarded(self) -> None:
        s0 = Session(RANGE_OK, contract=MULTI_CONTRACT, executable=EXE)
        s1 = s0.fuse(["affine", "head", "scale"], via="inline_producer")
        k = next(i for i, b in enumerate(s1._program["buffers"]) if b.get("name") == "t0")
        self.assertTrue(any(a.get("buf") == k for st in s1._program["stages"] for a in st["args"]))
        s2 = s1.drop_param("t0")
        self.assertEqual([st.id for st in s2.stages()], [st.id for st in s1.stages()])
        self.assertFalse(any(a.get("kind") == "buffer" and a.get("buf") == k
                             for st in s2._program["stages"] for a in st["args"]))
        step = s2.recipe()["steps"][-1]
        self.assertEqual((step["op"], step["buffer"]), ("drop_param", "t0"))
        for n in (16, 10, 1, 0):
            caller = _multi_caller(n)
            ref = s0.execute(caller, original=True)["allocations"]
            got = s2.execute(caller)["allocations"]
            self.assertEqual(got[1]["bytes"], ref[1]["bytes"], n)
            self.assertEqual(got[2]["bytes"], ref[2]["bytes"], n)
        replayed = Session.replay(RANGE_OK, MULTI_CONTRACT, s2.recipe(), executable=EXE)
        self.assertEqual([st.stage_identity for st in replayed.stages()], [st.stage_identity for st in s2.stages()])
        # The guarded form still loads the intermediate in its else branch: the drop is refused.
        g = Session(MULTI_OK, contract=MULTI_CONTRACT, executable=EXE).fuse(["affine", "pairs", "shift"],
                                                                          via="inline_producer")
        with self.assertRaises(Rejected) as refused:
            g.drop_param("t0")
        self.assertEqual(refused.exception.code, "template_refused")
        # A stage that reads the buffer: refused.
        with self.assertRaises(Rejected) as live:
            s0.drop_param("t0")
        self.assertEqual(live.exception.code, "template_refused")

    @unittest.skipUnless(os.environ.get("KCERT_L2_TESTS", "1") == "1", "L2 tests disabled")
    def test_l2_3_drop_both_intermediates(self) -> None:
        from bench.export.l2 import export_l2_pipeline
        from bench.kernelbench.l2.l2_layernorm_transposed import workload

        exported = export_l2_pipeline(workload.spec(3), name="l2_p3_unfused")
        s0 = Session(exported.mlir, exported.contract, target="a100@v0",
                     allowed_policies=("a100-tf32-mma/v1", "exact"), device="kcert-materialize", executable=EXE)
        s1 = s0.fuse(["normalize", "pool"], via="inline_producer", name="norm_pool")
        self.assertNotIn('"scf.if"', json.dumps(s1._program["symbols"]["norm_pool"]["body"]))
        self.assertTrue(s1.recipe()["steps"][-1]["value_premises"])
        s2 = s1.fuse(["bias", "stats", "norm_pool"], via="inline_producer")
        s3 = s2.drop_param("z").drop_param("normalized")
        self.assertEqual([st.id for st in s3.stages()], ["conv", "bias_stats", "bias_norm_pool", "gelu"])
        bound = {a["buf"] for st in s3._program["stages"] for a in st["args"] if a.get("kind") == "buffer"}
        names = {b["name"] for i, b in enumerate(s3._program["buffers"]) if i in bound}
        self.assertNotIn("z", names)
        self.assertNotIn("normalized", names)

    @unittest.skipUnless(os.environ.get("KCERT_L2_TESTS", "1") == "1", "L2 tests disabled")
    def test_l2_3_normalize_pool(self) -> None:
        from bench.export.l2 import export_l2_pipeline
        from bench.kernelbench.l2.l2_layernorm_transposed import workload

        exported = export_l2_pipeline(workload.spec(3), name="l2_p3_unfused")
        s0 = Session(exported.mlir, exported.contract, target="a100@v0",
                     allowed_policies=("a100-tf32-mma/v1", "exact"), device="kcert-materialize", executable=EXE)
        s1 = s0.fuse(["normalize", "pool"], via="inline_producer", name="norm_pool")
        self.assertEqual([st.id for st in s1.stages()], ["conv", "bias", "stats", "norm_pool", "gelu"])
        # bias -> stats: z is still read by normalize, so "drop" is not legal and "keep" is not offered.
        with self.assertRaises(Rejected):
            s0.fuse(["bias", "stats"], via="inline_producer", name="bias_stats")
        # Part 2: inline bias into both of its consumers and drop it with z.
        s2 = s1.fuse(["bias", "stats", "norm_pool"], via="inline_producer")
        self.assertEqual([st.id for st in s2.stages()], ["conv", "bias_stats", "bias_norm_pool", "gelu"])
        # Unguarded: every index into z is below rows * 131072 (the scaled slot of the rows scalar).
        step = s2.recipe()["steps"][-1]
        self.assertTrue(step["value_premises"])
        self.assertTrue(all(p["kind"] == "scaled-slot" for p in step["value_premises"]))
        self.assertIn(131072, [p["stride"] for p in step["value_premises"]])
        # No new branch: bias_stats has none, bias_norm_pool keeps only the guard of the two-stage
        # normalize -> pool fuse.
        for name in ("bias_stats", "bias_norm_pool"):
            self.assertNotIn('"scf.if"', json.dumps(s2._program["symbols"][name]["body"]), name)


if __name__ == "__main__":
    unittest.main()
