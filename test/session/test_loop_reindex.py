"""loop.reindex (issue #1640): split mode on L2_3-shaped serial nests.

Checks acceptance (including widths above loop.tile_serial's cap of 64), bitwise equality of the
complete public memory against the original program on the exact CPU model, and refusals.
"""
from __future__ import annotations

import os
from pathlib import Path
import random
import struct
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from kcert import Rejected, Session  # noqa: E402

EXE = Path(os.environ.get("KCERT_SOURCE_CORE", ROOT / "outputs/public-native/source_core")).resolve()
if not EXE.is_file():
    EXE = (ROOT / "outputs/public/source_core").resolve()

# A two-row miniature of L2_3's stats and pool stages: stats folds 4 lanes per LayerNorm row
# (row-major g < 32), pool averages a 2x2x2 window of a 4x4x4 plane (positions < 8), and a flat
# normalize-style loop with a runtime trip count. Every fold is order-sensitive in FP32.
MINI_MLIR = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%z: memref<256xf32>, %mean: memref<64xf32>, %pooled: memref<16xf32>, %scaled: memref<256xf32>, %rows: index) {
    %c128 = arith.constant 128 : index
    %count = arith.muli %rows, %c128 : index
    func.call @stats(%z, %mean, %rows) {kcert.stage = "stats"} : (memref<256xf32>, memref<64xf32>, index) -> ()
    func.call @pool(%z, %pooled, %rows) {kcert.stage = "pool"} : (memref<256xf32>, memref<16xf32>, index) -> ()
    func.call @scale(%z, %scaled, %count) {kcert.stage = "scale"} : (memref<256xf32>, memref<256xf32>, index) -> ()
    return
  }

  func.func @stats(%z: memref<256xf32>, %mean: memref<64xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c128 = arith.constant 128 : index
    %c32 = arith.constant 32 : index
    %c4 = arith.constant 4 : index
    %f0 = arith.constant 0.0 : f32
    %f4 = arith.constant 4.0 : f32
    scf.for %r = %zero to %rows step %one {
      %base = arith.muli %r, %c128 : index
      %output_base = arith.muli %r, %c32 : index
      scf.for %g = %zero to %c32 step %one {
        %offset = arith.muli %g, %c4 : index
        %first = arith.addi %base, %offset : index
        %t = scf.for %lane = %zero to %c4 step %one iter_args(%a = %f0) -> (f32) {
          %index = arith.addi %first, %lane : index
          %v = memref.load %z[%index] : memref<256xf32>
          %next = arith.addf %a, %v : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %m = arith.divf %t, %f4 : f32
        %out_index = arith.addi %output_base, %g : index
        memref.store %m, %mean[%out_index] : memref<64xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @pool(%input: memref<256xf32>, %output: memref<16xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %two = arith.constant 2 : index
    %four = arith.constant 4 : index
    %eight = arith.constant 8 : index
    %plane = arith.constant 128 : index
    %pitch_d = arith.constant 16 : index
    %f0 = arith.constant 0.0 : f32
    %f8 = arith.constant 8.0 : f32
    scf.for %r = %zero to %rows step %one {
      %base = arith.muli %r, %plane : index
      %out_base = arith.muli %r, %eight : index
      scf.for %position = %zero to %eight step %one {
        %folded = scf.for %lane = %zero to %eight step %one iter_args(%acc = %f0) -> (f32) {
          %od = arith.divui %position, %four : index
          %rest = arith.remui %position, %four : index
          %ld = arith.divui %lane, %four : index
          %lrest = arith.remui %lane, %four : index
          %sd = arith.muli %od, %two : index
          %d = arith.addi %sd, %ld : index
          %off_d = arith.muli %d, %pitch_d : index
          %w0 = arith.muli %rest, %four : index
          %w = arith.addi %w0, %lrest : index
          %sum = arith.addi %off_d, %w : index
          %address = arith.addi %base, %sum : index
          %loaded = memref.load %input[%address] : memref<256xf32>
          %next = arith.addf %acc, %loaded : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %avg = arith.divf %folded, %f8 : f32
        %out_index = arith.addi %out_base, %position : index
        memref.store %avg, %output[%out_index] : memref<16xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @scale(%z: memref<256xf32>, %out: memref<256xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f3 = arith.constant 3.0 : f32
    scf.for %i = %zero to %count step %one {
      %v = memref.load %z[%i] : memref<256xf32>
      %s = arith.mulf %v, %f3 : f32
      memref.store %s, %out[%i] : memref<256xf32>
    } {kcert.id = "elem"}
    return
  }
}
"""

MINI_CONTRACT = {
    "schema": "kcert.program-contract/v1",
    "buffers": [
        {"argument": 0, "role": "input", "alignment": 16},
        {"argument": 1, "role": "output", "alignment": 16},
        {"argument": 2, "role": "output", "alignment": 16},
        {"argument": 3, "role": "output", "alignment": 16},
    ],
    "scalars": [{"argument": 4, "lower": 0, "upper": 2}],
    "separations": [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]],
}


def make_caller(values: list[float], rows: int) -> dict:
    def buf(identity: int, words: int, data: list[float] | None, writable: bool) -> dict:
        raw = list(struct.pack(f"<{words}f", *data)) if data is not None else [0] * (4 * words)
        return {"identity": identity, "base": (identity + 1) << 36, "virtual_base": (identity + 1) << 36,
                "size": 4 * words, "live": True, "readable": not writable, "writable": writable, "bytes": raw}

    return {
        "arguments": [
            {"allocation": 0, "offset": 0, "extent": 256, "stride": 1},
            {"allocation": 1, "offset": 0, "extent": 64, "stride": 1},
            {"allocation": 2, "offset": 0, "extent": 16, "stride": 1},
            {"allocation": 3, "offset": 0, "extent": 256, "stride": 1},
            {"integer": rows},
        ],
        "allocations": [buf(0, 256, values, False), buf(1, 64, None, True), buf(2, 16, None, True),
                        buf(3, 256, None, True)],
    }


def callers() -> list[dict]:
    rng = random.Random(1640)
    out = []
    for rows in (0, 1, 2):
        # Mixed magnitudes so that any change of fold order would change FP32 bits.
        values = [rng.choice([1e8, -1e8, 1.0, 3.0e-3, -7.5]) * rng.random() for _ in range(256)]
        out.append(make_caller(values, rows))
    return out


@unittest.skipUnless(EXE.is_file(), "requires extracted public compiler")
class LoopReindexTests(unittest.TestCase):
    def setUp(self) -> None:
        self.s0 = Session(MINI_MLIR, MINI_CONTRACT, target="a100@v0", executable=EXE)

    def assert_bitwise(self, s: Session) -> None:
        for caller in callers():
            ref = self.s0.execute(caller, original=True)["allocations"]
            self.assertEqual(s.execute(caller)["allocations"], ref)

    def test_registered(self) -> None:
        names = {p["name"] for p in self.s0.registry()["passes"]}
        self.assertIn("loop.reindex", names)

    def test_split_nests_to_group_form(self) -> None:
        # stats g < 32 -> (4 x 8), pool position < 8 -> (2 x 4): the (n, c, d2) group form.
        s = self.s0.lower("stats", "loop.reindex", at="col", integers=[0, 8, 1])
        s = s.lower("pool", "loop.reindex", at="col", integers=[0, 4, 1])
        self.assert_bitwise(s)
        text = s.mlir("stats")
        self.assertIn("value = 8 : index", text)

    def test_split_wider_than_tile_serial(self) -> None:
        # The flat loop has a runtime trip count (rows*128); width 128 exceeds loop.tile_serial's cap.
        with self.assertRaises(Rejected):
            self.s0.lower("scale", "loop.tile_serial", at="elem", integers=[128, 1])
        s = self.s0.lower("scale", "loop.reindex", at="elem", integers=[0, 128, 1])
        self.assert_bitwise(s)
        # Splitting the whole 32-iteration stats row loop into a single group also stays exact.
        s = s.lower("stats", "loop.reindex", at="col", integers=[0, 32, 1])
        self.assert_bitwise(s)

    def test_refusals(self) -> None:
        for ints in ([1, 8, 1],      # interchange takes no width or stride
                     [2, 8, 1],      # coalesce takes no width or stride
                     [2],            # coalesce: "col" is not a carry-free perfect nest
                     [0, 1, 1],      # width below 2
                     [0, 1048577, 1],  # width above the limit
                     [0, 8, 2],      # stride differs from the source step
                     [0, 8],         # missing stride
                     ):
            with self.subTest(integers=ints):
                with self.assertRaises(Rejected):
                    self.s0.lower("stats", "loop.reindex", at="col", integers=ints)


# A carry-free perfect nest (row x col) whose body holds a carried fold loop, for coalesce.
NEST_MLIR = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%z: memref<256xf32>, %out: memref<64xf32>, %rows: index) {
    func.call @nest(%z, %out, %rows) {kcert.stage = "nest"} : (memref<256xf32>, memref<64xf32>, index) -> ()
    return
  }

  func.func @nest(%z: memref<256xf32>, %out: memref<64xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c128 = arith.constant 128 : index
    %c32 = arith.constant 32 : index
    %c4 = arith.constant 4 : index
    %f0 = arith.constant 0.0 : f32
    scf.for %r = %zero to %rows step %one {
      scf.for %g = %zero to %c32 step %one {
        %base = arith.muli %r, %c128 : index
        %offset = arith.muli %g, %c4 : index
        %first = arith.addi %base, %offset : index
        %t = scf.for %lane = %zero to %c4 step %one iter_args(%a = %f0) -> (f32) {
          %index = arith.addi %first, %lane : index
          %v = memref.load %z[%index] : memref<256xf32>
          %next = arith.addf %a, %v : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %row_base = arith.muli %r, %c32 : index
        %out_index = arith.addi %row_base, %g : index
        memref.store %t, %out[%out_index] : memref<64xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
"""

NEST_CONTRACT = {
    "schema": "kcert.program-contract/v1",
    "buffers": [
        {"argument": 0, "role": "input", "alignment": 16},
        {"argument": 1, "role": "output", "alignment": 16},
    ],
    "scalars": [{"argument": 2, "lower": 0, "upper": 2}],
    "separations": [[0, 1]],
}


def nest_callers() -> list[dict]:
    rng = random.Random(16402)
    out = []
    for rows in (0, 1, 2):
        values = [rng.choice([1e8, -1e8, 1.0, 3.0e-3, -7.5]) * rng.random() for _ in range(256)]
        raw = list(struct.pack("<256f", *values))
        out.append({
            "arguments": [
                {"allocation": 0, "offset": 0, "extent": 256, "stride": 1},
                {"allocation": 1, "offset": 0, "extent": 64, "stride": 1},
                {"integer": rows},
            ],
            "allocations": [
                {"identity": 0, "base": 1 << 36, "virtual_base": 1 << 36, "size": 1024, "live": True,
                 "readable": True, "writable": False, "bytes": raw},
                {"identity": 1, "base": 2 << 36, "virtual_base": 2 << 36, "size": 256, "live": True,
                 "readable": False, "writable": True, "bytes": [0] * 256},
            ],
        })
    return out


@unittest.skipUnless(EXE.is_file(), "requires extracted public compiler")
class LoopReindexCoalesceTests(unittest.TestCase):
    def setUp(self) -> None:
        self.s0 = Session(NEST_MLIR, NEST_CONTRACT, target="a100@v0", executable=EXE)

    def assert_bitwise(self, s: Session) -> None:
        for caller in nest_callers():
            ref = self.s0.execute(caller, original=True)["allocations"]
            self.assertEqual(s.execute(caller)["allocations"], ref)

    def test_coalesce_perfect_nest(self) -> None:
        s = self.s0.lower("nest", "loop.reindex", at="row", integers=[2])
        self.assert_bitwise(s)
        text = s.mlir("nest")
        self.assertIn("arith.divui", text)
        self.assertIn("arith.remui", text)

    def test_coalesce_then_split(self) -> None:
        # The flat loop runs rows*32 iterations: splitting it again into groups of 32 stays exact.
        s = self.s0.lower("nest", "loop.reindex", at="row", integers=[2])
        flat = s.labels("nest")["row"] + [1]
        s = s.lower("nest", "loop.reindex", at=flat, integers=[0, 32, 1])
        self.assert_bitwise(s)

    def test_coalesce_refusals(self) -> None:
        for at, ints in (("col", [2]),        # not a perfect nest
                         ("k", [2]),          # no inner loop nest
                         ("row", [2, 1]),     # extra integer
                         ("row", [3]),        # unknown mode
                         ):
            with self.subTest(at=at, integers=ints):
                with self.assertRaises(Rejected):
                    self.s0.lower("nest", "loop.reindex", at=at, integers=ints)


# Interchange: carry-free perfect nests (row x col) with straight-line bodies on flat rank-one views.
def interchange_mlir(body: str, extra_args: str = "", extra_types: str = "") -> str:
    return f"""
module attributes {{kcert.schema = "kcert.program/v1"}} {{
  func.func @pipeline(%z: memref<256xf32>, %out: memref<256xf32>, %acc: memref<256xf32>, %rows: index) {{
    func.call @nest(%z, %out, %acc, %rows) {{kcert.stage = "nest"}} : (memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    return
  }}

  func.func @nest(%z: memref<256xf32>, %out: memref<256xf32>, %acc: memref<256xf32>, %rows: index) {{
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c32 = arith.constant 32 : index
    %f3 = arith.constant 3.0 : f32
    scf.for %r = %zero to %rows step %one {{
      scf.for %g = %zero to %c32 step %one {{
        %base = arith.muli %r, %c32 : index
        %i = arith.addi %base, %g : index
{body}
      }} {{kcert.id = "col"}}
    }} {{kcert.id = "row"}}
    return
  }}
}}
"""


# out[i] = 3*z[i]; acc[i] = acc[i] + out[i] (in-place read-modify-write of acc at the own element).
IC_BODY_OK = """        %v = memref.load %z[%i] : memref<256xf32>
        %s = arith.mulf %v, %f3 : f32
        memref.store %s, %out[%i] : memref<256xf32>
        %a = memref.load %acc[%i] : memref<256xf32>
        %t = arith.addf %a, %s : f32
        memref.store %t, %acc[%i] : memref<256xf32>"""
# Every row overwrites out[g]: the last row wins, so the order matters.
IC_BODY_OVERWRITE = """        %v = memref.load %z[%i] : memref<256xf32>
        memref.store %v, %out[%g] : memref<256xf32>"""
# Cross-iteration read-after-write: reads acc[i+1], written by the next iteration.
IC_BODY_RAW = """        %c1 = arith.constant 1 : index
        %n = arith.addi %i, %c1 : index
        %a = memref.load %acc[%n] : memref<256xf32>
        memref.store %a, %acc[%i] : memref<256xf32>"""

IC_SEPARATED = [[0, 1], [0, 2], [1, 2]]


def ic_contract(separations: list[list[int]]) -> dict:
    return {
        "schema": "kcert.program-contract/v1",
        "buffers": [
            {"argument": 0, "role": "input", "alignment": 16},
            {"argument": 1, "role": "output", "alignment": 16},
            {"argument": 2, "role": "state", "alignment": 16},
        ],
        "scalars": [{"argument": 3, "lower": 0, "upper": 2}],
        "separations": separations,
    }


def ic_callers() -> list[dict]:
    rng = random.Random(16403)
    out = []
    for rows in (0, 1, 2):
        def data() -> list[int]:
            values = [rng.choice([1e8, -1e8, 1.0, 3.0e-3, -7.5]) * rng.random() for _ in range(256)]
            return list(struct.pack("<256f", *values))
        out.append({
            "arguments": [
                {"allocation": 0, "offset": 0, "extent": 256, "stride": 1},
                {"allocation": 1, "offset": 0, "extent": 256, "stride": 1},
                {"allocation": 2, "offset": 0, "extent": 256, "stride": 1},
                {"integer": rows},
            ],
            "allocations": [
                {"identity": 0, "base": 1 << 36, "virtual_base": 1 << 36, "size": 1024, "live": True,
                 "readable": True, "writable": False, "bytes": data()},
                {"identity": 1, "base": 2 << 36, "virtual_base": 2 << 36, "size": 1024, "live": True,
                 "readable": True, "writable": True, "bytes": data()},
                {"identity": 2, "base": 3 << 36, "virtual_base": 3 << 36, "size": 1024, "live": True,
                 "readable": True, "writable": True, "bytes": data()},
            ],
        })
    return out


@unittest.skipUnless(EXE.is_file(), "requires extracted public compiler")
class LoopReindexInterchangeTests(unittest.TestCase):
    def session(self, body: str, separations: list[list[int]] = IC_SEPARATED) -> Session:
        return Session(interchange_mlir(body), ic_contract(separations), target="a100@v0", executable=EXE)

    def assert_bitwise(self, s0: Session, s: Session) -> None:
        for caller in ic_callers():
            ref = s0.execute(caller, original=True)["allocations"]
            self.assertEqual(s.execute(caller)["allocations"], ref)

    def test_interchange_separated_views(self) -> None:
        s0 = self.session(IC_BODY_OK)
        s = s0.lower("nest", "loop.reindex", at="row", integers=[1])
        self.assert_bitwise(s0, s)
        text = s.mlir("nest")
        self.assertNotEqual(text, s0.mlir("nest"))
        # The outer loop now runs to the constant 32, the inner one to the runtime row count.
        loops = [line for line in text.splitlines() if "scf.for" in line]
        self.assertEqual(len(loops), 2)
        # Interchanging twice restores the source order and stays exact.
        # Labels follow the inductions: the new outer loop is "col", the new inner loop "row".
        with self.assertRaises(Rejected):
            s.lower("nest", "loop.reindex", at="row", integers=[1])
        back = s.lower("nest", "loop.reindex", at="col", integers=[1])
        self.assert_bitwise(s0, back)

    def test_interchange_refusals(self) -> None:
        cases = [
            (IC_BODY_OVERWRITE, IC_SEPARATED, "row", [1]),   # write index not injective in (r, g)
            (IC_BODY_RAW, IC_SEPARATED, "row", [1]),         # cross-iteration read-after-write
            (IC_BODY_OK, [[0, 1], [0, 2]], "row", [1]),      # out and acc not separated by the contract
            (IC_BODY_OK, [], "row", [1]),                    # no separations at all
            (IC_BODY_OK, IC_SEPARATED, "col", [1]),          # the inner loop is not a nest
            (IC_BODY_OK, IC_SEPARATED, "row", [1, 0]),       # extra integer
        ]
        for body, separations, at, ints in cases:
            with self.subTest(at=at, integers=ints, separations=separations):
                with self.assertRaises(Rejected):
                    self.session(body, separations).lower("nest", "loop.reindex", at=at, integers=ints)

    def test_interchange_refuses_carried_body(self) -> None:
        # The coalesce nest's body holds a carried fold loop: not straight-line.
        s0 = Session(NEST_MLIR, NEST_CONTRACT, target="a100@v0", executable=EXE)
        with self.assertRaises(Rejected):
            s0.lower("nest", "loop.reindex", at="row", integers=[1])


if __name__ == "__main__":
    unittest.main()
