"""End-to-end CPU tests for PR 2 generic proved loop passes:
  - loop.specialize_aligned (modes 0..5, true and false branches)
  - loop.interchange (carried inner loops, nested batch paths, multi-store tiles)
  - loop.hoist_invariant (pure ops and contract-separated readonly loads, void and carried loops)
  - loop.unroll_and_jam (general and aligned modes, void and carried inner loops)
  - Full 2x2 register-blocked GEMM composition across all passes + replay.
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


def _f32_buf(identity: int, values: list[float] | None, words: int, writable: bool, readable: bool | None = None) -> dict:
    raw = list(struct.pack(f"<{words}f", *values)) if values is not None else [0] * (4 * words)
    return {
        "identity": identity,
        "base": (identity + 1) << 36,
        "virtual_base": (identity + 1) << 36,
        "size": 4 * words,
        "live": True,
        "readable": (not writable) if readable is None else readable,
        "writable": writable,
        "bytes": raw,
    }


def _rand_f32(rng: random.Random, n: int) -> list[float]:
    return [rng.choice([1e4, -1e4, 1.0, 3.0e-2, -7.5]) * rng.random() for _ in range(n)]


# ---------------------------------------------------------------------------
# 1. Canonical 4x4x4 FP32 GEMM (carried k-reduction loop)
# ---------------------------------------------------------------------------
GEMM_MLIR = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%a: memref<16xf32>, %b: memref<16xf32>, %c: memref<16xf32>) {
    func.call @gemm(%a, %b, %c) {kcert.stage = "gemm"} : (memref<16xf32>, memref<16xf32>, memref<16xf32>) -> ()
    return
  }
  func.func @gemm(%a: memref<16xf32>, %b: memref<16xf32>, %c: memref<16xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %f0 = arith.constant 0.0 : f32
    scf.for %m = %c0 to %c4 step %c1 {
      scf.for %n = %c0 to %c4 step %c1 {
        %acc = scf.for %k = %c0 to %c4 step %c1 iter_args(%a0 = %f0) -> (f32) {
          %m4 = arith.muli %m, %c4 : index
          %ak = arith.addi %m4, %k : index
          %va = memref.load %a[%ak] : memref<16xf32>
          %k4 = arith.muli %k, %c4 : index
          %bn = arith.addi %k4, %n : index
          %vb = memref.load %b[%bn] : memref<16xf32>
          %next = math.fma %va, %vb, %a0 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %cm4 = arith.muli %m, %c4 : index
        %ci = arith.addi %cm4, %n : index
        memref.store %acc, %c[%ci] : memref<16xf32>
      } {kcert.id = "n"}
    } {kcert.id = "m"}
    return
  }
}
"""


def _gemm_contract(seps: list[list[int]] | None = None) -> dict:
    return {
        "schema": "kcert.program-contract/v1",
        "buffers": [
            {"argument": 0, "role": "input", "alignment": 16},
            {"argument": 1, "role": "input", "alignment": 16},
            {"argument": 2, "role": "output", "alignment": 16},
        ],
        "scalars": [],
        "separations": [[0, 2], [1, 2]] if seps is None else seps,
    }


def _gemm_callers(seed: int = 2026) -> list[dict]:
    rng = random.Random(seed)
    out = []
    for _ in range(3):
        a = _rand_f32(rng, 16)
        b = _rand_f32(rng, 16)
        out.append({
            "arguments": [
                {"allocation": 0, "offset": 0, "extent": 16, "stride": 1},
                {"allocation": 1, "offset": 0, "extent": 16, "stride": 1},
                {"allocation": 2, "offset": 0, "extent": 16, "stride": 1},
            ],
            "allocations": [
                _f32_buf(0, a, 16, writable=False),
                _f32_buf(1, b, 16, writable=False),
                _f32_buf(2, None, 16, writable=True),
            ],
        })
    return out


# ---------------------------------------------------------------------------
# 2. Batched GEMM (interchange inside an outer batch loop)
# ---------------------------------------------------------------------------
BMM_MLIR = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%a: memref<32xf32>, %b: memref<32xf32>, %c: memref<32xf32>) {
    func.call @bmm(%a, %b, %c) {kcert.stage = "bmm"} : (memref<32xf32>, memref<32xf32>, memref<32xf32>) -> ()
    return
  }
  func.func @bmm(%a: memref<32xf32>, %b: memref<32xf32>, %c: memref<32xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c4 = arith.constant 4 : index
    %c16 = arith.constant 16 : index
    %f0 = arith.constant 0.0 : f32
    scf.for %batch = %c0 to %c2 step %c1 {
      %boff = arith.muli %batch, %c16 : index
      scf.for %m = %c0 to %c4 step %c1 {
        scf.for %n = %c0 to %c4 step %c1 {
          %acc = scf.for %k = %c0 to %c4 step %c1 iter_args(%a0 = %f0) -> (f32) {
            %m4 = arith.muli %m, %c4 : index
            %mk = arith.addi %m4, %k : index
            %ai = arith.addi %boff, %mk : index
            %va = memref.load %a[%ai] : memref<32xf32>
            %k4 = arith.muli %k, %c4 : index
            %kn = arith.addi %k4, %n : index
            %bi = arith.addi %boff, %kn : index
            %vb = memref.load %b[%bi] : memref<32xf32>
            %next = math.fma %va, %vb, %a0 : f32
            scf.yield %next : f32
          }
          %cm4 = arith.muli %m, %c4 : index
          %cmn = arith.addi %cm4, %n : index
          %ci = arith.addi %boff, %cmn : index
          memref.store %acc, %c[%ci] : memref<32xf32>
        } {kcert.id = "n"}
      } {kcert.id = "m"}
    } {kcert.id = "batch"}
    return
  }
}
"""


# ---------------------------------------------------------------------------
# 3. Specialize-aligned test programs (reindex split, empty/unit loop, cmp/if/select)
# ---------------------------------------------------------------------------
SPECIALIZE_MLIR = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<16xf32>, %out: memref<16xf32>) {
    func.call @k(%x, %out) {kcert.stage = "k"} : (memref<16xf32>, memref<16xf32>) -> ()
    return
  }
  func.func @k(%x: memref<16xf32>, %out: memref<16xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    %f2 = arith.constant 2.0 : f32
    scf.for %i = %c0 to %c16 step %c1 {
      %inb = arith.cmpi ult, %i, %c16 {kcert.id = "cmp"} : index
      %idx = arith.select %inb, %i, %c0 {kcert.id = "sel"} : index
      scf.if %inb {
        %v = memref.load %x[%idx] : memref<16xf32>
        %y = arith.mulf %v, %f2 : f32
        %c2 = arith.cmpi ult, %i, %c16 : index
        %ys = arith.select %c2, %y, %f2 : f32
        memref.store %ys, %out[%idx] : memref<16xf32>
      } {kcert.id = "guard"}
    } {kcert.id = "main"}
    scf.for %dead = %c16 to %c16 step %c1 {
      %d = memref.load %x[%c0] : memref<16xf32>
      memref.store %d, %out[%c0] : memref<16xf32>
    } {kcert.id = "empty"}
    scf.for %u = %c0 to %c1 step %c1 {
      %v0 = memref.load %out[%u] : memref<16xf32>
      %y0 = arith.addf %v0, %f2 : f32
      memref.store %y0, %out[%u] : memref<16xf32>
    } {kcert.id = "unit"}
    return
  }
}
"""

SIMPLE_16_MLIR = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<16xf32>, %out: memref<16xf32>) {
    func.call @k(%x, %out) {kcert.stage = "k"} : (memref<16xf32>, memref<16xf32>) -> ()
    return
  }
  func.func @k(%x: memref<16xf32>, %out: memref<16xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    %f3 = arith.constant 3.0 : f32
    scf.for %i = %c0 to %c16 step %c1 {
      %v = memref.load %x[%i] : memref<16xf32>
      %y = arith.mulf %v, %f3 : f32
      memref.store %y, %out[%i] : memref<16xf32>
    } {kcert.id = "loop"}
    return
  }
}
"""


# ---------------------------------------------------------------------------
# 4. Hoist-invariant test program (pure op + separated readonly load inside loop)
# ---------------------------------------------------------------------------
HOIST_MLIR = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<16xf32>, %w: memref<4xf32>, %out: memref<16xf32>) {
    func.call @k(%x, %w, %out) {kcert.stage = "k"} : (memref<16xf32>, memref<4xf32>, memref<16xf32>) -> ()
    return
  }
  func.func @k(%x: memref<16xf32>, %w: memref<4xf32>, %out: memref<16xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    scf.for %r = %c0 to %c4 step %c1 {
      scf.for %c = %c0 to %c4 step %c1 {
        %row_base = arith.muli %r, %c4 : index
        %scale = memref.load %w[%r] : memref<4xf32>
        %idx = arith.addi %row_base, %c : index
        %v = memref.load %x[%idx] : memref<16xf32>
        %y = arith.mulf %v, %scale : f32
        memref.store %y, %out[%idx] : memref<16xf32>
      } {kcert.id = "inner"}
    } {kcert.id = "outer"}
    return
  }
}
"""


# ---------------------------------------------------------------------------
# 5. Runtime-bound unroll-and-jam test (general mode with tail vs aligned refusal)
# ---------------------------------------------------------------------------
RUNTIME_UJ_MLIR = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%a: memref<32xf32>, %out: memref<8xf32>, %rows: index) {
    func.call @sum(%a, %out, %rows) {kcert.stage = "sum"} : (memref<32xf32>, memref<8xf32>, index) -> ()
    return
  }
  func.func @sum(%a: memref<32xf32>, %out: memref<8xf32>, %rows: index) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %f0 = arith.constant 0.0 : f32
    scf.for %r = %c0 to %rows step %c1 {
      %base = arith.muli %r, %c4 : index
      %acc = scf.for %k = %c0 to %c4 step %c1 iter_args(%s = %f0) -> (f32) {
        %idx = arith.addi %base, %k : index
        %v = memref.load %a[%idx] : memref<32xf32>
        %ns = arith.addf %s, %v : f32
        scf.yield %ns : f32
      }
      memref.store %acc, %out[%r] : memref<8xf32>
    } {kcert.id = "rows"}
    return
  }
}
"""


# ---------------------------------------------------------------------------
# 6. Specialize-aligned false-branch MLIR (modes 2, 3, 4, 5 false branches)
# ---------------------------------------------------------------------------
SPECIALIZE_FALSE_MLIR = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<16xf32>, %out: memref<16xf32>) {
    func.call @k(%x, %out) {kcert.stage = "k"} : (memref<16xf32>, memref<16xf32>) -> ()
    return
  }
  func.func @k(%x: memref<16xf32>, %out: memref<16xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    %f2 = arith.constant 2.0 : f32
    scf.for %i = %c0 to %c16 step %c1 {
      %oob = arith.cmpi uge, %i, %c16 : index
      %idx = arith.select %oob, %c0, %i : index
      scf.if %oob {
        memref.store %f2, %out[%idx] : memref<16xf32>
      } else {
        %v = memref.load %x[%idx] : memref<16xf32>
        %y = arith.mulf %v, %f2 : f32
        %c2 = arith.cmpi uge, %i, %c16 : index
        %ys = arith.select %c2, %f2, %y : f32
        memref.store %ys, %out[%idx] : memref<16xf32>
      }
    }
    return
  }
}
"""

# ---------------------------------------------------------------------------
# 7. Hoist-invariant out of carried reduction loop (k > 0 and default integers=[])
# ---------------------------------------------------------------------------
HOIST_CARRIED_MLIR = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<16xf32>, %w: memref<4xf32>, %out: memref<4xf32>) {
    func.call @k(%x, %w, %out) {kcert.stage = "k"} : (memref<16xf32>, memref<4xf32>, memref<4xf32>) -> ()
    return
  }
  func.func @k(%x: memref<16xf32>, %w: memref<4xf32>, %out: memref<4xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %f0 = arith.constant 0.0 : f32
    scf.for %r = %c0 to %c4 step %c1 {
      %acc = scf.for %k = %c0 to %c4 step %c1 iter_args(%s = %f0) -> (f32) {
        %row_base = arith.muli %r, %c4 : index
        %scale = memref.load %w[%r] : memref<4xf32>
        %idx = arith.addi %row_base, %k : index
        %v = memref.load %x[%idx] : memref<16xf32>
        %p = math.fma %v, %scale, %s : f32
        scf.yield %p : f32
      }
      memref.store %acc, %out[%r] : memref<4xf32>
    }
    return
  }
}
"""

# ---------------------------------------------------------------------------
# 8. Void read-only inner loop unroll-and-jam test (types = [], pre load + void inner + post store)
#    and negative control with inner-loop store (rejected fail-closed).
# ---------------------------------------------------------------------------
VOID_INNER_UJ_MLIR = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%a: memref<16xf32>, %b: memref<4xf32>, %out: memref<16xf32>) {
    func.call @k(%a, %b, %out) {kcert.stage = "k"} : (memref<16xf32>, memref<4xf32>, memref<16xf32>) -> ()
    return
  }
  func.func @k(%a: memref<16xf32>, %b: memref<4xf32>, %out: memref<16xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    scf.for %i = %c0 to %c4 step %c1 {
      %v = memref.load %a[%i] : memref<16xf32>
      scf.for %k = %c0 to %c4 step %c1 {
        %dummy = memref.load %b[%k] : memref<4xf32>
      }
      memref.store %v, %out[%i] : memref<16xf32>
    } {kcert.id = "outer"}
    return
  }
}
"""

INNER_STORE_UJ_MLIR = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%a: memref<16xf32>, %b: memref<4xf32>, %out: memref<16xf32>) {
    func.call @k(%a, %b, %out) {kcert.stage = "k"} : (memref<16xf32>, memref<4xf32>, memref<16xf32>) -> ()
    return
  }
  func.func @k(%a: memref<16xf32>, %b: memref<4xf32>, %out: memref<16xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    scf.for %i = %c0 to %c4 step %c1 {
      %row = arith.muli %i, %c4 : index
      scf.for %k = %c0 to %c4 step %c1 {
        %idx = arith.addi %row, %k : index
        %v = memref.load %a[%idx] : memref<16xf32>
        memref.store %v, %out[%idx] : memref<16xf32>
      }
    } {kcert.id = "outer"}
    return
  }
}
"""


@unittest.skipUnless(EXE.is_file(), "requires extracted public compiler")
class GenericLoopPassesTests(unittest.TestCase):
    def assert_bitwise(self, base: Session, candidate: Session, callers: list[dict]) -> None:
        for caller in callers:
            ref = base.execute(caller, original=True)["allocations"]
            self.assertEqual(candidate.execute(caller)["allocations"], ref)

    def test_all_four_passes_registered(self) -> None:
        s0 = Session(GEMM_MLIR, _gemm_contract(), target="a100@v0", executable=EXE)
        passes = {p["name"]: p["version"] for p in s0.registry()["passes"]}
        for name in (
            "loop.specialize_aligned",
            "loop.interchange",
            "loop.hoist_invariant",
            "loop.unroll_and_jam",
        ):
            self.assertIn(name, passes)
            self.assertEqual(passes[name], 1)

    def test_specialize_aligned_all_modes_and_refusals(self) -> None:
        ct = {
            "schema": "kcert.program-contract/v1",
            "buffers": [
                {"argument": 0, "role": "input", "alignment": 16},
                {"argument": 1, "role": "state", "alignment": 16},
            ],
            "scalars": [],
            "separations": [[0, 1]],
        }
        rng = random.Random(20261)
        callers = [{
            "arguments": [
                {"allocation": 0, "offset": 0, "extent": 16, "stride": 1},
                {"allocation": 1, "offset": 0, "extent": 16, "stride": 1},
            ],
            "allocations": [
                _f32_buf(0, _rand_f32(rng, 16), 16, writable=False),
                _f32_buf(1, _rand_f32(rng, 16), 16, writable=True, readable=True),
            ],
        }]
        s0 = Session(SPECIALIZE_MLIR, ct, target="a100@v0", executable=EXE)

        # Mode 5: atomically fold cmpi ult %i, %c16 + index select %inb, %i, %c0 -> const true + %i
        s1 = s0.lower("k", "loop.specialize_aligned", at=[4, 0], integers=[5, 1])
        # Mode 2: eliminate scf.if %inb -> splice then-branch
        s2 = s1.lower("k", "loop.specialize_aligned", at=[4, 1], integers=[2, 1])
        # Mode 3: fold standalone cmpi ult %i, %c16 -> const true
        s3 = s2.lower("k", "loop.specialize_aligned", at=[4, 3], integers=[3, 1])
        # Mode 4: eliminate standalone f32 arith.select %c2, %y, %f2 -> substitute %y
        s4 = s3.lower("k", "loop.specialize_aligned", at=[4, 4], integers=[4, 1])
        # Mode 0: drop empty loop (16 to 16)
        s5 = s4.lower("k", "loop.specialize_aligned", at=[5], integers=[0])
        # Mode 1: fold unit loop (0 to 1)
        s6 = s5.lower("k", "loop.specialize_aligned", at=[5], integers=[1])

        self.assert_bitwise(s0, s6, callers)
        text = s6.mlir("k")
        self.assertNotIn("scf.if", text)
        self.assertNotIn("arith.select", text)
        self.assertNotIn('"arith.cmpi"', text)
        self.assertEqual(text.count("scf.for"), 1)

        rep = Session.replay(SPECIALIZE_MLIR, ct, s6.recipe(), executable=EXE)
        self.assertEqual(rep.candidate_identity, s6.candidate_identity)

        # Refusals
        with self.assertRaises(Rejected):
            s0.lower("k", "loop.specialize_aligned", at=[4], integers=[0])  # non-empty loop
        with self.assertRaises(Rejected):
            s0.lower("k", "loop.specialize_aligned", at=[4], integers=[1])  # 16-trip loop is not unit
        with self.assertRaises(Rejected):
            s0.lower("k", "loop.specialize_aligned", at=[4, 0], integers=[5, 0])  # wrong bool on Mode 5
        with self.assertRaises(Rejected):
            s2.lower("k", "loop.specialize_aligned", at=[4, 3], integers=[3, 0])  # wrong bool on Mode 3
        with self.assertRaises(Rejected):
            s0.lower("k", "loop.specialize_aligned", at=[4, 2], integers=[2, 1])  # cmp not yet constant
        with self.assertRaises(Rejected):
            s0.lower("k", "loop.specialize_aligned", at=[5], integers=[9])  # invalid mode
        with self.assertRaises(Rejected):
            s0.lower("k", "loop.specialize_aligned", at=[5], integers=[0], strings=["x"])  # non-empty strings

        # False-branch positive cases: Modes 5 ([5, 0]), 2 ([2, 0]), 3 ([3, 0]), 4 ([4, 0])
        f0 = Session(SPECIALIZE_FALSE_MLIR, ct, target="a100@v0", executable=EXE)
        f1 = f0.lower("k", "loop.specialize_aligned", at=[4, 0], integers=[5, 0])
        f2 = f1.lower("k", "loop.specialize_aligned", at=[4, 1], integers=[2, 0])
        f3 = f2.lower("k", "loop.specialize_aligned", at=[4, 3], integers=[3, 0])
        f4 = f3.lower("k", "loop.specialize_aligned", at=[4, 4], integers=[4, 0])
        self.assert_bitwise(f0, f4, callers)
        ftext = f4.mlir("k")
        self.assertNotIn("scf.if", ftext)
        self.assertNotIn("arith.select", ftext)
        self.assertNotIn('"arith.cmpi"', ftext)
        frep = Session.replay(SPECIALIZE_FALSE_MLIR, ct, f4.recipe(), executable=EXE)
        self.assertEqual(frep.candidate_identity, f4.candidate_identity)

    def test_reindex_split_then_specialize_aligned(self) -> None:
        ct = {
            "schema": "kcert.program-contract/v1",
            "buffers": [
                {"argument": 0, "role": "input", "alignment": 16},
                {"argument": 1, "role": "output", "alignment": 16},
            ],
            "scalars": [],
            "separations": [[0, 1]],
        }
        rng = random.Random(20262)
        callers = [{
            "arguments": [
                {"allocation": 0, "offset": 0, "extent": 16, "stride": 1},
                {"allocation": 1, "offset": 0, "extent": 16, "stride": 1},
            ],
            "allocations": [
                _f32_buf(0, _rand_f32(rng, 16), 16, writable=False),
                _f32_buf(1, None, 16, writable=True),
            ],
        }]
        s0 = Session(SIMPLE_16_MLIR, ct, target="a100@v0", executable=EXE)
        # loop.reindex split emits 1-trip wrapper holding 7 control ops + groups loop + empty tail loop (16..16)
        s1 = s0.lower("k", "loop.reindex", at="loop", integers=[0, 4, 1])
        # Unwrap the 1-trip wrapper loop (index 4)
        s2 = s1.lower("k", "loop.specialize_aligned", at=[4], integers=[1])
        # Drop the empty cleanup tail loop (now at index 4 + 7 + 1 = 12)
        s3 = s2.lower("k", "loop.specialize_aligned", at=[12], integers=[0])
        self.assert_bitwise(s0, s3, callers)
        # Only the 2 tiled loops (outer groups + inner 0..4) remain!
        self.assertEqual(s3.mlir("k").count("scf.for"), 2)
        rep = Session.replay(SIMPLE_16_MLIR, ct, s3.recipe(), executable=EXE)
        self.assertEqual(rep.candidate_identity, s3.candidate_identity)

    def test_interchange_carried_gemm_and_batched_nested(self) -> None:
        s0 = Session(GEMM_MLIR, _gemm_contract(), target="a100@v0", executable=EXE)
        s1 = s0.lower("gemm", "loop.interchange", at="m")
        callers = _gemm_callers()
        self.assert_bitwise(s0, s1, callers)
        self.assertNotEqual(s1.mlir("gemm"), s0.mlir("gemm"))
        # Interchanging back restores exactness too
        s2 = s1.lower("gemm", "loop.interchange", at=[4])
        self.assert_bitwise(s0, s2, callers)

        # Unseparated contract must be refused
        with self.assertRaises(Rejected):
            Session(GEMM_MLIR, _gemm_contract([[0, 2]]), target="a100@v0", executable=EXE).lower(
                "gemm", "loop.interchange", at="m"
            )
        # Extra integer must be refused
        with self.assertRaises(Rejected):
            s0.lower("gemm", "loop.interchange", at="m", integers=[1])

        # Batched GEMM: interchange (m, n) INSIDE outer batch loop
        b0 = Session(BMM_MLIR, _gemm_contract(), target="a100@v0", executable=EXE)
        b1 = b0.lower("bmm", "loop.interchange", at="m")
        rng = random.Random(20263)
        bcallers = [{
            "arguments": [
                {"allocation": 0, "offset": 0, "extent": 32, "stride": 1},
                {"allocation": 1, "offset": 0, "extent": 32, "stride": 1},
                {"allocation": 2, "offset": 0, "extent": 32, "stride": 1},
            ],
            "allocations": [
                _f32_buf(0, _rand_f32(rng, 32), 32, writable=False),
                _f32_buf(1, _rand_f32(rng, 32), 32, writable=False),
                _f32_buf(2, None, 32, writable=True),
            ],
        }]
        self.assert_bitwise(b0, b1, bcallers)
        rep = Session.replay(BMM_MLIR, _gemm_contract(), b1.recipe(), executable=EXE)
        self.assertEqual(rep.candidate_identity, b1.candidate_identity)

    def test_hoist_invariant_pure_and_readonly_load(self) -> None:
        ct = {
            "schema": "kcert.program-contract/v1",
            "buffers": [
                {"argument": 0, "role": "input", "alignment": 16},
                {"argument": 1, "role": "input", "alignment": 16},
                {"argument": 2, "role": "output", "alignment": 16},
            ],
            "scalars": [],
            "separations": [[0, 2], [1, 2]],
        }
        rng = random.Random(20264)
        callers = [{
            "arguments": [
                {"allocation": 0, "offset": 0, "extent": 16, "stride": 1},
                {"allocation": 1, "offset": 0, "extent": 4, "stride": 1},
                {"allocation": 2, "offset": 0, "extent": 16, "stride": 1},
            ],
            "allocations": [
                _f32_buf(0, _rand_f32(rng, 16), 16, writable=False),
                _f32_buf(1, _rand_f32(rng, 4), 4, writable=False),
                _f32_buf(2, None, 16, writable=True),
            ],
        }]
        s0 = Session(HOIST_MLIR, ct, target="a100@v0", executable=EXE)
        # Hoist pure `row_base = muli %r, %c4` (pos 0) out of `inner` (at [3, 0])
        s1 = s0.lower("k", "loop.hoist_invariant", at=[3, 0], integers=[0])
        # Hoist separated readonly `scale = memref.load %w[%r]` (now pos 0 inside `inner` at [3, 1])
        s2 = s1.lower("k", "loop.hoist_invariant", at=[3, 1], integers=[0])
        self.assert_bitwise(s0, s2, callers)
        rep = Session.replay(HOIST_MLIR, ct, s2.recipe(), executable=EXE)
        self.assertEqual(rep.candidate_identity, s2.candidate_identity)

        # Loop-variant instruction (uses %c, now at pos 0 inside `inner` at [3, 2]) must be refused
        with self.assertRaises(Rejected):
            s2.lower("k", "loop.hoist_invariant", at=[3, 2], integers=[0])
        # Unseparated load (w not separated from out) must be refused
        ct_unsep = dict(ct, separations=[[0, 2]])
        u0 = Session(HOIST_MLIR, ct_unsep, target="a100@v0", executable=EXE)
        with self.assertRaises(Rejected):
            u0.lower("k", "loop.hoist_invariant", at=[3, 0], integers=[1])
        # Negative index and non-empty strings must be refused
        with self.assertRaises(Rejected):
            s0.lower("k", "loop.hoist_invariant", at=[3, 0], integers=[-1])
        with self.assertRaises(Rejected):
            s0.lower("k", "loop.hoist_invariant", at=[3, 0], integers=[0], strings=["x"])

        # Hoist from k = 1 (readonly load) AND default integers=[] (k = 0 pure op) out of carried scf.for
        c_callers = [{
            "arguments": [
                {"allocation": 0, "offset": 0, "extent": 16, "stride": 1},
                {"allocation": 1, "offset": 0, "extent": 4, "stride": 1},
                {"allocation": 2, "offset": 0, "extent": 4, "stride": 1},
            ],
            "allocations": [
                _f32_buf(0, _rand_f32(rng, 16), 16, writable=False),
                _f32_buf(1, _rand_f32(rng, 4), 4, writable=False),
                _f32_buf(2, None, 4, writable=True),
            ],
        }]
        c0 = Session(HOIST_CARRIED_MLIR, ct, target="a100@v0", executable=EXE)
        c1 = c0.lower("k", "loop.hoist_invariant", at=[4, 0], integers=[1])  # k > 0 load hoist from carried loop
        c2 = c1.lower("k", "loop.hoist_invariant", at=[4, 1], integers=[])   # default k = 0 pure hoist from carried loop
        self.assert_bitwise(c0, c2, c_callers)
        crep = Session.replay(HOIST_CARRIED_MLIR, ct, c2.recipe(), executable=EXE)
        self.assertEqual(crep.candidate_identity, c2.candidate_identity)

    def test_unroll_and_jam_general_aligned_and_runtime(self) -> None:
        s0 = Session(GEMM_MLIR, _gemm_contract(), target="a100@v0", executable=EXE)
        callers = _gemm_callers(20265)
        for ints in ([2], [3, 0], [2, 1], [4, 1]):
            with self.subTest(integers=ints):
                s1 = s0.lower("gemm", "loop.unroll_and_jam", at="n", integers=ints)
                self.assert_bitwise(s0, s1, callers)
                rep = Session.replay(GEMM_MLIR, _gemm_contract(), s1.recipe(), executable=EXE)
                self.assertEqual(rep.candidate_identity, s1.candidate_identity)

        # Non-divisible aligned mode (3 does not divide 4) must be refused
        with self.assertRaises(Rejected):
            s0.lower("gemm", "loop.unroll_and_jam", at="n", integers=[3, 1])
        # Factor out of [2..8] must be refused
        for bad in ([1], [9], [2, 2]):
            with self.subTest(bad=bad):
                with self.assertRaises(Rejected):
                    s0.lower("gemm", "loop.unroll_and_jam", at="n", integers=bad)
        # Unseparated views must be refused
        with self.assertRaises(Rejected):
            Session(GEMM_MLIR, _gemm_contract([[0, 2]]), target="a100@v0", executable=EXE).lower(
                "gemm", "loop.unroll_and_jam", at="n", integers=[2, 1]
            )

        # Runtime trip count: general mode succeeds across rows in {0, 1, 2, 5, 7}; aligned mode refused
        rt_ct = {
            "schema": "kcert.program-contract/v1",
            "buffers": [
                {"argument": 0, "role": "input", "alignment": 16},
                {"argument": 1, "role": "output", "alignment": 16},
            ],
            "scalars": [{"argument": 2, "lower": 0, "upper": 8}],
            "separations": [[0, 1]],
        }
        r0 = Session(RUNTIME_UJ_MLIR, rt_ct, target="a100@v0", executable=EXE)
        r1 = r0.lower("sum", "loop.unroll_and_jam", at="rows", integers=[3])
        rng = random.Random(20266)
        rt_callers = []
        for rows in (0, 1, 2, 3, 5, 7):
            rt_callers.append({
                "arguments": [
                    {"allocation": 0, "offset": 0, "extent": 32, "stride": 1},
                    {"allocation": 1, "offset": 0, "extent": 8, "stride": 1},
                    {"integer": rows},
                ],
                "allocations": [
                    _f32_buf(0, _rand_f32(rng, 32), 32, writable=False),
                    _f32_buf(1, None, 8, writable=True),
                ],
            })
        self.assert_bitwise(r0, r1, rt_callers)
        with self.assertRaises(Rejected):
            r0.lower("sum", "loop.unroll_and_jam", at="rows", integers=[2, 1])

        # Void inner loop (types = []): both general [2] and aligned [2, 1] modes
        v_ct = _gemm_contract()
        v0 = Session(VOID_INNER_UJ_MLIR, v_ct, target="a100@v0", executable=EXE)
        v_callers = [{
            "arguments": [
                {"allocation": 0, "offset": 0, "extent": 16, "stride": 1},
                {"allocation": 1, "offset": 0, "extent": 4, "stride": 1},
                {"allocation": 2, "offset": 0, "extent": 16, "stride": 1},
            ],
            "allocations": [
                _f32_buf(0, _rand_f32(rng, 16), 16, writable=False),
                _f32_buf(1, _rand_f32(rng, 4), 4, writable=False),
                _f32_buf(2, None, 16, writable=True),
            ],
        }]
        for ints in ([2], [2, 1]):
            with self.subTest(void_inner_integers=ints):
                v1 = v0.lower("k", "loop.unroll_and_jam", at="outer", integers=ints)
                self.assert_bitwise(v0, v1, v_callers)
                vrep = Session.replay(VOID_INNER_UJ_MLIR, v_ct, v1.recipe(), executable=EXE)
                self.assertEqual(vrep.candidate_identity, v1.candidate_identity)

        # Negative control: inner loop writing to memory must be rejected fail-closed
        ws0 = Session(INNER_STORE_UJ_MLIR, v_ct, target="a100@v0", executable=EXE)
        with self.assertRaises(Rejected):
            ws0.lower("k", "loop.unroll_and_jam", at="outer", integers=[2, 1])

    def test_full_2x2_gemm_composition(self) -> None:
        """End-to-end 2x2 register-blocked GEMM using ONLY PR 2 proved passes:
        unroll_and_jam(n, 2, aligned) -> hoist_invariant x2 -> interchange(m, no) -> unroll_and_jam(m, 2, aligned) -> hoist_invariant x2."""
        s0 = Session(GEMM_MLIR, _gemm_contract(), target="a100@v0", executable=EXE)
        # 1. Unroll-and-jam inner n-loop by 2 (aligned, no tail) inside m (at [4, 0])
        s1 = s0.lower("gemm", "loop.unroll_and_jam", at=[4, 0], integers=[2, 1])
        # 2. Hoist c_2 and q = divui(4, 2) out of outer m-loop
        s2 = s1.lower("gemm", "loop.hoist_invariant", at=[4], integers=[0])
        s3 = s2.lower("gemm", "loop.hoist_invariant", at=[5], integers=[0])
        # 3. Interchange (m, no) -> (no, m) across multi-store 2-accumulator body
        s4 = s3.lower("gemm", "loop.interchange", at=[6])
        # 4. Unroll-and-jam m-loop by 2 (aligned, no tail) inside no -> 4-accumulator single k-loop!
        s5 = s4.lower("gemm", "loop.unroll_and_jam", at=[6, 0], integers=[2, 1])
        # 5. Hoist inner c_2' and q' out of no -> clean 3-loop 2x2 blocked GEMM
        s6 = s5.lower("gemm", "loop.hoist_invariant", at=[6], integers=[0])
        s7 = s6.lower("gemm", "loop.hoist_invariant", at=[7], integers=[0])

        self.assert_bitwise(s0, s7, _gemm_callers(20267))
        text = s7.mlir("gemm")
        # Exactly 3 scf.for loops remain (no, mo, jammed k) and the jammed k-loop yields 4 f32 accumulators!
        self.assertEqual(text.count("scf.for"), 3)
        self.assertIn("(f32, f32, f32, f32)", text)
        rep = Session.replay(GEMM_MLIR, _gemm_contract(), s7.recipe(), executable=EXE)
        self.assertEqual(rep.candidate_identity, s7.candidate_identity)


if __name__ == "__main__":
    unittest.main()
