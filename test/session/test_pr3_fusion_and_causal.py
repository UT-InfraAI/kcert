"""End-to-end CPU tests for PR 3 proved passes:
  - loop.narrow_causal_domain (void & carried loops, SLt/SLe/SGe/SGt + mirrored
    operand order, clamped mode 0 & direct mode 1, enclosing loops, refusals)
  - pipeline.fuse_tile_stages (1D & tiled 2D row-major producer-consumer fusion,
    sibling horizontal tile fusion for SwiGLU/LoRA, multi-stage chained fusion,
    enclosing loops, refusals)
  - Composition with loop.reindex and Session.replay, verifying exact
    bit-for-bit equality against both the original stage and Python reference.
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
    return [struct.unpack("<f", struct.pack("<f", rng.choice([1e2, -1e2, 1.0, 0.25, -3.5]) * rng.random()))[0] for _ in range(n)]


def _unpack_f32(alloc: dict) -> list[float]:
    raw = bytes(alloc["bytes"])
    return list(struct.unpack(f"<{len(raw) // 4}f", raw))


# ---------------------------------------------------------------------------
# 1. Causal attention KV loops (carried SLe, carried SGe else-active, void SLt,
#    and direct-clamp mode 1)
# ---------------------------------------------------------------------------
CAUSAL_CARRIED_SLE_MLIR = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s: memref<16xf32>, %v: memref<16xf32>, %out: memref<4xf32>) {
    func.call @causal_row(%s, %v, %out) {kcert.stage = "causal_row"} : (memref<16xf32>, memref<16xf32>, memref<4xf32>) -> ()
    return
  }
  func.func @causal_row(%s: memref<16xf32>, %v: memref<16xf32>, %out: memref<4xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %f0 = arith.constant 0.0 : f32
    scf.for %q = %c0 to %c4 step %c1 {
      %q4 = arith.muli %q, %c4 : index
      %acc = scf.for %k = %c0 to %c4 step %c1 iter_args(%a = %f0) -> (f32) {
        %ok = arith.cmpi sle, %k, %q : index
        %nxt = scf.if %ok -> (f32) {
          %idx = arith.addi %q4, %k : index
          %sv = memref.load %s[%idx] : memref<16xf32>
          %vv = memref.load %v[%idx] : memref<16xf32>
          %upd = math.fma %sv, %vv, %a : f32
          scf.yield %upd : f32
        } else {
          scf.yield %a : f32
        }
        scf.yield %nxt : f32
      } {kcert.id = "kv"}
      memref.store %acc, %out[%q] : memref<4xf32>
    } {kcert.id = "q"}
    return
  }
}
"""

CAUSAL_TILED_SLT_MLIR = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s: memref<16xf32>, %out: memref<16xf32>) {
    func.call @causal_tile(%s, %out) {kcert.stage = "causal_tile"} : (memref<16xf32>, memref<16xf32>) -> ()
    return
  }
  func.func @causal_tile(%s: memref<16xf32>, %out: memref<16xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c4 = arith.constant 4 : index
    scf.for %q0 = %c0 to %c4 step %c2 {
      %q_end = arith.addi %q0, %c1 : index
      scf.for %k0 = %c0 to %c4 step %c2 {
        %active = arith.cmpi slt, %k0, %q_end : index
        scf.if %active {
          scf.for %r = %c0 to %c2 step %c1 {
            %qr = arith.addi %q0, %r : index
            %row = arith.muli %qr, %c4 : index
            scf.for %c = %c0 to %c2 step %c1 {
              %kc = arith.addi %k0, %c : index
              %idx = arith.addi %row, %kc : index
              %val = memref.load %s[%idx] : memref<16xf32>
              memref.store %val, %out[%idx] : memref<16xf32>
            }
          }
        }
      } {kcert.id = "kv_tile"}
    } {kcert.id = "q_tile"}
    return
  }
}
"""

CAUSAL_NEG_POLARITY_MLIR = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s: memref<16xf32>, %out: memref<4xf32>) {
    func.call @causal_sge(%s, %out) {kcert.stage = "causal_sge"} : (memref<16xf32>, memref<4xf32>) -> ()
    return
  }
  func.func @causal_sge(%s: memref<16xf32>, %out: memref<4xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %f0 = arith.constant 0.0 : f32
    scf.for %q = %c0 to %c4 step %c1 {
      %q4 = arith.muli %q, %c4 : index
      %q1 = arith.addi %q, %c1 : index
      %acc = scf.for %k = %c0 to %c4 step %c1 iter_args(%a = %f0) -> (f32) {
        %skip = arith.cmpi sge, %k, %q1 : index
        %nxt = scf.if %skip -> (f32) {
          scf.yield %a : f32
        } else {
          %idx = arith.addi %q4, %k : index
          %sv = memref.load %s[%idx] : memref<16xf32>
          %upd = arith.addf %a, %sv : f32
          scf.yield %upd : f32
        }
        scf.yield %nxt : f32
      } {kcert.id = "kv"}
      memref.store %acc, %out[%q] : memref<4xf32>
    } {kcert.id = "q"}
    return
  }
}
"""

CAUSAL_BAD_ELSE_MLIR = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s: memref<16xf32>, %out: memref<4xf32>) {
    func.call @bad(%s, %out) {kcert.stage = "bad"} : (memref<16xf32>, memref<4xf32>) -> ()
    return
  }
  func.func @bad(%s: memref<16xf32>, %out: memref<4xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %f0 = arith.constant 0.0 : f32
    %f1 = arith.constant 1.0 : f32
    scf.for %q = %c0 to %c4 step %c1 {
      %q4 = arith.muli %q, %c4 : index
      %acc = scf.for %k = %c0 to %c4 step %c1 iter_args(%a = %f0) -> (f32) {
        %ok = arith.cmpi sle, %k, %q : index
        %nxt = scf.if %ok -> (f32) {
          %idx = arith.addi %q4, %k : index
          %sv = memref.load %s[%idx] : memref<16xf32>
          %upd = arith.addf %a, %sv : f32
          scf.yield %upd : f32
        } else {
          %bad = arith.addf %a, %f1 : f32
          scf.yield %bad : f32
        }
        scf.yield %nxt : f32
      } {kcert.id = "kv"}
      memref.store %acc, %out[%q] : memref<4xf32>
    }
    return
  }
}
"""

# ---------------------------------------------------------------------------
# 2. Tiled 2D Producer-Consumer fusion (Add -> Row-Reduction/Norm)
#    Uses ordinary `0 to 4 step 2` tiled loops (no `N - T + 1` workaround).
# ---------------------------------------------------------------------------
TILED_PC_MLIR = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%a: memref<16xf32>, %b: memref<16xf32>, %t: memref<16xf32>, %out: memref<4xf32>) {
    func.call @add_reduce(%a, %b, %t, %out) {kcert.stage = "add_reduce"} : (memref<16xf32>, memref<16xf32>, memref<16xf32>, memref<4xf32>) -> ()
    return
  }
  func.func @add_reduce(%a: memref<16xf32>, %b: memref<16xf32>, %t: memref<16xf32>, %out: memref<4xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c4 = arith.constant 4 : index
    %f0 = arith.constant 0.0 : f32
    scf.for %r0 = %c0 to %c4 step %c2 {
      scf.for %dr = %c0 to %c2 step %c1 {
        %r = arith.addi %r0, %dr : index
        %base = arith.muli %r, %c4 : index
        scf.for %c = %c0 to %c4 step %c1 {
          %idx = arith.addi %base, %c : index
          %va = memref.load %a[%idx] : memref<16xf32>
          %vb = memref.load %b[%idx] : memref<16xf32>
          %sum = arith.addf %va, %vb : f32
          memref.store %sum, %t[%idx] : memref<16xf32>
        }
      }
    } {kcert.id = "stage_add"}
    scf.for %r0b = %c0 to %c4 step %c2 {
      scf.for %drb = %c0 to %c2 step %c1 {
        %rb = arith.addi %r0b, %drb : index
        %baseb = arith.muli %rb, %c4 : index
        %ss = scf.for %cb = %c0 to %c4 step %c1 iter_args(%acc = %f0) -> (f32) {
          %idxb = arith.addi %baseb, %cb : index
          %vt = memref.load %t[%idxb] : memref<16xf32>
          %upd = math.fma %vt, %vt, %acc : f32
          scf.yield %upd : f32
        }
        memref.store %ss, %out[%rb] : memref<4xf32>
      }
    } {kcert.id = "stage_sqsum"}
    return
  }
}
"""

# ---------------------------------------------------------------------------
# 2b. Tiled 1D `0 to 8 step 4` Producer-Consumer and Sibling Horizontal fusion
# ---------------------------------------------------------------------------
TILED_8_STEP4_PC_MLIR = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%a: memref<8xf32>, %b: memref<8xf32>, %t: memref<8xf32>, %out: memref<8xf32>) {
    func.call @vec_pc(%a, %b, %t, %out) {kcert.stage = "vec_pc"} : (memref<8xf32>, memref<8xf32>, memref<8xf32>, memref<8xf32>) -> ()
    return
  }
  func.func @vec_pc(%a: memref<8xf32>, %b: memref<8xf32>, %t: memref<8xf32>, %out: memref<8xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c8 = arith.constant 8 : index
    scf.for %m0 = %c0 to %c8 step %c4 {
      scf.for %dm = %c0 to %c4 step %c1 {
        %m = arith.addi %m0, %dm : index
        %va = memref.load %a[%m] : memref<8xf32>
        %vb = memref.load %b[%m] : memref<8xf32>
        %s = arith.addf %va, %vb : f32
        memref.store %s, %t[%m] : memref<8xf32>
      }
    } {kcert.id = "stage_add"}
    scf.for %m0b = %c0 to %c8 step %c4 {
      scf.for %dmb = %c0 to %c4 step %c1 {
        %mb = arith.addi %m0b, %dmb : index
        %vt = memref.load %t[%mb] : memref<8xf32>
        %sq = arith.mulf %vt, %vt : f32
        memref.store %sq, %out[%mb] : memref<8xf32>
      }
    } {kcert.id = "stage_sq"}
    return
  }
}
"""

TILED_8_STEP4_SIBLING_MLIR = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<8xf32>, %g: memref<8xf32>, %u: memref<8xf32>) {
    func.call @vec_sib(%x, %g, %u) {kcert.stage = "vec_sib"} : (memref<8xf32>, memref<8xf32>, memref<8xf32>) -> ()
    return
  }
  func.func @vec_sib(%x: memref<8xf32>, %g: memref<8xf32>, %u: memref<8xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c8 = arith.constant 8 : index
    %f2 = arith.constant 2.0 : f32
    %f3 = arith.constant 3.0 : f32
    scf.for %m0 = %c0 to %c8 step %c4 {
      scf.for %dm = %c0 to %c4 step %c1 {
        %m = arith.addi %m0, %dm : index
        %vx = memref.load %x[%m] : memref<8xf32>
        %vg = arith.mulf %vx, %f2 : f32
        memref.store %vg, %g[%m] : memref<8xf32>
      }
    } {kcert.id = "stage_g"}
    scf.for %m0b = %c0 to %c8 step %c4 {
      scf.for %dmb = %c0 to %c4 step %c1 {
        %mb = arith.addi %m0b, %dmb : index
        %vxb = memref.load %x[%mb] : memref<8xf32>
        %vu = arith.mulf %vxb, %f3 : f32
        memref.store %vu, %u[%mb] : memref<8xf32>
      }
    } {kcert.id = "stage_u"}
    return
  }
}
"""

# ---------------------------------------------------------------------------
# 3. Sibling Horizontal + Consumer 3-Stage Chain (SwiGLU gate + up -> mul)
#    Uses ordinary `0 to 4 step 2` tiled loops.
# ---------------------------------------------------------------------------
SWIGLU_CHAIN_MLIR = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<16xf32>, %wg: memref<16xf32>, %wu: memref<16xf32>, %g: memref<16xf32>, %u: memref<16xf32>, %y: memref<16xf32>) {
    func.call @swiglu(%x, %wg, %wu, %g, %u, %y) {kcert.stage = "swiglu"} : (memref<16xf32>, memref<16xf32>, memref<16xf32>, memref<16xf32>, memref<16xf32>, memref<16xf32>) -> ()
    return
  }
  func.func @swiglu(%x: memref<16xf32>, %wg: memref<16xf32>, %wu: memref<16xf32>, %g: memref<16xf32>, %u: memref<16xf32>, %y: memref<16xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c4 = arith.constant 4 : index
    %f0 = arith.constant 0.0 : f32
    scf.for %m0 = %c0 to %c4 step %c2 {
      scf.for %dm = %c0 to %c2 step %c1 {
        %m = arith.addi %m0, %dm : index
        %m4 = arith.muli %m, %c4 : index
        scf.for %n = %c0 to %c4 step %c1 {
          %acc = scf.for %k = %c0 to %c4 step %c1 iter_args(%a = %f0) -> (f32) {
            %xk = arith.addi %m4, %k : index
            %vx = memref.load %x[%xk] : memref<16xf32>
            %k4 = arith.muli %k, %c4 : index
            %wn = arith.addi %k4, %n : index
            %vw = memref.load %wg[%wn] : memref<16xf32>
            %nxt = math.fma %vx, %vw, %a : f32
            scf.yield %nxt : f32
          }
          %out_i = arith.addi %m4, %n : index
          memref.store %acc, %g[%out_i] : memref<16xf32>
        }
      }
    } {kcert.id = "gate"}
    scf.for %m0u = %c0 to %c4 step %c2 {
      scf.for %dmu = %c0 to %c2 step %c1 {
        %mu = arith.addi %m0u, %dmu : index
        %mu4 = arith.muli %mu, %c4 : index
        scf.for %nu = %c0 to %c4 step %c1 {
          %accu = scf.for %ku = %c0 to %c4 step %c1 iter_args(%au = %f0) -> (f32) {
            %xku = arith.addi %mu4, %ku : index
            %vxu = memref.load %x[%xku] : memref<16xf32>
            %ku4 = arith.muli %ku, %c4 : index
            %wnu = arith.addi %ku4, %nu : index
            %vwu = memref.load %wu[%wnu] : memref<16xf32>
            %nxtu = math.fma %vxu, %vwu, %au : f32
            scf.yield %nxtu : f32
          }
          %out_u = arith.addi %mu4, %nu : index
          memref.store %accu, %u[%out_u] : memref<16xf32>
        }
      }
    } {kcert.id = "up"}
    scf.for %m0f = %c0 to %c4 step %c2 {
      scf.for %dmf = %c0 to %c2 step %c1 {
        %mf = arith.addi %m0f, %dmf : index
        %mf4 = arith.muli %mf, %c4 : index
        scf.for %nf = %c0 to %c4 step %c1 {
          %idx = arith.addi %mf4, %nf : index
          %vg = memref.load %g[%idx] : memref<16xf32>
          %vu = memref.load %u[%idx] : memref<16xf32>
          %prod = arith.mulf %vg, %vu : f32
          memref.store %prod, %y[%idx] : memref<16xf32>
        }
      }
    } {kcert.id = "mul"}
    return
  }
}
"""

# ---------------------------------------------------------------------------
# 4. Cross-iteration dependency (negative control for pipeline.fuse_tile_stages)
# ---------------------------------------------------------------------------
CROSS_ITER_MLIR = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%a: memref<8xf32>, %t: memref<8xf32>, %out: memref<8xf32>) {
    func.call @bad_fuse(%a, %t, %out) {kcert.stage = "bad_fuse"} : (memref<8xf32>, memref<8xf32>, memref<8xf32>) -> ()
    return
  }
  func.func @bad_fuse(%a: memref<8xf32>, %t: memref<8xf32>, %out: memref<8xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    scf.for %i = %c0 to %c4 step %c1 {
      %v = memref.load %a[%i] : memref<8xf32>
      memref.store %v, %t[%i] : memref<8xf32>
    } {kcert.id = "s0"}
    scf.for %j = %c0 to %c4 step %c1 {
      %j1 = arith.addi %j, %c1 : index
      %vt = memref.load %t[%j1] : memref<8xf32>
      memref.store %vt, %out[%j] : memref<8xf32>
    } {kcert.id = "s1"}
    return
  }
}
"""

# ---------------------------------------------------------------------------
# 5. Composition: fuse_tile_stages + narrow_causal_domain + loop.reindex
# ---------------------------------------------------------------------------
COMPOSED_CAUSAL_FUSE_MLIR = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%a: memref<16xf32>, %t: memref<16xf32>, %out: memref<4xf32>) {
    func.call @causal_fused(%a, %t, %out) {kcert.stage = "causal_fused"} : (memref<16xf32>, memref<16xf32>, memref<4xf32>) -> ()
    return
  }
  func.func @causal_fused(%a: memref<16xf32>, %t: memref<16xf32>, %out: memref<4xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %f0 = arith.constant 0.0 : f32
    %f2 = arith.constant 2.0 : f32
    scf.for %q = %c0 to %c4 step %c1 {
      %q4 = arith.muli %q, %c4 : index
      scf.for %k = %c0 to %c4 step %c1 {
        %idx = arith.addi %q4, %k : index
        %va = memref.load %a[%idx] : memref<16xf32>
        %sc = arith.mulf %va, %f2 : f32
        memref.store %sc, %t[%idx] : memref<16xf32>
      }
    } {kcert.id = "scale_scores"}
    scf.for %qb = %c0 to %c4 step %c1 {
      %qb4 = arith.muli %qb, %c4 : index
      %acc = scf.for %kb = %c0 to %c4 step %c1 iter_args(%s = %f0) -> (f32) {
        %ok = arith.cmpi sle, %kb, %qb : index
        %nxt = scf.if %ok -> (f32) {
          %idxb = arith.addi %qb4, %kb : index
          %vt = memref.load %t[%idxb] : memref<16xf32>
          %upd = arith.addf %s, %vt : f32
          scf.yield %upd : f32
        } else {
          scf.yield %s : f32
        }
        scf.yield %nxt : f32
      }
      memref.store %acc, %out[%qb] : memref<4xf32>
    } {kcert.id = "causal_sum"}
    return
  }
}
"""


@unittest.skipUnless(EXE.is_file(), "requires extracted public compiler")
class Pr3FusionAndCausalTests(unittest.TestCase):
    def assert_bitwise(self, base: Session, candidate: Session, callers: list[dict]) -> None:
        for caller in callers:
            ref = base.execute(caller, original=True)["allocations"]
            self.assertEqual(candidate.execute(caller)["allocations"], ref)

    def test_pr3_passes_registered(self) -> None:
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
        s0 = Session(CAUSAL_CARRIED_SLE_MLIR, ct, target="a100@v0", executable=EXE)
        passes = {p["name"]: p["version"] for p in s0.registry()["passes"]}
        for name in ("loop.narrow_causal_domain", "pipeline.fuse_tile_stages"):
            self.assertIn(name, passes)
            self.assertEqual(passes[name], 1)

    def test_narrow_causal_domain_carried_sle_and_replay(self) -> None:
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
        rng = random.Random(30301)
        callers = []
        for _ in range(3):
            s_vals = _rand_f32(rng, 16)
            v_vals = _rand_f32(rng, 16)
            callers.append({
                "arguments": [
                    {"allocation": 0, "offset": 0, "extent": 16, "stride": 1},
                    {"allocation": 1, "offset": 0, "extent": 16, "stride": 1},
                    {"allocation": 2, "offset": 0, "extent": 4, "stride": 1},
                ],
                "allocations": [
                    _f32_buf(0, s_vals, 16, writable=False),
                    _f32_buf(1, v_vals, 16, writable=False),
                    _f32_buf(2, None, 4, writable=True),
                ],
            })
        s0 = Session(CAUSAL_CARRIED_SLE_MLIR, ct, target="a100@v0", executable=EXE)
        # Body of causal_row: 4 constants (0..3), then outer for %q at 4; inside %q: muli at 0, inner for %k at 1
        s1 = s0.lower("causal_row", "loop.narrow_causal_domain", at=[4, 1], integers=[0])
        self.assertNotIn("scf.if", s1.mlir("causal_row"))
        self.assertIn("arith.select", s1.mlir("causal_row"))
        self.assert_bitwise(s0, s1, callers)
        replayed = Session.replay(CAUSAL_CARRIED_SLE_MLIR, ct, s1.recipe(), executable=EXE)
        self.assertEqual(replayed.candidate_identity, s1.candidate_identity)
        self.assert_bitwise(s0, replayed, callers)

    def test_narrow_causal_domain_tiled_slt_and_sge_direct_and_refusals(self) -> None:
        ct_tile = {
            "schema": "kcert.program-contract/v1",
            "buffers": [
                {"argument": 0, "role": "input", "alignment": 16},
                {"argument": 1, "role": "output", "alignment": 16},
            ],
            "scalars": [],
            "separations": [[0, 1]],
        }
        rng = random.Random(30302)
        s_vals = _rand_f32(rng, 16)
        tile_callers = [{
            "arguments": [
                {"allocation": 0, "offset": 0, "extent": 16, "stride": 1},
                {"allocation": 1, "offset": 0, "extent": 16, "stride": 1},
            ],
            "allocations": [
                _f32_buf(0, s_vals, 16, writable=False),
                _f32_buf(1, [0.0] * 16, 16, writable=True),
            ],
        }]
        st0 = Session(CAUSAL_TILED_SLT_MLIR, ct_tile, target="a100@v0", executable=EXE)
        # 4 constants (0..3), outer for %q0 at 4; inside %q0: addi at 0, inner for %k0 at 1
        st1 = st0.lower("causal_tile", "loop.narrow_causal_domain", at=[4, 1])
        self.assertNotIn("scf.if", st1.mlir("causal_tile"))
        self.assert_bitwise(st0, st1, tile_callers)

        # SGe else-active in direct mode 1 (q + 1 <= 4)
        sge_callers = [{
            "arguments": [
                {"allocation": 0, "offset": 0, "extent": 16, "stride": 1},
                {"allocation": 1, "offset": 0, "extent": 4, "stride": 1},
            ],
            "allocations": [
                _f32_buf(0, s_vals, 16, writable=False),
                _f32_buf(1, None, 4, writable=True),
            ],
        }]
        sn0 = Session(CAUSAL_NEG_POLARITY_MLIR, ct_tile, target="a100@v0", executable=EXE)
        # 4 constants (0..3), outer for %q at 4; inside %q: muli at 0, addi at 1, inner for %k at 2
        sn1 = sn0.lower("causal_sge", "loop.narrow_causal_domain", at=[4, 2], integers=[1])
        self.assertNotIn("scf.if", sn1.mlir("causal_sge"))
        self.assertNotIn("arith.select", sn1.mlir("causal_sge"))
        self.assert_bitwise(sn0, sn1, sge_callers)

        # Negative control: non-identity else branch must be rejected
        sb0 = Session(CAUSAL_BAD_ELSE_MLIR, ct_tile, target="a100@v0", executable=EXE)
        with self.assertRaises(Rejected):
            sb0.lower("bad", "loop.narrow_causal_domain", at=[5, 1])

        # Parameter validation refusals (invalid mode integer and non-empty strings)
        with self.assertRaises(Rejected):
            sn0.lower("causal_sge", "loop.narrow_causal_domain", at=[4, 2], integers=[9])
        with self.assertRaises(Rejected):
            sn0.lower("causal_sge", "loop.narrow_causal_domain", at=[4, 2], integers=[0], strings=["x"])

        # SGt else-active (k > q) + mirrored SGe (q >= k) + Mode 1 Inclusive (SLe direct)
        sgt_mlir = CAUSAL_NEG_POLARITY_MLIR.replace("arith.cmpi sge, %k, %q1", "arith.cmpi sgt, %k, %q")
        ssgt0 = Session(sgt_mlir, ct_tile, target="a100@v0", executable=EXE)
        ssgt1 = ssgt0.lower("causal_sge", "loop.narrow_causal_domain", at=[4, 2], integers=[0])
        self.assertNotIn("scf.if", ssgt1.mlir("causal_sge"))
        self.assert_bitwise(ssgt0, ssgt1, sge_callers)
        # Mode 1 Inclusive: q in [0, 4) -> q + 1 <= 4 = hi, so direct clamp succeeds without arith.select!
        ssgt_direct = ssgt0.lower("causal_sge", "loop.narrow_causal_domain", at=[4, 2], integers=[1])
        self.assertNotIn("scf.if", ssgt_direct.mlir("causal_sge"))
        self.assertNotIn("arith.select", ssgt_direct.mlir("causal_sge"))
        self.assert_bitwise(ssgt0, ssgt_direct, sge_callers)

        mirrored_mlir = CAUSAL_CARRIED_SLE_MLIR.replace("arith.cmpi sle, %k, %q", "arith.cmpi sge, %q, %k")
        ct_mir = {
            "schema": "kcert.program-contract/v1",
            "buffers": [
                {"argument": 0, "role": "input", "alignment": 16},
                {"argument": 1, "role": "input", "alignment": 16},
                {"argument": 2, "role": "output", "alignment": 16},
            ],
            "scalars": [],
            "separations": [[0, 2], [1, 2]],
        }
        sm0 = Session(mirrored_mlir, ct_mir, target="a100@v0", executable=EXE)
        sm1 = sm0.lower("causal_row", "loop.narrow_causal_domain", at=[4, 1], integers=[1])
        self.assertNotIn("scf.if", sm1.mlir("causal_row"))
        self.assertNotIn("arith.select", sm1.mlir("causal_row"))
        mir_callers = [{
            "arguments": [
                {"allocation": 0, "offset": 0, "extent": 16, "stride": 1},
                {"allocation": 1, "offset": 0, "extent": 16, "stride": 1},
                {"allocation": 2, "offset": 0, "extent": 4, "stride": 1},
            ],
            "allocations": [
                _f32_buf(0, s_vals, 16, writable=False),
                _f32_buf(1, _rand_f32(rng, 16), 16, writable=False),
                _f32_buf(2, None, 4, writable=True),
            ],
        }]
        self.assert_bitwise(sm0, sm1, mir_callers)

    def test_fuse_tile_stages_tiled_2d_producer_consumer_and_replay(self) -> None:
        ct = {
            "schema": "kcert.program-contract/v1",
            "buffers": [
                {"argument": 0, "role": "input", "alignment": 16},
                {"argument": 1, "role": "input", "alignment": 16},
                {"argument": 2, "role": "state", "alignment": 16},
                {"argument": 3, "role": "output", "alignment": 16},
            ],
            "scalars": [],
            "separations": [[0, 2], [0, 3], [1, 2], [1, 3], [2, 3]],
        }
        rng = random.Random(30303)
        callers = []
        for _ in range(3):
            callers.append({
                "arguments": [
                    {"allocation": 0, "offset": 0, "extent": 16, "stride": 1},
                    {"allocation": 1, "offset": 0, "extent": 16, "stride": 1},
                    {"allocation": 2, "offset": 0, "extent": 16, "stride": 1},
                    {"allocation": 3, "offset": 0, "extent": 4, "stride": 1},
                ],
                "allocations": [
                    _f32_buf(0, _rand_f32(rng, 16), 16, writable=False),
                    _f32_buf(1, _rand_f32(rng, 16), 16, writable=False),
                    _f32_buf(2, [0.0] * 16, 16, writable=True, readable=True),
                    _f32_buf(3, None, 4, writable=True),
                ],
            })
        s0 = Session(TILED_PC_MLIR, ct, target="a100@v0", executable=EXE)
        # 5 constants (0..4), stage_add at 5, stage_sqsum at 6
        s1 = s0.lower("add_reduce", "pipeline.fuse_tile_stages", at=[5])
        self.assert_bitwise(s0, s1, callers)
        replayed = Session.replay(TILED_PC_MLIR, ct, s1.recipe(), executable=EXE)
        self.assertEqual(replayed.candidate_identity, s1.candidate_identity)
        self.assert_bitwise(s0, replayed, callers)

    def test_fuse_tile_stages_0_to_8_step_4_pc_and_sibling(self) -> None:
        ct_pc = {
            "schema": "kcert.program-contract/v1",
            "buffers": [
                {"argument": 0, "role": "input", "alignment": 16},
                {"argument": 1, "role": "input", "alignment": 16},
                {"argument": 2, "role": "state", "alignment": 16},
                {"argument": 3, "role": "output", "alignment": 16},
            ],
            "scalars": [],
            "separations": [[0, 2], [0, 3], [1, 2], [1, 3], [2, 3]],
        }
        rng = random.Random(30306)
        pc_callers = [{
            "arguments": [{"allocation": i, "offset": 0, "extent": 8, "stride": 1} for i in range(4)],
            "allocations": [
                _f32_buf(0, _rand_f32(rng, 8), 8, writable=False),
                _f32_buf(1, _rand_f32(rng, 8), 8, writable=False),
                _f32_buf(2, [0.0] * 8, 8, writable=True, readable=True),
                _f32_buf(3, None, 8, writable=True),
            ],
        }]
        s0 = Session(TILED_8_STEP4_PC_MLIR, ct_pc, target="a100@v0", executable=EXE)
        # 4 constants (0..3), stage_add at 4, stage_sq at 5
        s1 = s0.lower("vec_pc", "pipeline.fuse_tile_stages", at=[4])
        self.assert_bitwise(s0, s1, pc_callers)
        replayed = Session.replay(TILED_8_STEP4_PC_MLIR, ct_pc, s1.recipe(), executable=EXE)
        self.assertEqual(replayed.candidate_identity, s1.candidate_identity)
        self.assert_bitwise(s0, replayed, pc_callers)

        ct_sib = {
            "schema": "kcert.program-contract/v1",
            "buffers": [
                {"argument": 0, "role": "input", "alignment": 16},
                {"argument": 1, "role": "output", "alignment": 16},
                {"argument": 2, "role": "output", "alignment": 16},
            ],
            "scalars": [],
            "separations": [[0, 1], [0, 2], [1, 2]],
        }
        sib_callers = [{
            "arguments": [{"allocation": i, "offset": 0, "extent": 8, "stride": 1} for i in range(3)],
            "allocations": [
                _f32_buf(0, _rand_f32(rng, 8), 8, writable=False),
                _f32_buf(1, None, 8, writable=True),
                _f32_buf(2, None, 8, writable=True),
            ],
        }]
        b0 = Session(TILED_8_STEP4_SIBLING_MLIR, ct_sib, target="a100@v0", executable=EXE)
        # 6 constants (0..5), stage_g at 6, stage_u at 7
        b1 = b0.lower("vec_sib", "pipeline.fuse_tile_stages", at=[6])
        self.assert_bitwise(b0, b1, sib_callers)
        breplayed = Session.replay(TILED_8_STEP4_SIBLING_MLIR, ct_sib, b1.recipe(), executable=EXE)
        self.assertEqual(breplayed.candidate_identity, b1.candidate_identity)
        self.assert_bitwise(b0, breplayed, sib_callers)

    def test_fuse_tile_stages_swiglu_sibling_then_consumer_chain(self) -> None:
        # Args: 0=x(in), 1=wg(in), 2=wu(in), 3=g(state), 4=u(state), 5=y(out)
        seps = [[i, j] for i in range(6) for j in range(i + 1, 6) if j >= 3]
        ct = {
            "schema": "kcert.program-contract/v1",
            "buffers": [
                {"argument": 0, "role": "input", "alignment": 16},
                {"argument": 1, "role": "input", "alignment": 16},
                {"argument": 2, "role": "input", "alignment": 16},
                {"argument": 3, "role": "state", "alignment": 16},
                {"argument": 4, "role": "state", "alignment": 16},
                {"argument": 5, "role": "output", "alignment": 16},
            ],
            "scalars": [],
            "separations": seps,
        }
        rng = random.Random(30304)
        callers = [{
            "arguments": [{"allocation": i, "offset": 0, "extent": 16, "stride": 1} for i in range(6)],
            "allocations": [
                _f32_buf(0, _rand_f32(rng, 16), 16, writable=False),
                _f32_buf(1, _rand_f32(rng, 16), 16, writable=False),
                _f32_buf(2, _rand_f32(rng, 16), 16, writable=False),
                _f32_buf(3, [0.0] * 16, 16, writable=True, readable=True),
                _f32_buf(4, [0.0] * 16, 16, writable=True, readable=True),
                _f32_buf(5, None, 16, writable=True),
            ],
        }]
        s0 = Session(SWIGLU_CHAIN_MLIR, ct, target="a100@v0", executable=EXE)
        # 5 constants (0..4): Step 1 sibling horizontal fusion of gate (site 5) and up (site 6)
        s1 = s0.lower("swiglu", "pipeline.fuse_tile_stages", at=[5])
        # Step 2: producer-consumer fusion of (gate+up) (site 5) and mul (now site 6)
        s2 = s1.lower("swiglu", "pipeline.fuse_tile_stages", at=[5])
        self.assert_bitwise(s0, s1, callers)
        self.assert_bitwise(s0, s2, callers)
        replayed = Session.replay(SWIGLU_CHAIN_MLIR, ct, s2.recipe(), executable=EXE)
        self.assertEqual(replayed.candidate_identity, s2.candidate_identity)
        self.assert_bitwise(s0, replayed, callers)

    def test_fuse_tile_stages_negative_controls(self) -> None:
        # 1. Cross-iteration read T[j+1] must refuse
        ct_cross = {
            "schema": "kcert.program-contract/v1",
            "buffers": [
                {"argument": 0, "role": "input", "alignment": 16},
                {"argument": 1, "role": "state", "alignment": 16},
                {"argument": 2, "role": "output", "alignment": 16},
            ],
            "scalars": [],
            "separations": [[0, 1], [0, 2], [1, 2]],
        }
        sc0 = Session(CROSS_ITER_MLIR, ct_cross, target="a100@v0", executable=EXE)
        with self.assertRaises(Rejected):
            sc0.lower("bad_fuse", "pipeline.fuse_tile_stages", at=[3])

        # 2. Missing separation between t (2) and out (3) must refuse
        ct_nosep = {
            "schema": "kcert.program-contract/v1",
            "buffers": [
                {"argument": 0, "role": "input", "alignment": 16},
                {"argument": 1, "role": "input", "alignment": 16},
                {"argument": 2, "role": "state", "alignment": 16},
                {"argument": 3, "role": "output", "alignment": 16},
            ],
            "scalars": [],
            "separations": [[0, 2], [0, 3], [1, 2], [1, 3]],
        }
        sn0 = Session(TILED_PC_MLIR, ct_nosep, target="a100@v0", executable=EXE)
        with self.assertRaises(Rejected):
            sn0.lower("add_reduce", "pipeline.fuse_tile_stages", at=[5])

        # 3. Unexpected integers or strings parameters must refuse
        ct_ok = {
            "schema": "kcert.program-contract/v1",
            "buffers": ct_nosep["buffers"],
            "scalars": [],
            "separations": [[0, 2], [0, 3], [1, 2], [1, 3], [2, 3]],
        }
        sok = Session(TILED_PC_MLIR, ct_ok, target="a100@v0", executable=EXE)
        with self.assertRaises(Rejected):
            sok.lower("add_reduce", "pipeline.fuse_tile_stages", at=[5], integers=[1])
        with self.assertRaises(Rejected):
            sok.lower("add_reduce", "pipeline.fuse_tile_stages", at=[5], strings=["x"])

    def test_composition_fuse_causal_narrow_and_reindex(self) -> None:
        ct = {
            "schema": "kcert.program-contract/v1",
            "buffers": [
                {"argument": 0, "role": "input", "alignment": 16},
                {"argument": 1, "role": "state", "alignment": 16},
                {"argument": 2, "role": "output", "alignment": 16},
            ],
            "scalars": [],
            "separations": [[0, 1], [0, 2], [1, 2]],
        }
        rng = random.Random(30305)
        a_vals = _rand_f32(rng, 16)
        callers = [{
            "arguments": [
                {"allocation": 0, "offset": 0, "extent": 16, "stride": 1},
                {"allocation": 1, "offset": 0, "extent": 16, "stride": 1},
                {"allocation": 2, "offset": 0, "extent": 4, "stride": 1},
            ],
            "allocations": [
                _f32_buf(0, a_vals, 16, writable=False),
                _f32_buf(1, [0.0] * 16, 16, writable=True, readable=True),
                _f32_buf(2, None, 4, writable=True),
            ],
        }]
        s0 = Session(COMPOSED_CAUSAL_FUSE_MLIR, ct, target="a100@v0", executable=EXE)
        # 5 constants (0..4), scale_scores at 5, causal_sum at 6
        s1 = s0.lower("causal_fused", "pipeline.fuse_tile_stages", at=[5])
        # Inside fused loop at site 5: muli(0), for_k(1), muli_b(2), for_kb_causal(3), store(4)
        s2 = s1.lower("causal_fused", "loop.narrow_causal_domain", at=[5, 3])
        self.assertNotIn("scf.if", s2.mlir("causal_fused"))
        # Also tile the fused inner score loop by width=2, stride=1 via loop.reindex!
        s3 = s2.lower("causal_fused", "loop.reindex", at=[5, 1], integers=[0, 2, 1])
        self.assert_bitwise(s0, s1, callers)
        self.assert_bitwise(s0, s2, callers)
        self.assert_bitwise(s0, s3, callers)
        replayed = Session.replay(COMPOSED_CAUSAL_FUSE_MLIR, ct, s3.recipe(), executable=EXE)
        self.assertEqual(replayed.candidate_identity, s3.candidate_identity)
        self.assert_bitwise(s0, replayed, callers)


if __name__ == "__main__":
    unittest.main()
