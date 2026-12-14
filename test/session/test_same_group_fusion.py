"""fuse.same_group in drop mode (#1639): LayerNorm stats + normalize_gelu (the L2_34 shape).

1. A scaled-down L2_34 pipeline (2 rows x 4 groups x 8 lanes, constant counts): stats stores
   mean and denom per group; normalize_gelu reads them at i divu 8. same_group drops BOTH
   intermediates to SSA (the multi-intermediate drop path), prunes their parameters, executes
   bitwise-equal to the unfused pipeline, and replays.
2. The real L2_34 stage bodies (bench/kernelbench/l2/l2_layernorm_transposed/kcert/a100/p34)
   with constant counts (rows = 2048): the Coq checker accepts the candidate (check only).
3. The checked-in L2_34 pipeline passes runtime counts (%rows, %scaled_rows_131072). The checker
   receives the pipeline's scaled-slot table (#1637) and accepts with the premise that the slot
   holds rows * 131072, rows within its contract bound (recorded as value_premises).
4. Keep mode on the L2_3 shape, scaled down (2 rows x 4x4x4 volume, LayerNorm over W=4, AvgPool3d(2)
   with the normalize inlined into the pool's fold): stats stores mean and denom; norm_pool reads
   them at address / 4. same_group keep interleaves, per row and pooled depth d < 2, stats' LN rows
   [8d, 8d+8) and norm_pool's outputs [4d, 4d+4); mean and denom stay in global memory. The fused
   stage executes bitwise-equal to the unfused pipeline (every allocation) and replays. The same
   pipeline with a runtime %rows (contract bound 2) fuses with a stride-1 slot premise and executes
   bitwise-equal at rows = 0, 1, 2.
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

from kcert import Rejected, Session

EXE = Path(os.environ.get("KCERT_SOURCE_CORE", ROOT / "outputs/public-native/source_core"))
P34 = ROOT / "bench/kernelbench/l2/l2_layernorm_transposed/kcert/a100/p34"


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


SMALL_MLIR = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%z: memref<64xf32>, %gamma: memref<8xf32>, %beta: memref<8xf32>, %out: memref<64xf32>) {
    %c2 = arith.constant 2 : index
    %c64 = arith.constant 64 : index
    %mean = memref.alloc() : memref<8xf32>
    %denom = memref.alloc() : memref<8xf32>
    func.call @stats(%z, %mean, %denom, %c2) {kcert.stage = "stats"} : (memref<64xf32>, memref<8xf32>, memref<8xf32>, index) -> ()
    func.call @normalize_gelu(%z, %mean, %denom, %gamma, %beta, %out, %c64) {kcert.stage = "normalize_gelu"} : (memref<64xf32>, memref<8xf32>, memref<8xf32>, memref<8xf32>, memref<8xf32>, memref<64xf32>, index) -> ()
    return
  }

  func.func @stats(%z: memref<64xf32>, %mean: memref<8xf32>, %denom: memref<8xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c32 = arith.constant 32 : index
    %c4 = arith.constant 4 : index
    %c8 = arith.constant 8 : index
    %f8 = arith.constant 0x41000000 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %f0 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %base = arith.muli %r, %c32 : index
      %output_base = arith.muli %r, %c4 : index
      scf.for %g = %zero to %c4 step %one {
        %offset = arith.muli %g, %c8 : index
        %first = arith.addi %base, %offset : index
        %shift = memref.load %z[%first] : memref<64xf32>
        %t1, %t2 = scf.for %lane = %zero to %c8 step %one iter_args(%a = %f0, %b = %f0) -> (f32, f32) {
          %index = arith.addi %first, %lane : index
          %v = memref.load %z[%index] : memref<64xf32>
          %d = arith.subf %v, %shift : f32
          %q = arith.mulf %d, %d : f32
          %next1 = arith.addf %a, %d : f32
          %next2 = arith.addf %b, %q : f32
          scf.yield %next1, %next2 : f32, f32
        } {kcert.id = "k"}
        %moment1 = arith.divf %t1, %f8 : f32
        %second = arith.divf %t2, %f8 : f32
        %square = arith.mulf %moment1, %moment1 : f32
        %raw = arith.subf %second, %square : f32
        %low = arith.cmpf ole, %raw, %f0 : f32
        %var = arith.select %low, %f0, %raw : f32
        %shifted = arith.addf %var, %feps : f32
        %std = math.sqrt %shifted : f32
        %average = arith.addf %shift, %moment1 : f32
        %out_index = arith.addi %output_base, %g : index
        memref.store %average, %mean[%out_index] : memref<8xf32>
        memref.store %std, %denom[%out_index] : memref<8xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @normalize_gelu(%z: memref<64xf32>, %mean: memref<8xf32>, %denom: memref<8xf32>, %gamma: memref<8xf32>, %beta: memref<8xf32>, %out: memref<64xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c8 = arith.constant 8 : index
    %f3f3504f3 = arith.constant 0x3F3504F3 : f32
    %f3f000000 = arith.constant 0x3F000000 : f32
    %f3f800000 = arith.constant 0x3F800000 : f32
    scf.for %i = %zero to %count step %one {
      %w1 = memref.load %z[%i] : memref<64xf32>
      %grp2 = arith.divui %i, %c8 : index
      %w3 = memref.load %mean[%grp2] : memref<8xf32>
      %v4 = arith.subf %w1, %w3 : f32
      %w5 = memref.load %denom[%grp2] : memref<8xf32>
      %v6 = arith.divf %v4, %w5 : f32
      %col7 = arith.remui %i, %c8 : index
      %w8 = memref.load %gamma[%col7] : memref<8xf32>
      %v9 = arith.mulf %v6, %w8 : f32
      %w10 = memref.load %beta[%col7] : memref<8xf32>
      %v11 = arith.addf %v9, %w10 : f32
      %z12 = arith.mulf %v11, %f3f3504f3 : f32
      %erf13 = math.erf %z12 {kcert.arithmetic = "fp32-erf-approx/v1"} : f32
      %h14 = arith.mulf %v11, %f3f000000 : f32
      %w15 = arith.addf %f3f800000, %erf13 : f32
      %g16 = arith.mulf %h14, %w15 : f32
      %v17 = arith.mulf %g16, %f3f800000 : f32
      memref.store %v17, %out[%i] : memref<64xf32>
    } {kcert.id = "elem"}
    return
  }
}
"""

SMALL_CONTRACT = {
    "schema": "kcert.program-contract/v1",
    "buffers": [
        {"argument": 0, "role": "input", "alignment": 4},
        {"argument": 1, "role": "input", "alignment": 4},
        {"argument": 2, "role": "input", "alignment": 4},
        {"argument": 3, "role": "output", "alignment": 4},
    ],
    "scalars": [],
    "separations": [[0, 3], [1, 3], [2, 3]],
}

KEEP_MLIR = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%z: memref<128xf32>, %gamma: memref<4xf32>, %beta: memref<4xf32>, %out: memref<16xf32>) {
    %c2 = arith.constant 2 : index
    %mean = memref.alloc() : memref<32xf32>
    %denom = memref.alloc() : memref<32xf32>
    func.call @stats(%z, %mean, %denom, %c2) {kcert.stage = "stats"} : (memref<128xf32>, memref<32xf32>, memref<32xf32>, index) -> ()
    func.call @norm_pool(%z, %mean, %denom, %gamma, %beta, %out, %c2) {kcert.stage = "norm_pool"} : (memref<128xf32>, memref<32xf32>, memref<32xf32>, memref<4xf32>, memref<4xf32>, memref<16xf32>, index) -> ()
    return
  }

  func.func @stats(%z: memref<128xf32>, %mean: memref<32xf32>, %denom: memref<32xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c16 = arith.constant 16 : index
    %c4 = arith.constant 4 : index
    %f4 = arith.constant 0x40800000 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %f0 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %base = arith.muli %r, %c64 : index
      %output_base = arith.muli %r, %c16 : index
      scf.for %g = %zero to %c16 step %one {
        %offset = arith.muli %g, %c4 : index
        %first = arith.addi %base, %offset : index
        %shift = memref.load %z[%first] : memref<128xf32>
        %t1, %t2 = scf.for %lane = %zero to %c4 step %one iter_args(%a = %f0, %b = %f0) -> (f32, f32) {
          %index = arith.addi %first, %lane : index
          %v = memref.load %z[%index] : memref<128xf32>
          %d = arith.subf %v, %shift : f32
          %q = arith.mulf %d, %d : f32
          %next1 = arith.addf %a, %d : f32
          %next2 = arith.addf %b, %q : f32
          scf.yield %next1, %next2 : f32, f32
        } {kcert.id = "k"}
        %moment1 = arith.divf %t1, %f4 : f32
        %second = arith.divf %t2, %f4 : f32
        %square = arith.mulf %moment1, %moment1 : f32
        %raw = arith.subf %second, %square : f32
        %low = arith.cmpf ole, %raw, %f0 : f32
        %var = arith.select %low, %f0, %raw : f32
        %shifted = arith.addf %var, %feps : f32
        %std = math.sqrt %shifted : f32
        %average = arith.addf %shift, %moment1 : f32
        %out_index = arith.addi %output_base, %g : index
        memref.store %average, %mean[%out_index] : memref<32xf32>
        memref.store %std, %denom[%out_index] : memref<32xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @norm_pool(%z: memref<128xf32>, %mean: memref<32xf32>, %denom: memref<32xf32>, %gamma: memref<4xf32>, %beta: memref<4xf32>, %output: memref<16xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %plane = arith.constant 64 : index
    %positions = arith.constant 8 : index
    %lanes = arith.constant 8 : index
    %pooled_h = arith.constant 4 : index
    %window_h = arith.constant 4 : index
    %pitch_h = arith.constant 16 : index
    %pooled_w = arith.constant 2 : index
    %window_w = arith.constant 2 : index
    %pitch_w = arith.constant 4 : index
    %step_d = arith.constant 2 : index
    %step_h = arith.constant 2 : index
    %step_w = arith.constant 2 : index
    %c4 = arith.constant 4 : index
    %initial = arith.constant 0.0 : f32
    %divisor = arith.constant 8.0 : f32
    scf.for %r = %zero to %rows step %one {
      %base = arith.muli %r, %plane : index
      %out_base = arith.muli %r, %positions : index
      scf.for %position = %zero to %positions step %one {
        %folded = scf.for %lane = %zero to %lanes step %one iter_args(%acc = %initial) -> (f32) {
          %out_d = arith.divui %position, %pooled_h : index
          %out_rest_d = arith.remui %position, %pooled_h : index
          %lane_d = arith.divui %lane, %window_h : index
          %lane_rest_d = arith.remui %lane, %window_h : index
          %start_d = arith.muli %out_d, %step_d : index
          %in_d = arith.addi %start_d, %lane_d : index
          %out_h = arith.divui %out_rest_d, %pooled_w : index
          %out_rest_h = arith.remui %out_rest_d, %pooled_w : index
          %lane_h = arith.divui %lane_rest_d, %window_w : index
          %lane_rest_h = arith.remui %lane_rest_d, %window_w : index
          %start_h = arith.muli %out_h, %step_h : index
          %in_h = arith.addi %start_h, %lane_h : index
          %start_w = arith.muli %out_rest_h, %step_w : index
          %in_w = arith.addi %start_w, %lane_rest_h : index
          %off_d = arith.muli %in_d, %pitch_h : index
          %off_h = arith.muli %in_h, %pitch_w : index
          %sum_h = arith.addi %off_d, %off_h : index
          %sum_w = arith.addi %sum_h, %in_w : index
          %address = arith.addi %base, %sum_w : index
          %x = memref.load %z[%address] : memref<128xf32>
          %grp = arith.divui %address, %c4 : index
          %m = memref.load %mean[%grp] : memref<32xf32>
          %centered = arith.subf %x, %m : f32
          %dn = memref.load %denom[%grp] : memref<32xf32>
          %scaled = arith.divf %centered, %dn : f32
          %col = arith.remui %address, %c4 : index
          %gm = memref.load %gamma[%col] : memref<4xf32>
          %weighted = arith.mulf %scaled, %gm : f32
          %bt = memref.load %beta[%col] : memref<4xf32>
          %y = arith.addf %weighted, %bt : f32
          %next = arith.addf %acc, %y : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %averaged = arith.divf %folded, %divisor : f32
        %out_index = arith.addi %out_base, %position : index
        memref.store %averaged, %output[%out_index] : memref<16xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
"""

def _keep_runtime_mlir() -> str:
    text = KEEP_MLIR.replace(
        "%out: memref<16xf32>) {\n    %c2 = arith.constant 2 : index\n",
        "%out: memref<16xf32>, %rows: index) {\n")
    return text.replace("%c2) {kcert.stage", "%rows) {kcert.stage")


KEEP_CONTRACT = {
    "schema": "kcert.program-contract/v1",
    "buffers": [
        {"argument": 0, "role": "input", "alignment": 4},
        {"argument": 1, "role": "input", "alignment": 4},
        {"argument": 2, "role": "input", "alignment": 4},
        {"argument": 3, "role": "output", "alignment": 4},
    ],
    "scalars": [],
    "separations": [[0, 3], [1, 3], [2, 3]],
}


def _p34_constant_count_program() -> tuple[str, dict]:
    """The real unfused L2_34 stats and normalize_gelu bodies, with the counts passed as constants."""
    from bench.export.l2 import export_l2_pipeline
    from bench.kernelbench.l2.l2_layernorm_transposed import workload

    text = export_l2_pipeline(workload.spec(34), name="l2_p34_unfused").mlir
    stats = text[text.index("  func.func @stats("):text.index("  func.func @normalize_gelu(")]
    norm = text[text.index("  func.func @normalize_gelu("):text.rindex("}")]
    big, small = "memref<268435456xf32>", "memref<4194304xf32>"
    head = f"""module attributes {{kcert.schema = "kcert.program/v1"}} {{
  func.func @pipeline(%z: {big}, %gamma: memref<64xf32>, %beta: memref<64xf32>, %out: {big}) {{
    %c2048 = arith.constant 2048 : index
    %c268435456 = arith.constant 268435456 : index
    %mean = memref.alloc() : {small}
    %denom = memref.alloc() : {small}
    func.call @stats(%z, %mean, %denom, %c2048) {{kcert.stage = "stats"}} : ({big}, {small}, {small}, index) -> ()
    func.call @normalize_gelu(%z, %mean, %denom, %gamma, %beta, %out, %c268435456) {{kcert.stage = "normalize_gelu"}} : ({big}, {small}, {small}, memref<64xf32>, memref<64xf32>, {big}, index) -> ()
    return
  }}

"""
    contract = {
        "schema": "kcert.program-contract/v1",
        "buffers": [
            {"argument": 0, "role": "input", "alignment": 4},
            {"argument": 1, "role": "input", "alignment": 4},
            {"argument": 2, "role": "input", "alignment": 4},
            {"argument": 3, "role": "output", "alignment": 4},
        ],
        "scalars": [],
        "separations": [[0, 3], [1, 3], [2, 3]],
    }
    return head + stats + norm + "}\n", contract


@unittest.skipUnless(EXE.exists(), "native source_core not built")
class SameGroupFusionTests(unittest.TestCase):
    def test_small_l2_34_drops_mean_and_denom_executes_and_replays(self) -> None:
        s0 = Session(SMALL_MLIR, contract=SMALL_CONTRACT, executable=EXE)
        s1 = s0.fuse(["stats", "normalize_gelu"], via="same_group", mode="drop", name="stats_norm")
        self.assertEqual([st.id for st in s1.stages()], ["stats_norm"])
        fused_stage = s1._program["stages"][0]
        bufs = [a["buf"] for a in fused_stage["args"] if a["kind"] == "buffer"]
        internal = [i for i, b in enumerate(s0._program["buffers"]) if b.get("name") in ("mean", "denom")]
        self.assertEqual(len(internal), 2)
        for b in internal:
            self.assertNotIn(b, bufs)
        self.assertEqual(s1.recipe()["steps"][-1]["via"], "same_group")

        z = [((i * 37) % 23 - 11) * 0.125 for i in range(64)]
        gamma = [1.0 + 0.0625 * i for i in range(8)]
        beta = [0.03125 * i - 0.1 for i in range(8)]
        caller = {
            "arguments": [
                {"allocation": 0, "offset": 0, "extent": 64, "stride": 1},
                {"allocation": 1, "offset": 0, "extent": 8, "stride": 1},
                {"allocation": 2, "offset": 0, "extent": 8, "stride": 1},
                {"allocation": 3, "offset": 0, "extent": 64, "stride": 1},
            ],
            "allocations": [
                _alloc(0, _pack_f32(z), readable=True, writable=False),
                _alloc(1, _pack_f32(gamma), readable=True, writable=False),
                _alloc(2, _pack_f32(beta), readable=True, writable=False),
                _alloc(3, _pack_f32([0.0] * 64), readable=False, writable=True),
            ],
        }
        ref = s0.execute(caller, original=True)["allocations"]
        got = s1.execute(caller)["allocations"]
        self.assertEqual(got, ref)

        replayed = Session.replay(SMALL_MLIR, SMALL_CONTRACT, s1.recipe(), executable=EXE)
        self.assertEqual(replayed.stages()[0].stage_identity, s1.stages()[0].stage_identity)
        self.assertEqual(replayed.execute(caller)["allocations"], ref)

    def test_keep_mode_needs_a_consumer_nest(self) -> None:
        # Keep mode interleaves two nests over the same rows; a flat consumer is refused.
        s0 = Session(SMALL_MLIR, contract=SMALL_CONTRACT, executable=EXE)
        with self.assertRaises(Rejected):
            s0.fuse(["stats", "normalize_gelu"], via="same_group", mode="keep", name="stats_norm")

    def test_l2_3_shape_keep_stats_norm_pool_bitwise_and_replays(self) -> None:
        s0 = Session(KEEP_MLIR, contract=KEEP_CONTRACT, executable=EXE)
        s1 = s0.fuse(["stats", "norm_pool"], via="same_group", mode="keep", name="stats_norm_pool")
        self.assertEqual([st.id for st in s1.stages()], ["stats_norm_pool"])
        fused_stage = s1._program["stages"][0]
        bufs = [a["buf"] for a in fused_stage["args"] if a["kind"] == "buffer"]
        internal = [i for i, b in enumerate(s0._program["buffers"]) if b.get("name") in ("mean", "denom")]
        self.assertEqual(len(internal), 2)
        for b in internal:
            self.assertIn(b, bufs)  # kept
        step = s1.recipe()["steps"][-1]
        self.assertEqual(step["via"], "same_group")
        self.assertEqual(step.get("modes"), ["keep"])
        ops = s1._program["symbols"][fused_stage["symbol"]]["body"]["operations"]
        consts = [o["attributes"]["value"]["value"] for o in ops if o["name"] == "arith.constant"
                  and o["attributes"].get("value", {}).get("kind") == "integer"]
        self.assertEqual(consts[-3:], [0, 2, 1])  # group loop d in [0, 2): KA = 8 LN rows, KB = 4 outputs

        z = [((i * 37) % 23 - 11) * 0.125 for i in range(128)]
        gamma = [1.0 + 0.0625 * i for i in range(4)]
        beta = [0.03125 * i - 0.1 for i in range(4)]
        caller = {
            "arguments": [
                {"allocation": 0, "offset": 0, "extent": 128, "stride": 1},
                {"allocation": 1, "offset": 0, "extent": 4, "stride": 1},
                {"allocation": 2, "offset": 0, "extent": 4, "stride": 1},
                {"allocation": 3, "offset": 0, "extent": 16, "stride": 1},
            ],
            "allocations": [
                _alloc(0, _pack_f32(z), readable=True, writable=False),
                _alloc(1, _pack_f32(gamma), readable=True, writable=False),
                _alloc(2, _pack_f32(beta), readable=True, writable=False),
                _alloc(3, _pack_f32([0.0] * 16), readable=False, writable=True),
            ],
        }
        ref = s0.execute(caller, original=True)["allocations"]
        got = s1.execute(caller)["allocations"]
        self.assertEqual(got, ref)

        replayed = Session.replay(KEEP_MLIR, KEEP_CONTRACT, s1.recipe(), executable=EXE)
        self.assertEqual(replayed.stages()[0].stage_identity, s1.stages()[0].stage_identity)
        self.assertEqual(replayed.execute(caller)["allocations"], ref)

    @unittest.skipUnless(P34.exists(), "L2_34 bench pipeline not present")
    def test_real_l2_34_bodies_with_constant_counts(self) -> None:
        mlir, contract = _p34_constant_count_program()
        s0 = Session(mlir, contract=contract, executable=EXE)
        s1 = s0.fuse(["stats", "normalize_gelu"], via="same_group", mode="drop", name="stats_norm")
        self.assertEqual([st.id for st in s1.stages()], ["stats_norm"])
        bufs = [a["buf"] for a in s1._program["stages"][0]["args"] if a["kind"] == "buffer"]
        internal = [i for i, b in enumerate(s0._program["buffers"]) if b.get("name") in ("mean", "denom")]
        self.assertEqual(len(internal), 2)
        for b in internal:
            self.assertNotIn(b, bufs)

    @unittest.skipUnless(P34.exists(), "L2_34 bench pipeline not present")
    def test_real_l2_34_runtime_counts_with_scaled_table(self) -> None:
        contract = json.loads((P34 / "contract.json").read_text())
        s0 = Session(P34 / "source.mlir", contract, executable=EXE)
        s1 = s0.fuse(["stats", "normalize_gelu"], via="same_group", mode="drop", name="stats_norm")
        self.assertIn("stats_norm", [st.id for st in s1.stages()])
        step = s1.recipe()["steps"][-1]
        premises = step.get("value_premises")
        self.assertEqual(len(premises), 1)
        self.assertEqual({k: premises[0][k] for k in ("kind", "stride", "upper")},
                         {"kind": "scaled-slot", "stride": 131072, "upper": 2048})

    def test_l2_3_shape_keep_runtime_rows(self) -> None:
        contract = dict(KEEP_CONTRACT, scalars=[{"argument": 4, "lower": 0, "upper": 2}])
        mlir = _keep_runtime_mlir()
        s0 = Session(mlir, contract=contract, executable=EXE)
        s1 = s0.fuse(["stats", "norm_pool"], via="same_group", mode="keep", name="stats_norm_pool")
        self.assertEqual([st.id for st in s1.stages()], ["stats_norm_pool"])
        premises = s1.recipe()["steps"][-1].get("value_premises")
        self.assertEqual(len(premises), 1)
        self.assertEqual({k: premises[0][k] for k in ("kind", "param", "stride", "upper")},
                         {"kind": "scaled-slot", "param": 4, "stride": 1, "upper": 2})
        z = [((i * 29) % 19 - 9) * 0.25 for i in range(128)]
        for rows in (0, 1, 2):
            caller = {
                "arguments": [
                    {"allocation": 0, "offset": 0, "extent": 128, "stride": 1},
                    {"allocation": 1, "offset": 0, "extent": 4, "stride": 1},
                    {"allocation": 2, "offset": 0, "extent": 4, "stride": 1},
                    {"allocation": 3, "offset": 0, "extent": 16, "stride": 1},
                    {"integer": rows},
                ],
                "allocations": [
                    _alloc(0, _pack_f32(z), readable=True, writable=False),
                    _alloc(1, _pack_f32([1.0, 0.5, 2.0, 1.5]), readable=True, writable=False),
                    _alloc(2, _pack_f32([0.0, 0.25, -0.5, 1.0]), readable=True, writable=False),
                    _alloc(3, _pack_f32([0.0] * 16), readable=False, writable=True),
                ],
            }
            with self.subTest(rows=rows):
                self.assertEqual(s1.execute(caller)["allocations"], s0.execute(caller, original=True)["allocations"])
        replayed = Session.replay(mlir, contract, s1.recipe(), executable=EXE)
        self.assertEqual(replayed.stages()[0].stage_identity, s1.stages()[0].stage_identity)


if __name__ == "__main__":
    unittest.main()
