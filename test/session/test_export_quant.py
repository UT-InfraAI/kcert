"""Focused end-to-end tests for `bench.export.quant` (AWQ, GPTQ, NF4, BitNet ternary).

Verifies export to `kcert.program/v1`, Session admission/lowering across both
`a100@v0` and `h100@v0`, internal scratch promotion, v2 `values` premises,
`loop.vectorize` literal scalar bound preservation, emission, label resolution,
and `Session.replay()` determinism.
"""
from __future__ import annotations

import os
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from kcert import Session
from bench.export.quant import (
    QuantStageSpec,
    export_quant_pipeline,
    export_quant_problem,
    list_quant_problems,
)

EXE = Path(os.environ.get("KCERT_SOURCE_CORE", ROOT / "outputs/public-native/source_core")).resolve()
if not EXE.is_file():
    EXE = (ROOT / "outputs/public/source_core").resolve()


class QuantExportSessionTests(unittest.TestCase):
    # ------------------------------------------------------------------
    # 1. AWQ dequantize + AWQ GEMV (exact & fp16-rounded-dot/v1)
    # ------------------------------------------------------------------
    def test_awq_dequantize_and_gemv_session_and_replay(self):
        self.assertIn("awq_dequantize", list_quant_problems())
        self.assertIn("torque_nf4", list_quant_problems())

        for profile in ("a100@v0", "h100@v0"):
            device = f"test-{profile}"
            # AWQ dequantize f16 + loop.output-group
            exp_dq = export_quant_problem("awq_dequantize", variant="f16")
            s_dq = exp_dq.open_session(target=profile, device=device, executable=EXE)
            sid = s_dq.stages()[0].id
            s_dq = s_dq.lower(sid, "loop.output-group", at=[21], integers=[4, 64])
            self.assertEqual(s_dq.stages()[0].state, "lowered")
            em_dq = s_dq.emit_one(sid, argument_metadata="none")
            self.assertIn(b"gpu.func", em_dq)
            rep_dq = Session.replay(exp_dq.mlir, exp_dq.contract, s_dq.recipe(), device=device, executable=EXE)
            self.assertEqual(rep_dq.candidate_identity, s_dq.candidate_identity)
            self.assertEqual(rep_dq.emit_one(sid, argument_metadata="none"), em_dq)

            # AWQ GEMV f16 under fp16-rounded-dot/v1 with parallel-half-dot-fp16
            exp_g = export_quant_problem("awq_gemv", variant="f16", policy="fp16-rounded-dot/v1")
            s_g = exp_g.open_session(target=profile, device=device, executable=EXE)
            gid = s_g.stages()[0].id
            s_g = s_g.lower(gid, "parallel-half-dot-fp16", at=[13, 2, 8], integers=[32], policy="fp16-rounded-dot/v1")
            self.assertEqual(s_g.stages()[0].state, "lowered")
            self.assertEqual(s_g.stages()[0].policy, "fp16-rounded-dot/v1")
            self.assertEqual(s_g.summary()["public_relation"], "mixed-budget/v1")
            em_g = s_g.emit_one(gid, argument_metadata="none")
            self.assertIn(b"gpu.func", em_g)
            rep_g = Session.replay(exp_g.mlir, exp_g.contract, s_g.recipe(), device=device, executable=EXE)
            self.assertEqual(rep_g.candidate_identity, s_g.candidate_identity)
            self.assertEqual(rep_g.emit_one(gid, argument_metadata="none"), em_g)

    # ------------------------------------------------------------------
    # 2. Torque GPTQ 2-stage pipeline (pass1 -> internal partial -> reduce)
    # ------------------------------------------------------------------
    def test_torque_gptq_pipeline_session_and_replay(self):
        from bench.quant.torque_gptq.suite import Shape as GptqShape

        shape = GptqShape(k=128, columns=16)
        exp = export_quant_problem("torque_gptq", variant="pipeline", k=128, columns=16)
        self.assertIn("%partial = memref.alloc() : memref<16xf32>", exp.mlir)
        self.assertIn("known_grid_size = array<i32: 1, 1, 1>", exp.mlir)

        for profile in ("a100@v0", "h100@v0"):
            device = f"test-{profile}"
            sess = exp.open_session(target=profile, device=device, executable=EXE)
            self.assertEqual([st.id for st in sess.stages()], ["pass1", "reduce"])
            summary = sess.summary()
            st_by_id = {st["id"]: st for st in summary["stages"]}
            self.assertEqual(st_by_id["reduce"]["producers"][0]["producer"]["stage"], "pass1")

            red_row = sess.labels("reduce")["row"]
            sess = sess.lower(
                "reduce",
                "loop.map_output_folds_tiled",
                at=red_row,
                integers=[1, 16, 1],
                strings=["static_launch"],
            )
            # Replay of non-empty-site tiled lowering on reduce reproduces stage identity and emission
            sess_red_only = exp.open_session(target=profile, device=device, executable=EXE).lower(
                "reduce",
                "loop.map_output_folds_tiled",
                at=red_row,
                integers=[1, 16, 1],
                strings=["static_launch"],
            )
            rep_red = Session.replay(
                exp.mlir, exp.contract, sess_red_only.recipe(), device=device, executable=EXE
            )
            self.assertEqual(rep_red.candidate_identity, sess_red_only.candidate_identity)
            self.assertEqual(
                rep_red.emit_one("reduce", argument_metadata="none"),
                sess_red_only.emit_one("reduce", argument_metadata="none"),
            )

            sess = sess.lower("pass1", "integer.pack_int4_fp32", at=[])
            sess = sess.lower(
                "pass1",
                "loop.map_output_folds_tiled",
                at=sess.labels("pass1")["row"],
                integers=[shape.tiles, 16, 1],
                strings=["static_launch"],
            )
            self.assertEqual([st.state for st in sess.stages()], ["lowered", "lowered"])
            for st_name in ("pass1", "reduce"):
                em = sess.emit_one(st_name, argument_metadata="none")
                self.assertIn(b"gpu.func", em)

    # ------------------------------------------------------------------
    # 3. Torque NF4 + archived codebook lookup
    # ------------------------------------------------------------------
    def test_torque_nf4_and_lookup_session_and_replay(self):
        from bench.quant.torque_nf4.check import output_site

        exp_nf4 = export_quant_problem("torque_nf4", k=64, columns=2)
        self.assertIn("known_block_size = array<i32: 1, 1, 1>", exp_nf4.mlir)

        for profile in ("a100@v0", "h100@v0"):
            device = f"test-{profile}"
            sess = exp_nf4.open_session(target=profile, device=device, executable=EXE)
            sid = sess.stages()[0].id
            labels = sess.labels(sid)
            self.assertIn("loop0", labels)
            self.assertEqual(labels["loop0"], output_site(sess._program["symbols"][sess.stages()[0].symbol]))
            sess_mapped = sess.lower(sid, "loop.map_output_folds", at="loop0", integers=[1, 32])
            rep_mapped = Session.replay(
                exp_nf4.mlir, exp_nf4.contract, sess_mapped.recipe(), device=device, executable=EXE
            )
            self.assertEqual(rep_mapped.candidate_identity, sess_mapped.candidate_identity)
            self.assertEqual(
                rep_mapped.emit_one(sid, argument_metadata="none"),
                sess_mapped.emit_one(sid, argument_metadata="none"),
            )

            sess = sess_mapped.lower(sid, "memory.constant_lookup", at=[])
            self.assertEqual(sess.stages()[0].state, "lowered")
            em_nf4 = sess.emit_one(sid, argument_metadata="none")
            self.assertIn(b"gpu.func", em_nf4)

        # Archived NF4 LUT codebook kernel from study/torque-nf4-lookup
        exp_book = export_quant_problem("torque_nf4_lookup", variant="book-0")
        sess_book = exp_book.open_session(target="h100@v0", device="test-h100@v0", executable=EXE)
        bid = sess_book.stages()[0].id
        sess_book = sess_book.lower(bid, "memory.constant_lookup", at=[])
        self.assertEqual(sess_book.stages()[0].state, "lowered")
        em_book = sess_book.emit_one(bid, argument_metadata="none")
        self.assertIn(b"gpu.func", em_book)

    # ------------------------------------------------------------------
    # 4. BitNet ternary 1.58-bit: packed dot16 + subgroup i32 reduction
    # ------------------------------------------------------------------
    def test_bitnet_ternary_packed_and_subgroup_session_and_replay(self):
        exp = export_quant_problem("bitnet_ternary", n=16, k=32)

        for profile in ("a100@v0", "h100@v0"):
            device = f"test-{profile}"
            # Path A: integer.ternary_dot16 + loop.map_output_folds (targeted via Session.labels)
            s0 = exp.open_session(target=profile, device=device, executable=EXE)
            sid = s0.stages()[0].id
            s_mapped = s0.lower(sid, "loop.map_output_folds", at="row", integers=[1, 32])
            rep_mapped = Session.replay(exp.mlir, exp.contract, s_mapped.recipe(), device=device, executable=EXE)
            self.assertEqual(rep_mapped.candidate_identity, s_mapped.candidate_identity)
            self.assertEqual(
                rep_mapped.emit_one(sid, argument_metadata="none"),
                s_mapped.emit_one(sid, argument_metadata="none"),
            )

            s1 = s0.lower(sid, "integer.ternary_dot16", at=[])
            self.assertIn("row", s1.labels(sid))
            s1 = s1.lower(sid, "loop.map_output_folds", at="row", integers=[1, 32])
            self.assertEqual(s1.stages()[0].state, "lowered")
            em1 = s1.emit_one(sid, argument_metadata="none")
            self.assertIn(b"gpu.func", em1)

            # Path B: loop.reduce_i32_subgroup
            s2 = exp.open_session(target=profile, device=device, executable=EXE)
            s2 = s2.lower(sid, "loop.reduce_i32_subgroup", at=[], integers=[32])
            self.assertEqual(s2.stages()[0].state, "lowered")
            em2 = s2.emit_one(sid, argument_metadata="none")
            self.assertIn(b"gpu.func", em2)
            # The contract-facts text is the proved warp program: every exchange is outside the active-output guard (#1701).
            self.assertEqual(s2.emission_assurance(sid), {
                "label": "proved", "theorem": "Kcert.Core.WarpSubgroupEmission.tracked_subgroup_emit_proved_sound"})
            facts = s2.emit_one(sid)
            self.assertEqual(facts.count(b"nvvm.shfl.sync bfly"), 5)
            self.assertNotIn(b"%ksg_", facts)
            self.assertEqual(s2.emission_assurance(sid, argument_metadata="none"), {"label": "general"})

    # ------------------------------------------------------------------
    # 5. Multi-stage dequant->GEMV + v2 values premise + loop.vectorize literal bounds
    # ------------------------------------------------------------------
    def test_dequant_gemv_pipeline_and_v2_vectorize_bounds(self):
        from bench.quant.awq_dequantize import suite as dq_suite

        dq_src, dq_ct, _dq_wit = dq_suite.load("f32")
        gemv_src = """module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @dequant_gemv(%weight: memref<2048xf32>, %x: memref<256xf32>, %out: memref<8xf32>, %batches: index) kernel {
      %c0 = arith.constant 0 : index
      %c1 = arith.constant 1 : index
      %c8 = arith.constant 8 : index
      %c256 = arith.constant 256 : index
      %zero = arith.constant 0.0 : f32
      scf.for %b = %c0 to %batches step %c1 {
        %ob = arith.muli %b, %c8 : index
        scf.for %col = %c0 to %c8 step %c1 {
          %acc = scf.for %row = %c0 to %c256 step %c1 iter_args(%s = %zero) -> (f32) {
            %wb = arith.muli %row, %c8 : index
            %wi = arith.addi %wb, %col : index
            %w = memref.load %weight[%wi] : memref<2048xf32>
            %xv = memref.load %x[%row] : memref<256xf32>
            %p = arith.mulf %w, %xv : f32
            %n = arith.addf %s, %p : f32
            scf.yield %n : f32
          }
          %oi = arith.addi %ob, %col : index
          memref.store %acc, %out[%oi] : memref<8xf32>
        }
      }
      gpu.return
    }
  }
}
"""
        gemv_ct = {
            "schema": "kcert.source-contract/v1",
            "scalars": [{"argument": 3, "lower": 0, "upper": 1}],
            "buffers": [
                {
                    "argument": 0,
                    "alignment": 4,
                    "readable": True,
                    "writable": False,
                    "initialized": [{"start": ["view_offset", 0], "length": ["constant", 2048 * 4]}],
                },
                {
                    "argument": 1,
                    "alignment": 4,
                    "readable": True,
                    "writable": False,
                    "initialized": [{"start": ["view_offset", 1], "length": ["constant", 256 * 4]}],
                },
                {"argument": 2, "alignment": 4, "readable": False, "writable": True, "initialized": []},
            ],
            "separations": [[0, 2], [1, 2]],
        }
        exp_pipe = export_quant_pipeline(
            [
                QuantStageSpec("dequant", dq_src, dq_ct, ["qweight", "qzeros", "scales", "w_deq", ("scalar", "rows")]),
                QuantStageSpec("gemv", gemv_src, gemv_ct, ["w_deq", "x", "out", ("const", 1)]),
            ],
            name="awq_dequant_gemv",
        )
        self.assertIn("%w_deq = memref.alloc() : memref<2048xf32>", exp_pipe.mlir)
        for profile in ("a100@v0", "h100@v0"):
            device = f"test-{profile}"
            s_pipe = exp_pipe.open_session(target=profile, device=device, executable=EXE)
            self.assertEqual(s_pipe.summary()["stages"][1]["producers"][0]["producer"]["stage"], "dequant")
            s_pipe = s_pipe.lower("dequant", "loop.output-group", at=[21], integers=[1, 32])
            s_pipe = s_pipe.lower("gemv", "loop.map_output_folds", at=[5], integers=[1, 32])
            self.assertEqual([st.state for st in s_pipe.stages()], ["lowered", "lowered"])
            rep_pipe = Session.replay(
                exp_pipe.mlir, exp_pipe.contract, s_pipe.recipe(), device=device, executable=EXE
            )
            self.assertEqual(rep_pipe.candidate_identity, s_pipe.candidate_identity)
            for sid in ("dequant", "gemv"):
                em = s_pipe.emit_one(sid, argument_metadata="none")
                self.assertIn(b"gpu.func", em)
                self.assertEqual(rep_pipe.emit_one(sid, argument_metadata="none"), em)

        # v2 contract values premise + loop.vectorize literal bound [0, 256] preservation
        vec_src = """module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @scale_vec(%x: memref<256xf32>, %y: memref<256xf32>, %n: index) kernel {
      %c0 = arith.constant 0 : index
      %c1 = arith.constant 1 : index
      %s = arith.constant 0.5 : f32
      scf.for %i = %c0 to %n step %c1 {
        %v = memref.load %x[%i] : memref<256xf32>
        %r = arith.mulf %v, %s : f32
        memref.store %r, %y[%i] : memref<256xf32>
      }
      gpu.return
    }
  }
}
"""
        vec_ct = {
            "schema": "kcert.source-contract/v2",
            "scalars": [{"argument": 2, "lower": 0, "upper": 256}],
            "buffers": [
                {
                    "argument": 0,
                    "alignment": 16,
                    "readable": True,
                    "writable": False,
                    "initialized": [{"start": ["view_offset", 0], "length": ["constant", 256 * 4]}],
                },
                {"argument": 1, "alignment": 16, "readable": False, "writable": True, "initialized": []},
            ],
            "separations": [[0, 1]],
            "values": [
                {"argument": 0, "format": "f32", "kind": "finite-magnitude", "magnitude_below_power": 54},
                {"argument": 0, "format": "f32", "kind": "no-subnormal"},
            ],
        }
        exp_vec = export_quant_pipeline(
            [
                QuantStageSpec(
                    "scale_vec",
                    vec_src,
                    vec_ct,
                    ["x", "y", ("const", 256)],
                    steps=[("loop.parallelize", [3], [1, 64], []), ("loop.vectorize", [], [4], [])],
                )
            ],
            name="quant_v2_vec",
        )
        self.assertEqual(exp_vec.contract["values"], vec_ct["values"])
        self.assertEqual((exp_vec.public_scalars[0]["lower"], exp_vec.public_scalars[0]["upper"]), (0, 256))

        for profile in ("a100@v0", "h100@v0"):
            device = f"test-{profile}"
            s_vec = exp_vec.open_session(target=profile, device=device, executable=EXE)
            s_vec = s_vec.lower("scale_vec", "loop.parallelize", at="elem", grid=1, block=64)
            s_vec = s_vec.lower("scale_vec", "loop.vectorize", at="elem", width=4)
            self.assertEqual(s_vec.stages()[0].state, "lowered")
            em_vec = s_vec.emit_one("scale_vec", argument_metadata="none")
            self.assertIn(b"vector.load", em_vec)
            self.assertIn(b"vector.store", em_vec)
            rep_vec = Session.replay(exp_vec.mlir, exp_vec.contract, s_vec.recipe(), device=device, executable=EXE)
            self.assertEqual(rep_vec.candidate_identity, s_vec.candidate_identity)
            self.assertEqual(rep_vec.emit_one("scale_vec", argument_metadata="none"), em_vec)


if __name__ == "__main__":
    unittest.main()
