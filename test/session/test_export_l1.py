"""Focused CPU-only tests for KernelBench L1 exporters (`bench/export/l1.py`).

Covers single-kernel strict FP32 L1, TF32/WGMMA v2-premised L1, and multi-stage
L1 pipelines across both `a100@v0` and `h100@v0`, verifying `Session` admission,
lowering, emission, and `Session.replay()`.
"""
from __future__ import annotations

import copy
import json
import os
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from kcert import Session
from kcert._mlir_parser import normalize_source
from bench.export.l1 import (
    L1StageSpec,
    apply_stage_hints,
    export_l1_kernel,
    export_l1_stages,
)
from runtime.toolchain import PINS

EXE = Path(os.environ.get("KCERT_SOURCE_CORE", ROOT / "outputs/public-native/source_core")).resolve()
if not EXE.is_file():
    EXE = (ROOT / "outputs/public/source_core").resolve()


class ExportL1Tests(unittest.TestCase):
    def test_single_kernel_strict_fp32_emission_and_replay(self):
        # 1. Static serial kernel preserves initialized/separations/launch attrs
        sq_dir = ROOT / "bench/kernelbench/l1/gemm/square_matmul"
        sq_src = (sq_dir / "source.mlir").read_bytes()
        sq_ct = json.loads((sq_dir / "contract.json").read_text())

        exp_serial = export_l1_kernel(sq_src, sq_ct, name="sq_serial")
        self.assertEqual(exp_serial.contract["separations"], [[0, 2], [1, 2]])
        self.assertEqual(exp_serial.contract["buffers"][0]["initialized"], sq_ct["buffers"][0]["initialized"])
        s_ser = exp_serial.open_session(target="a100@v0", device="test-export-l1", executable=EXE)
        sid_ser = exp_serial.stage_hints[0].stage_id
        em_ser = s_ser.emit_one(sid_ser, argument_metadata="none")
        self.assertIn(b"gpu.func", em_ser)
        rep_ser = Session.replay(
            exp_serial.mlir, exp_serial.contract, s_ser.recipe(), device="test-export-l1", executable=EXE
        )
        self.assertEqual(rep_ser.candidate_identity, s_ser.candidate_identity)
        self.assertEqual(rep_ser.emit_one(sid_ser, argument_metadata="none"), em_ser)

        # 2. Lowered strict FP32 GEMM admits, lowers, emits, and replays on both a100@v0 and h100@v0
        from bench.kernelbench.l1.gemm.gemm_layouts.workload import LayoutShape

        sh = LayoutShape(128, 128, 16, "l1_fp32_nn")
        steps = (("contraction.ordered_fp32_tiles", [], [64, 128, 8, 32, 64, 4, 1], []),)
        exp = export_l1_kernel(sh.source(), sh.contract(), name="fp32_gemm", policy="exact", steps=steps)
        sid = exp.stage_hints[0].stage_id
        for profile in ("a100@v0", "h100@v0"):
            sess = exp.open_session(target=profile, device="test-export-l1", executable=EXE)
            sess = apply_stage_hints(sess, exp)
            self.assertEqual(sess.stages()[0].state, "lowered")
            em = sess.emit_one(sid, argument_metadata="none")
            self.assertIn(b"gpu.func", em)
            self.assertIn(b"math.fma", em)
            rep = Session.replay(exp.mlir, exp.contract, sess.recipe(), device="test-export-l1", executable=EXE)
            self.assertEqual(rep.candidate_identity, sess.candidate_identity)
            self.assertEqual(rep.emit_one(sid, argument_metadata="none"), em)

    def test_tf32_v2_premised_and_wgmma_emission_and_replay(self):
        from bench.kernelbench.l1.gemm.tf32_wgmma.workload import Tf32Shape

        # 1. A100 TF32 MMA GEMM with kcert.source-contract/v2 finite-magnitude + no-subnormal premises
        sh_a100 = Tf32Shape(256, 256, 40, "l1_tf32_premised")
        ct_v2 = copy.deepcopy(sh_a100.contract())
        ct_v2["schema"] = "kcert.source-contract/v2"
        ct_v2["values"] = [
            {"argument": 0, "kind": "finite-magnitude", "format": "f32", "magnitude_below_power": 54},
            {"argument": 1, "kind": "finite-magnitude", "format": "f32", "magnitude_below_power": 54},
            {"argument": 0, "kind": "no-subnormal", "format": "f32"},
            {"argument": 1, "kind": "no-subnormal", "format": "f32"},
        ]
        steps_mma = (("contraction.tf32_mma_gemm", [], [4], []),)
        exp_mma = export_l1_kernel(
            sh_a100.source(),
            ct_v2,
            name="tf32_mma_v2",
            policy="a100-tf32-mma/v1",
            steps=steps_mma,
        )
        self.assertEqual(len(exp_mma.contract.get("values", [])), 4)
        self.assertIn("a100-tf32-mma/v1", exp_mma.allowed_policies)
        s_mma = apply_stage_hints(
            exp_mma.open_session(target="a100@v0", device="test-export-l1", executable=EXE),
            exp_mma,
        )
        sid_mma = exp_mma.stage_hints[0].stage_id
        self.assertEqual(s_mma.stages()[0].state, "lowered")
        self.assertEqual(s_mma.stages()[0].policy, "a100-tf32-mma/v1")
        em_mma = s_mma.emit_one(sid_mma, argument_metadata="none")
        self.assertIn(b"gpu.func", em_mma)
        self.assertNotIn(b"nvvm.vote.sync", em_mma)
        rep_mma = Session.replay(
            exp_mma.mlir, exp_mma.contract, s_mma.recipe(), device="test-export-l1", executable=EXE
        )
        self.assertEqual(rep_mma.candidate_identity, s_mma.candidate_identity)
        self.assertEqual(rep_mma.emit_one(sid_mma, argument_metadata="none"), em_mma)

        # 2. Hopper H100 TF32 WGMMA TMA GEMM
        sh_h100 = Tf32Shape(256, 256, 64, "l1_wgmma_tma")
        steps_wg = (("contraction.tf32_wgmma", [], [16], ["tma"]),)
        exp_wg = export_l1_kernel(
            sh_h100.source(),
            sh_h100.contract(),
            name="tf32_wgmma_tma",
            policy="a100-tf32-mma/v1",
            steps=steps_wg,
        )
        s_wg = apply_stage_hints(
            exp_wg.open_session(target="h100@v0", device="test-export-l1", executable=EXE),
            exp_wg,
        )
        sid_wg = exp_wg.stage_hints[0].stage_id
        self.assertEqual(s_wg.stages()[0].state, "lowered")
        em_wg = s_wg.emit_one(sid_wg, argument_metadata="none")
        self.assertIn(b"gpu.func", em_wg)
        rep_wg = Session.replay(exp_wg.mlir, exp_wg.contract, s_wg.recipe(), device="test-export-l1", executable=EXE)
        self.assertEqual(rep_wg.candidate_identity, s_wg.candidate_identity)
        self.assertEqual(rep_wg.emit_one(sid_wg, argument_metadata="none"), em_wg)

    def test_multistage_fp32_splitk_pipeline_emission_and_replay(self):
        from bench.kernelbench.l1.gemm.large_k_matmul.split import Split

        sp = Split(m=64, n=128, k=32, slices=2)
        red_src = sp.reduce_source()
        norm_red, _ = normalize_source(red_src, pins_path=PINS)
        red_site = next([i] for i, op in enumerate(norm_red["body"]["operations"]) if op["name"] == "scf.for")

        specs = [
            L1StageSpec(
                stage_id="partials",
                source=sp.partials_source(),
                contract=sp.partials_contract(),
                bindings=["a", "b", "w", ("scalar", "rows"), ("const", sp.n), ("scalar", "ks")],
                policy="exact",
                steps=(("contraction.ordered_fp32_tiles", [], [64, 128, 8, 32, 64, 4, 1], []),),
            ),
            L1StageSpec(
                stage_id="reduce",
                source=red_src,
                contract=sp.reduce_contract(),
                bindings=["w", "c", ("scalar", "out_rows")],
                policy="exact",
                steps=(("loop.map_output_folds", red_site, [64, 128], []),),
            ),
        ]
        exp = export_l1_stages(specs, name="large_k_split")
        # Workspace `w` becomes an internal memref.alloc()
        self.assertIn("%w = memref.alloc()", exp.mlir)
        self.assertEqual({b["name"]: b["role"] for b in exp.public_buffers}, {"a": "input", "b": "input", "c": "output"})

        sess = apply_stage_hints(
            exp.open_session(target="a100@v0", device="test-export-l1", executable=EXE),
            exp,
        )
        self.assertEqual([st.state for st in sess.stages()], ["lowered", "lowered"])
        rep = Session.replay(exp.mlir, exp.contract, sess.recipe(), device="test-export-l1", executable=EXE)
        self.assertEqual(rep.candidate_identity, sess.candidate_identity)
        for hint in exp.stage_hints:
            em = sess.emit_one(hint.stage_id, argument_metadata="none")
            self.assertIn(b"gpu.func", em)
            self.assertEqual(rep.emit_one(hint.stage_id, argument_metadata="none"), em)

    def test_multistage_wgmma_conv_premised_pipeline_emission_and_replay(self):
        from bench.kernelbench.l1.conv.conv_standard import nhwc as cs_nhwc, wgmma_conv as cs_wg, workload as cs_wl

        g = cs_wg.geometry(55, batches=1)
        gf = cs_nhwc.flattened(g)
        tt = cs_wg.transpose_tile(g)
        conv_src, _, _ = cs_wl.fixture(gf)
        conv_ct = cs_wl.premised_contract(gf, power=55)
        conv_ct["values"] = list(conv_ct["values"]) + [
            {"argument": 0, "kind": "no-subnormal", "format": "f32"},
            {"argument": 1, "kind": "no-subnormal", "format": "f32"},
        ]

        specs = [
            L1StageSpec(
                stage_id="transpose",
                source=cs_nhwc.transpose_source(g, rounded=True),
                contract=cs_nhwc.transpose_contract(g),
                bindings=cs_wg.F_TRANSPOSE_BINDINGS,
                policy="exact",
                steps=((cs_nhwc.TRANSPOSE_PASS, [], [tt, cs_wg.transpose_grid(g, tt)], []),),
            ),
            L1StageSpec(
                stage_id="krsc",
                source=cs_wg.krsc_source(g, flipped=False),
                contract=cs_nhwc.copy_contract(g.weights),
                bindings=cs_wg.F_KRSC_BINDINGS,
                policy="exact",
                steps=(("loop.parallelize", [cs_wg.krsc_site(False)], [cs_wg.parallel_grid(g.weights), cs_wg.BLOCK], []),),
            ),
            L1StageSpec(
                stage_id="conv",
                source=conv_src,
                contract=conv_ct,
                bindings=cs_wg.F_CONV_BINDINGS,
                policy=cs_wl.POLICY,
                steps=((cs_wg.PASS, [], [16], ["conv-premised"]),),
            ),
        ]
        exp = export_l1_stages(specs, name="wgmma_conv_55_premised", preserve_premised_buffers=True)
        # Premised workspaces (NHWC=arg_2, KRSC=arg_3) are preserved as public state buffers with v2 value premises
        roles = {b["name"]: b["role"] for b in exp.public_buffers}
        self.assertEqual(roles["arg_2"], "state")
        self.assertEqual(roles["arg_3"], "state")
        # A no-subnormal clause on a WGMMA stage would make the compiler print scalar code (bench/export/premises.py).
        self.assertEqual([v["kind"] for v in exp.contract["values"]], ["finite-magnitude"] * 2)

        sess = apply_stage_hints(
            exp.open_session(target="h100@v0", device="test-export-l1", executable=EXE),
            exp,
        )
        self.assertEqual([st.state for st in sess.stages()], ["lowered", "lowered", "lowered"])
        self.assertIn(b"wgmma.mma_async", sess.emit_one("conv"))
        rep = Session.replay(exp.mlir, exp.contract, sess.recipe(), device="test-export-l1", executable=EXE)
        self.assertEqual(rep.candidate_identity, sess.candidate_identity)
        for hint in exp.stage_hints:
            em = sess.emit_one(hint.stage_id, argument_metadata="none")
            self.assertIn(b"gpu.func", em)
            self.assertEqual(rep.emit_one(hint.stage_id, argument_metadata="none"), em)


if __name__ == "__main__":
    unittest.main()
