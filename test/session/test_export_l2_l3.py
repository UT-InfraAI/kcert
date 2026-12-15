"""Phase 4 CPU-only end-to-end tests: L2/L3 exporters, subview round-trip, and kcert.launch dry-run."""
from __future__ import annotations

import json
import os
from pathlib import Path
import struct
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

import kcert
from kcert import Rejected, Session
from kcert.launch import CompiledPipeline, load_build_manifest, prepare_launch_plan
from bench.export import (
    ExportedProgram,
    ExternalOpBoundary,
    export_l2_gemm_problem,
    export_l2_pipeline,
    export_l3_model,
)

EXE = Path(os.environ.get("KCERT_SOURCE_CORE", ROOT / "outputs/public-native/source_core"))
if not EXE.is_file():
    EXE = ROOT / "outputs/public/source_core"

L3_CONSTRUCTIONS = ROOT / "outputs/l3-source-constructions/models"
L3_GRAPHS = ROOT / "outputs/l3-cpu-start/graphs"
HAS_L3_DATA = (L3_CONSTRUCTIONS / "01-sources.json.gz").is_file() and (L3_GRAPHS / "01-graph.json.gz").is_file()


def _pack_f32(vals: list[float]) -> list[int]:
    return list(struct.pack(f"<{len(vals)}f", *vals))


def _unpack_f32(raw: list[int]) -> list[float]:
    b = bytes(raw)
    return list(struct.unpack(f"<{len(b) // 4}f", b))


class Phase4ExportAndLaunchTests(unittest.TestCase):
    # ------------------------------------------------------------------
    # 1. L2 Chain: GEMM + epilogue (PROBLEMS[9])
    # ------------------------------------------------------------------
    def test_l2_chain_gemm_epilogue_small(self):
        exp = export_l2_gemm_problem(9, dims=(16, 32, 8))
        self.assertIn("memref.alloc()", exp.mlir)
        # gemm_columns (32..32) folded to PConst, count (rows*32) collapsed to PScaledArg
        self.assertIn("arith.muli %gemm_rows", exp.mlir)
        scalar_names = [sc["name"] for sc in exp.public_scalars]
        self.assertEqual(scalar_names, ["gemm_rows", "gemm_k"])

        s = exp.open_session(target="h100@v0", executable=EXE)
        self.assertEqual([st.id for st in s.stages()], ["gemm", "epilogue"])
        self.assertEqual(set(s.labels("gemm").keys()), {"row", "col", "k"})
        self.assertEqual(set(s.labels("epilogue").keys()), {"elem"})

        # Lower epilogue stage with loop.parallelize
        s_low = s.lower("epilogue", "loop.parallelize", grid=1, block=128)
        self.assertEqual(s_low.stages()[1].state, "lowered")

        # Concrete execution on small caller (m=2 rows, k=8): lowered matches original
        x_vals = [float((i % 5) - 2) * 0.25 for i in range(16 * 8)]
        w_vals = [float((i % 7) - 3) * 0.125 for i in range(32 * 8)]
        b_vals = [0.5] * 32
        caller = {
            "arguments": [
                {"allocation": 0, "offset": 0, "extent": 128, "stride": 1},
                {"allocation": 1, "offset": 0, "extent": 256, "stride": 1},
                {"allocation": 2, "offset": 0, "extent": 32, "stride": 1},
                {"allocation": 3, "offset": 0, "extent": 512, "stride": 1},
                {"integer": 2},
                {"integer": 8},
            ],
            "allocations": [
                {"identity": 0, "base": 1 << 36, "virtual_base": 1 << 36, "size": 128 * 4,
                 "live": True, "readable": True, "writable": False, "bytes": _pack_f32(x_vals)},
                {"identity": 1, "base": 2 << 36, "virtual_base": 2 << 36, "size": 256 * 4,
                 "live": True, "readable": True, "writable": False, "bytes": _pack_f32(w_vals)},
                {"identity": 2, "base": 3 << 36, "virtual_base": 3 << 36, "size": 32 * 4,
                 "live": True, "readable": True, "writable": False, "bytes": _pack_f32(b_vals)},
                {"identity": 3, "base": 4 << 36, "virtual_base": 4 << 36, "size": 512 * 4,
                 "live": True, "readable": False, "writable": True, "bytes": [0] * (512 * 4)},
            ],
        }
        self.assertTrue(s_low.validate_caller(caller))
        obs_low = s_low.execute(caller, original=False)
        obs_orig = s_low.execute(caller, original=True)
        self.assertEqual(obs_low["allocations"][3]["bytes"], obs_orig["allocations"][3]["bytes"])
        # Spot-check numeric correctness of first row against (x @ w^T + bias - 2.0) * 1.5 -> ReLU
        out_f32 = _unpack_f32(obs_low["allocations"][3]["bytes"])
        dot00 = sum(x_vals[kk] * w_vals[kk] for kk in range(8))
        expected00 = max(0.0, (dot00 + 0.5 - 2.0) * 1.5)
        self.assertAlmostEqual(out_f32[0], expected00, places=5)

    # ------------------------------------------------------------------
    # 2. L2 Chain: GroupNorm (#30) & BatchNorm+Softmax (#84)
    # ------------------------------------------------------------------
    def test_l2_chain_norm_and_softmax_small(self):
        exp30 = export_l2_gemm_problem(30, dims=(16, 64, 8))
        s30 = exp30.open_session(target="h100@v0", executable=EXE)
        self.assertEqual([st.id for st in s30.stages()], ["gemm", "mean", "var", "normalize"])

        exp84 = export_l2_gemm_problem(84, dims=(16, 32, 8))
        pub_roles = {b["name"]: b["role"] for b in exp84.public_buffers}
        self.assertEqual(pub_roles["new_running_mean"], "output")
        self.assertEqual(pub_roles["new_running_var"], "output")
        self.assertEqual(pub_roles["out"], "output")
        for internal_name in ("mean_p", "var_p", "rowmax_p", "rowsum_p", "gemm"):
            self.assertNotIn(internal_name, pub_roles)
            self.assertIn(f"%{internal_name} = memref.alloc()", exp84.mlir)

        s84 = exp84.open_session(target="h100@v0", executable=EXE)
        summary = s84.summary()
        st_by_id = {st["id"]: st for st in summary["stages"]}
        self.assertEqual(st_by_id["mean_partial"]["producers"][0]["producer"]["stage"], "gemm")
        self.assertEqual(st_by_id["mean_final"]["producers"][0]["producer"]["stage"], "mean_partial")
        self.assertEqual(st_by_id["normalize"]["producers"][0]["producer"]["stage"], "gemm")

    # ------------------------------------------------------------------
    # 3. L2 PipelineSpec: Conv+Activation (#54) & Conv+in-place BN (#52)
    # ------------------------------------------------------------------
    def test_l2_pipeline_conv_and_in_place_state(self):
        from bench.kernelbench.l2.l2_54 import workload as w54
        from bench.kernelbench.l2.l2_conv_norm import workload as wcn

        spec54 = w54.spec(batch=2, side=8, ic=4, oc=4, word_fixture=True)
        exp54 = export_l2_pipeline(spec54, name="l2_54_small")
        self.assertIsNotNone(exp54.consistent)
        self.assertIn("%y = memref.alloc()", exp54.mlir)
        self.assertIn("arith.muli %rows", exp54.mlir)
        s54 = exp54.open_session(target="h100@v0", executable=EXE)
        self.assertEqual([st.id for st in s54.stages()], ["conv", "activation"])
        sum54 = s54.summary()
        self.assertEqual(sum54["stages"][1]["producers"][0]["producer"]["stage"], "conv")

        spec52 = wcn.spec(
            problem=52,
            batch=2,
            spatial=(4, 4),
            ic=4,
            oc=4,
            word_fixture=True,
            running_in_place=True,
        )
        exp52 = export_l2_pipeline(spec52, name="l2_52_inplace")
        roles52 = {b["name"]: b["role"] for b in exp52.public_buffers}
        self.assertEqual(roles52["rm"], "state")
        self.assertEqual(roles52["rv"], "state")
        self.assertEqual(roles52["out"], "output")
        self.assertNotIn("y", roles52)
        self.assertNotIn("activated", roles52)

        s52 = exp52.open_session(target="h100@v0", executable=EXE)
        self.assertEqual(
            [st.id for st in s52.stages()],
            ["transpose", "weight", "conv", "activation", "moments", "combine", "stats", "out"],
        )
        sum52 = s52.summary()
        st52 = {st["id"]: st for st in sum52["stages"]}
        self.assertEqual(st52["activation"]["producers"][0]["producer"]["stage"], "conv")
        self.assertEqual(st52["out"]["producers"][0]["producer"]["stage"], "activation")

    # ------------------------------------------------------------------
    # 4. L2 PipelineSpec: Multi-stage Conv -> Pool -> Reduce (#65)
    # ------------------------------------------------------------------
    def test_l2_pipeline_pool_reduce_65(self):
        from bench.kernelbench.l2.l2_65 import workload as w65

        spec65 = w65.spec(batch=2, spatial=(8, 8), ic=4, oc=4)
        exp65 = export_l2_pipeline(spec65, name="l2_65_small")
        pub_names = {b["name"] for b in exp65.public_buffers}
        self.assertEqual(pub_names, {"x", "w", "conv_bias", "out"})
        for scratch in ("y", "s", "q", "h"):
            self.assertIn(f"%{scratch} = memref.alloc()", exp65.mlir)

        s65 = exp65.open_session(target="h100@v0", executable=EXE)
        self.assertEqual([st.id for st in s65.stages()], ["conv", "pool", "channels", "rows", "total"])

    # ------------------------------------------------------------------
    # 5. L3: #01 MLP & #06 Inception (cat)
    # ------------------------------------------------------------------
    @unittest.skipUnless(HAS_L3_DATA, "requires outputs/l3-source-constructions and outputs/l3-cpu-start/graphs")
    def test_l3_mlp_and_inception_cat(self):
        exp1 = export_l3_model(1)
        self.assertIsInstance(exp1, ExportedProgram)
        s1 = exp1.open_session(target="a100@v0", executable=EXE)
        self.assertEqual(len(s1.stages()), 5)
        relu_stage = next(st.id for st in s1.stages() if "relu" in st.id)
        s1_low = s1.lower(relu_stage, "loop.parallelize", grid=16, block=256)
        self.assertEqual(next(st for st in s1_low.stages() if st.id == relu_stage).state, "lowered")

        exp6 = export_l3_model(6)
        self.assertIsInstance(exp6, ExportedProgram)
        s6 = exp6.open_session(target="a100@v0", executable=EXE)
        self.assertGreaterEqual(len(s6.stages()), 8)
        self.assertTrue(any("cat" in st.id for st in s6.stages()))

    @unittest.skipUnless(HAS_L3_DATA, "requires L3 source constructions and graphs")
    def test_l3_hopper_direct_tn_requires_caller_operands(self):
        from bench.export.materialize import apply_hints_or_auto_lower

        options = {"target_profile": "h100@v0", "tf32": True, "prefer_wgmma": True}
        for model in (1, 3):
            with self.subTest(model=model):
                whole = export_l3_model(model, **options)
                hints = [h for h in whole.stage_hints if "direct_tn" in h.notes]
                self.assertEqual([h.stage_id for h in hints], ["s0_addmm"])
                self.assertEqual(hints[0].notes["tail"], ["relu"])
                self.assertEqual(hints[0].notes["direct_tn"]["variant"], "direct_rne_epilogue")
                self.assertNotIn("s1_relu", [h.stage_id for h in whole.stage_hints])
                control = export_l3_model(model, stage_slice=(0, 2), **{**options, "tf32": False})
                self.assertFalse(any("direct_tn" in h.notes for h in control.stage_hints))
                # The intermediate becomes a caller operand at this slice boundary.
                fragment = export_l3_model(model, stage_slice=(2, 3), **options)
                self.assertEqual(fragment.stage_hints[0].notes["tail"], [])
                self.assertEqual(fragment.stage_hints[0].notes["direct_tn"]["variant"], "direct_rne_epilogue")

        whole = export_l3_model(33, **options)
        self.assertFalse(any("direct_tn" in h.notes for h in whole.stage_hints))
        fragment = export_l3_model(33, stage_slice=(2, 4), **options)
        direct, = fragment.stage_hints
        self.assertEqual(direct.notes["direct_tn"]["split_k"], 4)
        self.assertEqual(direct.notes["tail"], ["tanh"])
        lowered = apply_hints_or_auto_lower(fragment.open_session(target="h100@v0", executable=EXE), fragment)
        self.assertEqual([s.id for s in lowered.stages()], [f"{direct.stage_id}_partials", direct.stage_id])

    def test_l2_gemm_direct_route_prints_wgmma(self):
        from bench.export.l2 import export_l2_chain
        from bench.export.materialize import _direct_gemm, apply_hints_or_auto_lower
        from bench.kernelbench.l2.gemm import problems, tf32mma

        problem = problems.PROBLEMS[12]
        chain = problems.chain_of(problem, tuple(problem.tile), dims=tuple(problem.dims))
        program = _direct_gemm(export_l2_chain(tf32mma.route(chain, grid=128, direct=True)), {"gemm"}, "direct_rne")
        lowered = apply_hints_or_auto_lower(program.open_session(target="h100@v0", executable=EXE), program)
        emitted = lowered.emit_one("gemm")
        self.assertIn(b"wgmma.mma_async", emitted)
        self.assertNotIn(b"vote.sync", emitted)

    @unittest.skipUnless(HAS_L3_DATA, "requires L3 source constructions and graphs")
    def test_l3_premised_intermediates(self):
        from bench.export.materialize import apply_hints_or_auto_lower

        options = {"target_profile": "h100@v0", "tf32": True, "prefer_wgmma": True, "premised_intermediates": True}
        with self.assertRaises(ValueError):
            export_l3_model(3, **{**options, "tf32": False, "prefer_wgmma": False})
        whole = export_l3_model(3, hopper_direct_tn=True, **options)
        self.assertEqual(len(whole.stage_hints), 17)
        self.assertTrue(all("direct_tn" in h.notes for h in whole.stage_hints))
        # Every activation that a later layer reads is a public state buffer with both declared clauses.
        states = {b["argument"] for b in whole.public_buffers if b["role"] == "state"}
        self.assertEqual(len(states), 16)
        for kind in ("finite-magnitude", "no-subnormal"):
            self.assertLessEqual(states, {v["argument"] for v in whole.contract["values"] if v["kind"] == kind})
        lowered = apply_hints_or_auto_lower(whole.open_session(target="h100@v0", executable=EXE), whole)
        self.assertEqual(len(lowered.stages()), 17)

    @unittest.skipUnless(HAS_L3_DATA, "requires L3 source constructions and graphs")
    def test_l3_direct_tn_explicit_source_dispatch(self):
        from bench.export.materialize import apply_hints_or_auto_lower

        hopper = {"target_profile": "h100@v0", "tf32": True}
        for model, index in ((2, 2), (43, 0), (44, 14), (50, 0)):
            with self.subTest(model=model, index=index):
                bounds = (index, index + 1)
                fragment = export_l3_model(model, stage_slice=bounds, hopper_direct_tn=True, **hopper)
                hint, = fragment.stage_hints
                self.assertEqual(hint.stage_id, f"s{index}_addmm")
                options = hint.notes["direct_tn"]
                self.assertEqual(options["variant"], "direct_rne_epilogue")
                self.assertEqual(options.get("split_k", 1), 4 if model == 2 else 1)
                session = fragment.open_session(target="h100@v0", executable=EXE)
                lowered = apply_hints_or_auto_lower(session, fragment)
                self.assertEqual(lowered.stages()[-1].id, hint.stage_id)
                self.assertTrue(all(s.state == "lowered" for s in lowered.stages()))

        for model, explicit in ((2, {}), (1, {"hopper_direct_tn": False})):
            control = export_l3_model(model, stage_slice=(0, 2), prefer_wgmma=True, **explicit, **hopper)
            self.assertFalse(any("direct_tn" in hint.notes for hint in control.stage_hints))
        for target, tf32 in (("h100@v0", False), ("a100@v0", True)):
            with self.assertRaisesRegex(ValueError, "requires a Hopper TF32 export"):
                export_l3_model(2, stage_slice=(0, 1), target_profile=target, tf32=tf32, hopper_direct_tn=True)

    @unittest.skipUnless(HAS_L3_DATA, "requires L3 source constructions and graphs")
    def test_l3_small_tn_search_and_checked_public_dispatch(self):
        from unittest.mock import patch
        from bench.export.l3 import _import_l3_modules, _load_json_maybe_gz
        from bench.export.materialize import apply_hints_or_auto_lower

        lower, plans, _, runner = _import_l3_modules()
        import wgmma_rne

        opts = dict(target_profile="h100@v0", tf32=True, prefer_wgmma=True, hopper_small_tn=(64, 128))
        mlp = export_l3_model(3, stage_slice=(2, 3), **opts)
        producer, bias = mlp.stage_hints
        self.assertEqual(producer.notes["small_tn"]["tile_columns"], 128)
        self.assertEqual(bias.notes["tail"], [])
        # Proved WgmmaRnaDirectComposite small_tn lowering succeeds with async-sync-proved.
        lowered_mlp = apply_hints_or_auto_lower(mlp.open_session(target="h100@v0", executable=EXE), mlp)
        self.assertEqual(lowered_mlp.emission_assurance("s0_addmm_0")["label"], "async-sync-proved")
        with self.assertRaises(ValueError):
            export_l3_model(3, **{**opts, "target_profile": "a100@v0"})
        unsliced = export_l3_model(3, **opts)
        self.assertEqual([h.stage_id for h in unsliced.stage_hints if "small_tn" in h.notes], ["s0_addmm_0"])

        projection = export_l3_model(31, stage_slice=(1, 2), **opts)
        self.assertEqual([h.stage_id for h in projection.stage_hints], ["s1_mm"])
        lowered_proj = apply_hints_or_auto_lower(projection.open_session(target="h100@v0", executable=EXE), projection)
        self.assertEqual(lowered_proj.emission_assurance("s1_mm")["label"], "async-sync-proved")

        # #43's captured B is row-major. A caller can supply its transposed
        # physical [batch,N,K] layout without changing the aten.bmm operation.
        real = export_l3_model(43, stage_slice=(3, 4), **opts)
        self.assertFalse(any("small_tn" in h.notes for h in real.stage_hints))
        record = _load_json_maybe_gz(runner.CONSTRUCTIONS / "models/43-sources.json.gz")
        graph = _load_json_maybe_gz(runner.GRAPHS / "43-graph.json.gz")
        nodes = {n["index"]: n for n in graph["nodes"]}
        sequence, parts = lower.stages(record["sequence"], nodes, graph["values"])
        bmm = nodes[sequence[3]["node"]]
        b = graph["values"][bmm["args"][1]["tensor"]]
        _, k, n = b["shape"]
        b["stride"] = [k * n, 1, k]
        kernel = lower.lower(bmm, graph["values"], log={}, part=parts[3])
        info = plans.stage_info(kernel)
        public = {info["a"][0], info["b"][0]}
        with patch.object(wgmma_rne, "enabled", return_value=True):
            moves = plans.plan_moves(info, plans.baseline(info), tf32=True, small_tn_inputs=public)
            self.assertEqual({tuple(p["tile"]) for p in moves if p["kind"] == "small_tn_rne"},
                             {(64, 64), (64, 128), (128, 64)})
        packed = export_l3_model((record, graph), stage_slice=(3, 4), **opts)
        self.assertEqual(len(packed.stage_hints), 1)
        with self.assertRaises(Rejected):
            apply_hints_or_auto_lower(packed.open_session(target="h100@v0", executable=EXE), packed)

    def test_l3_materialization_dispatches_one_schedule_per_target_and_regime(self):
        from unittest.mock import patch

        from bench.export import materialize

        models = (1, 5, 12, 13, 15, 21, 24, 35, 43, 44, 50)
        exports = {}

        def export(model, **options):
            name = str(len(exports))
            exports[name] = (model, options)
            return [ExportedProgram(name, "", {}, (), (), (), ())]

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for folder, suffix in (("l3-source-constructions/models", "sources"), ("l3-cpu-start/graphs", "graph")):
                inputs = root / "outputs" / folder
                inputs.mkdir(parents=True)
                for model in models:
                    (inputs / f"{model:02d}-{suffix}.json.gz").touch()
            with patch.multiple(materialize, ROOT=root, export_l3_model=export):
                jobs, errors = materialize.build_l3_jobs()

        self.assertEqual(errors, [])
        regimes = (("a100", ""), ("h100", ""), ("a100", "_tf32"), ("h100", "_wgmma"))
        self.assertCountEqual([job[2:4] for job in jobs], [
            (target, f"model_{model:02d}{suffix}_seg0") for model in models for target, suffix in regimes
        ])

        expected_tuning = {
            (1, "a100", False): {"apply_a100_mlp_tuning": True},
            (1, "a100", True): {"apply_a100_mlp_tuning": True},
            (1, "h100", True): {"use_archived_standing": False, "hopper_direct_tn": True},
            (5, "a100", True): {"nhwc_graph": True},
            (5, "h100", True): {"nhwc_graph": True, "nhwc_premised_only": True, "nhwc_gemm_conv": True, "hopper_direct_tn": True},
            (12, "a100", True): {"a100_vgg_schedule": "periodic", "fresh_workspaces": False, "hopper_gemv_classifier": True},
            (12, "h100", True): {"nhwc_graph": True, "nhwc_premised_only": True, "nhwc_gemm_conv": True, "hopper_gemv_classifier": True},
            (13, "a100", True): {"premised_intermediates": False},
            (13, "h100", True): {"hopper_bn_schedule": "shifted_relu_vec4_conv1728"},
            (15, "a100", True): {"nhwc_graph": True, "hopper_gemv_classifier": True},
            (15, "h100", True): {"nhwc_graph": True, "nhwc_premised_only": True, "nhwc_gemm_conv": True, "hopper_gemv_classifier": True},
            (16, "h100", True): {"nhwc_graph": True, "nhwc_premised_only": True, "nhwc_gemm_conv": True, "hopper_gemv_classifier": True},
            (21, "h100", True): {"stream_1x1": True},
            (43, "a100", True): {"use_tf32_mma_bmm": True},
            (43, "h100", True): {"use_archived_standing": False, "hopper_direct_tn": True, "auto_inline": True, "auto_vec4": True, "use_tf32_mma_bmm": True},
            (44, "a100", True): {"use_tf32_mma_bmm": True},
            (44, "h100", True): {"hopper_direct_tn": True, "auto_inline": True, "auto_vec4": True, "use_tf32_mma_bmm": True},
            (50, "a100", True): {"use_tf32_mma_bmm": True, "auto_vec4": True},
            (50, "h100", True): {"hopper_direct_tn": True, "auto_inline": True, "auto_vec4": True, "use_tf32_mma_bmm": True},
        }
        for _, _, target, case, program, *_ in jobs:
            model, options = exports[program.name]
            with self.subTest(target=target, case=case):
                tf32 = case.endswith(("_tf32_seg0", "_wgmma_seg0"))
                tuning = expected_tuning.get((model, target, tf32), {})
                if tf32:
                    tuning = {"premised_intermediates": True, **tuning}
                if model in (43, 44):
                    tuning = {**tuning, "gathered_softmax": True}
                if target == "a100" and model != 1:
                    tuning = {"apply_a100_mlp_tuning": False, **tuning}
                self.assertEqual(options, {
                    "allow_partition": True, "apply_persistent_rnn": model == 35,
                    "target_profile": f"{target}@v0", "tf32": tf32,
                    "prefer_wgmma": tf32 and target == "h100",
                    "use_archived_standing": True, **tuning,
                })

    @unittest.skipUnless(HAS_L3_DATA, "requires L3 source constructions and graphs")
    def test_l3_a100_nhwc_graph(self):
        from bench.export.materialize import apply_hints_or_auto_lower

        program = export_l3_model(18, tf32=True, use_archived_standing=True, nhwc_graph=True)
        hints = {hint.stage_id: hint for hint in program.stage_hints}
        self.assertEqual([step[0] for step in hints["s0_nchw_conv_0"].steps], ["contraction.tf32_mma"])
        gemms = [hint for hint in program.stage_hints if hint.notes["family"] == "conv_nhwc_gemm"]
        self.assertTrue(gemms)
        self.assertTrue(all(hint.notes["required_schedule"] for hint in gemms))
        session = apply_hints_or_auto_lower(program.open_session(target="a100@v0", device="test", executable=EXE), program)
        self.assertTrue(all(stage.state == "lowered" for stage in session.stages()))
        for stage in ("s0_nchw_conv_0", gemms[0].stage_id):
            self.assertIn(b"mma.sync", session.emit_one(stage))

    def test_a100_nhwc_conv_transpose(self):
        from bench.export.l1 import export_l1_kernel
        from bench.export.l3 import _import_l3_modules
        from bench.export.l3_nhwc import a100_nhwc_tconv_kernels
        from bench.export.materialize import _apply_step

        _import_l3_modules()
        info = dict(batch=2, ic=64, oc=32, h=8, w=8, kh=2, kw=2, has_bias=True,
                    b=("w", 0), bias=("bias", 0))
        kernels, workspaces = a100_nhwc_tconv_kernels(info, ("x", 0), ("out", 0))
        self.assertEqual(sorted(workspaces.values()), [128 * 64, 128 * 128])
        for kernel in kernels:
            with self.subTest(family=kernel.family):
                program = export_l1_kernel(kernel.source, kernel.contract, name="tconv", policy=kernel.policy)
                session = program.open_session(target="a100@v0", device="test", executable=EXE)
                stage = session.stages()[0].id
                for step in kernel.steps:
                    session = _apply_step(session, stage, step, policy=kernel.policy)
                self.assertEqual(session.stages()[0].state, "lowered")

    @unittest.skipUnless(HAS_L3_DATA, "requires L3 source constructions and graphs")
    def test_l3_a100_alexnet_direct_stem(self):
        import re
        from dataclasses import replace
        from types import SimpleNamespace
        from unittest.mock import patch

        from bench.export.materialize import apply_hints_or_auto_lower, build_l3_jobs

        for problem, options in (
            (5, {}), (6, {"tf32": True}), (5, {"tf32": True, "target_profile": "h100@v0"}),
            (5, {"tf32": True, "prefer_wgmma": True}), (5, {"tf32": True, "stage_slice": (0, 2)}),
        ):
            with self.subTest(problem=problem, options=options):
                with self.assertRaisesRegex(ValueError, "full A100 TF32 export of model 5"):
                    export_l3_model(problem, **options, a100_alexnet_direct_stem=True)

        control = export_l3_model(5, tf32=True)
        candidate = export_l3_model(5, tf32=True, a100_alexnet_direct_stem=True)
        self.assertEqual(control.public_buffers, candidate.public_buffers)
        self.assertEqual({k: v for k, v in control.contract.items() if k != "values"},
                         {k: v for k, v in candidate.contract.items() if k != "values"})
        self.assertCountEqual(control.contract["values"],
                              [v for v in candidate.contract["values"] if v["argument"] != 0])
        self.assertCountEqual([v["kind"] for v in candidate.contract["values"] if v["argument"] == 0],
                              ["finite-magnitude", "no-subnormal"])

        def stem(stage):
            return stage.stage_id.startswith("s0_convolution_") or stage.stage_id == "s1_relu"

        def functions(program):
            return dict(re.findall(r"^  func\.func @([^\(]+)(\(.*?^  \})$", program.mlir, re.M | re.S))

        def remaining_stages(program):
            sources = functions(program)
            return [(replace(hint, symbol=""), sources[hint.symbol])
                    for hint in program.stage_hints if not stem(hint)]

        self.assertEqual(remaining_stages(control), remaining_stages(candidate))
        self.assertEqual(sum(map(stem, control.stage_hints)), 25)
        conv, epilogue = (hint for hint in candidate.stage_hints if stem(hint))
        self.assertEqual([conv.stage_id, epilogue.stage_id], ["s0_convolution_0", "s0_convolution_1"])
        self.assertTrue(conv.notes["required_schedule"])
        self.assertTrue(epilogue.notes["required_schedule"])
        self.assertEqual(conv.policy, "a100-tf32-mma/v1")
        self.assertEqual(conv.steps, (("contraction.tf32_mma", [], [864], []),))
        self.assertEqual(conv.notes["stride"], [4, 4])
        self.assertEqual(conv.notes["kernel"], [11, 11])
        source = functions(candidate)[conv.symbol]
        self.assertIn("memref<297369600xf32>", source)  # 1024 * 96 * 55 * 55
        self.assertIn("%out_length = arith.constant 3025 : index", source)
        for axis in ("h", "w"):
            self.assertIn(f"%step_{axis} = arith.constant 4 : index", source)
            self.assertRegex(source, rf"arith\.muli .*%step_{axis}")
        self.assertTrue(epilogue.notes["bias"])
        self.assertEqual(epilogue.notes["tail"], ["relu"])
        for hint in (conv, epilogue):
            session = SimpleNamespace(stages=lambda: [SimpleNamespace(id=hint.stage_id)])
            with patch("bench.export.materialize._apply_step", side_effect=ValueError("refused")):
                with self.assertRaisesRegex(RuntimeError, f"Stage hint failed for {hint.stage_id}"):
                    apply_hints_or_auto_lower(session, candidate)
        jobs, _ = build_l3_jobs(max_models=5)
        selected, = (job[4] for job in jobs if job[2:4] == ("a100", "model_05_tf32_seg0"))
        shipped = export_l3_model(5, tf32=True, use_archived_standing=True, nhwc_graph=True, premised_intermediates=True)
        self.assertEqual(selected.mlir, shipped.mlir)
        self.assertEqual(selected.stage_hints, shipped.stage_hints)

    # ------------------------------------------------------------------
    # L3: #12 A100 matched periodic offsets.
    @unittest.skipUnless(HAS_L3_DATA, "requires outputs/l3-source-constructions and outputs/l3-cpu-start/graphs")
    def test_l3_a100_vgg_periodic_schedules(self):
        options = {"target_profile": "a100@v0", "tf32": True, "fresh_workspaces": False}
        with self.assertRaisesRegex(ValueError, "full A100 TF32 export of model 12"):
            export_l3_model(12, **options, a100_vgg_schedule="periodic", stage_slice=(21, 23))

        default = export_l3_model(12, **options)
        control = export_l3_model(12, **options, a100_vgg_schedule="prerounded")
        periodic = export_l3_model(12, **options, a100_vgg_schedule="periodic")
        self.assertEqual(control.mlir, periodic.mlir)
        self.assertEqual(control.contract, periodic.contract)
        self.assertEqual(control.public_buffers, periodic.public_buffers)
        self.assertNotEqual(default.mlir, control.mlir)

        changed = []
        for before, after in zip(control.stage_hints, periodic.stage_hints, strict=True):
            self.assertEqual(before.stage_id, after.stage_id)
            if before.steps != after.steps:
                changed.append(after.stage_id)
                self.assertEqual(before.steps, (("contraction.tf32_window_prerounded", [], [432], []),))
                self.assertEqual(after.steps, (("contraction.tf32_window_prerounded_periodic", [], [432], []),))
                self.assertEqual(before.policy, "a100-tf32-mma/v1")
                self.assertEqual(after.policy, before.policy)
        self.assertEqual(changed, [f"s{site}_convolution_8" for site in (21, 23, 25)])

        for site in (21, 23, 25):
            hints = [h for h in periodic.stage_hints if h.stage_id.startswith(f"s{site}_convolution_")]
            self.assertEqual([h.notes["family"] for h in hints],
                             ["tf32_flag", "tf32_flag", "tf32_flag", "tf32_round"] * 2
                             + ["conv_tf32", "conv_epilogue", "elementwise"])
            self.assertEqual(hints[9].notes["inplace_relu"]["consumer_stage"], hints[10].stage_id)
            self.assertTrue(all(h.notes["required_schedule"] for h in hints))

    # ------------------------------------------------------------------
    # L3: #24 A100 exact squeeze-and-excitation expansion.
    @unittest.skipUnless(HAS_L3_DATA, "requires outputs/l3-source-constructions and outputs/l3-cpu-start/graphs")
    def test_l3_a100_effnet_ordered_lanes(self):
        with self.assertRaisesRegex(ValueError, "full A100 TF32 export of model 24"):
            export_l3_model(24, a100_effnet_ordered_lanes=True)

        control = export_l3_model(24, tf32=True)
        candidate = export_l3_model(24, tf32=True, a100_effnet_ordered_lanes=True)
        self.assertEqual(control.public_buffers, candidate.public_buffers)
        region = "s80_convolution"
        self.assertEqual(sum(h.stage_id.startswith(region) for h in control.stage_hints), 28)
        hint, = (h for h in candidate.stage_hints if h.stage_id.startswith(region))
        self.assertEqual(hint.stage_id, region)
        self.assertEqual(hint.policy, "exact")
        self.assertTrue(hint.notes["required_schedule"])
        self.assertEqual(hint.steps, (
            ("loop.unroll_hint", [6, 2, 0], [24], []),
            ("loop.map_output_folds_lanes", [6], [1, 216, 2, 8], []),
        ))
        def others(export):
            return [(h.stage_id, h.policy, h.steps) for h in export.stage_hints
                    if not h.stage_id.startswith(region)]

        self.assertEqual(others(control), others(candidate))

    @unittest.skipUnless(HAS_L3_DATA, "requires L3 source constructions and graphs")
    def test_public_hopper_conv_uses_requested_target(self):
        from bench.common import target

        def native_layers(profile):
            program = export_l3_model(11, target_profile=profile, tf32=True, prefer_wgmma=True)
            return {h.notes["node_index"] for h in program.stage_hints
                    if h.notes.get("family") == "conv_wgmma" and h.notes.get("oc", 0) > 128}

        with patch.object(target, "PROFILE", "a100@v0"), patch.dict(os.environ, {"KCERT_L3_WGMMA": "1"}):
            self.assertEqual(len(native_layers("h100@v0")), 9)
        with patch.object(target, "PROFILE", "h100@v0"), patch.dict(os.environ, {"KCERT_L3_WGMMA": "1"}):
            self.assertEqual(native_layers("a100@v0"), set())
        with patch.dict(os.environ, {"KCERT_L3_WGMMA": "0"}):
            self.assertEqual(native_layers("h100@v0"), set())

    @unittest.skipUnless(HAS_L3_DATA and EXE.is_file(), "requires L3 sources and native compiler")
    def test_public_hopper_conv_rejects_scalar_emission(self):
        from bench.export.materialize import apply_hints_or_auto_lower

        with patch.dict(os.environ, {"KCERT_L3_WGMMA": "1"}):
            program = export_l3_model(11, target_profile="h100@v0", tf32=True, prefer_wgmma=True)
        session = program.open_session(target="h100@v0", device="wgmma-conv-export")
        with patch.object(Session, "emit_one", return_value=b"nvvm.fma"), self.assertRaisesRegex(
            RuntimeError, r"lacks required native.*nvvm\.wgmma|printed no WGMMA instruction",
        ):
            apply_hints_or_auto_lower(session, program)

    @unittest.skipUnless(HAS_L3_DATA, "requires L3 source constructions and graphs")
    def test_l3_hopper_shifted_bn(self):
        options = {"target_profile": "h100@v0", "tf32": True, "prefer_wgmma": True}
        with self.assertRaisesRegex(ValueError, "Unknown Hopper BN schedule"):
            export_l3_model(13, **options, hopper_bn_schedule="unknown")
        with self.assertRaisesRegex(ValueError, "full Hopper TF32 export of model 13"):
            export_l3_model(13, tf32=True, hopper_bn_schedule="shifted")
        control = export_l3_model(13, **options)
        candidate = export_l3_model(13, **options, hopper_bn_schedule="shifted")
        self.assertEqual(control.public_buffers, candidate.public_buffers)
        prefix = "s1_native_batch_norm_"
        def others(export):
            return [(h.stage_id, h.policy, h.steps) for h in export.stage_hints
                    if not h.stage_id.startswith(prefix)]

        self.assertEqual(others(control), others(candidate))
        self.assertEqual(sum(h.stage_id.startswith(prefix) for h in control.stage_hints), 5)
        stats = [h for h in candidate.stage_hints if h.stage_id.startswith(prefix)]
        self.assertEqual([h.stage_id for h in stats], [f"{prefix}{i}" for i in range(3)])
        self.assertTrue(all(h.notes["required_schedule"] for h in stats))
        self.assertIn(("loop.unroll_hint", [8, 2, 2], [16], []), stats[0].steps)
        self.assertIn(("loop.map_output_folds_tiled", [8], [32, 32, 128], ["static_launch"]), stats[0].steps)

    @unittest.skipUnless(HAS_L3_DATA, "requires L3 source constructions and graphs")
    def test_l3_hopper_shifted_bn_relu(self):
        from bench.export.materialize import apply_hints_or_auto_lower, render_pipeline_py

        options = {"target_profile": "h100@v0", "tf32": True, "prefer_wgmma": True}
        for model, overrides in ((12, {}), (13, {"tf32": False}), (13, {"stage_slice": (0, 4)}),
                                 (13, {"target_profile": "a100@v0"})):
            with self.subTest(model=model, overrides=overrides):
                with self.assertRaisesRegex(ValueError, "full Hopper TF32 export of model 13"):
                    export_l3_model(model, **{**options, **overrides}, hopper_bn_schedule="shifted_relu")

        control = export_l3_model(13, **options, hopper_bn_schedule="shifted")
        candidate = export_l3_model(13, **options, hopper_bn_schedule="shifted_relu")
        self.assertEqual((candidate.mlir, candidate.contract), (control.mlir, control.contract))
        args = {"target": "h100@v0", "executable": EXE, "device": "kcert-materialize", "request_timeout": 600}
        source = candidate.open_session(**args)
        control_session = apply_hints_or_auto_lower(source, control, strict_hints=True)
        fused_session = apply_hints_or_auto_lower(source, candidate, strict_hints=True)
        self.assertEqual(len(control_session.stages()), 8)
        bn, relu = "s2_native_batch_norm", "s3_relu"
        self.assertEqual([st.id for st in fused_session.stages()],
                         [st.id for st in control_session.stages() if st.id != relu])
        self.assertTrue(all(st.state == "lowered" for st in fused_session.stages()))

        recipe = fused_session.recipe()
        fusion, *lowers = recipe["steps"]
        self.assertEqual((fusion["op"], fusion["via"], fusion["stages"], fusion["modes"]),
                         ("fuse", "same_index", [bn, relu], ["inplace"]))
        self.assertEqual([step for step in lowers if step["stages"] != [bn]],
                         [step for step in control_session.recipe()["steps"] if step["stages"][0] not in (bn, relu)])
        replayed = Session.replay(candidate.mlir, candidate.contract, recipe,
                                  executable=EXE, device="kcert-materialize", request_timeout=600)
        self.assertEqual(replayed.candidate_identity, fused_session.candidate_identity)

        code = render_pipeline_py(candidate.name, args["target"], "model_13_wgmma_shifted_bn_relu_seg0", recipe,
                                  synthesized_fusions=frozenset({(bn, relu)}))
        namespace = {"__file__": "pipeline.py", "__name__": "pipeline"}
        exec(code, namespace)
        self.assertEqual(namespace["apply"](source).candidate_identity, fused_session.candidate_identity)

        with tempfile.TemporaryDirectory() as directory:
            plan = prepare_launch_plan(replayed.build(directory).manifest_path)
        stage = next(st for st in plan.stages if st.stage_id == bn)
        self.assertEqual((stage.grid, stage.block), ((65535, 1, 1), (256, 1, 1)))
        self.assertEqual(len(stage.bound_arguments), 7)
        unlabeled = export_l3_model(13, **options, hopper_bn_schedule="shifted_relu", auto_label=False)
        unlabeled_session = apply_hints_or_auto_lower(unlabeled.open_session(**args), unlabeled, strict_hints=True)
        self.assertEqual(len(unlabeled_session.stages()), 7)

    @unittest.skipUnless(HAS_L3_DATA, "requires L3 source constructions and graphs")
    def test_l3_hopper_shifted_bn_relu_vec4(self):
        from bench.export.materialize import apply_hints_or_auto_lower

        options = {"target_profile": "h100@v0", "tf32": True, "prefer_wgmma": True}
        scalar = export_l3_model(13, **options, hopper_bn_schedule="shifted_relu")
        vector = export_l3_model(13, **options, hopper_bn_schedule="shifted_relu_vec4")
        self.assertEqual((vector.mlir, vector.contract), (scalar.mlir, scalar.contract))
        self.assertEqual(vector.public_scalars, ())
        args = {"executable": EXE, "device": "kcert-materialize", "request_timeout": 600}
        source = vector.open_session(target="h100@v0", **args)
        control = apply_hints_or_auto_lower(source, scalar, strict_hints=True)
        candidate = apply_hints_or_auto_lower(source, vector, strict_hints=True)
        recipe = candidate.recipe()
        bn = "s2_native_batch_norm"
        steps = [step for step in recipe["steps"] if step.get("stages") == [bn]]
        self.assertEqual([(step["pass"], step["params"]["integers"]) for step in steps],
                         [("loop.parallelize", [65535, 512]), ("loop.vectorize", [4])])
        replayed = Session.replay(vector.mlir, vector.contract, recipe, **args)
        self.assertEqual(replayed.candidate_identity, candidate.candidate_identity)

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            scalar_plan = prepare_launch_plan(control.build(root / "scalar").manifest_path)
            vector_plan = prepare_launch_plan(replayed.build(root / "vector").manifest_path)
            self.assertEqual(len(vector_plan.stages), 7)
            self.assertEqual([stage.stage_id for stage in scalar_plan.stages],
                             [stage.stage_id for stage in vector_plan.stages])
            for previous, current in zip(scalar_plan.stages, vector_plan.stages, strict=True):
                if current.stage_id == bn:
                    self.assertEqual((current.grid, current.block), ((65535, 1, 1), (512, 1, 1)))
                    self.assertEqual(len(current.bound_arguments), 7)
                    count = current.bound_arguments[-1]
                    self.assertEqual((count.kind, count.value), ("const", 268435456))
                    text = current.artifact_path.read_text()
                    self.assertIn("vector.load", text)
                    self.assertIn("vector.store", text)
                else:
                    self.assertEqual((previous.grid, previous.block), (current.grid, current.block))
                    self.assertEqual(previous.artifact_path.read_bytes(), current.artifact_path.read_bytes())

    @unittest.skipUnless(HAS_L3_DATA, "requires L3 source constructions and graphs")
    def test_l3_hopper_shifted_bn_relu_vec4_conv1728(self):
        from bench.export.materialize import apply_hints_or_auto_lower

        options = {"target_profile": "h100@v0", "tf32": True, "prefer_wgmma": True}
        standard = export_l3_model(13, **options, hopper_bn_schedule="shifted_relu_vec4")
        tuned = export_l3_model(13, **options, hopper_bn_schedule="shifted_relu_vec4_conv1728")
        self.assertEqual((tuned.mlir, tuned.contract), (standard.mlir, standard.contract))
        source = tuned.open_session(target="h100@v0", executable=EXE, device="kcert-materialize", request_timeout=600)
        control = apply_hints_or_auto_lower(source, standard, strict_hints=True)
        candidate = apply_hints_or_auto_lower(source, tuned, strict_hints=True)

        expected = control.recipe()
        stage_id = "s4_convolution"
        step, = (step for step in expected["steps"] if step["stages"] == [stage_id])
        self.assertEqual(step["op"], "lower")
        self.assertEqual(step["pass"], "contraction.tf32_mma")
        self.assertEqual(step["policy"], "a100-tf32-mma/v1")
        self.assertEqual(step["params"], {"integers": [216]})
        step["params"]["integers"] = [1728]
        self.assertEqual(candidate.recipe(), expected)

        with tempfile.TemporaryDirectory() as directory:
            plan = prepare_launch_plan(candidate.build(directory).manifest_path)
        convolution, = (stage for stage in plan.stages if stage.stage_id == stage_id)
        self.assertEqual((convolution.grid, convolution.block), ((1728, 1, 1), (128, 1, 1)))
        self.assertEqual(convolution.dynamic_smem, 0)

    # ------------------------------------------------------------------
    # L3: #21 Hopper checked weight streaming.
    @unittest.skipUnless(HAS_L3_DATA, "requires outputs/l3-source-constructions and outputs/l3-cpu-start/graphs")
    def test_l3_hopper_folded_control(self):
        options = {"target_profile": "h100@v0", "tf32": True, "prefer_wgmma": True}
        folded = export_l3_model(21, **options, folded_1x1=True)
        self.assertEqual(len(folded.stage_hints), 24)
        hints = {h.stage_id: h for h in folded.stage_hints}
        for sid, grid in (("s0_convolution", 23520), ("s9_convolution", 1960)):
            self.assertEqual(hints[sid].steps, (("contraction.tf32_mma_gemm", [], [grid], []),))
            self.assertEqual(hints[sid].policy, "a100-tf32-mma/v1")

    @unittest.skipUnless(HAS_L3_DATA, "requires outputs/l3-source-constructions and outputs/l3-cpu-start/graphs")
    def test_l3_hopper_weight_stream(self):
        import ctypes
        import random
        from dataclasses import replace
        from unittest.mock import patch

        from bench.export.materialize import apply_hints_or_auto_lower
        from kcert.contract import synthesize_witness
        from runtime.launch.tensor_map import TensorMapRejected

        options = {"target_profile": "h100@v0", "tf32": True, "prefer_wgmma": True}
        with self.assertRaisesRegex(ValueError, "model 21"):
            export_l3_model(13, **options, stream_1x1=True)
        exp = export_l3_model(21, **options, stream_1x1=True)
        session = exp.open_session(target="h100@v0", executable=EXE, request_timeout=600)
        session = apply_hints_or_auto_lower(session, exp)
        replayed = Session.replay(exp.mlir, exp.contract, session.recipe(), executable=EXE)
        self.assertEqual(session.candidate_identity, replayed.candidate_identity)

        with tempfile.TemporaryDirectory() as directory:
            receipt = session.build(directory)
            manifest = json.loads(receipt.manifest_path.read_text())
            stream_stage = next(st for st in manifest["stages"] if st["symbol"] == "wide_tma_rne_gemm_rs")
            self.assertEqual(stream_stage["launch"]["dynamic_smem"], 197696)
            stream_stage["launch"]["dynamic_smem"] = 0
            receipt.manifest_path.write_text(json.dumps(manifest))
            plan = prepare_launch_plan(receipt.manifest_path)
        pad, gemm, *_ = plan.stages
        self.assertEqual((pad.symbol, pad.grid, pad.block), ("stream_pad_weight", (384, 1, 1), (256, 1, 1)))
        self.assertEqual((gemm.grid, gemm.block), ((132, 1, 1), (384, 1, 1)))
        self.assertEqual(gemm.dynamic_smem, 197696)
        workspace = pad.bound_arguments[1]
        self.assertEqual(workspace.alloc_id, gemm.bound_arguments[1].alloc_id)
        self.assertEqual(workspace.kind, "internal_buffer")
        self.assertEqual(next(b.extent for b in plan.internal_buffers if b.alloc_id == workspace.alloc_id), 98304)
        activation = next(m for m in gemm.tensor_maps["maps"] if m["operand"] == "X")
        weight = next(m for m in gemm.tensor_maps["maps"] if m["operand"] == "B")
        self.assertEqual(activation["rank"], 4)
        self.assertEqual((activation["element"], weight["element"]), ("f32", "tf32-rne"))
        self.assertEqual([v["constant"] for v in activation["extents"]], [32, 1568, 112, 10])
        self.assertEqual(activation["strides_bytes"], [128, 200704, 22478848])
        self.assertEqual(activation["oob_fill"], "zero")

        # The historical folded project reads all W and X and writes the full NCHW output.
        project = next(stage for stage in plan.stages if stage.stage_id == "s9_convolution")
        self.assertEqual((len(plan.stages), project.grid), (25, (1960, 1, 1)))
        weight, features, output = project.bound_arguments[:3]
        self.assertEqual([(a.name, a.offset_bytes) for a in (weight, features, output)],
                         [("s6", 0), ("s26", 0), ("s29", 0)])
        caller = synthesize_witness(session._program, session._contract)
        by_identity = {a["identity"]: a for a in caller["allocations"]}
        rng = random.Random(1907)
        for b in session._program["buffers"]:
            if b["kind"] == "subview" or b["elem"] != "f32":
                continue
            pos = b["param"] if b["kind"] == "public" else len(plan.public_params) + b["alloc_id"]
            a = by_identity[caller["arguments"][pos]["allocation"]]
            a.pop("bytes", None)
            a["buffer"] = {"kind": "pattern", "bytes": _pack_f32([rng.uniform(0.5, 1.5) for _ in range(11)])}
        self.assertTrue(session.validate_caller(caller))
        x = by_identity[caller["arguments"][gemm.bound_arguments[0].param]["allocation"]]
        scratch = by_identity[caller["arguments"][len(plan.public_params) + workspace.alloc_id]["allocation"]]
        for field in ("base", "virtual_base"):
            x[field] += 4
        self.assertFalse(session.validate_caller(caller))
        for field in ("base", "virtual_base"):
            x[field] -= 4
            scratch[field] = x[field]
        self.assertFalse(session.validate_caller(caller))

        # CUDA expects an address to each 128-byte by-value descriptor, with 64-byte alignment.
        pipeline = CompiledPipeline(plan)
        pipeline._loaded = True
        pipeline._functions = {stage.stage_id: ctypes.c_void_p(1) for stage in plan.stages}
        pipeline._internal_addrs = {
            buf.alloc_id: (1 << 45) + buf.arena_offset for buf in plan.internal_buffers
        }
        buffers = {p.name: (p.param + 1) << 36 for p in plan.public_params}
        descriptor = bytes(range(128))
        with (
            patch.object(pipeline, "_require_cuda", return_value=(object(), self.fail, None)),
            patch("runtime.launch.tensor_map.encode", return_value=descriptor),
        ):
            prepared_gemm = pipeline.prepare(buffers)._stages[1]
            # Both the declared slice and the remaining bytes of its allocation bound a TMA map.
            x, *remaining = gemm.bound_arguments
            self.assertIsNotNone(x.view_nbytes)
            for short_view in (replace(x, view_nbytes=x.view_nbytes - 128), replace(x, offset_bytes=128)):
                with self.subTest(view=short_view):
                    short_gemm = replace(gemm, bound_arguments=(short_view, *remaining))
                    pipeline.plan = replace(plan, stages=(short_gemm,))
                    with self.assertRaisesRegex(TensorMapRejected, "outside its view"):
                        pipeline.prepare(buffers)
        for position in (5, 6):
            address = prepared_gemm.param_ptrs[position]
            self.assertEqual(address % 64, 0)
            self.assertEqual(ctypes.string_at(address, len(descriptor)), descriptor)

    # L3: #08 ResNetBasicBlock (in-place add_, BN state, i64 counter, prune_dead)
    # ------------------------------------------------------------------
    @unittest.skipUnless(HAS_L3_DATA, "requires outputs/l3-source-constructions and outputs/l3-cpu-start/graphs")
    def test_l3_resnet_in_place_residual_and_bn_state(self):
        exp8 = export_l3_model(8)
        self.assertIsInstance(exp8, ExportedProgram)
        state_bufs = [b for b in exp8.public_buffers if b["role"] == "state"]
        self.assertTrue(any(b["elem"] == "f32" for b in state_bufs), "Expected f32 BN running_mean/var state")
        self.assertTrue(any(b["elem"] == "i64" for b in state_bufs), "Expected i64 num_batches_tracked state")

        s8 = exp8.open_session(target="a100@v0", executable=EXE)
        self.assertTrue(any("add_" in st.id for st in s8.stages()))
        s8_pruned = s8.prune_dead()
        # Public state buffers remain intact after prune_dead
        self.assertEqual(len(s8_pruned._contract["buffers"]), len(s8._contract["buffers"]))

    # ------------------------------------------------------------------
    # 7. L3: #43 MinGPTCausalAttention (i8 masks + subviews + s.mlir() round-trip) & #33 VanillaRNN
    # ------------------------------------------------------------------
    @unittest.skipUnless(HAS_L3_DATA, "requires outputs/l3-source-constructions and outputs/l3-cpu-start/graphs")
    def test_l3_attention_subviews_and_bool_masks(self):
        exp43 = export_l3_model(43)
        self.assertIsInstance(exp43, ExportedProgram)
        self.assertIn("memref.subview", exp43.mlir)
        self.assertIn("strided<[1], offset: ?>", exp43.mlir)
        self.assertIn("xi8>", exp43.mlir)

        from bench.export.materialize import apply_hints_or_auto_lower

        gathered = export_l3_model(43, gathered_softmax=True, target_profile="a100@v0")
        candidate = apply_hints_or_auto_lower(gathered.open_session(target="a100@v0", executable=EXE), gathered)
        recipe = candidate.recipe()
        drops = [s for s in recipe["steps"] if s["op"] == "fuse"]
        self.assertEqual([s["modes"] for s in drops], [["drop"]] * 3)
        self.assertEqual(len(candidate.stages()), 9)
        restored = Session.replay(gathered.mlir, gathered.contract, recipe, executable=EXE)
        self.assertEqual(restored.candidate_identity, candidate.candidate_identity)
        self.assertIn(b"nvvm.shfl.sync", restored.emit_one(drops[-1]["name"]))

        s43 = exp43.open_session(target="a100@v0", executable=EXE)
        self.assertEqual(len(s43.stages()), 13)
        # Symbol deduplication keeps unique symbols strictly below stage count
        self.assertLess(len(s43._program["symbols"]), len(s43.stages()))

        # Full s.mlir() round-trip through Session with subviews & i8 masks
        rt_mlir = s43.mlir()
        s43_rt = Session(rt_mlir, exp43.contract, target="a100@v0", executable=EXE)
        self.assertEqual([st.id for st in s43_rt.stages()], [st.id for st in s43.stages()])

        exp33 = export_l3_model(33)
        s33 = exp33.open_session(target="a100@v0", executable=EXE)
        self.assertEqual(len(s33.stages()), 5)

        # Windowed slice on large unrolled LSTM #35 (tests stage_slice + external_rng)
        exp35_win = export_l3_model(35, stage_slice=(0, 6))
        self.assertTrue(any(b.get("external_rng") for b in exp35_win.public_buffers))
        s35 = exp35_win.open_session(target="a100@v0", executable=EXE)
        self.assertEqual(len(s35.stages()), 6)

    # ------------------------------------------------------------------
    # 8. L3: Synthetic unsupported-op partitioning (allow_partition=True)
    # ------------------------------------------------------------------
    def test_l3_partition_around_unsupported(self):
        record = {
            "name": "synthetic_partition",
            "storages": {
                "s_in": {"dtype": "torch.float32", "elements": 8},
                "s_mid1": {"dtype": "torch.float32", "elements": 8},
                "s_mid2": {"dtype": "torch.float32", "elements": 8},
                "s_out": {"dtype": "torch.float32", "elements": 8},
            },
            "sequence": [
                {"node": 0, "kernel": None, "storages": ["s_in", "s_mid1"], "count": 1},
                {"node": 1, "kernel": None, "storages": ["s_mid1", "s_mid2"], "count": 1},
                {"node": 2, "kernel": None, "storages": ["s_mid2", "s_out"], "count": 1},
            ],
            "outputs": [{"tensor": "v_out"}],
            "state_after": {},
            "external_rng": [],
        }
        graph = {
            "training": False,
            "values": {
                "v_in": {"storage": "s_in", "storage_offset": 0, "shape": [8], "stride": [1],
                         "dtype": "torch.float32", "label": "input:0"},
                "v_mid1": {"storage": "s_mid1", "storage_offset": 0, "shape": [8], "stride": [1],
                           "dtype": "torch.float32"},
                "v_mid2": {"storage": "s_mid2", "storage_offset": 0, "shape": [8], "stride": [1],
                           "dtype": "torch.float32"},
                "v_out": {"storage": "s_out", "storage_offset": 0, "shape": [8], "stride": [1],
                          "dtype": "torch.float32"},
            },
            "nodes": [
                {"index": 0, "op": "aten.relu.default", "args": [{"tensor": "v_in"}], "kwargs": {},
                 "outputs": {"tensor": "v_mid1"}, "writes_arguments": []},
                {"index": 1, "op": "aten.unsupported_mock_op.default", "args": [{"tensor": "v_mid1"}], "kwargs": {},
                 "outputs": {"tensor": "v_mid2"}, "writes_arguments": []},
                {"index": 2, "op": "aten.relu.default", "args": [{"tensor": "v_mid2"}], "kwargs": {},
                 "outputs": {"tensor": "v_out"}, "writes_arguments": []},
            ],
        }
        segments = export_l3_model(
            (record, graph),
            apply_hoist=False,
            apply_counters=False,
            apply_rnn_split=False,
            apply_dead_elim=False,
            allow_partition=True,
        )
        self.assertIsInstance(segments, list)
        self.assertEqual(len(segments), 3)
        self.assertIsInstance(segments[0], ExportedProgram)
        self.assertIsInstance(segments[1], ExternalOpBoundary)
        self.assertIsInstance(segments[2], ExportedProgram)
        self.assertEqual(segments[1].op, "aten.unsupported_mock_op.default")
        self.assertEqual(segments[1].read_storages, ("s_mid1",))
        self.assertEqual(segments[1].write_storages, ("s_mid2",))

        # Both boundary-promoted segments admit cleanly in Session
        seg0_roles = {b["name"]: b["role"] for b in segments[0].public_buffers}
        seg2_roles = {b["name"]: b["role"] for b in segments[2].public_buffers}
        self.assertEqual(seg0_roles, {"s_in": "input", "s_mid1": "output"})
        self.assertEqual(seg2_roles, {"s_mid2": "input", "s_out": "output"})

        s_seg0 = segments[0].open_session(target="a100@v0", executable=EXE)
        s_seg2 = segments[2].open_session(target="a100@v0", executable=EXE)
        self.assertEqual(len(s_seg0.stages()), 1)
        self.assertEqual(len(s_seg2.stages()), 1)

    # ------------------------------------------------------------------
    # 9. kcert.launch: CPU dry-run on serial, lowered, and native_launch manifests
    # ------------------------------------------------------------------
    def test_launch_manifest_and_dry_run_plan(self):
        # Part A: Regular lowered pipeline with internal memref.alloc + PScaledArg
        exp9 = export_l2_gemm_problem(9, dims=(16, 32, 8))
        s9 = exp9.open_session(target="h100@v0", executable=EXE)
        s9_low = (
            s9.lower("gemm", "loop.map_output_folds", at="row", groups=16, block=32)
            .lower("epilogue", "loop.parallelize", grid=4, block=128)
        )
        with tempfile.TemporaryDirectory() as tmp:
            out_dir = Path(tmp) / "l2_9_build"
            receipt = s9_low.build(out_dir)
            manifest = load_build_manifest(out_dir)
            self.assertEqual(manifest["schema"], "kcert.build-receipt/v1")
            self.assertEqual(len(manifest["stages"]), 2)

            plan = prepare_launch_plan(
                out_dir,
                buffers={"x": 0x100000, "weight": 0x200000, "bias": 0x300000, "out": 0x400000},
                scalars={"gemm_rows": 16, "gemm_k": 8},
                internal_base_addrs={0: 0x500000},
            )
            self.assertEqual(plan.target, "h100@v0")
            self.assertEqual(len(plan.internal_buffers), 1)
            self.assertEqual(plan.internal_buffers[0].name, "gemm")
            self.assertEqual(plan.internal_buffers[0].arena_offset, 0)
            self.assertGreaterEqual(plan.total_internal_bytes, 512 * 4)
            self.assertEqual(plan.total_internal_bytes % 256, 0)

            # Check PScaledArg resolved: gemm_rows(16) * 32 = 512
            ep_plan = plan.stages[1]
            self.assertEqual(ep_plan.kind, "stage_launch")
            self.assertEqual(ep_plan.grid, (4, 1, 1))
            self.assertEqual(ep_plan.block, (128, 1, 1))
            scaled_arg = next(a for a in ep_plan.bound_arguments if a.kind == "scaled")
            self.assertEqual(scaled_arg.value, 512)
            self.assertEqual(scaled_arg.stride, 32)
            # Internal scratch pointer resolved
            scratch_arg = next(a for a in ep_plan.bound_arguments if a.kind == "internal_buffer")
            self.assertEqual(scratch_arg.value, 0x500000)

            # CompiledPipeline dry-run wrapper (CPU-only, no cubin compilation)
            pipe = CompiledPipeline.from_build(out_dir, compile_cubins=False)
            self.assertEqual(len(pipe.plan.stages), 2)
            self.assertEqual(pipe.plan.summary()["total_internal_bytes"], plan.total_internal_bytes)

            # Serial build refuses prepare_launch_plan(allow_serial=False)
            serial_dir = Path(tmp) / "serial_build"
            s9.build(serial_dir, allow_serial=True)
            with self.assertRaises(Rejected) as ctx:
                prepare_launch_plan(serial_dir, allow_serial=False)
            self.assertEqual(ctx.exception.code, "unlowered_stages")
            serial_plan = prepare_launch_plan(serial_dir, allow_serial=True)
            self.assertEqual(serial_plan.stages[0].kind, "serial")
            self.assertEqual(serial_plan.stages[0].grid, (1, 1, 1))

        # Part B: native_launch manifest entry with TMA tensor_maps (direct_rne)
        import test_phase3_subgraphs_and_expand as p3

        DIRECT_RNE_CONTRACT = p3.DIRECT_RNE_CONTRACT
        DIRECT_RNE_GEMM_MLIR = p3.DIRECT_RNE_GEMM_MLIR

        s_rne = (
            Session(
                DIRECT_RNE_GEMM_MLIR,
                DIRECT_RNE_CONTRACT,
                allowed_policies=("exact", "tf32-rne/v1"),
                executable=EXE,
            )
            .lower("gemm", "contraction.ordered_fp32_tiles", integers=[128, 128, 16, 32, 64, 4, 2])
            .lower("gemm", "contraction.strided_leaf", variant="direct_rne", grid=16)
        )
        with tempfile.TemporaryDirectory() as tmp:
            nl_dir = Path(tmp) / "native_launch_build"
            s_rne.build(nl_dir)
            nl_plan = prepare_launch_plan(
                nl_dir,
                buffers={0: 0x1000000, 1: 0x2000000, 2: 0x3000000},
                scalars={3: 256, 4: 256, 5: 256},
            )
            self.assertEqual(len(nl_plan.stages), 1)
            st0 = nl_plan.stages[0]
            self.assertEqual(st0.kind, "native_launch")
            self.assertEqual(st0.policy, "tf32-rne/v1")
            self.assertIn("tensormap", st0.argument_abi)
            self.assertIsNotNone(st0.tensor_maps)
            tm_args = [a for a in st0.bound_arguments if a.kind == "tensormap"]
            self.assertGreaterEqual(len(tm_args), 2)
            self.assertEqual(nl_plan.summary()["stages"][0]["tensor_map_count"], len(tm_args))


if __name__ == "__main__":
    unittest.main()
