#!/usr/bin/env python3
"""Pin the stable kcert.session/v1 surface and the recipe/receipt schema versions (#1634).

A failure here means a change to the public API. Follow docs/API_STABILITY.md:
an additive change updates this test and the document; a removal or rename needs a
deprecation period. The checker-backed tests skip when no source_core is built.
"""
from __future__ import annotations

import copy
import inspect
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

import kcert  # noqa: E402
from kcert import BuildReceipt, Rejected, Session  # noqa: E402
from kcert.launch import load_build_manifest  # noqa: E402
from kcert.recipe import (  # noqa: E402
    BUILD_RECEIPT_SCHEMA,
    BUILD_RECEIPT_SCHEMA_VERSION,
    RECIPE_SCHEMA,
    RECIPE_SCHEMA_VERSION,
    build_recipe,
    load_recipe,
)

DOC = ROOT / "docs/API_STABILITY.md"
EXE = Path(os.environ.get("KCERT_SOURCE_CORE", ROOT / "outputs/public/source_core"))

STABLE_EXPORTS = {
    "BuildReceipt",
    "ExtendedAdmissionResult",
    "InternalError",
    "LaunchShape",
    "ProvedEmission",
    "Rejected",
    "SUBGRAPH_REGISTRY",
    "Session",
    "StageInfo",
    "SubgraphMatch",
    "SubgraphSpec",
    "TILE_SUBGRAPH_FAMILY",
    "TileSchedule",
    "TrainingKernelEmission",
    "VALID_TILE_POLICIES",
    "admit_extended_mlir",
    "discover_subgraphs",
    "emit_cross_entropy_backward",
    "emit_flash_attn_backward",
    "emit_fused_adamw",
    "emit_layernorm_backward",
    "emit_proved",
    "emit_rmsnorm_backward",
    "emit_training_backward",
    "emitters",
    "lower_tile",
    "training",
    "validate_tile_policy",
}

# (name, kind, default) for each parameter; "<core>"/"<pins>" stand for the
# environment-dependent DEFAULT_CORE / DEFAULT_PINS paths.
P, K = inspect.Parameter.POSITIONAL_OR_KEYWORD, inspect.Parameter.KEYWORD_ONLY
VK = inspect.Parameter.VAR_KEYWORD
E = inspect.Parameter.empty
SESSION_METHODS = {
    "__init__": [("self", P, E), ("mlir", P, E), ("contract", P, E), ("witness", K, None),
                 ("target", K, "h100@v0"), ("device", K, "cuda:0"), ("allowed_policies", K, ("exact",)),
                 ("executable", K, "<core>"), ("pins", K, "<pins>"), ("request_timeout", K, 60.0),
                 ("cache_capacity", K, None), ("_worker", K, None)],
    "replay": [("mlir", P, E), ("contract", P, E), ("recipe", P, E), ("witness", K, None),
               ("device", K, "cuda:0"), ("executable", K, "<core>"), ("pins", K, "<pins>"),
               ("request_timeout", K, 60.0), ("_worker", K, None)],
    "reorder": [("self", P, E), ("first", P, E), ("second", P, E)],
    "drop_param": [("self", P, E), ("buffer", P, E), ("names", K, None),
                   ("candidates_ast", K, None), ("precomputed_digests", K, None)],
    "prune_dead": [("self", P, E), ("stages", P, None)],
    "fuse": [("self", P, E), ("stages", P, E), ("via", K, "same_index"), ("name", K, None),
             ("mode", K, None), ("candidate", K, None), ("params", VK, E)],
    "expand": [("self", P, E), ("stage", P, E), ("via", K, E), ("names", K, None), ("policy", K, None),
               ("through", K, None), ("params", VK, E)],
    "lower": [("self", P, E), ("target", P, E), ("pass_or_family", P, E), ("at", K, None),
              ("names", K, None), ("policy", K, None), ("params", VK, E)],
    "lower_subgraph": [("self", P, E), ("family_or_stages", P, E), ("family", P, None),
                       ("stages", K, None), ("names", K, None), ("policy", K, None), ("params", VK, E)],
    "emit_proved": [("self", P, E), ("emitter", P, E), ("params", VK, E)],
    "mlir": [("self", P, E), ("stage", P, None)],
    "stages": [("self", P, E)],
    "labels": [("self", P, E), ("stage", P, E)],
    "summary": [("self", P, E)],
    "registry": [("self", P, E)],
    "recipe": [("self", P, E)],
    "stage_description": [("self", P, E), ("stage", P, E)],
    "validate_caller": [("self", P, E), ("caller", P, E)],
    "output_budgets": [("self", P, E), ("stage", P, E), ("caller", P, E)],
    "execute": [("self", P, E), ("caller", P, E), ("original", K, False)],
    "emit_one": [("self", P, E), ("stage", P, E), ("argument_metadata", K, "contract-facts"),
                 ("min_blocks_per_sm", K, None)],
    "stage0_assurance": [("self", P, E), ("stage", P, E), ("argument_metadata", K, "contract-facts"),
                         ("min_blocks_per_sm", K, None)],
    "emission_assurance": [("self", P, E), ("stage", P, E), ("argument_metadata", K, "contract-facts"),
                           ("min_blocks_per_sm", K, None)],
    "emit": [("self", P, E), ("argument_metadata", K, "contract-facts"), ("min_blocks_per_sm", K, None)],
    "build": [("self", P, E), ("out_dir", P, E), ("cache_dir", K, None), ("allow_serial", K, False),
              ("argument_metadata", K, "contract-facts"), ("min_blocks_per_sm", K, None),
              ("inspection_context", K, "<nullcontext>")],
}
SESSION_PROPERTIES = {"target", "problem_identity", "candidate_identity", "compiler_sha256", "pins_sha256",
                      "generation", "normalization_receipt"}
DATACLASS_FIELDS = {
    "BuildReceipt": ["out_dir", "problem_identity", "candidate_identity", "stages", "cache_hits",
                     "cache_misses", "manifest_path", "schema_version"],
    "LaunchShape": ["grid", "block", "dynamic_smem"],
    "StageInfo": ["id", "symbol", "state", "policy", "reads", "writes", "dead", "launch", "stage_identity"],
    "SubgraphSpec": ["family", "variants", "stage_arity", "default_policy", "allowed_params", "infer_defaults",
                     "retired_variants"],
    "SubgraphMatch": ["stages", "family", "variant", "inferred_params"],
}
# Names that docs/API_STABILITY.md section 2.3 declares stable; each must be in a live registry().
STABLE_REGISTRY = {
    "graph_rewrites": {"reorder", "prune_dead", "fuse", "expand"},
    "fusion_families": {"same_index", "horizontal"},
    "expand_families": {"split_k", "nhwc_layout", "bn_split_stats", "winograd_f2x2", "space_to_depth"},
    "subgraph_lowerings": {"cta.stable_row", "cta.norm", "contraction.strided_leaf", "contraction.tf32_mma_bmm", "attention.online_softmax",
                           "attention.fused_online_sdpa", "reduction.cta_row_reduce", "tile.compile"},
}
STABLE_PASSES = {
    "loop.parallelize", "loop.vectorize", "loop.map_rectangular", "loop.map_output_folds",
    "loop.map_output_folds_tiled", "loop.map_output_folds_lanes", "loop.output-group", "loop.unroll_hint",
    "loop.tile_serial", "loop.register_product", "loop.reduce_i32_subgroup", "loop.warp_fold_tree",
    "loop.warp_row_softmax", "loop.warp_row_layernorm", "memory.fp16.pack", "memory.store.sink",
    "memory.load.hoist", "memory.fp16.vector_load", "memory.constant_lookup", "memory.readonly_cache",
    "sequence.readonly.swap", "sequence.schedule", "index.zero.replace", "index.lanes.rematerialize",
    "index.narrow_readonly", "source.transform_sequence", "integer.add.swap", "integer.multiply.swap",
    "integer.pack_int4_decode", "integer.pack_int4_fp32", "integer.ternary_dot16", "integer.packed_dot4",
    "floating.ordered_max", "floating.pack_half2", "floating.ordered_shared_tree", "floating.half-dot.fma",
    "contraction.ordered_fp32_tiles", "contraction.ordered_fp32_tiles_balanced",
    "contraction.ordered_fp32_tiles_epilogue", "contraction.ordered_fp32_conv",
    "contraction.ordered_fp32_conv_epilogue", "contraction.ordered_fp32_conv_tail", "conv.depthwise_nhwc",
    "contraction.tf32_mma", "contraction.tf32_mma_gemm", "contraction.tf32_mma_gemm_epilogue",
    "contraction.split_tf32_mma", "contraction.split_tf32_conv", "contraction.tf32_phase_staged",
    "contraction.tf32_phase_epilogue", "contraction.tf32_row_packed", "contraction.tf32_row_conv_epilogue",
    "contraction.tf32_row_conv_interleave", "contraction.tf32_window_narrow",
    "contraction.tf32_window_prerounded", "contraction.tf32_window_prerounded_periodic",
    "contraction.tf32_wgmma",
}


def _default_token(value):
    if isinstance(value, Path):
        return "<pins>" if value.name.endswith(".json") else "<core>"
    if value is not inspect.Parameter.empty and inspect.isclass(value) and value.__name__ == "nullcontext":
        return "<nullcontext>"
    return value


def _shape(fn) -> list[tuple]:
    return [(p.name, p.kind, _default_token(p.default)) for p in inspect.signature(fn).parameters.values()]


class PublicSurfaceTests(unittest.TestCase):
    def test_top_level_exports(self):
        self.assertEqual(set(kcert.__all__), STABLE_EXPORTS)
        for name in STABLE_EXPORTS:
            self.assertTrue(hasattr(kcert, name), name)

    def test_version_attributes(self):
        import re

        self.assertRegex(kcert.__version__, r"^\d+\.\d+\.\d+((a|b|rc)\d+)?(\.dev\d+)?$")
        pyproject = (ROOT / "pyproject.toml").read_text(encoding="utf-8")
        match = re.search(r'(?m)^version\s*=\s*"([^"]+)"\s*$', pyproject)
        self.assertIsNotNone(match, "version missing from pyproject.toml")
        self.assertEqual(kcert.__version__, match.group(1))
        self.assertEqual(kcert.SESSION_API, "kcert.session/v1")
        major = int(kcert.__version__.split(".")[0])
        if major >= 1:
            self.assertEqual(f"kcert.session/v{major}", kcert.SESSION_API)

    def test_session_public_methods(self):
        public = {
            name for name, value in vars(Session).items()
            if not name.startswith("_") and not isinstance(value, property)
        }
        self.assertEqual(public, set(SESSION_METHODS) - {"__init__"})
        props = {name for name, value in vars(Session).items() if isinstance(value, property)}
        self.assertEqual(props, SESSION_PROPERTIES)
        self.assertIsInstance(inspect.getattr_static(Session, "replay"), classmethod)

    def test_session_signatures(self):
        for name, expected in SESSION_METHODS.items():
            with self.subTest(method=name):
                self.assertEqual(_shape(getattr(Session, name)), expected)

    def test_value_type_fields(self):
        import dataclasses

        for name, fields in DATACLASS_FIELDS.items():
            with self.subTest(type=name):
                cls = getattr(kcert, name)
                self.assertEqual([f.name for f in dataclasses.fields(cls)], fields)
                self.assertTrue(cls.__dataclass_params__.frozen)

    def test_exception_surface(self):
        self.assertTrue(issubclass(kcert.Rejected, ValueError))
        self.assertTrue(issubclass(kcert.InternalError, RuntimeError))
        r = Rejected("no", diagnostic={"code": "invalid_params"})
        self.assertEqual((r.reason, r.code), ("no", "invalid_params"))
        self.assertEqual(kcert.InternalError("boom", exception="E").exception, "E")
        self.assertEqual(
            [p.name for p in inspect.signature(kcert.discover_subgraphs).parameters.values()], ["session"]
        )

    def test_document_names_the_stable_surface(self):
        text = DOC.read_text(encoding="utf-8")
        for name in sorted(STABLE_EXPORTS | set(SESSION_METHODS) - {"__init__"} | SESSION_PROPERTIES):
            self.assertIn(f"`{name}", text, name)
        for names in STABLE_REGISTRY.values():
            for name in names:
                self.assertIn(f"`{name}`", text, name)
        for name in STABLE_PASSES:
            self.assertIn(f"`{name}`", text, name)
        for family, spec in kcert.SUBGRAPH_REGISTRY.items():
            self.assertIn(f"`{family}`", text)
            for variant in spec.variants:
                self.assertIn(f"`{variant}`", text, f"{family}/{variant}")
        self.assertIn('`guards="checked" \\| "unchecked"`', text)
        self.assertIn("## 4. Deprecation policy", text)
        self.assertNotRegex(text, r"#\d+")


def _recipe() -> dict:
    return build_recipe(
        problem_identity="p" * 64,
        compiler_sha256="c" * 64,
        pins_sha256="d" * 64,
        target="a100@v0",
        allowed_policies=("exact",),
        blobs={},
        steps=[{"op": "reorder", "first": "a", "second": "b"}],
    )


class SchemaVersionTests(unittest.TestCase):
    def test_recipe_writes_schema_version(self):
        rec = _recipe()
        self.assertEqual(rec["schema"], RECIPE_SCHEMA)
        self.assertEqual(rec["schema_version"], RECIPE_SCHEMA_VERSION)
        self.assertEqual(RECIPE_SCHEMA_VERSION, int(RECIPE_SCHEMA.rsplit("/v", 1)[1]))

    def test_recipe_json_round_trip(self):
        rec = _recipe()
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "recipe.json"
            path.write_text(json.dumps(rec), encoding="utf-8")
            self.assertEqual(load_recipe(path), rec)
            self.assertEqual(load_recipe(str(path)), rec)
        self.assertEqual(load_recipe(rec), rec)

    def test_old_recipe_without_schema_version_loads(self):
        old = _recipe()
        del old["schema_version"]
        loaded = load_recipe(old)
        self.assertEqual(loaded["schema_version"], 1)
        self.assertNotIn("schema_version", old)  # the caller's dict is not changed

    def test_committed_bench_recipe_loads(self):
        committed = sorted((ROOT / "bench").rglob("recipe.json"))
        if not committed:
            self.skipTest("no committed recipe.json")
        self.assertEqual(load_recipe(committed[0])["schema_version"], 1)

    def test_unsupported_recipe_schema_version_rejected(self):
        for bad in (2, 0, "1", 1.0, True, None):
            with self.subTest(schema_version=bad):
                rec = _recipe()
                rec["schema_version"] = bad
                with self.assertRaises(Rejected) as ctx:
                    load_recipe(rec)
                self.assertEqual(ctx.exception.code, "invalid_recipe")

    def _manifest(self, tmp: Path, **extra) -> Path:
        (tmp / "s0.mlir").write_text("module {}\n", encoding="utf-8")
        manifest = {
            "schema": BUILD_RECEIPT_SCHEMA,
            "problem_identity": "p",
            "candidate_identity": "c",
            "target": "a100@v0",
            "stages": [{"id": "s0", "symbol": "s0", "state": "serial", "artifact": "s0.mlir", "launch": None}],
            **extra,
        }
        path = tmp / "manifest.json"
        path.write_text(json.dumps(manifest), encoding="utf-8")
        return path

    def test_receipt_schema_version_round_trip_and_back_compat(self):
        self.assertEqual(BUILD_RECEIPT_SCHEMA, "kcert.build-receipt/v1")
        self.assertEqual(BUILD_RECEIPT_SCHEMA_VERSION, 1)
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            self.assertEqual(load_build_manifest(self._manifest(tmp_path, schema_version=1))["schema_version"], 1)
            self.assertNotIn("schema_version", load_build_manifest(self._manifest(tmp_path)))
            for bad in (2, "1", None):
                with self.subTest(schema_version=bad):
                    with self.assertRaises(Rejected) as ctx:
                        load_build_manifest(self._manifest(tmp_path, schema_version=bad))
                    self.assertEqual(ctx.exception.code, "invalid_manifest")

    def test_build_receipt_default_schema_version(self):
        receipt = BuildReceipt(out_dir=Path("."), problem_identity="p", candidate_identity="c", stages=(),
                               cache_hits=0, cache_misses=0, manifest_path=Path("manifest.json"))
        self.assertEqual(receipt.schema_version, BUILD_RECEIPT_SCHEMA_VERSION)


@unittest.skipUnless(EXE.exists(), "needs a built source_core (set KCERT_SOURCE_CORE)")
class CheckerBackedStabilityTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        sys.path.insert(0, str(ROOT / "test/session"))
        from test_session_ops import TWO_STAGE_CONTRACT, TWO_STAGE_MLIR

        cls.mlir, cls.contract = TWO_STAGE_MLIR, TWO_STAGE_CONTRACT
        s0 = Session(cls.mlir, cls.contract, target="a100@v0", executable=EXE)
        cls.s0 = s0
        cls.s1 = (
            s0.fuse(["inc", "dbl"], name="fused")
              .lower("fused", "loop.parallelize", grid=1, block=4)
        )

    def test_registry_lists_stable_names(self):
        reg = self.s0.registry()
        for key, names in STABLE_REGISTRY.items():
            with self.subTest(key=key):
                self.assertLessEqual(names, set(reg[key]))
        passes = {p["name"]: p["version"] for p in reg["passes"]}
        self.assertLessEqual(STABLE_PASSES, set(passes))
        self.assertTrue(all(passes[name] == 1 for name in STABLE_PASSES))
        self.assertLessEqual({"a100@v0", "h100@v0"}, {p["profile"] for p in reg["profiles"]})

    def test_replay_accepts_recipe_without_schema_version(self):
        rec = self.s1.recipe()
        self.assertEqual(rec["schema_version"], 1)
        old = copy.deepcopy(rec)
        del old["schema_version"]
        for recipe in (rec, old):
            replayed = Session.replay(self.mlir, self.contract, recipe, executable=EXE)
            self.assertEqual(replayed.candidate_identity, self.s1.candidate_identity)
        future = dict(rec, schema_version=2)
        with self.assertRaises(Rejected) as ctx:
            Session.replay(self.mlir, self.contract, future, executable=EXE)
        self.assertEqual(ctx.exception.code, "invalid_recipe")

    def test_build_writes_receipt_schema_version(self):
        with tempfile.TemporaryDirectory() as tmp:
            receipt = self.s1.build(Path(tmp) / "out")
            self.assertEqual(receipt.schema_version, 1)
            manifest = json.loads(receipt.manifest_path.read_text(encoding="utf-8"))
            self.assertEqual((manifest["schema"], manifest["schema_version"]), (BUILD_RECEIPT_SCHEMA, 1))
            self.assertEqual(load_build_manifest(receipt.out_dir)["schema_version"], 1)


if __name__ == "__main__":
    unittest.main()
