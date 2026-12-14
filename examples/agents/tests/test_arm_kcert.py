"""arm_kcert tests: scripted Coder, KCert launch-meta binding, and optional Session smoke tests."""
from __future__ import annotations

import json
import os
import sys
import tempfile
import unittest
from dataclasses import dataclass, field
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
CORE = Path(os.environ.get("KCERT_SOURCE_CORE") or ROOT / "outputs/public-native/source_core")
if CORE.exists():
    os.environ.setdefault("KCERT_SOURCE_CORE", str(CORE))

try:
    import torch  # noqa: F401
    HAS_TORCH = True
except ImportError:
    HAS_TORCH = False

from examples.agents import arm_kcert  # noqa: E402
from examples.agents.bedrock_client import BedrockClient  # noqa: E402
from examples.agents.ledger import Ledger  # noqa: E402

PRICES = {"m": {"input_per_mtok": 1.0, "output_per_mtok": 1.0, "cache_read_per_mtok": 0, "cache_write_per_mtok": 0}}
K = "bench/kernelbench"
BAD = {"op": "lower", "stage": "S", "pass": "loop.nonexistent", "at": [0]}
FIX = Path(__file__).resolve().parent / "fixtures"
RT = arm_kcert.RefTensor


@dataclass
class StubTask:
    task_id: str
    source_mlir: str
    contract_json: str
    model_py: str = "unused.py"
    policies: dict = field(default_factory=lambda: {"fp32": ["exact"], "tf32": ["exact"]})


@dataclass
class StubCandidate:
    kind: str
    path: str
    meta: dict = field(default_factory=dict)


@dataclass
class StubResult:
    compiled: bool = True
    correct: bool = True
    speedup_eager: float | None = 1.0
    latency_ms: float | None = 0.1
    error: str | None = None
    log: str = ""


def _blk(obj):
    return "```json\n" + json.dumps(obj) + "\n```"


CASES = {
    "L1_gelu": (
        f"{K}/l1/activation/gelu/kcert/a100/full",
        "gelu",
        [5],
        [{"op": "lower", "stage": "gelu", "pass": "loop.parallelize", "at": [5], "params": {"grid": 4, "block": 64}}],
        [{"op": "lower", "stage": "gelu", "pass": "loop.parallelize", "at": [5], "params": {"grid": 8, "block": 32}}],
    ),
    "L2_32": (
        f"{K}/l2/l2_32/kcert/a100/full_min_stage",
        "channel_min",
        [8],
        [{"op": "lower", "stage": "channel_min", "pass": "loop.map_output_folds", "at": [8], "params": {"integers": [4, 32]}}],
        [{"op": "lower", "stage": "channel_min", "pass": "loop.map_output_folds", "at": [8], "params": {"integers": [4, 64]}}],
    ),
}


class ScriptedBedrock:
    def __init__(self, replies):
        self.replies, self.calls = list(replies), []

    def converse(self, **kw):
        self.calls.append(kw)
        sysmsg = kw["system"][0]["text"]
        if "correctness auditor" in sysmsg:
            text = _blk({"critical_issue": "unknown pass", "why_it_matters": "rejected", "minimal_fix_hint": "use catalog"})
        elif "performance engineer" in sysmsg:
            text = _blk({"bottleneck": "launch", "optimisation method": "retile", "modification plan": "change block"})
        else:
            text = _blk({"actions": self.replies.pop(0)})
        return {
            "output": {"message": {"content": [{"text": text}]}},
            "usage": {"inputTokens": 10, "outputTokens": 10},
            "stopReason": "end_turn",
        }


def run_case(name, out):
    d, stage, _, good, good2 = CASES[name]
    bad = [dict(BAD, stage=stage)]
    task = StubTask(name, f"{d}/source.mlir", f"{d}/contract.json")
    tdir = Path(out) / name
    led = Ledger(tdir / "usage.jsonl", task_id=name, arm="kcert", regime="fp32", price_table=PRICES, budget_usd=10.0)
    fake = ScriptedBedrock([bad, good, good2])
    client = BedrockClient("m", ledger=led, client=fake)
    seen = []

    def stub_eval(task, cand, regime, **kw):
        seen.append(cand)
        assert cand.kind == "kcert_build" and (Path(cand.path) / "manifest.json").exists()
        return StubResult(speedup_eager=2.0 if len(seen) == 2 else 1.5)

    s = arm_kcert.run_task(
        task, regime="fp32", client=client, out_dir=tdir, rounds=3, evaluate_fn=stub_eval,
        candidate_cls=StubCandidate, profile_fn=lambda *a: "(stub profile)", launch_meta_override={},
    )
    return s, seen, fake, tdir


def _synthetic(tmp_path: Path, memrefs, out_name, scalars=()):
    sig = ", ".join(f"%{n}: memref<{e}x{t}>" for n, e, t in memrefs) + "".join(f", %{s}: index" for s in scalars)
    call = ", ".join(f"%{n}" for n, _, _ in memrefs) + "".join(f", %{s}" for s in scalars)
    types = ", ".join(f"memref<{e}x{t}>" for _, e, t in memrefs) + ", index" * len(scalars)
    (tmp_path / "source.mlir").write_text(
        'module attributes {kcert.schema = "kcert.program/v1"} {\n'
        f"  func.func @pipeline({sig}) {{\n"
        f'    func.call @s({call}) {{kcert.stage = "s"}} : ({types}) -> ()\n    return\n  }}\n'
        f"  func.func @s({sig}) {{\n    return\n  }}\n}}\n",
        encoding="utf-8",
    )
    buffers = [
        {
            "argument": i,
            "role": "output" if n == out_name else "input",
            "alignment": 4,
            **({"writable": True, "readable": False} if n == out_name else {"writable": False, "readable": True}),
        }
        for i, (n, _, _) in enumerate(memrefs)
    ]
    scal = [{"argument": len(memrefs) + i, "lower": 0, "upper": 5} for i in range(len(scalars))]
    (tmp_path / "contract.json").write_text(
        json.dumps({"schema": "kcert.program-contract/v1", "buffers": buffers, "scalars": scal, "separations": []}),
        encoding="utf-8",
    )
    return tmp_path / "source.mlir", tmp_path / "contract.json"


def _synthetic_meta(tmp_path: Path, memrefs, out_name, refs, out_numel, scalars=()):
    mlir, con = _synthetic(tmp_path, memrefs, out_name, scalars)
    return arm_kcert.derive_launch_meta(mlir, con, refs, out_numel)


REFS = [
    RT("x", "input", 8),
    RT("sum_weight", "param", 1),
    RT("conv.weight", "param", 6),
    RT("conv.bias", "param", 4),
    RT("norm.weight", "param", 4),
    RT("norm.bias", "param", 4),
]


class TestArmKcert(unittest.TestCase):
    def test_parse_and_validation_errors(self):
        with self.assertRaises(arm_kcert.ActionError) as ctx:
            arm_kcert.apply_actions(object(), [{"op": "bogus"}])
        self.assertEqual(ctx.exception.error_type, "InvalidAction")
        self.assertEqual(arm_kcert.parse_actions('```json\n[{"op":"prune_dead"}]\n```'), [{"op": "prune_dead"}])

    def test_task_launch_meta_missing_source(self):
        @dataclass
        class T:
            task_id: str = "L1_34"
            source_mlir: str | None = None
            contract_json: str | None = None
            model_py: str = "x.py"

        with self.assertRaisesRegex(arm_kcert.InvalidTask, "no KCert source.mlir"):
            arm_kcert.task_launch_meta(T())

    @unittest.skipUnless(CORE.exists(), "source_core not built")
    def test_reject_repair_replay_build(self):
        for name in CASES:
            with self.subTest(case=name), tempfile.TemporaryDirectory() as td:
                s, seen, fake, tdir = run_case(name, td)
                h = s["history"]
                self.assertEqual([x["phase"] for x in h], ["seed", "repair", "opt"])
                self.assertEqual([x["runnable"] for x in h], [False, True, True])
                self.assertTrue("unknown-pass" in h[0]["error"] or "pass_rejected" in h[0]["error"])
                self.assertEqual(len(seen), 3)
                ev = tdir / "evaluation"
                seed_eval = json.loads((ev / "round000_seed_eval.json").read_text())
                self.assertEqual(seed_eval["error_type"], "Rejected")
                self.assertFalse(seed_eval["gpu_used"])
                self.assertTrue(list((ev / "rejections").glob("round000_seed_Rejected.json")))
                rep = json.loads((ev / "round001_repair_eval.json").read_text())
                self.assertTrue(rep["kcert"]["replay_verified"])
                self.assertTrue(rep["kcert"]["build"]["artifacts"])
                self.assertTrue(rep["kcert"]["build"]["emission_assurance"])
                prompts = [c["messages"][0]["content"][0]["text"] for c in fake.calls]
                self.assertTrue(any("loop.nonexistent" in p and "unknown-pass" in p for p in prompts))
                self.assertEqual(s["best_round"], 2)
                self.assertTrue((tdir / "best_recipe.json").exists())
                self.assertTrue(
                    {"task_id", "regime", "best_score", "cost", "history", "best_kernel", "final_hidden_eval"} <= set(s)
                )

    @unittest.skipUnless(HAS_TORCH, "needs torch")
    def test_meta_rejects_shrunk_reference_and_intermediate_stage(self):
        for pipeline_dir, ref in (
            (f"{K}/l2/gemm/kcert/a100/p9", "ref_kcert_p9_small.py"),
            (f"{K}/l2/l2_32/kcert/a100/full_min_stage", "ref_kcert_conv_min.py"),
        ):
            numels, out = arm_kcert.reference_shapes(FIX / ref)
            d = ROOT / pipeline_dir
            with self.assertRaises(arm_kcert.InvalidTask):
                arm_kcert.derive_launch_meta(d / "source.mlir", d / "contract.json", numels, out)

    def test_name_binding_reordered_pipeline(self):
        with tempfile.TemporaryDirectory() as td:
            mem = [
                ("x", 8, "f32"), ("w", 6, "f32"), ("bias", 4, "f32"),
                ("gamma", 4, "f32"), ("beta", 4, "f32"), ("sum_weight", 1, "f32"), ("out", 16, "f32"),
            ]
            m = _synthetic_meta(Path(td), mem, "out", REFS, 16)
            self.assertEqual(m["buffers"], [0, 5, 1, 2, 3, 4])
            self.assertEqual(m["output"], 6)

    def test_name_binding_output_not_last_by_role(self):
        with tempfile.TemporaryDirectory() as td:
            refs = [RT("x", "input", 8), RT("weight", "param", 6)]
            mem = [("x", 8, "f32"), ("out", 3, "f32"), ("w", 6, "f32")]
            m = _synthetic_meta(Path(td), mem, "out", refs, 3)
            self.assertEqual(m, {"buffers": [0, 2], "output": 1, "scalars": {}})

    def test_name_binding_packed_bool_mask_after_output(self):
        with tempfile.TemporaryDirectory() as td:
            refs = [RT("x", "input", 16), RT("mask", "input", 10, "bool")]
            mem = [("input", 16, "f32"), ("output", 16, "f32"), ("mask", 3, "i32")]
            m = _synthetic_meta(Path(td), mem, "output", refs, 16)
            self.assertEqual(m["buffers"], [0, 2])
            self.assertEqual(m["output"], 1)
            bad = [("input", 16, "f32"), ("output", 16, "f32"), ("mask", 10, "i32")]
            with self.assertRaisesRegex(arm_kcert.InvalidTask, "no reference tensor of that extent"):
                _synthetic_meta(Path(td), bad, "output", refs, 16)

    def test_name_binding_l3_storage_ids(self):
        with tempfile.TemporaryDirectory() as td:
            refs = [
                RT("x", "input", 20), RT("a.weight", "param", 6), RT("a.bias", "param", 3),
                RT("b.weight", "param", 3), RT("bn.num_batches_tracked", "buffer", 1, "int64"),
            ]
            mem = [
                ("s4", 20, "f32"), ("s3", 1, "i64"), ("s2", 3, "f32"),
                ("s0", 6, "f32"), ("s1", 3, "f32"), ("s9", 5, "f32"),
            ]
            m = _synthetic_meta(Path(td), mem, "s9", refs, 5)
            self.assertEqual(m["buffers"], [0, 3, 4, 2, 1])
            self.assertEqual(m["output"], 5)

    def test_name_binding_unique_extent_fallback_and_ambiguity(self):
        with tempfile.TemporaryDirectory() as td:
            refs = [RT("x", "input", 8), RT("p", "param", 5)]
            m = _synthetic_meta(Path(td), [("input", 8, "f32"), ("t1", 5, "f32"), ("out", 8, "f32")], "out", refs, 8)
            self.assertEqual(m["buffers"], [0, 1])
            refs2 = [RT("x", "input", 8), RT("p", "param", 5), RT("q", "param", 5)]
            with self.assertRaisesRegex(arm_kcert.InvalidTask, "ambiguous"):
                _synthetic_meta(
                    Path(td),
                    [("input", 8, "f32"), ("t1", 5, "f32"), ("t2", 5, "f32"), ("out", 8, "f32")],
                    "out",
                    refs2,
                    8,
                )

    def test_name_binding_missing_reference_tensor_and_workspace_inputs(self):
        with tempfile.TemporaryDirectory() as td:
            refs = [RT("x", "input", 8), RT("conv.weight", "param", 6), RT("conv.bias", "param", 4)]
            mem = [("x", 8, "f32"), ("w", 6, "f32"), ("nhwc", 8, "f32"), ("out", 8, "f32")]
            with self.assertRaisesRegex(arm_kcert.InvalidTask, r"conv\.bias\[4\]"):
                _synthetic_meta(Path(td), mem, "out", refs, 8)

    def test_ignored_reference_tensors_are_explicit_only(self):
        with tempfile.TemporaryDirectory() as td:
            tmp_path = Path(td)
            refs = [RT("x", "input", 8), RT("conv.weight", "param", 6), RT("conv.bias", "param", 4)]
            mem = [("x", 8, "f32"), ("w", 6, "f32"), ("out", 8, "f32")]
            with self.assertRaises(arm_kcert.InvalidTask):
                _synthetic_meta(tmp_path, mem, "out", refs, 8)
            mlir, con = _synthetic(tmp_path, mem, "out")
            ign = [{"name": "conv.bias", "reason": "never used"}]
            m = arm_kcert.derive_launch_meta(mlir, con, refs, 8, ignored=ign)
            self.assertEqual(m["buffers"], [0, 1, None])
            self.assertEqual(m["output"], 2)
            with self.assertRaisesRegex(arm_kcert.InvalidTask, "does not name exactly one"):
                arm_kcert.derive_launch_meta(mlir, con, refs, 8, ignored=[{"name": "nope", "reason": "r"}])
            with self.assertRaisesRegex(arm_kcert.InvalidTask, "no reason"):
                arm_kcert.derive_launch_meta(mlir, con, refs, 8, ignored=[{"name": "conv.bias"}])

    def test_binding_overrides_beat_ties_with_ignored_tensor(self):
        with tempfile.TemporaryDirectory() as td:
            tmp_path = Path(td)
            refs = [RT("x", "input", 8), RT("bias", "param", 4), RT("conv_transpose.bias", "param", 4)]
            mem = [("x", 8, "f32"), ("b0", 4, "f32"), ("out", 8, "f32")]
            mlir, con = _synthetic(tmp_path, mem, "out")
            ign = [{"name": "bias", "reason": "never used"}]
            m = arm_kcert.derive_launch_meta(mlir, con, refs, 8, ignored=ign, overrides={"b0": "conv_transpose.bias"})
            self.assertEqual(m["buffers"], [0, None, 1])
            with self.assertRaisesRegex(arm_kcert.InvalidTask, "no such reference tensor"):
                arm_kcert.derive_launch_meta(mlir, con, refs, 8, ignored=ign, overrides={"b0": "missing"})


if __name__ == "__main__":
    unittest.main()
