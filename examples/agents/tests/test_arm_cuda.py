"""arm_cuda loop test with a scripted LLM and local stub harness/profiler (no GPU, no network)."""
from __future__ import annotations

import json
import tempfile
import unittest
from dataclasses import dataclass, field
from pathlib import Path

from examples.agents import arm_cuda
from examples.agents.bedrock_client import BedrockClient
from examples.agents.ledger import Ledger
from examples.agents.prompts_cuda.regime import regime_instruction

PRICES = {
    "m": {
        "input_per_mtok": 1000.0,
        "output_per_mtok": 1000.0,
        "cache_read_per_mtok": 0,
        "cache_write_per_mtok": 0,
    }
}
REF = "import torch\nclass Model(torch.nn.Module):\n    def forward(self, x):\n        return x*2\n"


@dataclass
class StubTask:
    task_id: str
    model_py: str


@dataclass
class StubCandidate:
    kind: str
    path: str
    meta: dict = field(default_factory=dict)


@dataclass
class StubResult:
    compiled: bool
    correct: bool
    speedup_eager: float | None = None
    error: str | None = None
    log: str = ""


class ScriptedBedrock:
    def __init__(self):
        self.calls = []

    def converse(self, **kw):
        self.calls.append(kw)
        sysmsg = kw["system"][0]["text"]
        if "correctness auditor" in sysmsg:
            text = '```json\n{"critical_issue": "a", "why_it_matters": "b", "minimal_fix_hint": "c"}\n```'
        elif "performance engineer" in sysmsg:
            text = '```json\n{"bottleneck": "x", "optimisation method": "y", "modification plan": "z"}\n```'
        else:
            n = sum(1 for c in self.calls if "CUDA-kernel optimisation specialist" in c["system"][0]["text"])
            text = f"```python\n# kernel version {n}\nclass ModelNew: pass\n```"
        return {
            "output": {"message": {"content": [{"text": text}]}},
            "usage": {"inputTokens": 10, "outputTokens": 10},
            "stopReason": "end_turn",
        }


def _make(tmp_path: Path, budget: float = 10.0):
    ref = tmp_path / "ref.py"
    ref.write_text(REF, encoding="utf-8")
    task = StubTask("L1_99", str(ref))
    led = Ledger(tmp_path / "out" / "usage.jsonl", task_id="L1_99", price_table=PRICES, budget_usd=budget)
    fake = ScriptedBedrock()
    client = BedrockClient("m", ledger=led, client=fake)
    return task, client, fake, led


class TestArmCuda(unittest.TestCase):
    def test_seed_fail_repair_then_optimize(self):
        with tempfile.TemporaryDirectory() as td:
            tmp_path = Path(td)
            task, client, fake, led = _make(tmp_path)
            results = iter([
                StubResult(False, False, error="nvcc error: boom"),
                StubResult(True, True, 1.5),
                StubResult(True, True, 2.0),
                StubResult(True, True, 1.0),
                StubResult(True, True, 2.0),
            ])
            evals = []

            def evaluate(t, cand, regime, **kw):
                evals.append((cand.path, regime, kw))
                return next(results)

            profiled = []

            def profile(t, cand, regime, backend):
                profiled.append((cand.path, backend))
                return "PROFILE-TEXT"

            s = arm_cuda.run_task(
                task, regime="fp32", client=client, out_dir=tmp_path / "out", rounds=4,
                evaluate_fn=evaluate, candidate_cls=StubCandidate, profile_fn=profile,
            )
            kinds = [r["call_subtype"] for r in led.rows()]
            self.assertEqual(
                kinds,
                ["seed", "problem_identify", "repair", "judge_optimization", "optimization",
                 "judge_optimization", "optimization"],
            )
            self.assertEqual(
                [r["call_type"] for r in led.rows()],
                ["coder", "judge", "coder", "judge", "coder", "judge", "coder"],
            )
            self.assertEqual([h["phase"] for h in s["history"]], ["seed", "repair", "opt", "opt"])
            self.assertEqual(s["best_round"], 2)
            self.assertEqual(s["best_score"], 2.0)
            self.assertEqual(s["stopped_reason"], "completed")
            self.assertTrue(evals[-1][2].get("hidden"))
            self.assertTrue(all(r == "fp32" for _, r, _ in evals))
            for c in fake.calls:
                sysmsg = c["system"][0]["text"]
                has = regime_instruction("fp32") in sysmsg
                self.assertEqual(has, "correctness auditor" not in sysmsg)
            self.assertEqual(profiled[0][1], "none")
            self.assertIn("round001", profiled[0][0])
            self.assertTrue(any("PROFILE-TEXT" in c["messages"][0]["content"][0]["text"] for c in fake.calls))
            self.assertTrue(any("nvcc error: boom" in c["messages"][0]["content"][0]["text"] for c in fake.calls))

            out = tmp_path / "out"
            self.assertEqual(len(list((out / "code").glob("*.py"))), 4)
            self.assertEqual(len(list((out / "evaluation").glob("round*_eval.json"))), 4)
            self.assertEqual(len(list((out / "transcripts").glob("*.json"))), 7)
            self.assertEqual(len(list((out / "profiling").glob("*.txt"))), 2)
            self.assertTrue((out / "best_kernel.py").exists())
            self.assertGreater(json.loads((out / "summary.json").read_text())["cost"]["usd"], 0)

    def test_budget_circuit_breaker_stops_cleanly(self):
        with tempfile.TemporaryDirectory() as td:
            tmp_path = Path(td)
            task, client, fake, led = _make(tmp_path, budget=0.05)
            s = arm_cuda.run_task(
                task, regime="tf32", client=client, out_dir=tmp_path / "out", rounds=10, final_hidden=False,
                evaluate_fn=lambda t, c, r, **kw: StubResult(True, True, 1.0),
                candidate_cls=StubCandidate, profile_fn=lambda *a: "",
            )
            self.assertTrue(s["stopped_reason"].startswith("budget"))
            self.assertLess(s["rounds_run"], 10)
            self.assertTrue((tmp_path / "out" / "summary.json").exists())
            self.assertGreaterEqual(led.task_usd("L1_99"), 0.05)
            self.assertEqual(len(fake.calls), len(led.rows()))
            self.assertIn(regime_instruction("tf32"), fake.calls[0]["system"][0]["text"])

    def test_missing_code_block_is_a_failed_candidate(self):
        with tempfile.TemporaryDirectory() as td:
            tmp_path = Path(td)
            task, client, fake, _ = _make(tmp_path)
            orig = fake.converse

            def no_fence(**kw):
                r = orig(**kw)
                if len(fake.calls) == 1:
                    r["output"]["message"]["content"][0]["text"] = "sorry, no code"
                return r

            fake.converse = no_fence
            s = arm_cuda.run_task(
                task, regime="fp32", client=client, out_dir=tmp_path / "out", rounds=2,
                final_hidden=False,
                evaluate_fn=lambda t, c, r, **kw: StubResult(True, True, 1.2),
                candidate_cls=StubCandidate, profile_fn=lambda *a: "",
            )
            self.assertFalse(s["history"][0]["runnable"])
            self.assertIn("No ``` code block", s["history"][0]["error"])
            self.assertEqual(s["history"][1]["phase"], "repair")
            self.assertEqual(s["best_score"], 1.2)

    def test_harness_exception_does_not_kill_loop(self):
        with tempfile.TemporaryDirectory() as td:
            tmp_path = Path(td)
            task, client, _, _ = _make(tmp_path)

            def boom(*a, **k):
                raise RuntimeError("harness down")

            s = arm_cuda.run_task(
                task, regime="fp32", client=client, out_dir=tmp_path / "out", rounds=2,
                final_hidden=False, evaluate_fn=boom, candidate_cls=StubCandidate,
                profile_fn=lambda *a: "",
            )
            self.assertEqual(s["rounds_run"], 2)
            self.assertFalse(s["best_runnable"])


if __name__ == "__main__":
    unittest.main()
