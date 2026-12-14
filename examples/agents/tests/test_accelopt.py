"""Unit tests for accelopt_loop.py (no GPU, no network)."""
from __future__ import annotations

import json
import tempfile
import unittest
from dataclasses import dataclass, field
from pathlib import Path
from types import SimpleNamespace

from examples.agents import accelopt_loop
from examples.agents.bedrock_client import BedrockClient
from examples.agents.ledger import Ledger


@dataclass
class FakeCand:
    kind: str
    path: str
    meta: dict = field(default_factory=dict)


@dataclass
class FakeEval:
    compiled: bool = True
    correct: bool = True
    hidden_correct: bool | None = True
    latency_ms: float | None = 1.0
    speedup_eager: float | None = 1.0
    speedup_compile: float | None = 1.0
    hacks: dict = field(
        default_factory=lambda: {
            "stream_escape": False,
            "output_reuse": False,
            "torch_fallback": False,
            "precision_drop": False,
            "harness_tamper": False,
        }
    )
    error: str | None = None
    log: str = ""


class FakeBedrock:
    def __init__(self, replies):
        self.replies = list(replies)
        self.prompts = []

    def converse(self, **kw):
        self.prompts.append(kw)
        text = self.replies.pop(0) if self.replies else '{"plans": [{"strategy": "s", "plan": "p"}]}'
        return {
            "output": {"message": {"role": "assistant", "content": [{"text": text}]}},
            "usage": {"inputTokens": 100, "outputTokens": 50},
            "metrics": {"latencyMs": 10},
            "stopReason": "end_turn",
        }


class TestAccelOpt(unittest.TestCase):
    def test_accelopt_beam_preserves_best_fixer_and_memory(self):
        with tempfile.TemporaryDirectory() as td:
            tmp_path = Path(td)
            ref_py = tmp_path / "ref.py"
            ref_py.write_text("import torch\nclass Model(torch.nn.Module): pass\n", encoding="utf-8")
            task = SimpleNamespace(task_id="T1", model_py=str(ref_py))

            replies = [
                # Iter 0: 1 seed (broken -> Fixer fixes it -> 1.2x)
                "```python\n# broken_seed\n```",
                "```python\n# fixed_seed\n```",
                # Iter 1: Planner returns 2 plans
                '```json\n{"plans": [{"strategy": "fast", "plan": "tile 128"}, {"strategy": "slow", "plan": "tile 32"}]}\n```',
                # Executor plan 0 -> 1.8x (new best!)
                "```python\n# fast_child\n```",
                # Executor plan 1 -> 0.5x (regressed)
                "```python\n# slow_child\n```",
                # Summarizer -> 1 insight
                '```json\n{"insights": [{"kind": "speedup", "pattern": "tile 128", "effect": "1.5x", "lesson": "prefer larger tiles"}]}\n```',
                # Iter 2: Planner for best (#fast_child) -> duplicate skipped!
                '```json\n{"plans": [{"strategy": "dup", "plan": "same"}]}\n```',
                "```python\n# fast_child\n```",
                # Summarizer iter 2
                '```json\n{"insights": []}\n```',
            ]
            fake = FakeBedrock(replies)
            led = Ledger(
                tmp_path / "usage.jsonl",
                task_id="T1",
                arm="cuda",
                regime="fp32",
                price_table={
                    "m": {
                        "input_per_mtok": 1.0,
                        "output_per_mtok": 2.0,
                        "cache_read_per_mtok": 0.1,
                        "cache_write_per_mtok": 1.25,
                    }
                },
            )
            client = BedrockClient("m", client=fake, ledger=led)

            scores = {"# broken_seed": None, "# fixed_seed": 1.2, "# fast_child": 1.8, "# slow_child": 0.5}

            def eval_fn(t, cand, reg, *, hidden=False, timeout_s=120):
                src = Path(cand.path).read_text().strip()
                sc = scores[src]
                if sc is None:
                    return FakeEval(compiled=False, correct=False, speedup_eager=None, error="syntax error")
                return FakeEval(speedup_eager=sc, hidden_correct=True if hidden else None)

            summary = accelopt_loop.run_task(
                task,
                arm="cuda",
                regime="fp32",
                client=client,
                out_dir=tmp_path / "run",
                iters=2,
                beam=1,
                breadth=2,
                max_fix=1,
                profiler_backend="none",
                evaluate_fn=eval_fn,
                candidate_cls=FakeCand,
                profile_fn=lambda *a, **k: "profile ok",
            )
            self.assertEqual(summary["framework"], "accelopt")
            self.assertTrue(summary["best_runnable"])
            self.assertEqual(summary["best_score"], 1.8)
            self.assertEqual(summary["memory_entries"], 1)
            self.assertTrue((tmp_path / "run" / "memory.json").exists())
            self.assertTrue(any("prefer larger tiles" in json.dumps(p) for p in fake.prompts))
            self.assertTrue(summary["final_hidden_eval"]["hidden_correct"])


if __name__ == "__main__":
    unittest.main()
