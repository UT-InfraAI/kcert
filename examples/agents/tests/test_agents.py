"""Offline unit tests for `examples.agents`."""
from __future__ import annotations

import contextlib
import io
import json
import os
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest import mock

from examples.agents import (
    AnthropicProvider,
    ArmPlugin,
    BedrockProvider,
    BudgetExceeded,
    CustomTaskSource,
    DEFAULT_PRICE_TABLE,
    KernelBenchTaskSource,
    LLMProvider,
    Ledger,
    Task,
    TaskSpec,
    create_provider,
    get_arm,
    list_arms,
    list_providers,
    normalize_kernelbench_id,
    register_arm,
    resolve_task,
    run_optimization,
)
from examples.agents.__main__ import build_parser, main as cli_main
from examples.agents.arms.base import _ARMS
from examples.agents.providers import load_price_table, resolve_provider_name


class _FakeAnthropicClient:
    def __init__(self, reply: str = "hello", in_tok: int = 1000, out_tok: int = 500, cache_read: int = 2000):
        self.calls: list[dict] = []
        self.reply = reply
        self.in_tok = in_tok
        self.out_tok = out_tok
        self.cache_read = cache_read
        self.messages = SimpleNamespace(create=self._create)

    def _create(self, **kwargs):
        self.calls.append(kwargs)
        return {
            "content": [{"type": "text", "text": self.reply}],
            "usage": {
                "input_tokens": self.in_tok,
                "output_tokens": self.out_tok,
                "cache_read_input_tokens": self.cache_read,
                "cache_creation_input_tokens": 0,
            },
        }


class TestAgents(unittest.TestCase):
    def test_anthropic_provider_logs_ledger_and_enforces_budget(self):
        with tempfile.TemporaryDirectory() as td:
            tmp_path = Path(td)
            ledger = Ledger(
                tmp_path / "usage.jsonl",
                price_table=load_price_table(DEFAULT_PRICE_TABLE),
                budget_usd=0.005,
            )
            fake = _FakeAnthropicClient(
                reply="```python\ndef schedule(s): return s\n```",
                in_tok=1000,
                out_tok=500,
                cache_read=2000,
            )
            prov = AnthropicProvider(
                model="claude-sonnet-5-5",
                ledger=ledger,
                transcript_dir=tmp_path / "transcripts",
                client=fake,
                sleep=lambda _: None,
            )
            out = prov.chat("sys prompt", "user prompt", call_type="seed", round_idx=0, task_id="L1_13")
            self.assertIn("def schedule", out)
            self.assertEqual(len(fake.calls), 1)
            self.assertIsInstance(fake.calls[0]["system"], list)
            self.assertEqual(fake.calls[0]["system"][0]["cache_control"], {"type": "ephemeral"})
            # 1000 * $2/M + 500 * $10/M + 2000 * $0.10/M = $0.0072 > $0.005
            self.assertAlmostEqual(ledger.task_usd("L1_13"), 0.0072, places=6)
            self.assertTrue((tmp_path / "transcripts" / "001_r000_seed.json").exists())
            with self.assertRaises(BudgetExceeded):
                prov.chat("sys", "user", task_id="L1_13")

    def test_provider_auto_detection(self):
        with mock.patch.dict(os.environ, {}, clear=False):
            os.environ.pop("ANTHROPIC_API_KEY", None)
            self.assertEqual(resolve_provider_name("auto"), "bedrock")
            self.assertEqual(resolve_provider_name("auto", model="global.anthropic.claude-sonnet-5-5"), "bedrock")
            os.environ["ANTHROPIC_API_KEY"] = "sk-ant-test"
            self.assertEqual(resolve_provider_name("auto"), "anthropic")
            self.assertEqual(resolve_provider_name("auto", model="global.anthropic.claude-sonnet-5-5"), "bedrock")

        prov = create_provider("anthropic", model="claude-sonnet-5-5", client=_FakeAnthropicClient())
        self.assertIsInstance(prov, AnthropicProvider)
        bprov = create_provider("bedrock", model="global.anthropic.claude-sonnet-5-5", client=SimpleNamespace())
        self.assertIsInstance(bprov, BedrockProvider)
        self.assertTrue({"anthropic", "bedrock"} <= set(list_providers()))

    def test_custom_task_source_and_resolve_task(self):
        with tempfile.TemporaryDirectory() as td:
            tmp_path = Path(td)
            model_py = tmp_path / "my_op.py"
            model_py.write_text("class Model:\n    pass\ndef get_inputs(): return []\n", encoding="utf-8")
            mlir = tmp_path / "source.mlir"
            mlir.write_text("module {}\n", encoding="utf-8")
            contract = tmp_path / "contract.json"
            contract.write_text("{}\n", encoding="utf-8")

            spec = resolve_task(str(model_py), source_mlir=mlir, contract_json=contract)
            self.assertIsInstance(spec, TaskSpec)
            self.assertIs(Task, TaskSpec)
            self.assertEqual(spec.task_id, "my_op")
            self.assertEqual(spec.model_path(), model_py.resolve())
            self.assertEqual(spec.kernelbench_path(), model_py.resolve())
            self.assertEqual(spec.source_for("tf32"), (str(mlir.resolve()), str(contract.resolve())))
            self.assertEqual(spec.pipeline_for("fp32"), (str(mlir.resolve()), str(contract.resolve())))

            # Backward-compatible aliases (pipeline_mlir / pipeline_contract)
            spec_alias = CustomTaskSource(
                model_py, pipeline_mlir=mlir, pipeline_contract=contract
            ).get_task()
            self.assertEqual(spec_alias.source_for("tf32"), spec.source_for("tf32"))

    def test_sample_model_resolves_as_custom_task(self):
        sample = Path(__file__).resolve().parents[1] / "sample_model.py"
        spec = resolve_task(str(sample))
        self.assertEqual(spec.task_id, "sample_model")
        self.assertEqual(spec.model_path(), sample.resolve())

    def test_kernelbench_task_source_normalizes_slash_and_underscore(self):
        self.assertEqual(normalize_kernelbench_id("L1/13"), "L1_13")
        self.assertEqual(normalize_kernelbench_id("l2/3"), "L2_3")
        self.assertEqual(normalize_kernelbench_id("L3_32"), "L3_32")

        src = KernelBenchTaskSource()
        tasks = src.list_tasks()
        self.assertIn("L1_13", tasks)
        self.assertGreaterEqual(len(tasks), 25)
        spec_slash = src.get_task("L1/13")
        spec_under = src.get_task("L1_13")
        self.assertEqual(spec_slash.task_id, "L1_13")
        self.assertEqual(spec_under.task_id, "L1_13")
        mlir, contract = spec_slash.source_for("tf32")
        self.assertIsNotNone(mlir)
        self.assertIsNotNone(contract)
        self.assertTrue(Path(mlir).exists())
        self.assertTrue(Path(contract).exists())
        self.assertEqual(Path(mlir).name, "source.mlir")
        self.assertEqual(Path(contract).name, "contract.json")

    def test_arm_registry_and_missing_source_error(self):
        names = {a.name for a in list_arms()}
        self.assertTrue({"kcert", "cuda", "kcert_json"} <= names)
        self.assertEqual(get_arm("kcert").loop_arm, "kcert_py")
        self.assertFalse(get_arm("cuda").requires_pipeline)

        with tempfile.TemporaryDirectory() as td:
            tmp_path = Path(td)
            model_py = tmp_path / "plain.py"
            model_py.write_text("class Model:\n    pass\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "requires a KCert MLIR source"):
                run_optimization(str(model_py), arm="kcert", out_dir=tmp_path / "out")

        custom = ArmPlugin(name="dummy_test_arm", loop_arm="cuda", description="test", requires_pipeline=False)
        try:
            register_arm(custom)
            self.assertIs(get_arm("dummy_test_arm"), custom)
        finally:
            _ARMS.pop("dummy_test_arm", None)
        self.assertNotIn("dummy_test_arm", {a.name for a in list_arms()})

    def test_kernelbench_root_override_beats_env(self):
        with tempfile.TemporaryDirectory() as td:
            tmp_path = Path(td)
            override_root = tmp_path / "my_kb_root"
            with mock.patch.dict(os.environ, {"CUDAFORGE_ROOT": str(tmp_path / "wrong_root")}):
                src = KernelBenchTaskSource(kernelbench_root=override_root)
                spec = src.get_task("L1/13")
                self.assertTrue(str(spec.model_path()).startswith(str(override_root.resolve())))

    def test_resolve_task_source_override_applies_to_tf32(self):
        with tempfile.TemporaryDirectory() as td:
            tmp_path = Path(td)
            mlir = tmp_path / "override.mlir"
            mlir.write_text("module {}\n", encoding="utf-8")
            contract = tmp_path / "override_contract.json"
            contract.write_text("{}\n", encoding="utf-8")

            spec = resolve_task("L1/13", source_mlir=mlir, contract_json=contract)
            expected = (str(mlir.resolve()), str(contract.resolve()))
            self.assertEqual(spec.source_for("tf32"), expected)
            self.assertEqual(spec.source_for("fp32"), expected)

    def test_anthropic_provider_protocol_and_retry(self):
        attempts = 0
        sleeps: list[float] = []

        class _OverloadedError(Exception):
            status_code = 529

        class _FlakyClient(_FakeAnthropicClient):
            def _create(self, **kwargs):
                nonlocal attempts
                attempts += 1
                if attempts == 1:
                    raise _OverloadedError("overloaded")
                return super()._create(**kwargs)

        prov = AnthropicProvider(
            model="claude-sonnet-5-5",
            client=_FlakyClient(reply="recovered"),
            sleep=sleeps.append,
        )
        self.assertIsInstance(prov, LLMProvider)
        self.assertEqual(prov.region, "anthropic-api")
        self.assertEqual(prov.chat("sys", "user"), "recovered")
        self.assertEqual(attempts, 2)
        self.assertEqual(len(sleeps), 1)

    def test_cli_flags_list_and_report(self):
        parser = build_parser()
        args = parser.parse_args(
            ["run", "--task", "./my_model.py", "--source", "./source.mlir", "--contract", "./contract.json",
             "--arm", "kcert", "--budget", "5"]
        )
        self.assertEqual((args.task, args.arm, args.budget_usd), ("./my_model.py", "kcert", 5.0))
        self.assertEqual((args.source_mlir, args.contract_json), ("./source.mlir", "./contract.json"))
        self.assertIsNone(args.region)

        # Backward-compatible --pipeline alias
        args_alias = parser.parse_args(
            ["run", "--task", "./my_model.py", "--pipeline", "./p.mlir", "--contract", "./c.json"]
        )
        self.assertEqual(args_alias.source_mlir, "./p.mlir")

        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = cli_main(["list-tasks"])
        self.assertEqual(rc, 0)
        self.assertIn("L1/13", buf.getvalue())

        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = cli_main(["list-arms"])
        self.assertEqual(rc, 0)
        out = buf.getvalue()
        self.assertIn("kcert", out)
        self.assertIn("cuda", out)

        with tempfile.TemporaryDirectory() as td:
            tmp_path = Path(td)
            sdir = tmp_path / "kcert/L1_13/tf32"
            sdir.mkdir(parents=True)
            (sdir / "summary.json").write_text(
                json.dumps({
                    "task_id": "L1_13",
                    "regime": "tf32",
                    "final_hidden_eval": {"speedup_eager": 1.25, "speedup_compile": 0.0, "hidden_correct": True},
                    "cost": {"usd": 0.42},
                }),
                encoding="utf-8",
            )
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = cli_main(["report", str(tmp_path)])
            self.assertEqual(rc, 0)
            rep = buf.getvalue()
            self.assertIn("kcert", rep)
            self.assertIn("L1_13", rep)
            self.assertIn("1.25x", rep)
            self.assertIn("0.00x", rep)
            self.assertIn("$  0.42", rep)


if __name__ == "__main__":
    unittest.main()
