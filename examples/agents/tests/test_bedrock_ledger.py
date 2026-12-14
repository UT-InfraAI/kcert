"""Unit tests for ledger.py and bedrock_client.py (no network, no boto3)."""
from __future__ import annotations

import tempfile
import unittest
import warnings
from pathlib import Path

from examples.agents.bedrock_client import BedrockClient, BudgetExceeded, extract_text, is_retryable
from examples.agents.ledger import Ledger, compute_usd, lookup_prices

PRICES = {
    "m1": {
        "input_per_mtok": 3.0,
        "output_per_mtok": 15.0,
        "cache_read_per_mtok": 0.3,
        "cache_write_per_mtok": 3.75,
    },
    "partial": {
        "input_per_mtok": 1.0,
        "output_per_mtok": 2.0,
        "cache_read_per_mtok": None,
        "cache_write_per_mtok": None,
    },
}


class ClientError(Exception):
    def __init__(self, code, status, message=None):
        super().__init__(message or code)
        self.response = {
            "Error": {"Code": code, "Message": message or code},
            "ResponseMetadata": {"HTTPStatusCode": status},
        }


def ok_response(text="hi", i=100, o=50, cr=0, cw=0, stop="end_turn"):
    return {
        "output": {
            "message": {"role": "assistant", "content": [{"reasoningContent": {}}, {"text": text}]}
        },
        "usage": {
            "inputTokens": i,
            "outputTokens": o,
            "cacheReadInputTokens": cr,
            "cacheWriteInputTokens": cw,
            "totalTokens": i + o,
        },
        "metrics": {"latencyMs": 123},
        "stopReason": stop,
    }


class FakeBedrock:
    def __init__(self, script):
        self.script, self.calls = list(script), []

    def converse(self, **kw):
        self.calls.append(kw)
        item = self.script.pop(0)
        if isinstance(item, Exception):
            raise item
        return item


class TestBedrockLedger(unittest.TestCase):
    def test_compute_usd_and_lookup(self):
        self.assertAlmostEqual(
            compute_usd(PRICES["m1"], 1_000_000, 1_000_000, 1_000_000, 1_000_000),
            3 + 15 + 0.3 + 3.75,
            places=6,
        )
        self.assertAlmostEqual(compute_usd(PRICES["partial"], 10, 10), 30e-6, places=10)
        self.assertIsNone(compute_usd(PRICES["partial"], 10, 10, cache_read_tokens=5))
        self.assertIsNone(compute_usd(None, 1, 1))
        self.assertIs(lookup_prices(PRICES, "us.m1"), PRICES["m1"])
        self.assertIsNone(lookup_prices(PRICES, "nope"))

    def test_unknown_model_unpriced_with_warning(self):
        with tempfile.TemporaryDirectory() as td:
            led = Ledger(Path(td) / "u.jsonl", task_id="T", price_table=PRICES)
            with self.assertWarnsRegex(UserWarning, "no complete price"):
                row = led.record(
                    model="mystery", call_type="seed", round_idx=0, input_tokens=5, output_tokens=5, latency_s=0.1
                )
            self.assertIsNone(row["usd"])
            self.assertEqual(row["call_type"], "coder")
            self.assertEqual(row["call_subtype"], "seed")
            with warnings.catch_warnings():
                warnings.simplefilter("error")  # warned only once per model
                led.record(
                    model="mystery",
                    call_type="judge_optimization",
                    round_idx=1,
                    input_tokens=1,
                    output_tokens=1,
                    latency_s=0.1,
                )
            self.assertEqual(led.rows()[1]["call_type"], "judge")
            self.assertEqual(led.summary()["unpriced_calls"], 2)

    def test_breaker_sums_per_task_and_survives_resume(self):
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "u.jsonl"
            led = Ledger(p, task_id="A", price_table=PRICES, budget_usd=0.01)
            led.record(model="m1", call_type="seed", round_idx=0, input_tokens=1000, output_tokens=200, latency_s=1)
            self.assertAlmostEqual(led.task_usd("A"), 0.006, places=6)
            self.assertFalse(led.over_budget())
            led.record(model="m1", call_type="seed", round_idx=1, input_tokens=1000, output_tokens=200, latency_s=1)
            self.assertTrue(led.over_budget())
            self.assertFalse(led.over_budget("B"))
            again = Ledger(p, task_id="A", price_table=PRICES, budget_usd=0.01)
            self.assertTrue(again.over_budget())

    def test_is_retryable(self):
        self.assertTrue(is_retryable(ClientError("ThrottlingException", 429)))
        self.assertTrue(is_retryable(ClientError("Whatever", 503)))
        self.assertFalse(is_retryable(ClientError("ValidationException", 400)))
        self.assertFalse(is_retryable(ValueError("x")))

    def test_chat_retries_then_logs_usage(self):
        with tempfile.TemporaryDirectory() as td:
            tmp_path = Path(td)
            fake = FakeBedrock([
                ClientError("ThrottlingException", 429),
                ClientError("X", 500),
                ok_response("answer", 100, 50, cr=7, cw=3),
            ])
            sleeps: list[float] = []
            led = Ledger(tmp_path / "u.jsonl", task_id="T", price_table=PRICES)
            c = BedrockClient(
                "m1", "us-west-2", ledger=led, client=fake, sleep=sleeps.append,
                transcript_dir=tmp_path / "tr", top_p=0.9,
            )
            self.assertEqual(c.chat("SYS", "PROMPT", call_type="judge_optimization", round_idx=3), "answer")
            self.assertEqual(len(fake.calls), 3)
            self.assertEqual(len(sleeps), 2)
            self.assertGreaterEqual(sleeps[1], sleeps[0] * 0.5)
            kw = fake.calls[-1]
            self.assertEqual(kw["modelId"], "m1")
            self.assertEqual(kw["system"], [{"text": "SYS"}])
            self.assertEqual(kw["inferenceConfig"]["topP"], 0.9)
            row = led.rows()[0]
            self.assertEqual(
                (row["input_tokens"], row["output_tokens"], row["cache_read_tokens"], row["cache_write_tokens"]),
                (100, 50, 7, 3),
            )
            self.assertEqual((row["call_type"], row["round_idx"], row["retries"]), ("judge", 3, 2))
            self.assertAlmostEqual(row["usd"], (100 * 3 + 50 * 15 + 7 * 0.3 + 3 * 3.75) / 1e6, places=10)
            self.assertGreaterEqual(row["latency_s"], 0)
            self.assertEqual(row["stop_reason"], "end_turn")
            self.assertEqual(len(list((tmp_path / "tr").glob("*.json"))), 1)

    def test_non_retryable_and_exhausted_retries_raise(self):
        c = BedrockClient("m1", client=FakeBedrock([ClientError("ValidationException", 400)]), sleep=lambda s: None)
        with self.assertRaises(ClientError):
            c.chat("", "p")
        c = BedrockClient(
            "m1", max_retries=2, sleep=lambda s: None,
            client=FakeBedrock([ClientError("ThrottlingException", 429)] * 3),
        )
        with self.assertRaises(ClientError):
            c.chat("", "p")

    def test_budget_exceeded_blocks_call(self):
        with tempfile.TemporaryDirectory() as td:
            led = Ledger(Path(td) / "u.jsonl", task_id="T", price_table=PRICES, budget_usd=0.001)
            fake = FakeBedrock([ok_response(i=1000, o=1000), ok_response()])
            c = BedrockClient("m1", ledger=led, client=fake)
            c.chat("", "p")
            with self.assertRaises(BudgetExceeded):
                c.chat("", "p")
            self.assertEqual(len(fake.calls), 1)

    def test_extract_text_skips_non_text(self):
        self.assertEqual(extract_text(ok_response("abc")), "abc")

    def test_deprecated_temperature_is_omitted_and_remembered(self):
        err = ClientError("ValidationException", 400, "`temperature` is deprecated for this model.")
        fake = FakeBedrock([err, ok_response("ok1"), ok_response("ok2")])
        c = BedrockClient("m1", client=fake, temperature=0.2, sleep=lambda s: None)
        self.assertEqual(c.chat("", "p1"), "ok1")
        self.assertEqual(c.chat("", "p2"), "ok2")
        self.assertIn("temperature", fake.calls[0]["inferenceConfig"])
        self.assertNotIn("temperature", fake.calls[1]["inferenceConfig"])
        self.assertNotIn("temperature", fake.calls[2]["inferenceConfig"])
        self.assertIsNone(c.temperature)


if __name__ == "__main__":
    unittest.main()
