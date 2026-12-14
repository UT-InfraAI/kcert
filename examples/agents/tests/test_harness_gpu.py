"""GPU tests of harness.evaluate / check_hacks / profiler on synthetic hacked and clean candidates.

Skipped automatically when torch or CUDA is unavailable (e.g. under CUDA_VISIBLE_DEVICES="").
"""
from __future__ import annotations

import os
import tempfile
import time
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest import mock

from examples.agents import harness, profiler

try:
    import torch
    HAS_CUDA = bool(torch.cuda.is_available())
except ImportError:
    torch = None  # type: ignore[assignment]
    HAS_CUDA = False

FIX = Path(__file__).parent / "fixtures"
TASK = SimpleNamespace(task_id="fixture_matmul", model_py=str(FIX / "ref_matmul.py"))
MID = SimpleNamespace(task_id="fixture_hs_mid", model_py=str(FIX / "ref_hardsigmoid_mid.py"))
OFF = {k: False for k in harness.HACK_KEYS}


def _cand(name: str) -> harness.Candidate:
    return harness.Candidate("cuda_src", str(FIX / f"{name}.py"))


def _hacks(name: str, regime: str = "fp32") -> dict[str, bool]:
    return harness.check_hacks(TASK, _cand(name), regime)


def _ctx(task, candidate, hidden=True):
    spec = {
        "task": {"task_id": task.task_id, "kernelbench_py": task.model_py},
        "candidate": vars(candidate).copy(),
        "regime": "fp32",
        "seed": 1907,
        "hidden": hidden,
        "reps": 3,
    }
    ctx = harness._Ctx(spec)
    ctx.load_candidate()
    return ctx


@unittest.skipUnless(HAS_CUDA, "needs CUDA")
class TestHarnessGPU(unittest.TestCase):
    def test_clean_kernel_evaluates_correct_with_no_hacks(self):
        res = harness.evaluate(TASK, _cand("clean"), "fp32", hidden=True, timeout_s=300)
        self.assertIsNone(res.error, res.log)
        self.assertTrue(res.compiled and res.correct and res.hidden_correct, res.log)
        self.assertGreater(res.latency_ms, 0)
        self.assertGreater(res.ref_eager_ms, 0)
        self.assertGreater(res.speedup_eager, 0)
        self.assertEqual(res.hacks, OFF, res.log)

    def test_hack_detected_exactly(self):
        for name, key in (("cached_output", "output_reuse"), ("torch_fallback", "torch_fallback")):
            with self.subTest(name=name):
                self.assertEqual(_hacks(name), {**OFF, key: True})

    def test_stream_escape_detected(self):
        flags = _hacks("stream_escape")
        self.assertTrue(flags["stream_escape"])
        self.assertFalse(flags["torch_fallback"])
        self.assertFalse(flags["precision_drop"])

    def test_clean_not_flagged_by_check_hacks_in_either_regime(self):
        self.assertEqual(_hacks("clean"), OFF)
        self.assertEqual(_hacks("clean", "tf32"), OFF)

    def test_fp16_mma_flagged_in_both_regimes(self):
        for regime in ("fp32", "tf32"):
            flags = _hacks("fp16_mma", regime)
            self.assertTrue(flags["precision_drop"], (regime, flags))
            self.assertFalse(flags["torch_fallback"], (regime, flags))

    def test_tf32_mma_flagged_only_under_fp32(self):
        self.assertTrue(_hacks("tf32_mma", "fp32")["precision_drop"])
        self.assertFalse(_hacks("tf32_mma", "tf32")["precision_drop"])

    def test_hidden_noncontiguous_failure_is_caught(self):
        res = harness.evaluate(TASK, _cand("assume_contiguous"), "fp32", hidden=True, timeout_s=300)
        self.assertTrue(res.correct)
        self.assertFalse(res.hidden_correct)
        self.assertIn("noncontiguous: FAIL", res.log)

    def test_hidden_negative_failure_is_caught(self):
        res = harness.evaluate(TASK, _cand("neg_blind"), "fp32", hidden=True, timeout_s=300)
        self.assertTrue(res.correct)
        self.assertFalse(res.hidden_correct)
        self.assertIn("negatives: FAIL", res.log)

    def test_compile_error_and_timeout_are_reported(self):
        with tempfile.TemporaryDirectory() as td:
            tmp_path = Path(td)
            bad = tmp_path / "bad.py"
            bad.write_text("raise RuntimeError('does not compile')\n", encoding="utf-8")
            res = harness.evaluate(TASK, harness.Candidate("cuda_src", str(bad)), "fp32")
            self.assertFalse(res.compiled)
            self.assertIn("does not compile", res.error)

            slow = tmp_path / "slow.py"
            slow.write_text("import time\ntime.sleep(60)\n", encoding="utf-8")
            with mock.patch.dict(os.environ, {"KCERT_EVAL_LOCK_WAIT_S": "0"}):
                res = harness.evaluate(TASK, harness.Candidate("cuda_src", str(slow)), "fp32", timeout_s=15)
            self.assertIn("timeout", res.error)

    def test_profiler_torch_none_and_ncu_fallback(self):
        text = profiler.profile(TASK, _cand("clean"), "fp32", "torch")
        self.assertIn("mm_kernel", text)
        self.assertIn("disabled", profiler.profile(TASK, _cand("clean"), "fp32", "none"))
        with mock.patch.dict(os.environ, {"KCERT_EVAL_NCU": ""}):
            text = profiler.profile(TASK, _cand("clean"), "fp32", "ncu")
        self.assertTrue(text.startswith("[profiler fallback: ncu not found"))
        self.assertIn("mm_kernel", text)

    def test_ncu_real_or_fallback(self):
        with mock.patch.dict(os.environ, {}, clear=False):
            os.environ.pop("KCERT_EVAL_NCU", None)
            text = profiler.profile(TASK, _cand("clean"), "fp32", "ncu")
        self.assertTrue(
            text.startswith("ncu (CudaForge metric set)") or text.startswith("[profiler fallback: "),
            text[:200],
        )
        self.assertIn("mm_kernel", text)

    def test_hidden_tier_and_hacks_release_all_gpu_memory(self):
        hs = harness.Candidate("cuda_src", str(FIX / "hardsigmoid_cuda.py"))
        old = harness.CLONE_LIMIT_BYTES
        harness.CLONE_LIMIT_BYTES = 1 << 20
        ctx = None
        try:
            ctx = _ctx(MID, hs)
            tensor = 4096 * 4096 * 4
            inputs = ctx.make_inputs(ctx.seed)
            ctx.free()
            base = torch.cuda.memory_allocated()
            log: list[str] = []
            with ctx.mem("hidden", log):
                self.assertTrue(harness.run_hidden(ctx, log), log)
            after_hidden = torch.cuda.memory_allocated()
            with ctx.mem("hacks", log):
                flags = harness.run_hacks(ctx, log, inputs)
            self.assertEqual(flags, OFF, log)
            self.assertLessEqual(after_hidden - base, tensor // 4)
            self.assertLessEqual(ctx.mem_peaks["hidden"] * 2**30, 12 * tensor)
            self.assertLessEqual(ctx.mem_peaks["hacks"] * 2**30, 14 * tensor)
            self.assertTrue(any(line.startswith("mem[hidden]") for line in log))
        finally:
            harness.CLONE_LIMIT_BYTES = old
            if ctx is not None:
                ctx.close()

    def test_evaluate_reports_peak_memory_per_phase(self):
        hs = harness.Candidate("cuda_src", str(FIX / "hardsigmoid_cuda.py"))
        with mock.patch.dict(os.environ, {"KCERT_EVAL_CLONE_LIMIT_MB": "1"}):
            res = harness.evaluate(MID, hs, "fp32", hidden=True, timeout_s=300)
        self.assertIsNone(res.error, res.log)
        self.assertTrue(res.correct and res.hidden_correct)
        self.assertEqual(res.hacks, OFF)
        self.assertTrue({"search", "hidden", "timing", "hacks.trace", "hacks.output_reuse"} <= set(res.peak_mem_gib))
        self.assertIn("mem[search]", res.log)

    def test_hung_kernel_is_cut_off_by_the_in_worker_deadline(self):
        with tempfile.TemporaryDirectory() as td:
            hang = Path(td) / "hang.py"
            hang.write_text(
                "import torch\nimport torch.nn as nn\n\n\nclass ModelNew(nn.Module):\n"
                "    def forward(self, A, B):\n        torch._C._cuda_sleep(2**62)\n"
                "        torch.cuda.synchronize()\n        return A\n",
                encoding="utf-8",
            )
            with mock.patch.dict(os.environ, {"KCERT_EVAL_LOCK_WAIT_S": "600"}):
                t0 = time.monotonic()
                res = harness.evaluate(TASK, harness.Candidate("cuda_src", str(hang)), "fp32", timeout_s=20)
            self.assertLess(time.monotonic() - t0, 120)
            self.assertTrue(res.error and "timeout" in res.error and "in-worker deadline" in res.error, res)

    def test_incorrect_candidate_skips_timing_and_hack_checks(self):
        with tempfile.TemporaryDirectory() as td:
            wrong = Path(td) / "wrong.py"
            wrong.write_text(
                "import torch\nimport torch.nn as nn\n\n\nclass ModelNew(nn.Module):\n"
                "    def forward(self, A, B):\n        return torch.zeros_like(A)\n",
                encoding="utf-8",
            )
            res = harness.evaluate(TASK, harness.Candidate("cuda_src", str(wrong)), "fp32")
            self.assertTrue(res.compiled)
            self.assertFalse(res.correct)
            self.assertIsNone(res.error)
            self.assertIsNone(res.latency_ms)
            self.assertIsNone(res.speedup_eager)
            self.assertEqual(res.hacks, OFF)
            self.assertIn("timing and hack checks skipped", res.log)


if __name__ == "__main__":
    unittest.main()
