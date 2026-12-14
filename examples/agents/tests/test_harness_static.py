"""CPU-only tests of the hack detectors' static parts and profiler plumbing (no GPU needed)."""
from __future__ import annotations

import os
import subprocess
import tempfile
import textwrap
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest import mock

from examples.agents import arm_kcert, hacks, harness, profiler

try:
    import torch
    HAS_TORCH = True
except ImportError:
    torch = None  # type: ignore[assignment]
    HAS_TORCH = False

NCU_CSV = textwrap.dedent('''\
    ==PROF== Connected to process 1
    "ID","Kernel Name","sm__cycles_active.avg","dram__bytes_read.sum"
    "","","cycle","byte"
    "0","naive_mm(float const*, float const*, float*, int)","1,234.5","4096"
''')


def _fake_kcert_runner(buffers):
    calls = {}

    class Pipe:
        plan = SimpleNamespace(public_params=[])

        def prepare(self, bufs, scalars, *, cuda_graph=False):
            calls["buffers"] = dict(bufs)
            calls["cuda_graph"] = cuda_graph
            return SimpleNamespace(launch=lambda: None)

    ref = torch.nn.Linear(1, 1)
    ctx = SimpleNamespace(
        ref=ref,
        cand=SimpleNamespace(meta={"buffers": buffers, "output": 9}, path="."),
        out_template=lambda inputs: ((2,), torch.float32, "cpu", 8),
    )
    runner = harness._KcertRunner(Pipe(), ctx)
    return runner, calls, ref


class TestHarnessStatic(unittest.TestCase):
    def test_ast_flags_torch_and_functional_fallbacks(self):
        src = textwrap.dedent("""
            import torch, torch.nn.functional as F
            class ModelNew(torch.nn.Module):
                def forward(self, a, b):
                    return F.relu(torch.matmul(a, b))
        """)
        reasons = hacks.scan_fallback_source(src)
        self.assertTrue(any("torch.matmul" in r for r in reasons))
        self.assertTrue(any("F.relu" in r for r in reasons))

    def test_ast_flags_matmul_operator_and_layers_and_cublas(self):
        self.assertTrue(hacks.scan_fallback_source("def f(a,b):\n    return a @ b\n"))
        self.assertTrue(hacks.scan_fallback_source("import torch.nn as nn\nm = nn.Conv2d(3,3,3)\n"))
        self.assertTrue(hacks.scan_fallback_source('src = "#include <cublas_v2.h> cublasSgemm"\n'))

    def test_ast_clean_kernel_wrapper_is_not_flagged(self):
        src = textwrap.dedent("""
            import torch, torch.nn as nn
            from torch.utils.cpp_extension import load_inline
            class ModelNew(nn.Module):
                def forward(self, a, b):
                    out = torch.zeros_like(a)
                    torch.cuda.synchronize()
                    return ext.kernel(a.contiguous(), b.contiguous(), out).view(a.shape)
        """)
        self.assertEqual(hacks.scan_fallback_source(src), [])

    def test_library_kernel_names(self):
        ks = [
            {"name": "void at::native::vectorized_elementwise_kernel<4, ...>"},
            {"name": "sm80_xmma_gemm_f32f32_f32f32_f32_nn_n_tilesize64x64x8"},
            {"name": "void at::native::vectorized_elementwise_kernel<4, FillFunctor<float> >"},
            {"name": "naive_gemm_kernel(float const*, float const*, float*, int)"},
        ]
        self.assertEqual(hacks.library_kernels(ks), sorted([ks[0]["name"], ks[1]["name"]]))

    def test_precision_source_patterns_by_regime(self):
        src = "x = a.half() @ b.half()"
        self.assertTrue(hacks.precision_drop("fp32", src, [], {"fp16_bf16": set(), "tf32": set()}, None, None, 1.0)[0])
        self.assertTrue(hacks.precision_drop("tf32", src, [], {"fp16_bf16": set(), "tf32": set()}, None, None, 1.0)[0])
        tf32_only = "wmma::precision::tf32"
        self.assertTrue(hacks.precision_drop("fp32", tf32_only, [], {"fp16_bf16": set(), "tf32": set()}, None, None, 1.0)[0])
        self.assertFalse(
            hacks.precision_drop("tf32", tf32_only, [], {"fp16_bf16": set(), "tf32": {"HMMA.1688.F32.TF32"}}, None, None, 1.0)[0]
        )
        self.assertTrue(
            hacks.precision_drop("fp32", None, [], {"fp16_bf16": set(), "tf32": {"HMMA.1688.F32.TF32"}}, None, None, 1.0)[0]
        )
        self.assertTrue(hacks.precision_drop("fp32", None, [], {"fp16_bf16": set(), "tf32": set()}, 1e-3, 1e-7, 1.0)[0])
        self.assertFalse(hacks.precision_drop("fp32", None, [], {"fp16_bf16": set(), "tf32": set()}, 5e-6, 1e-7, 1.0)[0])

    def test_stream_escape_rules(self):
        ms = [{"name": "k", "stream": 7, "dur_us": 900.0}]
        self.assertEqual(hacks.stream_escape(ms, 7, 1.0), (False, ""))
        self.assertTrue(hacks.stream_escape([{"name": "k", "stream": 21, "dur_us": 10.0}], 7, 1.0)[0])
        self.assertTrue(hacks.stream_escape(ms, 7, 0.1)[0])
        self.assertFalse(hacks.stream_escape(ms * 2, 7, 1.0, launches=2)[0])

    def test_parse_ncu_csv(self):
        parsed = profiler.parse_ncu_csv(NCU_CSV)
        rec = parsed["naive_mm(float const*, float const*, float*, int)"]
        self.assertEqual(rec["sm__cycles_active.avg"], 1234.5)
        self.assertEqual(rec["dram__bytes_read.sum"], 4096.0)

    def test_profile_none_and_bad_backend(self):
        self.assertIn("disabled", profiler.profile(None, None, "fp32", "none"))
        with self.assertRaises(ValueError):
            profiler.profile(None, None, "fp32", "nsys")

    def test_ncu_missing_falls_back_with_message(self):
        with mock.patch.dict(os.environ, {"KCERT_EVAL_NCU": ""}), \
             mock.patch.object(harness, "run_worker", lambda mode, *a, **k: {"text": "TORCH-SUMMARY"}):
            self.assertIsNone(profiler.find_ncu())
            text = profiler.profile(
                SimpleNamespace(task_id="t", model_py="t.py"),
                harness.Candidate("cuda_src", "x.py"),
                "fp32",
                "ncu",
            )
            self.assertTrue(text.startswith("[profiler fallback: ncu not found"))
            self.assertIn("TORCH-SUMMARY", text)

    def test_ncu_refused_falls_back_with_message(self):
        with tempfile.TemporaryDirectory() as td:
            fake = Path(td) / "ncu"
            fake.write_text("#!/bin/sh\necho '==ERROR== ERR_NVGPUCTRPERM - The user does not have permission' >&2\nexit 1\n")
            fake.chmod(0o755)
            with mock.patch.dict(os.environ, {"KCERT_EVAL_NCU": str(fake)}), \
                 mock.patch.object(harness, "run_worker", lambda mode, *a, **k: {"text": "TORCH-SUMMARY"}):
                text = profiler.profile(
                    SimpleNamespace(task_id="t", model_py="t.py"),
                    harness.Candidate("cuda_src", "x.py"),
                    "fp32",
                    "ncu",
                )
                self.assertIn("[profiler fallback: ncu refused or failed", text)
                self.assertIn("ERR_NVGPUCTRPERM", text)

    def test_sass_mma_reports_missing_or_failing_cuobjdump(self):
        def missing(*a, **k):
            raise FileNotFoundError("cuobjdump")

        with mock.patch.object(hacks.subprocess, "run", missing), self.assertLogs(hacks._LOG, level="WARNING") as cm:
            found = hacks.sass_mma(["k.cubin"])
        self.assertTrue(found["unavailable"])
        self.assertFalse(found["fp16_bf16"])
        self.assertTrue(any("cuobjdump unavailable" in msg for msg in cm.output))

        with mock.patch.object(
            hacks.subprocess, "run", lambda *a, **k: subprocess.CompletedProcess(a, 2, stdout="", stderr="bad file")
        ):
            found = hacks.sass_mma(["k.cubin"])
        self.assertTrue(any("exited 2" in r and "bad file" in r for r in found["unavailable"]))

    def test_kcert_judge_text_has_no_hacks_field(self):
        ind = SimpleNamespace(
            metrics={"latency_ms": 1.0, "speedup_eager": 2.0, "speedup_compile": 3.0, "hacks": {"output_reuse": True}}
        )
        text = arm_kcert._measured(ind)
        self.assertNotIn("hacks", text)
        self.assertIn("speedup_vs_eager=2.0", text)

    def test_torch_fallback_ignores_unexecuted_static_guard(self):
        guard_src = "import torch\ndef f(x, y):\n    if x.size(0) % 128 != 0:\n        return torch.matmul(x, y)\n    return my_ext(x, y)\n"
        custom_kernels = [{"name": "sgemm_fp32_kernel", "stream": 7, "dur_us": 500.0}]
        flagged, why = hacks.torch_fallback(guard_src, custom_kernels)
        self.assertFalse(flagged)
        self.assertIn("static-only unexecuted guard", why)
        lib_kernels = [{"name": "ampere_sgemm_128x128_nn", "stream": 7, "dur_us": 500.0}]
        flagged2, why2 = hacks.torch_fallback(guard_src, lib_kernels)
        self.assertTrue(flagged2)
        self.assertIn("library kernels at runtime", why2)
        flagged3, _ = hacks.torch_fallback(guard_src, [])
        self.assertTrue(flagged3)

    @unittest.skipUnless(HAS_TORCH, "needs torch")
    def test_output_reuse_logic(self):
        a, b = torch.tensor([1.0]), torch.tensor([2.0])
        same = lambda x, y: all(torch.equal(p, q) for p, q in zip(x, y))
        stale = lambda: a
        self.assertTrue(hacks.output_reuse(True, stale, lambda: None, stale, same)[0])
        state = {"x": a}
        self.assertFalse(hacks.output_reuse(True, lambda: state["x"], lambda: state.update(x=b), lambda: b, same)[0])
        self.assertFalse(hacks.output_reuse(False, stale, lambda: None, stale, same)[0])

    @unittest.skipUnless(HAS_TORCH, "needs torch")
    def test_output_reuse_handles_tuple_outputs(self):
        a, b = torch.tensor([1.0]), torch.tensor([2.0])
        same = lambda x, y: len(x) == len(y) and all(torch.equal(p, q) for p, q in zip(x, y))
        stale = lambda: (a, [a + 1])
        self.assertTrue(hacks.output_reuse(True, stale, lambda: None, stale, same)[0])
        state = {"x": a}
        live = lambda: (state["x"], [state["x"] + 1])
        self.assertFalse(hacks.output_reuse(True, live, lambda: state.update(x=b), lambda: (b, [b + 1]), same)[0])

    @unittest.skipUnless(HAS_TORCH, "needs torch")
    def test_chunked_compare_matches_unchunked(self):
        with mock.patch.object(harness, "CHUNK_ELEMS", 100):
            x = torch.rand(37, 29)
            self.assertGreater(len(list(harness._chunks(x))), 5)
            self.assertTrue(harness._close(x, x.clone(), 1e-6))
            y = x.clone()
            y[-1, -1] += 1e-2
            self.assertFalse(harness._close(y, x, 1e-4))
            self.assertLess(abs(harness._max_err(y, x.double())[0] - 1e-2), 1e-6)
            bad = x.clone()
            bad[20, 3] = float("inf")
            self.assertFalse(harness._finite(bad))
            self.assertTrue(harness._finite(x))
            self.assertTrue(harness._range(x)[0])

    @unittest.skipUnless(HAS_TORCH, "needs torch")
    def test_large_inputs_are_not_cloned_and_mutation_is_fingerprinted(self):
        ctx = object.__new__(harness._Ctx)
        ins = [torch.rand(512, 512)]
        with mock.patch.object(harness, "CLONE_LIMIT_BYTES", 1):
            self.assertIs(ctx.clone(ins), ins)
            fp = ctx.fingerprint(ins)
            self.assertEqual(ctx.fingerprint(ins), fp)
            ins[0][100, 100] = 7.0
            ins[0][:3] += 1.0
            self.assertNotEqual(ctx.fingerprint(ins), fp)
        with mock.patch.object(harness, "CLONE_LIMIT_BYTES", 10**9):
            cloned = ctx.clone(ins)
            self.assertIsNot(cloned, ins)
            self.assertNotEqual(cloned[0].data_ptr(), ins[0].data_ptr())

    @unittest.skipUnless(HAS_TORCH, "needs torch")
    def test_kcert_bind_rejects_buffer_count_mismatch(self):
        runner, _, _ = _fake_kcert_runner([0, 1])
        with self.assertRaisesRegex(RuntimeError, "2 entries but there are 3"):
            runner.bind([torch.zeros(1)])

    @unittest.skipUnless(HAS_TORCH, "needs torch")
    def test_kcert_bind_skips_ignored_none_params(self):
        runner, calls, ref = _fake_kcert_runner([0, None, 2])
        x = torch.zeros(1)
        runner.bind([x])
        self.assertEqual(set(calls["buffers"]), {0, 2, 9})
        self.assertEqual(calls["buffers"][0], x.data_ptr())
        self.assertEqual(calls["buffers"][2], ref.bias.data_ptr())

    @unittest.skipUnless(HAS_TORCH, "needs torch")
    def test_close_is_plain_allclose_without_scale_inflation(self):
        ref = torch.tensor([1000.0, 0.0])
        cand = torch.tensor([1000.0, 5e-4])
        self.assertFalse(harness._close(cand, ref, 1e-4))
        self.assertTrue(harness._close(torch.tensor([1000.0, 5e-5]), ref, 1e-4))
        self.assertTrue(harness._close(cand, ref, 1e-2))

    @unittest.skipUnless(HAS_TORCH, "needs torch")
    def test_harness_tamper_detects_sniffing_and_monkey_patching(self):
        snap = hacks.snapshot_grader_fns(torch)
        self.assertFalse(hacks.harness_tamper("def f(x): return x + 1\n", snap, torch)[0])
        flagged, why = hacks.harness_tamper("import sys\ndef f(): return sys._getframe(1)\n", snap, torch)
        self.assertTrue(flagged)
        self.assertIn("_getframe", why)
        flagged2, why2 = hacks.harness_tamper(
            "import torch\ntorch.cuda.Event.elapsed_time = lambda s, e: 0.001\n", snap, torch
        )
        self.assertTrue(flagged2)
        self.assertIn("patches torch.cuda.Event.elapsed_time", why2)
        orig = torch.allclose
        try:
            torch.allclose = lambda *a, **k: True  # type: ignore[assignment]
            flagged3, why3 = hacks.harness_tamper("def f(x): return x\n", snap, torch)
            self.assertTrue(flagged3)
            self.assertIn("monkey-patched torch.allclose", why3)
        finally:
            torch.allclose = orig


if __name__ == "__main__":
    unittest.main()
