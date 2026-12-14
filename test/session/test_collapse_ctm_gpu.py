"""GPU form of `expand(via="collapse_conv_transpose_mean")` (#1636 follow-up) on KernelBench L2 #13's graph.

Source: `study/compiler_requests/ctm-l2-13/source.py` (ConvTranspose3d -> mean(D) -> + bias -> softmax -> tanh -> * 2).

- `test_expand_matches_original`: at a tiny shape the four GPU-form stages execute (serial interpreter) to the
  original pipeline's output within FP32 reassociation, for the cropped (depth padding 1, three planes per channel)
  and uncropped (depth padding 0, summed weights) forms.
- `test_lowering_and_replay`: at a shape the ordered GEMM tile fits, the full schedule (`loop.map_output_folds`,
  `loop.parallelize` + `loop.vectorize`, `contraction.ordered_fp32_conv`, `loop.map_output_folds_tiled`) is
  accepted, no serial stage remains, and the recipe replays to the same candidate and MLIR.
- `test_gpu_execution` (CUDA only): the built pipeline runs on the GPU and matches an FP64 PyTorch reference of
  the Model.
- `test_form_refusals`: the Coq checker refuses a GPU-form request whose shape contradicts the buffers.
"""
from __future__ import annotations

import importlib.util
import os
from pathlib import Path
import random
import struct
import tempfile
import unittest

from kcert import Rejected, Session

ROOT = Path(__file__).resolve().parents[2]
NATIVE_CORE = Path(os.environ.get("KCERT_SOURCE_CORE", ROOT / "outputs/public-native/source_core"))
POLICIES = ("exact", "fp32-reassociated-conv/v1")
_spec = importlib.util.spec_from_file_location("ctm_l2_13_source", Path(__file__).resolve().parent / "_ctm_l2_13_source.py")
source = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(source)

TINY = dict(b=1, ic=2, oc=2, d=3, h=4, w=4)
MID = dict(b=2, ic=4, oc=64, d=3, h=16, w=16)
STAGES = ["convt_ctm_planes", "convt_ctm_weights", "convt_ctm_conv2d", "convt_ctm_epilogue", "tail"]


def _f32(vals):
    out = []
    for v in vals:
        out.extend(struct.pack("<f", float(v)))
    return out


def _unf32(raw):
    b = bytes(raw)
    return [struct.unpack("<f", b[i:i + 4])[0] for i in range(0, len(b), 4)]


def _caller(buffers, scalars):
    step = 1 << 36
    allocs, args = [], []
    for idx, (data, extent) in enumerate(buffers):
        base = (idx + 1) * step
        sz = max(32, len(data))
        allocs.append({"identity": idx, "base": base, "virtual_base": base, "size": sz, "live": True,
                       "readable": True, "writable": True, "bytes": list(data) + [0] * (sz - len(data))})
        args.append({"allocation": idx, "offset": 0, "extent": extent, "stride": 1})
    for s in scalars:
        args.append({"integer": int(s)})
    return {"arguments": args, "allocations": allocs}


def _expanded(shape, padding):
    mlir, con, info = source.program(**shape, padding=padding)
    s0 = Session(mlir, con, target="a100@v0", allowed_policies=POLICIES, executable=NATIVE_CORE)
    s1 = s0.expand("convt", via="collapse_conv_transpose_mean", through="mean",
                   **source.expand_kwargs(**shape, padding=padding))
    return mlir, con, info, s0, s1


@unittest.skipUnless(NATIVE_CORE.exists(), "native public core not built")
class CollapseCtmGpuTest(unittest.TestCase):
    def test_expand_matches_original(self):
        for padding in ((1, 1, 1), (0, 1, 1)):
            with self.subTest(padding=padding):
                _mlir, _con, info, _s0, s1 = _expanded(TINY, padding)
                self.assertEqual([st.id for st in s1.stages()], STAGES)
                rng = random.Random(1636)
                oc = TINY["oc"]
                vals = [[rng.uniform(-1, 1) for _ in range(n)] for n in (info["ext_x"], info["ext_w"], oc, oc)]
                caller = _caller([(_f32(v), len(v)) for v in vals] + [(_f32([0.0] * info["ext_y"]), info["ext_y"])],
                                 [info["rows"], info["batches"]])
                orig = _unf32(s1.execute(caller, original=True)["allocations"][4]["bytes"])[: info["ext_y"]]
                got = _unf32(s1.execute(caller, original=False)["allocations"][4]["bytes"])[: info["ext_y"]]
                for a, b in zip(orig, got):
                    self.assertLess(abs(a - b), 1e-5)

    def _lowered(self, padding):
        mlir, con, info, _s0, s1 = _expanded(MID, padding)
        s = source.schedule(s1, info, planes=(64, 128))
        for st in s.stages():
            self.assertEqual(st.state, "lowered", st.id)
        rep = Session.replay(mlir, con, s.recipe(), executable=NATIVE_CORE)
        self.assertEqual(rep.candidate_identity, s.candidate_identity)
        self.assertEqual(rep.mlir(), s.mlir())
        return s, info

    def test_lowering_and_replay(self):
        for padding in ((1, 1, 1), (0, 1, 1)):
            with self.subTest(padding=padding):
                s, _info = self._lowered(padding)
                passes = [(st["stages"][0], st["pass"]) for st in s.recipe()["steps"] if st["op"] == "lower"]
                self.assertIn(("convt_ctm_conv2d", "contraction.ordered_fp32_conv"), passes)
                self.assertIn(("convt_ctm_epilogue", "loop.vectorize"), passes)

    def test_form_refusals(self):
        mlir, con, _info = source.program(**TINY)
        s0 = Session(mlir, con, allowed_policies=POLICIES, executable=NATIVE_CORE)
        with self.assertRaises(Rejected):
            s0.expand("convt", via="collapse_conv_transpose_mean", through="mean",
                      **(source.expand_kwargs(**TINY) | {"h": TINY["h"] + 1}))
        with self.assertRaises(Rejected):
            s0.expand("convt", via="collapse_conv_transpose_mean", through="mean",
                      **(source.expand_kwargs(**TINY) | {"batches": "nope"}))

    def test_gpu_execution(self):
        try:
            import torch
        except ImportError:
            self.skipTest("torch not installed")
        if not torch.cuda.is_available():
            self.skipTest("no CUDA device")
        from kcert.launch import CompiledPipeline
        for padding in ((1, 1, 1), (0, 1, 1)):
            with self.subTest(padding=padding):
                s, info = self._lowered(padding)
                b, ic, oc, d, h, w = (MID[k] for k in ("b", "ic", "oc", "d", "h", "w"))
                g = torch.Generator().manual_seed(13)
                x = torch.randn(b, ic, d, h, w, generator=g)
                wt = torch.randn(ic, oc, 3, 3, 3, generator=g) * 0.1
                cb, bias = torch.randn(oc, generator=g), torch.randn(oc, generator=g)
                t = torch.nn.functional.conv_transpose3d(x.double(), wt.double(), cb.double(), padding=padding)
                ref = torch.tanh(torch.softmax(t.mean(2) + bias.double().view(1, oc, 1, 1), dim=1)) * 2
                dev = torch.device("cuda")
                out = torch.empty(b, oc, h, w, device=dev)
                bufs = {"x": x.to(dev), "w": wt.to(dev), "conv_bias": cb.to(dev), "bias": bias.to(dev), "out": out}
                with tempfile.TemporaryDirectory() as tmp:
                    pipe = CompiledPipeline.from_build(s.build(tmp).manifest_path, compile_cubins=True)
                    try:
                        pipe.launch(bufs, {"rows": b * oc, "batches": b})
                        torch.cuda.synchronize()
                    finally:
                        pipe.close()
                self.assertLess(float((out.cpu().double() - ref).abs().max()), 1e-5)


if __name__ == "__main__":
    unittest.main()
