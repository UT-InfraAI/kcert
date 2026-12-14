"""TF32 form of `expand(via="collapse_conv_transpose_mean", form="tf32")` (#1636 follow-up) on KernelBench L2 #13.

Source: `study/compiler_requests/ctm-l2-13/source.py` (ConvTranspose3d -> mean(D) -> + bias -> softmax -> tanh -> * 2).
Bound: `forms/collapse_conv_transpose_mean/DepthCollapseTf32.v`.

- `test_conv_text_is_the_gather_template`: the emitted conv stage is, instruction for instruction, the TF32-faithful
  stride-1 ConvTranspose2d source of the L1 conv-transpose packages (the domain of `contraction.tf32_mma`), plus the
  template's bias tail.
- `test_expand_close_to_original`: at a tiny shape the three stages execute (serial interpreter) within TF32 operand
  rounding of the original pipeline, for the cropped (depth padding 1) and uncropped (depth padding 0) forms.
- `test_lowering_and_replay`: the full schedule (`loop.map_output_folds_tiled`, `loop.parallelize` +
  `loop.vectorize`, `contraction.tf32_mma` under `a100-tf32-mma/v1`) is accepted, no serial stage remains, the conv
  stage keeps `fp32-collapse-tf32-conv/v1` as an upstream policy, and the recipe replays to the same candidate and
  MLIR.
- `test_policy_binds_form`: the Coq checker refuses the four-stage FP32 GPU form under the TF32 policy.
- `test_gpu_execution` (CUDA only): the built pipeline runs on the GPU, close to an FP64 PyTorch reference and to
  PyTorch's TF32 eager result (the TF32 cell gate, atol = rtol = 1e-2).
"""
from __future__ import annotations

import importlib.util
import os
from pathlib import Path
import random
import struct
import sys
import tempfile
import unittest

from kcert import Rejected, Session

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
NATIVE_CORE = Path(os.environ.get("KCERT_SOURCE_CORE", ROOT / "outputs/public-native/source_core"))
_spec = importlib.util.spec_from_file_location("ctm_l2_13_source_tf32", Path(__file__).resolve().parent / "_ctm_l2_13_source.py")
source = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(source)
POLICIES = source.TF32_POLICIES

TINY = dict(b=1, ic=2, oc=2, d=3, h=4, w=4)
MID = dict(b=2, ic=4, oc=64, d=3, h=16, w=16)
STAGES = ["convt_ctm_planes", "convt_ctm_weights", "convt_ctm_conv2d", "tail"]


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


def _expanded(shape, padding, form="tf32"):
    mlir, con, info = source.program(**shape, padding=padding)
    s0 = Session(mlir, con, target="a100@v0", allowed_policies=POLICIES, executable=NATIVE_CORE)
    s1 = s0.expand("convt", via="collapse_conv_transpose_mean", through="mean",
                   **source.expand_kwargs(**shape, padding=padding, form=form))
    return mlir, con, info, s1


class ConvTextTest(unittest.TestCase):
    def test_conv_text_is_the_gather_template(self):
        from bench.kernelbench.l1.conv.conv_transpose_common import workload as ctw
        from kcert.synthesize.expand import _ctm_tf32_conv_text
        for (h, w, k, p) in ((16, 16, 3, 1), (16, 12, 3, 0), (8, 8, 5, 2), (8, 8, 3, 2)):
            with self.subTest(h=h, w=w, k=k, p=p):
                b, oc, c2 = 2, 8, 6
                g = ctw.ConvTranspose(b * oc, oc, c2, (h, w), (k, k), padding=(p, p))
                ref = source._gpu_to_func(ctw.source(g, rounded=True).decode()).replace("@conv_transpose2d", "@conv")
                got = _ctm_tf32_conv_text("conv", b_inputs=g.inputs, weights=g.weights, outputs=g.outputs, oc=oc,
                                          c2=c2, h=h, w=w, kh=k, kw=k, oh=g.out[0], ow=g.out[1], ph=p, pw=p,
                                          has_bias=False)
                norm = lambda s: [ln.strip() for ln in s.strip().splitlines() if ln.strip()]  # noqa: E731
                self.assertEqual(norm(got), norm(ref))


@unittest.skipUnless(NATIVE_CORE.exists(), "native public core not built")
class CollapseCtmTf32Test(unittest.TestCase):
    def test_expand_close_to_original(self):
        for padding in ((1, 1, 1), (0, 1, 1)):
            with self.subTest(padding=padding):
                _mlir, _con, info, s1 = _expanded(TINY, padding)
                self.assertEqual([st.id for st in s1.stages()], STAGES)
                rng = random.Random(1636)
                oc = TINY["oc"]
                vals = [[rng.uniform(-1, 1) for _ in range(n)] for n in (info["ext_x"], info["ext_w"], oc, oc)]
                caller = _caller([(_f32(v), len(v)) for v in vals] + [(_f32([0.0] * info["ext_y"]), info["ext_y"])],
                                 [info["rows"], info["batches"]])
                orig = _unf32(s1.execute(caller, original=True)["allocations"][4]["bytes"])[: info["ext_y"]]
                got = _unf32(s1.execute(caller, original=False)["allocations"][4]["bytes"])[: info["ext_y"]]
                # Outputs lie in (-2, 2); TF32 operands carry 2^-11 relative rounding.
                self.assertLess(max(abs(a - b) for a, b in zip(orig, got)), 5e-3)

    def _lowered(self, padding):
        mlir, con, info, s1 = _expanded(MID, padding)
        s = source.schedule_tf32(s1, info, ic=MID["ic"], padding=padding)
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
                self.assertIn(("convt_ctm_conv2d", "contraction.tf32_mma"), passes)
                self.assertIn(("convt_ctm_weights", "loop.vectorize"), passes)
                conv = next(st for st in s._program["stages"] if st["id"] == "convt_ctm_conv2d")
                self.assertEqual(conv["policy"], "a100-tf32-mma/v1")
                self.assertIn("fp32-collapse-tf32-conv/v1", conv.get("upstream_policies", []))

    def test_policy_binds_form(self):
        mlir, con, _info = source.program(**MID)
        s0 = Session(mlir, con, target="a100@v0", allowed_policies=POLICIES, executable=NATIVE_CORE)
        with self.assertRaises(Rejected):
            s0.expand("convt", via="collapse_conv_transpose_mean", through="mean",
                      policy="fp32-collapse-tf32-conv/v1", **source.expand_kwargs(**MID, form="gpu"))
        with self.assertRaises(Rejected):
            s0.expand("convt", via="collapse_conv_transpose_mean", through="mean",
                      **(source.expand_kwargs(**MID, form="tf32") | {"batches": "nope"}))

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
                s, _info = self._lowered(padding)
                b, ic, oc, d, h, w = (MID[k] for k in ("b", "ic", "oc", "d", "h", "w"))
                g = torch.Generator().manual_seed(13)
                x = torch.randn(b, ic, d, h, w, generator=g)
                wt = torch.randn(ic, oc, 3, 3, 3, generator=g) * 0.1
                cb, bias = torch.randn(oc, generator=g), torch.randn(oc, generator=g)

                def model(xx, ww, cc, bb):
                    t = torch.nn.functional.conv_transpose3d(xx, ww, cc, padding=padding)
                    return torch.tanh(torch.softmax(t.mean(2) + bb.view(1, oc, 1, 1), dim=1)) * 2
                ref = model(x.double(), wt.double(), cb.double(), bias.double())
                dev = torch.device("cuda")
                xd, wd, cd, bd = x.to(dev), wt.to(dev), cb.to(dev), bias.to(dev)
                saved = torch.backends.cudnn.allow_tf32
                torch.backends.cudnn.allow_tf32 = True
                try:
                    eager = model(xd, wd, cd, bd)
                finally:
                    torch.backends.cudnn.allow_tf32 = saved
                out = torch.empty(b, oc, h, w, device=dev)
                bufs = {"x": xd, "w": wd, "conv_bias": cd, "bias": bd, "out": out}
                with tempfile.TemporaryDirectory() as tmp:
                    pipe = CompiledPipeline.from_build(s.build(tmp).manifest_path, compile_cubins=True)
                    try:
                        pipe.launch(bufs, {"rows": b * oc, "batches": b})
                        torch.cuda.synchronize()
                    finally:
                        pipe.close()
                self.assertLess(float((out.cpu().double() - ref).abs().max()), 1e-3)
                self.assertTrue(torch.allclose(out, eager, atol=1e-2, rtol=1e-2))


if __name__ == "__main__":
    unittest.main()
