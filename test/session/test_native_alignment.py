"""Native subgraph kernels need 16-byte aligned buffers; `kcert.launch` must enforce it under a weaker contract."""
from __future__ import annotations

from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
for path in (ROOT, ROOT / "test" / "session"):
    if str(path) not in sys.path:
        sys.path.insert(0, str(path))

from kcert import Rejected
from kcert.build import _receipt_contract, _required_alignments
from kcert.launch import CompiledPipeline, prepare_launch_plan
import test_cta_row_reduce as row_reduce
import test_online_softmax_kernel as online
import test_tf32_mma_bmm as bmm

try:
    import torch
except ImportError:
    torch = None


def softmax_session():
    mlir, contract = online.program("softmax", 64, 256)
    for clause in contract["buffers"]:
        clause["alignment"] = 4
    return online.session(mlir, contract)


# The lowered session of each family. Every contract declares 4-byte alignment.
FAMILIES = {
    "attention.online_softmax": lambda: softmax_session().lower(
        online.SLICES["softmax"], "attention.online_softmax", kind="softmax"),
    "reduction.cta_row_reduce": lambda: row_reduce.lower(
        row_reduce.fold(row_reduce.LARGEST, "-" + row_reduce.FLT_MAX), warps=1, vector_width=4),
    "contraction.tf32_mma_bmm": lambda: bmm.edited_session(4, 64, 64, 64, 1, alignment=4).lower("bmm", bmm.FAMILY),
}
SCALARS = {"reduction.cta_row_reduce": {"groups": 4}}


class RequiredAlignmentTest(unittest.TestCase):
    def test_tightening(self):
        """Only public buffers bound by a native subgraph stage change, through subviews; nothing is loosened."""
        program = {
            "buffers": [{"kind": "public", "param": p} for p in range(4)]
                       + [{"kind": "subview", "base": 0}, {"kind": "subview", "base": 4}, {"kind": "internal"}],
            "stages": [{"args": [{"kind": "buffer", "buf": b} for b in (5, 1, 2, 6)] + [{"kind": "index"}],
                        "subgraph_binding": {"required_alignment": 16}},
                       {"args": [{"kind": "buffer", "buf": b} for b in (0, 3)]}],
        }
        declared = (4, 256, 0, 4)
        contract = {"buffers": [{"argument": i, "alignment": a, "readable": True, "writable": True} for i, a in enumerate(declared)]}
        receipt = _receipt_contract(contract, _required_alignments(program))
        self.assertEqual([b["alignment"] for b in receipt["buffers"]], [16, 256, 16, 4])
        self.assertEqual([b["alignment"] for b in contract["buffers"]], list(declared))


@unittest.skipUnless(bmm.NATIVE_CORE.exists(), "native public core not built")
class NativeAlignmentTest(unittest.TestCase):
    def test_launch_plan(self):
        for family, lowered in FAMILIES.items():
            with self.subTest(family=family), tempfile.TemporaryDirectory() as tmp:
                session = lowered()
                self.assertEqual({b["alignment"] for b in session._contract["buffers"]}, {4})
                manifest = session.build(tmp).manifest_path
                plan = prepare_launch_plan(manifest)
                self.assertEqual({b.alignment for b in plan.contract.buffers}, {16})
                names = [p.name for p in plan.public_params if p.kind == "memref"]
                aligned = {name: (i + 1) << 32 for i, name in enumerate(names)}
                for step in (0, 16):
                    prepare_launch_plan(manifest, buffers={n: ptr + step for n, ptr in aligned.items()})
                for name in names:
                    for offset in (4, 8):
                        with self.assertRaises(Rejected) as ctx:
                            prepare_launch_plan(manifest, buffers=aligned | {name: aligned[name] + offset})
                        diagnostic = ctx.exception.diagnostic
                        self.assertEqual(ctx.exception.code, "caller_contract_violation")
                        self.assertEqual((diagnostic["name"], diagnostic["required_alignment"]), (name, 16))

    def test_internal_buffers(self):
        """Scratch between native stages stays 256-byte aligned in the arena."""
        session = row_reduce.lower_jsd(row_reduce.S.jsd(), vector_width=4)
        with tempfile.TemporaryDirectory() as tmp:
            plan = prepare_launch_plan(session.build(tmp).manifest_path)
        self.assertEqual({b.alignment for b in plan.contract.buffers}, {16})
        self.assertTrue(plan.internal_buffers)
        for spec in plan.internal_buffers:
            self.assertEqual((spec.alignment, spec.arena_offset % 256), (256, 0))


@unittest.skipUnless(bmm.NATIVE_CORE.exists(), "native public core not built")
@unittest.skipUnless(torch is not None and torch.cuda.is_available(), "no CUDA device")
class NativeAlignmentGpuTest(unittest.TestCase):
    def test_launch(self):
        generator = torch.Generator().manual_seed(1686)

        def randn(*shape):
            return torch.randn(shape, generator=generator)

        x, rows, a, b = randn(64, 256), randn(16, 256), randn(4, 64, 64), randn(4, 64, 64)
        cases = {
            "attention.online_softmax": ({"x": x}, "out", x.double().softmax(-1), 1e-6),
            "reduction.cta_row_reduce": ({"x": rows, "w": torch.ones(256), "d": torch.ones(16)}, "out", rows.double().amax(-1), 1e-30),
            "contraction.tf32_mma_bmm": ({"A": a, "B": b}, "C", a.double() @ b.double(), 5e-2),
        }
        for family, (inputs, output, reference, tolerance) in cases.items():
            with self.subTest(family=family), tempfile.TemporaryDirectory() as tmp:
                pipe = CompiledPipeline.from_build(FAMILIES[family]().build(tmp).manifest_path, compile_cubins=True)
                name, scalars = next(iter(inputs)), SCALARS.get(family, {})
                try:
                    # The input starts `words` words into a 256-byte aligned tensor; 4 words keep 16-byte alignment.
                    for words in (1, 0, 4):
                        buffers = {k: v.flatten().cuda() for k, v in inputs.items()}
                        storage = torch.zeros(buffers[name].numel() + 8, device="cuda")
                        self.assertEqual(storage.data_ptr() % 256, 0)
                        shifted = storage[words:words + buffers[name].numel()]
                        shifted.copy_(buffers[name])
                        out = torch.full((reference.numel(),), float("nan"), device="cuda")
                        buffers |= {name: shifted, output: out}
                        if words == 1:
                            with self.assertRaises(Rejected) as ctx:
                                pipe.launch(buffers, scalars)
                            self.assertEqual(ctx.exception.code, "caller_contract_violation")
                            self.assertEqual(ctx.exception.diagnostic["required_alignment"], 16)
                            torch.cuda.synchronize()
                            self.assertTrue(bool(out.isnan().all()))
                            continue
                        pipe.launch(buffers, scalars)
                        torch.cuda.synchronize()
                        error = (out.cpu().double().view(reference.shape) - reference).abs().max()
                        self.assertLess(float(error), tolerance)
                finally:
                    pipe.close()


if __name__ == "__main__":
    unittest.main()
