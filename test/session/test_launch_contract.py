"""Caller-contract and value-premise checks on the launch path (#1644). CPU only."""
from __future__ import annotations

import json
import os
from dataclasses import replace
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from kcert import Rejected, Session
from kcert.launch import (
    BoundArgument,
    BufferContractSpec,
    CallerContractSpec,
    CompiledPipeline,
    LaunchPlan,
    PublicParamSpec,
    ScalarContractSpec,
    StageLaunchPlan,
    check_caller_contract,
    check_value_premises,
    load_build_manifest,
    prepare_launch_plan,
)

try:
    import numpy as np
except ImportError:
    np = None
try:
    import torch
except ImportError:
    torch = None

EXE = Path(os.environ.get("KCERT_SOURCE_CORE", ROOT / "outputs/public-native/source_core")).resolve()
if not EXE.is_file():
    EXE = (ROOT / "outputs/public/source_core").resolve()

COPY_MLIR = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<16xf32>, %out: memref<16xf32>, %n: index) {
    func.call @k(%x, %out, %n) {kcert.stage = "k"} : (memref<16xf32>, memref<16xf32>, index) -> ()
    return
  }
  func.func @k(%x: memref<16xf32>, %out: memref<16xf32>, %n: index) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    scf.for %i = %c0 to %n step %c1 {
      %v = memref.load %x[%i] : memref<16xf32>
      memref.store %v, %out[%i] : memref<16xf32>
    }
    return
  }
}
"""
VALUES = [
    {"argument": 0, "kind": "finite-magnitude", "format": "f32", "magnitude_below_power": 54},
    {"argument": 0, "kind": "no-subnormal", "format": "f32"},
]
COPY_CONTRACT = {
    "schema": "kcert.program-contract/v1",
    "buffers": [
        {"argument": 0, "role": "input", "alignment": 64},
        {"argument": 1, "role": "output", "alignment": 16},
    ],
    "scalars": [{"argument": 2, "lower": 1, "upper": 16}],
    "separations": [[0, 1]],
    "values": VALUES,
}
RECEIPT_CONTRACT = {
    "buffers": [
        {"argument": 0, "alignment": 64, "readable": True, "writable": False},
        {"argument": 1, "alignment": 16, "readable": False, "writable": True},
    ],
    "scalars": [{"argument": 2, "lower": 1, "upper": 16}],
    "separations": [[0, 1]],
    "values": VALUES,
}


class FakeTensor:
    def __init__(self, ptr: int, nbytes: int = 64, contiguous: bool = True):
        self.ptr, self.nbytes, self.contiguous = ptr, nbytes, contiguous

    def data_ptr(self) -> int:
        return self.ptr

    def is_contiguous(self) -> bool:
        return self.contiguous


def make_plan(values=(), *, elem: str = "f32", extent: int = 16) -> LaunchPlan:
    """x (64B aligned) and out are separate; aux is not separated from anything."""
    return LaunchPlan(
        build_dir=Path("/nonexistent"),
        manifest_path=Path("/nonexistent/manifest.json"),
        target="a100@v0",
        problem_identity="p",
        candidate_identity="c",
        public_params=(
            PublicParamSpec(param=0, kind="memref", name="x", elem=elem, extent=extent),
            PublicParamSpec(param=1, kind="memref", name="out", elem="f32", extent=16),
            PublicParamSpec(param=2, kind="memref", name="aux", elem="f32", extent=16),
            PublicParamSpec(param=3, kind="index", name="n"),
        ),
        internal_buffers=(),
        stages=(),
        total_internal_bytes=0,
        contract=CallerContractSpec(
            buffers=(BufferContractSpec(0, 64, True, False), BufferContractSpec(1, 16, False, True)),
            scalars=(ScalarContractSpec(3, 1, 16),),
            separations=((0, 1),),
            values=tuple(values),
        ),
    )


class RejectedCodeMixin:
    def assertCode(self, code: str, fn, *args, **kwargs) -> dict:
        with self.assertRaises(Rejected) as ctx:
            fn(*args, **kwargs)
        self.assertEqual(ctx.exception.code, code)
        return ctx.exception.diagnostic


class ManifestContractTests(RejectedCodeMixin, unittest.TestCase):
    def _write(self, directory: str, **fields) -> Path:
        artifact = Path(directory) / "k.mlir"
        artifact.write_text("module {}\n")
        path = Path(directory) / "manifest.json"
        path.write_text(json.dumps({
            "schema": "kcert.build-receipt/v1",
            "schema_version": 1,
            "public_params": [
                {"param": 0, "kind": "memref", "name": "x", "elem": "f32", "extent": 16},
                {"param": 1, "kind": "memref", "name": "out", "elem": "f32", "extent": 16},
                {"param": 2, "kind": "index", "name": "n"},
            ],
            "stages": [{"id": "k", "symbol": "k", "state": "serial", "artifact": "k.mlir", "launch": None}],
            **fields,
        }))
        return path

    @unittest.skipUnless(EXE.is_file(), "source_core is not built")
    def test_build_records_contract(self):
        session = Session(COPY_MLIR, COPY_CONTRACT, executable=EXE)
        with tempfile.TemporaryDirectory() as tmp:
            receipt = session.build(tmp, allow_serial=True)
            self.assertEqual(load_build_manifest(receipt.manifest_path)["contract"], RECEIPT_CONTRACT)
            plan = prepare_launch_plan(receipt.manifest_path, allow_serial=True)
        self.assertEqual(plan.contract.buffers[0], BufferContractSpec(0, 64, True, False))
        self.assertEqual(plan.contract.scalars, (ScalarContractSpec(2, 1, 16),))
        self.assertEqual(plan.contract.separations, ((0, 1),))
        self.assertEqual(list(plan.contract.values), VALUES)
        self.assertEqual(plan.summary()["contract"], RECEIPT_CONTRACT)

    def test_legacy_manifest_loads(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = self._write(tmp)
            self.assertNotIn("contract", load_build_manifest(path))
            plan = prepare_launch_plan(path, allow_serial=True, buffers={"x": 0x1004, "out": 0x1004})
        self.assertEqual(plan.contract, CallerContractSpec())

    def test_plan_checks_only_bound_inputs(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = self._write(tmp, contract=RECEIPT_CONTRACT)
            prepare_launch_plan(path, allow_serial=True)
            prepare_launch_plan(path, allow_serial=True, buffers={"x": 0x1000})
            prepare_launch_plan(path, allow_serial=True, scalars={"n": 16})
            for kwargs in ({"buffers": {"x": 0x1004}}, {"buffers": {0: 0x1000, 1: 0x1000}}, {"scalars": {"n": 17}}):
                with self.subTest(**kwargs):
                    self.assertCode("caller_contract_violation", prepare_launch_plan, path, allow_serial=True, **kwargs)

    def test_malformed_contract_is_refused(self):
        buffer, scalar = RECEIPT_CONTRACT["buffers"][0], RECEIPT_CONTRACT["scalars"][0]
        cases = [
            None,
            [],
            {k: v for k, v in RECEIPT_CONTRACT.items() if k != "values"},
            RECEIPT_CONTRACT | {"buffers": [buffer | {"alignment": -1}]},
            RECEIPT_CONTRACT | {"buffers": [buffer | {"alignment": "64"}]},
            RECEIPT_CONTRACT | {"buffers": [buffer | {"argument": True}]},
            RECEIPT_CONTRACT | {"buffers": [buffer | {"readable": 1}]},
            RECEIPT_CONTRACT | {"scalars": [scalar | {"lower": 17}]},
            RECEIPT_CONTRACT | {"separations": [[0, 1, 2]]},
            RECEIPT_CONTRACT | {"separations": [["x", "out"]]},
            RECEIPT_CONTRACT | {"values": ["no-subnormal"]},
        ]
        with tempfile.TemporaryDirectory() as tmp:
            for contract in cases:
                with self.subTest(contract=contract):
                    self.assertCode("invalid_manifest", load_build_manifest, self._write(tmp, contract=contract))


class StructuralContractTests(RejectedCodeMixin, unittest.TestCase):
    def refused(self, buffers=None, scalars=None, **kwargs) -> dict:
        return self.assertCode("caller_contract_violation", check_caller_contract, make_plan(), buffers, scalars, **kwargs)

    def test_valid_inputs(self):
        buffers = {"x": FakeTensor(0x1000), 1: 0x1040, "aux": 0x2004}
        for n in (1, 16):
            check_caller_contract(make_plan(), buffers, {"n": n}, scratch_range=(0x3000, 0x4000))
        check_caller_contract(make_plan(), None, None)

    def test_pointers(self):
        diagnostic = self.refused({"x": 0x1010})
        self.assertEqual((diagnostic["name"], diagnostic["ptr"], diagnostic["required_alignment"]), ("x", 0x1010, 64))
        self.refused({"aux": 0})

    def test_separations(self):
        for out in (0x1000, 0x1030, 0xFD0):
            with self.subTest(out=hex(out)):
                self.assertEqual(self.refused({"x": 0x1000, "out": out})["params"], [0, 1])
        # An oversized tensor occupies its full size.
        self.refused({"x": FakeTensor(0x1000, 128), "out": 0x1040})
        check_caller_contract(make_plan(), {"x": 0x1000, "aux": 0x1000, "out": 0x1040}, None)

    def test_scratch_overlap(self):
        self.assertEqual(self.refused({"aux": 0x1000}, scratch_range=(0x103C, 0x2000))["name"], "aux")
        check_caller_contract(make_plan(), {"aux": 0x1000}, None, scratch_range=(0x1040, 0x2000))
        check_caller_contract(make_plan(), {"aux": 0x1000}, None, scratch_range=(0x1000, 0x1000))

    def test_tensor_layout(self):
        diagnostic = self.refused({"x": FakeTensor(0x1000, 60)})
        self.assertEqual((diagnostic["actual_nbytes"], diagnostic["required_nbytes"]), (60, 64))
        self.refused({"x": FakeTensor(0x1000, contiguous=False)})

    def test_scalars(self):
        for value in (0, 17, True, 4.0):
            with self.subTest(value=value):
                self.assertEqual(self.refused(scalars={"n": value})["name"], "n")


def _words(*raw: int):
    return np.array(raw, dtype=np.uint32).view(np.float32)


@unittest.skipIf(np is None, "numpy is not installed")
class ValuePremiseTests(RejectedCodeMixin, unittest.TestCase):
    def check(self, clause: dict, array, code: str | None) -> None:
        """Check on NumPy and, when installed, on torch."""
        clause = {"argument": 0, "format": "f32"} | clause
        plan = make_plan([clause], elem=clause["format"], extent=len(array))
        for value in [array] + ([torch.from_numpy(array.copy())] if torch is not None else []):
            with self.subTest(clause=clause, array=array, type=type(value).__name__):
                if code is None:
                    check_value_premises(plan, {"x": value})
                else:
                    self.assertCode(code, check_value_premises, plan, {"x": value})

    def test_finite_magnitude(self):
        for dtype, fmt, powers in ((np.float32, "f32", (54, 0, -126, -127, -148)), (np.float16, "f16", (10, 0, -14, -15, -23))):
            for power in powers:
                clause = {"kind": "finite-magnitude", "format": fmt, "magnitude_below_power": power}
                limit = dtype(2.0**power)
                below = np.nextafter(limit, dtype(0))
                self.check(clause, np.array([0, 2.0 ** (power - 1), -below], dtype=dtype), None)
                for bad in (np.nan, np.inf, -np.inf, limit, -limit):
                    self.check(clause, np.array([0, bad], dtype=dtype), "value_premise_violation")
        for dtype, fmt, power in ((np.float32, "f32", 128), (np.float16, "f16", 16)):
            clause = {"kind": "finite-magnitude", "format": fmt, "magnitude_below_power": power}
            self.check(clause, np.array([np.finfo(dtype).max], dtype=dtype), None)
            self.check(clause, np.array([np.inf], dtype=dtype), "value_premise_violation")

    def test_no_subnormal(self):
        clause = {"kind": "no-subnormal"}
        self.check(clause, np.array([0.0, -0.0, 1.0, -(2.0**-126)], dtype=np.float32), None)
        for bad in (1e-40, -1e-40):
            self.check(clause, np.array([1.0, bad], dtype=np.float32), "value_premise_violation")

    def test_split_normal(self):
        clause = {"kind": "split-normal"}
        self.check(clause, np.array([0.0, -0.0, 2.0**-103, -(2.0**-103), 1.0], dtype=np.float32), None)
        for bad in (2.0**-104, -(2.0**-104), np.inf, np.nan):
            self.check(clause, np.array([1.0, bad], dtype=np.float32), "value_premise_violation")

    def test_tf32_flagged(self):
        clause, on = {"kind": "tf32-flagged", "flag_index": 1}, 0x3F800000
        self.check(clause, _words(0x3F802000, on, 0), None)
        # Low bits set, 2^56, infinity, and a subnormal with clear low bits (excluded by flag_premise_wordb).
        for bad in (0x3F800001, 0x5B800000, 0x7F800000, 0x00002000):
            self.check(clause, _words(bad, on), "value_premise_violation")
            self.check(clause, _words(bad, 0), None)
            # A flag outside the view does not load.
            self.check(clause | {"flag_index": 2}, _words(bad, on), None)

    def test_only_contract_extent_is_scanned(self):
        plan = make_plan([VALUES[1]], extent=2)
        check_value_premises(plan, {"x": np.array([1, 2, 1e-40], dtype=np.float32)})

    def test_unchecked_premises_are_refused(self):
        good = np.ones(16, dtype=np.float32)
        check_value_premises(make_plan(VALUES), {"x": good})
        cases = [
            (VALUES, {"x": 0x1000}),
            (VALUES, {}),
            (VALUES, {"x": good[:8]}),
            ([{"argument": 0, "kind": "positive", "format": "f32"}], {"x": good}),
            ([{"argument": 0, "kind": "no-subnormal", "format": "f16"}], {"x": good}),
            ([{"argument": 3, "kind": "no-subnormal", "format": "f32"}], {"x": good, "n": good}),
            ([{"argument": 0, "kind": "finite-magnitude", "format": "f32"}], {"x": good}),
            ([VALUES[0] | {"magnitude_below_power": 129}], {"x": good}),
            ([{"argument": 0, "kind": "tf32-flagged", "format": "f32", "flag_index": -1}], {"x": good}),
        ]
        for values, buffers in cases:
            with self.subTest(values=values):
                self.assertCode("value_premise_unchecked", check_value_premises, make_plan(values), buffers)


class LaunchGateTests(RejectedCodeMixin, unittest.TestCase):
    """`prepare()` refuses a bad caller before it encodes a tensor map or launches."""

    def setUp(self):
        stage = StageLaunchPlan(
            stage_id="s0", symbol="kernel", kind="stage_launch", state="lowered", policy="exact",
            stage_identity="id", artifact_path=Path("/nonexistent/s0.mlir"), grid=(1, 1, 1), block=(1, 1, 1),
            dynamic_smem=0, argument_abi=("pointer", "pointer", "index64"),
            bound_arguments=(
                BoundArgument(abi="pointer", kind="public_buffer", value=None, name="x", param=0),
                BoundArgument(abi="pointer", kind="public_buffer", value=None, name="out", param=1),
                BoundArgument(abi="index64", kind="scalar", value=None, name="n", param=3),
            ),
        )
        self.pipeline = CompiledPipeline(replace(make_plan(VALUES), stages=(stage,), total_internal_bytes=256))
        self.pipeline._loaded = True
        self.pipeline._functions = {"s0": 0x1234}
        self.pipeline._scratch_ptr = 0x8000
        self.launches = 0

        class FakeCuda:
            def cuLaunchKernel(_self, *args):
                self.launches += 1
                return 0

        patcher = patch.object(self.pipeline, "_require_cuda", return_value=(FakeCuda(), lambda *_: None, None))
        patcher.start()
        self.addCleanup(patcher.stop)

    def test_structural_gate(self):
        cases = [
            ({"x": 0x1000, "out": 0x1000}, 4),
            ({"x": 0x1010, "out": 0x2000}, 4),
            ({"x": 0x1000, "out": 0x80F0}, 4),
            ({"x": 0x1000, "out": 0x2000}, 17),
        ]
        with patch.object(self.pipeline, "_bind_stage_arguments", side_effect=AssertionError("bound before the check")):
            for buffers, n in cases:
                with self.subTest(buffers=buffers, n=n):
                    self.assertCode("caller_contract_violation", self.pipeline.launch, buffers, {"n": n})
        self.assertEqual(self.launches, 0)

    def test_checks_run_once_per_prepare(self):
        with patch("kcert.launch.check_caller_contract", wraps=check_caller_contract) as structural, \
             patch("kcert.launch.check_value_premises") as values:
            prepared = self.pipeline.prepare({"x": 0x1000, "out": 0x2000}, {"n": 4})
            prepared.launch()
            prepared.launch()
        self.assertEqual((structural.call_count, values.call_count, self.launches), (1, 0, 2))

    def test_raw_pointer_with_check_values(self):
        buffers = {"x": 0x1000, "out": 0x2000}
        self.assertCode("value_premise_unchecked", self.pipeline.launch, buffers, {"n": 4}, check_values=True)
        self.assertEqual(self.launches, 0)

    @unittest.skipIf(torch is None, "torch is not installed")
    def test_check_values_is_opt_in(self):
        storage = torch.ones(64)
        start = (-storage.data_ptr() % 64) // 4
        x = storage[start:start + 16]
        buffers = {"x": x, "out": x.data_ptr() + (1 << 20)}
        self.pipeline.launch(buffers, {"n": 4}, check_values=True)
        x[3] = 1e-40
        self.pipeline.launch(buffers, {"n": 4})
        self.assertEqual(self.launches, 2)
        self.assertCode("value_premise_violation", self.pipeline.launch, buffers, {"n": 4}, check_values=True)
        self.assertEqual(self.launches, 2)


if __name__ == "__main__":
    unittest.main()
