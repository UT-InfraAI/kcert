"""Session admission, receipts and reference matching for the blockwise-scaled E4M3 GEMM (#1549)."""
from __future__ import annotations

import os
from pathlib import Path
import struct
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
for path in (ROOT, ROOT / "test/differential"):
    if str(path) not in sys.path:
        sys.path.insert(0, str(path))

from fp8_block_gemm import (COLUMNS, FAMILIES, PASS, POLICY, ROWS, SITE, STAGE, caller, contract,
                            family_caller, operands, source, with_bytes)
from kcert import Rejected, Session
from runtime.launch.numerical_observation import matches, prepare_stage

CORE = Path(os.environ.get("KCERT_SOURCE_CORE", ROOT / "outputs/public-native/source_core"))
TARGET = "h100@v0"


def open_session(witness, target=TARGET, blocks=4, **kwargs):
    options = dict(source=source(blocks), contract=contract())
    options.update(kwargs)
    return Session(options.pop("source"), options.pop("contract"), witness=witness, target=target,
                   device=f"cuda-arch:{target}", executable=CORE,
                   allowed_policies=("exact", POLICY), **options)


class Fp8BlockGemmSessionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if not CORE.is_file():
            raise unittest.SkipTest(f"source core unavailable: {CORE}")

    def test_lowers_on_h100_with_receipt_and_oracle_match(self):
        for blocks in (1, 4):
            with self.subTest(blocks=blocks):
                witness = family_caller("uniform", blocks, active_rows=3)
                reference = open_session(witness, blocks=blocks)
                lowered = reference.lower(STAGE, PASS, at=SITE, policy=POLICY)
                self.assertEqual(lowered.stages()[0].launch.block, (128, 1, 1))
                emitted = lowered.emit_one(STAGE, argument_metadata="contract-facts")
                self.assertIn(b"nvvm.wgmma.mma_async", emitted)
                self.assertIn(b"<e4m3>", emitted)
                self.assertIn(b'"arith.mulf"', emitted)
                self.assertIn(b'"arith.addf"', emitted)
                self.assertNotIn(b"math.fma", emitted)
                self.assertNotIn(b"fma.rn.f32", emitted)
                assurance = lowered.emission_assurance(STAGE)
                self.assertEqual(assurance["label"], "async-sync-proved")
                self.assertIn("fp8_emit_proved", assurance["theorem"])
                receipt = lowered.output_budgets(STAGE, witness)
                self.assertEqual(receipt["schema"], "kcert.checked-output-budgets/v1")
                self.assertEqual(len(receipt["slots"]), 3 * COLUMNS)
                self.assertTrue(all(int(slot["contribution_units"]) >= 0 for slot in receipt["slots"]))
                expected = reference.execute(witness, original=True)["allocations"]
                cells = prepare_stage(lowered, STAGE, witness)
                self.assertEqual(len(cells), 4 * 3 * COLUMNS)
                self.assertTrue(lowered.validate_caller(witness))
                self.assertTrue(matches(lowered, witness, expected[3], expected[3]["bytes"], cells))
                overflow = list(struct.pack("<f", 2.0 ** 100)) + expected[3]["bytes"][4:]
                self.assertFalse(matches(lowered, witness, expected[3], overflow, cells))
                tail = bytes(expected[3]["bytes"][3 * COLUMNS * 4:])
                self.assertEqual(tail, bytes([0xA5]) * len(tail))
                with self.assertRaises(Rejected):
                    lowered.execute(witness)
                replay = Session.replay(source(blocks), contract(), lowered.recipe(), witness=witness, executable=CORE)
                self.assertEqual(replay.emit_one(STAGE, argument_metadata="contract-facts"), emitted)

    def test_every_family_has_a_receipt(self):
        witness = family_caller("uniform", active_rows=ROWS)
        lowered = open_session(witness).lower(STAGE, PASS, at=SITE, policy=POLICY)
        for family in FAMILIES:
            with self.subTest(family=family):
                cells = prepare_stage(lowered, STAGE, family_caller(family))
                self.assertEqual(len(cells), 4 * ROWS * COLUMNS)

    def test_rejects_a100_and_missing_policy(self):
        witness = family_caller("uniform", active_rows=1)
        with self.assertRaises(Rejected):
            open_session(witness, target="a100@v0").lower(STAGE, PASS, at=SITE, policy=POLICY)
        with self.assertRaises(Rejected):
            open_session(witness).lower(STAGE, PASS, at=SITE)

    def test_rejects_malformed_shapes(self):
        witness = family_caller("uniform", active_rows=1)
        a, b, scales = operands("uniform", 5)
        cases = {
            "subtracting accumulator": dict(source=source(op="arith.subf")),
            "sixteen-term block": dict(source=source(terms=16)),
            "four columns": dict(source=source(columns=4)),
        }
        for name, options in cases.items():
            with self.subTest(case=name), self.assertRaises(Rejected):
                open_session(witness, **options).lower(STAGE, PASS, at=SITE, policy=POLICY)
        five = caller(a, b, scales, active_rows=1)
        with self.assertRaises(Rejected):
            open_session(five, blocks=5).lower(STAGE, PASS, at=SITE, policy=POLICY)

    def test_receipt_refuses_nonfinite_operands(self):
        witness = family_caller("uniform", active_rows=2)
        lowered = open_session(witness).lower(STAGE, PASS, at=SITE, policy=POLICY)
        for allocation, raw in ((0, bytes([0x7F])), (1, bytes([0xFF])), (2, struct.pack("<f", float("inf")))):
            with self.subTest(allocation=allocation):
                bad = with_bytes(witness, allocation, 0, raw)
                with self.assertRaises(Rejected):
                    prepare_stage(lowered, STAGE, bad)
                self.assertFalse(lowered.validate_caller(bad))
        idle = with_bytes(witness, 0, 0, bytes(1))
        idle["arguments"][-1]["integer"] = 0
        self.assertEqual(prepare_stage(lowered, STAGE, idle), {})


if __name__ == "__main__":
    unittest.main()
