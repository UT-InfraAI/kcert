#!/usr/bin/env python3
"""Caller budgets of the blockwise-scaled E4M3 GEMM under the option C premise (#1648).

No GPU and no toolchain pins: `Session.output_budgets` runs the extracted checker. It skips
when the source core is not built.
"""
from __future__ import annotations

from fractions import Fraction
import os
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
for path in (ROOT, ROOT / "test/differential"):
    if str(path) not in sys.path:
        sys.path.insert(0, str(path))

from fp8_block_gemm import COLUMNS, PASS, POLICY, ROWS, SITE, STAGE, TERMS, caller, e4m3_value, source, contract
from kcert import Session

CORE = Path(os.environ.get("KCERT_SOURCE_CORE", ROOT / "outputs/public-native/source_core"))
TARGET = "h100@v0"

# The GH200 worst E4M3 dot (docs/validation/mma_edge_operands/gh200-worst.json): a subnormal
# operand times 2^8 and 31 products that the device drops, returning 0.5.
WORST = ([0x01] + [0x0F] * 31, [0x78] + [0x08] * 31, Fraction(1, 2))
ONES = ([0x38] * TERMS, [0x38] * TERMS)
# Budget of the all-ones cell in units of 2^-149. With zero or normal operands the premise bound
# equals the earlier norm bound (e4m3_ones_bound_is_norm_bound in MmaFp8EnvelopeRegression.v),
# so this is also the budget before #1648.
ONES_BUDGET = 95018337656633049081460634122325518579118659


def budgets(lhs, rhs):
    """Slot budgets (units of 2^-149) for one block, row 0 active, every column reading rhs."""
    witness = caller(lhs + [0] * (TERMS * (ROWS - 1)), rhs * COLUMNS, [1.0], active_rows=1)
    session = Session(source(1), contract(), witness=witness, target=TARGET, device=f"cuda-arch:{TARGET}",
                      executable=CORE, allowed_policies=("exact", POLICY))
    lowered = session.lower(STAGE, PASS, at=SITE, policy=POLICY)
    receipt = lowered.output_budgets(STAGE, witness)
    return [int(slot["selected_limit_units"]) for slot in receipt["slots"]]


@unittest.skipUnless(CORE.is_file(), f"source core unavailable: {CORE}")
class Fp8BlockBudgetTests(unittest.TestCase):
    def test_subnormal_operand_gets_the_wider_budget(self):
        lhs, rhs, device = WORST
        exact = sum(Fraction(e4m3_value(a)) * Fraction(e4m3_value(b)) for a, b in zip(lhs, rhs))
        norm = sum(abs(Fraction(e4m3_value(a)) * Fraction(e4m3_value(b))) for a, b in zip(lhs, rhs))
        found = budgets(lhs, rhs)
        self.assertEqual(len(found), COLUMNS)
        for limit in found:
            budget = Fraction(limit, 2 ** 149)
            # The GH200 word is inside the budget, which the norm bound alone (34 * 2^-13 of the
            # norm, about 0.0021 here) is not.
            self.assertGreater(budget, abs(device - exact))
            self.assertGreater(abs(device - exact), 34 * norm / 2 ** 13)
            # 34 allowances of 2^-13 of 2^E = 4, the binade of the subnormal product.
            self.assertGreaterEqual(budget, Fraction(34 * 4, 2 ** 13))

    def test_normal_operands_keep_the_norm_budget(self):
        self.assertEqual(budgets(*ONES), [ONES_BUDGET] * COLUMNS)


if __name__ == "__main__":
    unittest.main()
