"""Sigmoid with the declared hardware profiles (#331, #370): the derived numerical
policy holds at the extremes of every declared set, with exact host arithmetic.

Source: Y = 1 / (1 + exp(-x)) with fp32-exp-hw/v1 and fp32-div-hw/v1, that is
Y = mul.rn(1, r) with r = hw_rcp(D), D = RN(1 + E), E = hw_ex2(mul.rn(-x, log2 e)).
Policy: |Y - s| <= (2^-19 + 2^-23 |x| (1 - s)) s + 2^-126 with s = 1 / (1 + exp(-x)).
The addition is monotone in E, so the extreme permitted exponential words bound
every D; for each such D every permitted reciprocal word is checked, together
with the model (consistency-witness) result.
"""
import random
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / 'bench/common/fp32_fixtures'))
sys.path.insert(0, str(ROOT / 'test/local'))
from fp32_hw_approx_fixtures import (reciprocal_candidates, mul_rn, word, ONE)
from test_swish_hw_policy import permitted_exponentials, add_rn
from bench.kernelbench.l1.activation.sigmoid.workload import hardware_policy_holds, hardware_reference_word

NEG_ONE = 0xBF800000


def outcomes(x):
    """Every source result for the extreme permitted exponentials of input x."""
    results = set()
    for e in permitted_exponentials(mul_rn(x, NEG_ONE)):
        for r in reciprocal_candidates(add_rn(ONE, e)):
            results.add(mul_rn(ONE, r))
    return results


class SigmoidHardwarePolicy(unittest.TestCase):
    def test_policy_at_declared_extremes(self):
        rng = random.Random(331)
        xs = [word(v) for v in (0.0, -0.0, 1e-30, 1e-45, 0.5, 0.999999, 1.0, 2.0, 10.0, 20.0, 87.0, 87.34, 88.0,
                                88.8, 89.0, 100.0, 103.97, 104.0, 1e6, 3e38, -1e-30, -1e-45, -0.5, -1.0, -10.0,
                                -20.0, -80.0, -86.0, -87.0, -87.3365, -87.5, -88.0, -88.5, -88.7, -88.7228,
                                -88.73, -88.8, -89.0, -100.0, -104.0, -1e6, -3e38)]
        xs += [0x7F800000, 0xFF800000, 0x00000001, 0x80000001, 0x007FFFFF, 0x807FFFFF, 0x7F7FFFFF, 0xFF7FFFFF,
               0xC2B17217, 0xC2B17218, 0xC2AEAC50, 0xC2AEAC4F]
        xs += [word(rng.random()) for _ in range(300)]
        xs += [word(rng.uniform(-90, 90)) for _ in range(300)]
        checked = 0
        for x in xs:
            for y in outcomes(x):
                self.assertTrue(hardware_policy_holds(x, y), (hex(x), hex(y)))
                checked += 1
            self.assertTrue(hardware_policy_holds(x, hardware_reference_word(x)), hex(x))
        self.assertGreater(checked, 5 * len(xs))

    def test_nan_inputs_give_nan(self):
        for x in (0x7FC00000, 0xFFC12345, 0x7FA12345):
            self.assertEqual(hardware_reference_word(x), 0x7FC00000)
            self.assertTrue(hardware_policy_holds(x, 0x7FC00000))
            self.assertFalse(hardware_policy_holds(x, ONE))

    def test_policy_rejects_wrong_words(self):
        self.assertFalse(hardware_policy_holds(word(0.0), word(0.5 + 2.0 ** -17)))
        self.assertFalse(hardware_policy_holds(word(1.0), 0x7F800000))
        self.assertFalse(hardware_policy_holds(0xFF800000, word(2.0 ** -120)))


if __name__ == '__main__':
    unittest.main()
