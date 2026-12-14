"""Softplus with the declared hardware profiles (#360, #370, #373): the derived
whole-expression policy holds for every permitted result, with exact host arithmetic.

Source: Y = x > 20 ? x : (E > 2^-5 ? log_hw(RN(1 + E)) : E (1 + E (-1/2 + E c3)))
with E = exp_hw(x), c3 = RN(1/3), fp32-exp-hw/v1 and fp32-log-hw/v1.
Policy: |Y - y*| <= 2^-15 y* + 2^-120 with y* = ln(1 + e^x) for finite x.

For each input the test enumerates every permitted ex2.approx.f32 word E (the
permitted set is an interval of words), evaluates the branch that the computed
E selects, and on the logarithm side takes both extreme permitted lg2.approx.f32
words for D = RN(1 + E): the product by ln 2 is monotone in that word, so the
extremes bound every logarithm result. When the permitted E interval is too wide
to enumerate (results below 2^-100, from the absolute allowance), the cubic side
returns E itself and its two ends bound the error.
"""
import random
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / 'bench/common/fp32_fixtures'))
from fp32_hw_approx_fixtures import (ex2_permitted, lg2_permitted, exp_reference, lg2_witness, mul_rn, finite,
                                     word, LOG2E, LN2_WORD, POS_INF)
from bench.kernelbench.l1.activation.softplus.workload import (HW_EDGE_WORDS, UNIT, add_rn, hardware_policy_holds,
                                                          hardware_reference_word, moderate, policy_ratio,
                                                          small_side, as_float, is_nan)

WIDE = 4096


def interval(permitted, center, top):
    """The extreme words of the permitted interval of nonnegative words containing center."""
    def edge(direction):
        good, step = center, 1
        while True:
            probe = center + direction * step
            if not 0 <= probe <= top or not permitted(probe):
                break
            good, step = probe, step * 2
        bad = center + direction * step
        while abs(bad - good) > 1:
            middle = (good + bad) // 2
            if 0 <= middle <= top and permitted(middle):
                good = middle
            else:
                bad = middle
        return good
    return edge(-1), edge(1)


def outcomes(x):
    """Every source result for x, up to the monotone logarithm extremes; also the E interval."""
    t = mul_rn(x, LOG2E)
    center = exp_reference(x)
    assert ex2_permitted(t, center)
    low, high = interval(lambda w: ex2_permitted(t, w), center, POS_INF)
    if high - low > WIDE:
        assert as_float(high) < 2.0 ** -100, hex(x)
        assert all(small_side(e) == e for e in (low, high))
        return {low, high}, (low, high)
    results = set()
    for e in range(low, high + 1):
        if moderate(e):
            d = add_rn(UNIT, e)
            lg = lg2_witness(d)
            for y in interval(lambda w: lg2_permitted(d, w), lg, 0x7F7FFFFF):
                results.add(mul_rn(y, LN2_WORD))
        else:
            results.add(small_side(e))
    return results, (low, high)


def inputs():
    rng = random.Random(360)
    xs = [word(v) for v in (1e-30, 1e-7, 0.5, 0.999999, 1.0, 2.0, 5.0, 10.0, 15.0, 19.9999, 20.0,
                            -1e-30, -1e-7, -0.5, -1.0, -2.0, -3.0, -3.4, -3.5, -4.0, -6.0, -10.0, -16.0, -17.0,
                            -20.0, -40.0, -80.0, -86.0, -87.0, -87.3, -87.5, -88.0, -89.0, -95.0, -100.0, -103.0,
                            -104.0, -110.0, -150.0)]
    xs += [0x00000000, 0x80000000, 0x00000001, 0x80000001, 0x007FFFFF, 0x807FFFFF, 0x00800000, 0x80800000,
           0x41A00000, 0x419FFFFF, 0x419FFFFE]
    xs += [w for w in HW_EDGE_WORDS if finite(w) and not is_nan(w) and as_float(w) <= 20 and as_float(w) > -1e6]
    xs += list(range(0xC05DCE9E - 40, 0xC05DCE9E + 41))             # E = 2^-5 neighbourhood
    xs += [word(rng.random()) for _ in range(400)]                   # the benchmark's [0, 1)
    xs += [word(rng.uniform(-110, 20)) for _ in range(1500)]
    xs += [word(rng.uniform(-5, -2)) for _ in range(400)]
    raw = (rng.getrandbits(32) for _ in range(4000))                 # every binade, both signs
    xs += [w for w in raw if finite(w) and as_float(w) <= 20][:1000]
    return list(dict.fromkeys(xs))


class SoftplusHardwarePolicy(unittest.TestCase):
    def test_policy_for_every_permitted_result(self):
        worst, both = 0.0, 0
        for x in inputs():
            results, (low, high) = outcomes(x)
            if not moderate(low) and moderate(high):
                both += 1
            for y in results:
                self.assertTrue(hardware_policy_holds(x, y), (hex(x), hex(y)))
                worst = max(worst, float(policy_ratio(x, y)))
            self.assertTrue(hardware_policy_holds(x, hardware_reference_word(x)))
        # Inputs near the limit admit permitted exponentials on both sides of the branch limit.
        self.assertGreater(both, 0)
        self.assertLess(worst, 1.0)
        print(f'worst error / policy bound {worst:.4f}; inputs with both branches permitted {both}')

    def test_special_and_identity_inputs(self):
        for x in (0x7F800000, 0x41A00001, 0x42000000, 0x7F7FFFFF, 0x4B000000):
            self.assertEqual(hardware_reference_word(x), x)
            self.assertTrue(hardware_policy_holds(x, x))
        self.assertEqual(hardware_reference_word(0xFF800000), 0)
        self.assertTrue(hardware_policy_holds(0xFF800000, 0))
        for x in (0x7FC00000, 0xFFC00000, 0x7FA12345, 0xFFA12345):
            self.assertEqual(hardware_reference_word(x), 0x7FC00000)
        # The discarded sides stay non-trapping values at the extremes.
        for e in (POS_INF, 0x7F7FFFFF, 0, 0x80000000):
            self.assertFalse(is_nan(small_side(e)))


if __name__ == '__main__':
    unittest.main()
