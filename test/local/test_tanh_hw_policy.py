"""Tanh with the declared hardware profiles (#333, #370): the derived numerical
policy holds at the extremes of every declared set, with exact host arithmetic.

Source: Y = 1 - 2 / (exp(2x) + 1) with fp32-exp-hw/v1 and fp32-div-hw/v1, i.e.
Y = RN(1 - RN(2 * r)), r = hw_rcp(RN(E + 1)), E = hw_ex2(RN(RN(2x) * log2 e)).
Policy: |Y - tanh x| <= 2^-19 for every non-NaN x (tanh(+-inf) = +-1).
Y is increasing in E and decreasing in r, and every strict operation is
monotone, so the extreme permitted exponential and reciprocal words bound every
source result; both extremes and the model reference are checked.
"""
import random
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / 'bench/common/fp32_fixtures'))
from fp32_hw_approx_fixtures import ex2_permitted, reciprocal_candidates, exact, finite, word, POS_INF
from bench.kernelbench.l1.activation.tanh import workload
from bench.kernelbench.l1.activation.tanh.workload import binary, hardware_policy_holds, hardware_word, LOG2E

TWO, ONE = 0x40000000, 0x3F800000


def permitted_exponentials(t):
    """Smallest and largest permitted ex2.approx.f32 results for t, plus the witness."""
    out = {workload.hardware_ex2_witness(t)}
    value = float(exact(t)) if finite(t) else None
    if value is None or value > 140 or value < -160 or (t & 0x7FFFFFFF) < 0x00800000:
        for candidate in (0, ONE, POS_INF, 0x7FC00000):
            if ex2_permitted(t, candidate):
                out.add(candidate)
        if value is not None and value < -160:
            out.update(w for w in range(0, 16) if ex2_permitted(t, w))
        return out
    center = word(2.0 ** value) if value < 128 else 0x7F7FFFFF
    low = high = None
    for delta in range(-400, 401):
        candidate = center + delta
        if 0 <= candidate <= 0x7F800000 and ex2_permitted(t, candidate):
            low = candidate if low is None else low
            high = candidate
    if ex2_permitted(t, POS_INF):
        high = POS_INF
    out.update(w for w in (low, high) if w is not None)
    return out


def outcomes(x):
    """Extreme source results for input x."""
    t = binary('mul', binary('mul', x, TWO), LOG2E)
    results = set()
    for e in permitted_exponentials(t):
        denominator = binary('add', e, ONE)
        candidates = reciprocal_candidates(denominator)
        rs = sorted(candidates, key=lambda r: exact(r) if finite(r) else 1 << 200)
        for r in {rs[0], rs[-1], workload.hardware_reciprocal_witness(denominator)}:
            results.add(hardware_word(x, ex2=lambda _t, e=e: e, rcp=lambda _d, r=r: r))
    return results


class TanhHardwarePolicy(unittest.TestCase):
    def test_policy_at_declared_extremes(self):
        rng = random.Random(333)
        values = (0.0, -0.0, 1e-45, 1e-38, 1e-30, 1e-10, 2.0 ** -24, 2.0 ** -21, 1e-6, 1e-4, 1e-3, 0.01, 0.1,
                  0.25, 0.5, 0.549, 0.55, 0.6, 0.75, 0.77, 0.999999, 1.0, 1.5, 2.0, 4.0, 8.0, 9.0, 10.0, 15.0,
                  20.0, 40.0, 43.6, 43.7, 44.0, 44.36, 44.4, 50.0, 60.0, 88.0, 100.0, 1e6, 1.7e38, 3e38)
        xs = [word(v) for v in values] + [word(-v) for v in values]
        xs += [0x7F800000, 0xFF800000, 0x7F7FFFFF, 0xFF7FFFFF, 0x00000001, 0x80000001, 0x007FFFFF, 0x00800000]
        xs += [word(rng.random()) for _ in range(400)]
        xs += [word(rng.uniform(-50, 50)) for _ in range(300)]
        xs += [word(rng.uniform(-1e-3, 1e-3)) for _ in range(100)]
        for x in xs:
            for y in outcomes(x):
                self.assertTrue(hardware_policy_holds(x, y), (hex(x), hex(y)))
            self.assertTrue(hardware_policy_holds(x, workload.reference_word(x, 'hw')), hex(x))

    def test_nan_inputs_give_nan(self):
        for x in (0x7FC00000, 0xFFC12345, 0x7FA12345, 0x7F800001):
            self.assertTrue(all(y & 0x7FFFFFFF > 0x7F800000 for y in outcomes(x)), hex(x))
            self.assertTrue(hardware_policy_holds(x, workload.reference_word(x, 'hw')))

    def test_policy_rejects_out_of_bound_results(self):
        # The bound is tight enough to be meaningful: 2^-18 off tanh fails, a NaN fails.
        x = word(0.5)
        self.assertFalse(hardware_policy_holds(x, word(0.46211715726000974 + 2.0 ** -18)))
        self.assertFalse(hardware_policy_holds(x, 0x7FC00000))
        self.assertFalse(hardware_policy_holds(word(1e-30), word(2.0 ** -18)))


if __name__ == '__main__':
    unittest.main()
