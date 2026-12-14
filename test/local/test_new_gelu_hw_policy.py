"""NewGELU with the declared hardware profiles (#335, #370): the derived
whole-expression policy holds for every permitted hardware result, with exact
host arithmetic.

Source: Y = RN(RN(0.5 x) * RN(2 r)), r = hw_rcp(D), D = RN(E + 1),
E = hw_ex2(RN(w * log2 e)), w = RN(-2 RN(K0 RN(x + RN(K1 RN(RN(x x) x))))).
Policy: |Y - y*| <= 2^-19 (1 + |z*| (1 - s*)) |y*| + 2^-110 with
z* = sqrt(2/pi)(x + 0.044715 x^3), s* = 1/(1 + exp(-2 z*)), y* = x s*.

t is a strict function of x. For every permitted E, D lies between the words
D(E_min) and D(E_max), and every word in between is checked. For each D, Y is
monotone in r (RN(2r) and RN(h q) are monotone), so the smallest and largest
permitted reciprocals bound every source result for that D. Both are checked,
as are the model's witnesses.
"""
import random
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / 'bench/common/fp32_fixtures'))
from fp32_hw_approx_fixtures import ex2_permitted, reciprocal_candidates, exact, finite, word, POS_INF
from bench.kernelbench.l1.activation.new_gelu import workload
from bench.kernelbench.l1.activation.new_gelu.workload import (hardware_policy_holds, hardware_word, f32, bits,
                                                          K0, K1, LOG2E, MINUS_TWO)
import numpy as np

ONE = 0x3F800000


def exponent_argument(x):
    with np.errstate(all='ignore'):
        xs = f32(x)
        z = (xs + ((xs * xs) * xs) * f32(K1)) * f32(K0)
        return bits((z * f32(MINUS_TWO)) * f32(LOG2E))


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


def denominators(t):
    """Every D = RN(E + 1) word for a permitted E (all words between the extremes)."""
    ds = sorted({bits(f32(e) + np.float32(1)) for e in permitted_exponentials(t) if e & 0x7FFFFFFF <= 0x7F800000})
    if not ds:
        return [0x7FC00000]
    assert ds[-1] - ds[0] < 4096, (hex(t), hex(ds[0]), hex(ds[-1]))
    return list(range(ds[0], ds[-1] + 1))


def outcomes(x):
    """Extreme source results for input x."""
    results = set()
    for d in denominators(exponent_argument(x)):
        candidates = reciprocal_candidates(d)
        rs = sorted(candidates, key=lambda r: exact(r) if finite(r) else 1 << 200)
        for r in {rs[0], rs[-1], workload.bits(np.float32(1) / f32(d)) if finite(d) else rs[0]}:
            results.add(trace_with_denominator(x, d, r))
    return results


def trace_with_denominator(x, d, r):
    """The rest of the source after D: Y = RN(RN(0.5 x) * RN(2 r))."""
    with np.errstate(all='ignore'):
        y = (f32(x) * np.float32(0.5)) * (np.float32(2) * f32(r))
    w = bits(y)
    return 0x7FC00000 if w & 0x7FFFFFFF > 0x7F800000 else w


class NewGeluHardwarePolicy(unittest.TestCase):
    def test_policy_at_declared_extremes(self):
        rng = random.Random(335)
        values = (0.0, 1e-45, 1e-40, 1e-38, 2.0 ** -64, 2.0 ** -63, 1e-19, 1e-10, 2.0 ** -24, 1e-6, 1e-3, 0.01,
                  0.1, 0.25, 0.5, 0.75, 0.999999, 1.0, 1.5, 2.0, 3.0, 4.0, 5.0, 6.0, 8.0, 9.0, 9.5, 9.8, 9.9, 9.95,
                  10.0, 10.05, 10.1, 10.5, 11.0, 12.0, 20.0, 100.0, 1e4, 1e6, 1e10, 6.9e12, 7e12, 1e13, 1e19,
                  1.9e19, 1e30, 1.7e38, 3e38)
        xs = [word(v) for v in values] + [word(-v) for v in values]
        xs += [0x80000000, 0x7F7FFFFF, 0xFF7FFFFF, 0x00000001, 0x80000001, 0x007FFFFF, 0x807FFFFF, 0x00800000]
        xs += list(workload.EDGE_WORDS)
        xs += [word(rng.random()) for _ in range(400)]                          # torch.rand domain
        xs += [word(k / 16777216) for k in rng.sample(range(1 << 24), 200)]
        xs += [word(rng.uniform(-12, 12)) for _ in range(400)]
        xs += [word(rng.uniform(-11, -9)) for _ in range(200)]                 # exp(w) near overflow
        xs += [word(rng.uniform(-1e-3, 1e-3)) for _ in range(100)]
        for x in xs:
            for y in outcomes(x):
                self.assertTrue(hardware_policy_holds(x, y), (hex(x), hex(y)))
            self.assertTrue(hardware_policy_holds(x, workload.hardware_reference_word(x)), hex(x))

    def test_special_inputs(self):
        for x in (0x7FC00000, 0xFFC12345, 0x7FA12345, 0x7F800001):
            self.assertTrue(all(y & 0x7FFFFFFF > 0x7F800000 for y in outcomes(x)), hex(x))
        self.assertTrue(all(y == 0x7F800000 for y in outcomes(0x7F800000)))
        self.assertTrue(all(y & 0x7FFFFFFF > 0x7F800000 for y in outcomes(0xFF800000)))
        self.assertEqual(workload.hardware_reference_word(0), 0)
        self.assertEqual(workload.hardware_reference_word(0x80000000), 0x80000000)

    def test_model_matches_generic_trace(self):
        # hardware_word with explicit witness callbacks equals the default model.
        rng = random.Random(1335)
        for x in [rng.getrandbits(32) for _ in range(300)] + list(workload.EDGE_WORDS):
            rcp = lambda d: bits(np.float32(1) / f32(d))
            self.assertEqual(hardware_word(x, rcp=rcp) if (x & 0x7FFFFFFF) <= 0x7F800000 else 0x7FC00000,
                             workload.hardware_reference_word(x), hex(x))

    def test_policy_rejects_out_of_bound_results(self):
        x = word(0.5)
        star = 0.3457140497              # 0.5 * 0.5 * (1 + tanh(0.39894228 * 1.0055894))
        self.assertTrue(hardware_policy_holds(x, workload.hardware_reference_word(x)))
        self.assertFalse(hardware_policy_holds(x, word(star + 2.0 ** -17)))
        self.assertFalse(hardware_policy_holds(x, 0x7FC00000))
        self.assertFalse(hardware_policy_holds(word(-20.0), word(1e-30)))


if __name__ == '__main__':
    unittest.main()
