"""Swish with the declared hardware profiles (#370): the derived numerical policy
holds at the extremes of every declared set, with exact host arithmetic.

Source: Y = x * (1 / (1 + exp(-x))) with fp32-exp-hw/v1 and fp32-div-hw/v1.
Policy: |Y - y*| <= (2^-19 + 2^-23 |x| sigma(-x)) |y*| + 2^-110 with
y* = x / (1 + exp(-x)). Every strict operation is monotone in the declared
result it consumes, so the extreme permitted exponential and reciprocal words
bound every source result; both extremes and the model reference are checked.
"""
import decimal
from fractions import Fraction
import math
import random
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'bench/common/fp32_fixtures'))
from fp32_hw_approx_fixtures import (ex2_permitted, rcp_permitted, exp_reference, div_reference, mul_rn, div_rn,
                                     reciprocal_candidates, exact, finite, is_nan, word, LOG2E, ONE, POS_INF)

decimal.getcontext().prec = 80
D = decimal.Decimal
ADD_ONE = 0x3F800000


def add_rn(a, b):
    import numpy as np
    from fp32_approx_fixtures import as_float, bits
    with np.errstate(all='ignore'):
        return bits(np.float32(as_float(a)) + np.float32(as_float(b)))


def permitted_exponentials(n):
    """Smallest and largest permitted ex2.approx.f32 results for t = mul.rn(n, L), plus the model reference."""
    t = mul_rn(n, LOG2E)
    value = float(exact(t)) if finite(t) else None
    out = {exp_reference(n)}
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


def policy_holds(x, y):
    xv = exact(x)
    exact_value = D(xv.numerator) / D(xv.denominator)
    if exact_value > 1000:
        star, sigma = exact_value, D(0)          # exp(-x) < 10^-400: below the 80-digit resolution
    elif exact_value < -1000:
        star, sigma = D(0), D(1)                 # |y*| < 10^-400
    else:
        star = exact_value / (1 + (-exact_value).exp())
        sigma = 1 / (1 + exact_value.exp())
    if not finite(y):
        return False
    error = abs(D(exact(y).numerator) / D(exact(y).denominator) - star)
    bound = (D(2) ** -19 + D(2) ** -23 * abs(exact_value) * sigma) * abs(star) + D(2) ** -110
    return error <= bound


def outcomes(x):
    """Extreme source results for input x."""
    n = mul_rn(x, 0xBF800000)
    results = set()
    for e in permitted_exponentials(n):
        denominator = add_rn(ADD_ONE, e)
        candidates = reciprocal_candidates(denominator)
        rs = sorted(candidates, key=lambda r: exact(r) if finite(r) else Fraction(1 << 200))
        for r in {rs[0], rs[-1], div_rn(ONE, denominator)}:
            results.add(mul_rn(x, mul_rn(ONE, r)))
    return results


class SwishHardwarePolicy(unittest.TestCase):
    def test_policy_at_declared_extremes(self):
        rng = random.Random(370)
        xs = [word(v) for v in (0.0, 1e-30, 0.5, 0.999999, 1.0, 2.0, 10.0, 20.0, 87.0, 88.0, 89.0, 100.0, 1e6, 3e38,
                                -1e-30, -0.5, -1.0, -10.0, -20.0, -80.0, -86.0, -87.0, -87.5, -88.0, -88.5, -88.7,
                                -88.73, -88.8, -89.0, -100.0, -104.0, -1e6, -3e38)]
        xs += [word(rng.random()) for _ in range(300)]
        xs += [word(rng.uniform(-90, 90)) for _ in range(300)]
        for x in xs:
            for y in outcomes(x):
                self.assertTrue(policy_holds(x, y), (hex(x), hex(y)))
            self.assertTrue(policy_holds(x, mul_rn(x, div_reference(ONE, add_rn(ADD_ONE, exp_reference(mul_rn(x, 0xBF800000)))))))


if __name__ == '__main__':
    unittest.main()
