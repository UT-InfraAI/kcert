"""GELU with the declared fp32-erf-approx/v1 (#398, KernelBench L1 #26): the
derived whole-expression policy holds for every result the declared erf bound
permits, with exact host arithmetic.

Source: Y = RN(RN(0.5 x) * RN(1 + E)), E = erf_approx(z), z = RN(x * a),
a = fl32(M_SQRT1_2) = 0x3F3504F3.
Declared erf bound: |E - erf z| <= 2^-22 |erf z| + 2^-150, and the declared exact
special value E = sign(z) for |z| >= 4.
Policy: |Y - g| <= 2^-23 |g| + 2^-22 min(|x|, 6) + 2^-147, g = 0.5 x (1 + erf(x/sqrt 2)).

For each input, every FP32 word E that meets the declared erf bound is
checked, not only the engine's result; the engine's word is one of them.
"""
import decimal
from fractions import Fraction
import random
import struct
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
import numpy as np
from bench.kernelbench.l1.activation.gelu.workload import EDGE_WORDS, erf_word, reference_word, as_float, bits, ALPHA

RELATIVE = Fraction(1, 1 << 22)
TINY = Fraction(1, 1 << 150)


def exact(raw):
    exponent, fraction = (raw >> 23) & 0xFF, raw & 0x7FFFFF
    if exponent == 0xFF:
        raise ValueError('not finite')
    value = Fraction(fraction, 1 << 149) if exponent == 0 else Fraction((1 << 23) + fraction) * Fraction(2) ** (exponent - 150)
    return -value if raw >> 31 else value


def _pi(context):
    def arctan_inverse(n):
        x = decimal.Decimal(1) / n; x2 = x * x; term = x; total = x; k = 1
        while True:
            term = -term * x2; k += 2
            delta = term / k
            if abs(delta) < decimal.Decimal(10) ** -(context.prec + 5):
                return total
            total += delta
    return 4 * (4 * arctan_inverse(5) - arctan_inverse(239))


def erf_enclosure(value: Fraction):
    sign = -1 if value < 0 else 1
    t = abs(value)
    with decimal.localcontext() as context:
        context.prec = 160
        scale = 2 / _pi(context).sqrt()
        x = decimal.Decimal(t.numerator) / decimal.Decimal(t.denominator)
        if t <= 6:
            x2 = x * x; term = x; total = x; n = 0
            while True:
                n += 1
                term = -term * x2 / n
                delta = term / (2 * n + 1)
                total += delta
                if abs(delta) < decimal.Decimal(10) ** -130 and n > 2 * x2:
                    break
            middle = Fraction(scale * total)
            radius = Fraction(1, 10 ** 100)
        else:
            tail = Fraction((-(x * x)).exp() / (x * _pi(context).sqrt())) + Fraction(1, 10 ** 100)
            middle = 1 - tail / 2
            radius = tail / 2
    lower, upper = middle - radius, middle + radius
    return (lower, upper) if sign > 0 else (-upper, -lower)


def finite_word(raw):
    return (raw >> 23) & 0xFF != 0xFF


def word(value):
    return struct.unpack('<I', struct.pack('<f', value))[0]


def gelu_exact(raw):
    """(lower, upper) bounds on g = 0.5 x (1 + erf(x/sqrt 2))."""
    x = exact(raw)
    with decimal.localcontext() as context:
        context.prec = 160
        argument = (decimal.Decimal(x.numerator) / decimal.Decimal(x.denominator)) / decimal.Decimal(2).sqrt()
        # erf(argument) through the fixture's exact-rational enclosure of the 160-digit decimal.
        lower, upper = erf_enclosure(Fraction(argument))
        slack = Fraction(1, 10 ** 120) * (1 + abs(x))
    values = [Fraction(1, 2) * x * (1 + lower), Fraction(1, 2) * x * (1 + upper)]
    return min(values) - slack, max(values) + slack


def permitted_erf_words(z):
    """Every FP32 word E the declared profile permits: the signed 1 for |z| >= 4 (a declared exact
    special value), otherwise every word with |E - erf z| <= 2^-22 |erf z| + 2^-150 for all erf z
    in the enclosure."""
    if z & 0x7FFFFFFF >= 0x40800000:
        return [0x3F800000 | (z & 0x80000000)]
    lower, upper = erf_enclosure(exact(z))
    smallest = min(abs(lower), abs(upper)) if lower * upper > 0 else Fraction(0)
    center = word(float((lower + upper) / 2))
    out = []
    for candidate in sorted({(base + delta) & 0xFFFFFFFF for base in (center, center ^ 0x80000000)
                             for delta in range(-64, 65)}):
        if not finite_word(candidate):
            continue
        e = exact(candidate)
        if max(abs(e - lower), abs(e - upper)) <= RELATIVE * smallest + TINY:
            out.append(candidate)
    return out


def source_result(x_raw, e_raw):
    with np.errstate(all='ignore'):
        x = as_float(x_raw)
        y = (x * np.float32(0.5)) * (np.float32(1.0) + as_float(e_raw))
    return bits(y)


def policy_holds(x_raw, y_raw):
    if not finite_word(y_raw):
        return False
    x = exact(x_raw)
    lower, upper = gelu_exact(x_raw)
    smallest = min(abs(lower), abs(upper)) if lower * upper > 0 else Fraction(0)
    y = exact(y_raw)
    bound = Fraction(1, 1 << 23) * max(abs(lower), abs(upper)) + Fraction(1, 1 << 22) * min(abs(x), Fraction(6)) + \
        Fraction(1, 1 << 147)
    return max(abs(y - lower), abs(y - upper)) <= bound


def inputs(count=1200, seed=26):
    rng = random.Random(seed)
    words = [w for w in EDGE_WORDS if finite_word(w)]
    words += [word(k / 16777216) for k in rng.sample(range(1 << 24), count // 4)]          # torch.rand
    words += [word(rng.uniform(-8.0, 8.0)) for _ in range(count // 4)]
    words += [word(rng.uniform(-1.0, 1.0) * 2.0 ** rng.randint(-149, 0)) for _ in range(count // 8)]
    words += [word(rng.choice((-1.0, 1.0)) * 2.0 ** rng.uniform(3.0, 127.0)) for _ in range(count // 8)]
    words += [word(s * v) for v in (1.41421354, 1.41421366, 5.656854, 5.6568546, 6.0, 8.48) for s in (1.0, -1.0)]
    return [w for w in words if finite_word(w)]


class GeluErfPolicyTests(unittest.TestCase):
    def test_policy_for_every_permitted_erf_result(self):
        checked = 0
        for raw in inputs():
            with np.errstate(all='ignore'):
                z = bits(as_float(raw) * as_float(ALPHA))
            permitted = permitted_erf_words(z)
            self.assertIn(erf_word(z), permitted, hex(raw))
            self.assertEqual(source_result(raw, erf_word(z)), reference_word(raw))
            for e in permitted:
                self.assertTrue(policy_holds(raw, source_result(raw, e)), (hex(raw), hex(e)))
                checked += 1
        self.assertGreater(checked, 4000)

    def test_policy_meets_the_evaluator_criterion(self):
        for raw in inputs(400, seed=27):
            x = exact(raw)
            lower, upper = gelu_exact(raw)
            bound = Fraction(1, 1 << 23) * max(abs(lower), abs(upper)) + \
                Fraction(1, 1 << 22) * min(abs(x), Fraction(6)) + Fraction(1, 1 << 147)
            criterion = Fraction(1, 10000) + Fraction(1, 10000) * min(abs(lower), abs(upper))
            self.assertLessEqual(bound, criterion / 64, hex(raw))

    def test_special_values(self):
        self.assertEqual(reference_word(0x7F800000), 0x7F800000)
        self.assertEqual(reference_word(0xFF800000), 0x7FC00000)
        self.assertEqual(reference_word(0x7FC12345), 0x7FC00000)
        self.assertEqual(reference_word(0), 0)
        self.assertEqual(reference_word(0x80000000), 0x80000000)


if __name__ == '__main__':
    unittest.main()
