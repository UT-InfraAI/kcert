"""Independent Softplus traces, upstream provenance and the source-bound error budget (#360)."""
import decimal
from fractions import Fraction
import hashlib
import json
import random
import struct
import sys
from pathlib import Path
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from bench.kernelbench.l1.activation.softplus.workload import (
    EDGE_WORDS, PACKAGE, as_float, contract, fixture, is_nan, reference_word, small_witness, source_text,
)
from bench.kernelbench.l1.activation.softplus.oracle import Oracle, fixture_trace

# |y - softplus(x)| <= 2^-19 (1 + 2^-18) softplus(x) for finite -87 <= x <= 20.
RELATIVE = Fraction(1, 1 << 19) * (1 + Fraction(1, 1 << 18))
UNDERFLOW_ABSOLUTE = Fraction(1, 1 << 125)


def word(value):
    return struct.unpack('<I', struct.pack('<f', value))[0]


def exact(raw):
    """Exact rational value of a finite FP32 word."""
    exponent, fraction = (raw >> 23) & 0xFF, raw & 0x7FFFFF
    value = (Fraction(fraction, 1 << 149) if exponent == 0 else
             Fraction((1 << 23) + fraction) * Fraction(2) ** (exponent - 150))
    return -value if raw >> 31 else value


def softplus(value: Fraction):
    """ln(1 + exp(value)) to 60 significant digits."""
    with decimal.localcontext() as context:
        context.prec = 60
        x = decimal.Decimal(value.numerator) / decimal.Decimal(value.denominator)
        return Fraction((1 + x.exp()).ln())


def samples(seed=360, count=3000):
    rng = random.Random(seed)
    words = list(EDGE_WORDS)
    words += [word(k / 16777216) for k in rng.sample(range(1 << 24), count)]
    words += [word(rng.uniform(-90.0, 25.0)) for _ in range(count)]
    words += [rng.getrandbits(32) for _ in range(count)]
    for centre in (0x41A00000, 0xC2AE0000, 0x00000000, 0x80000000):
        words += [(centre + d) & 0xFFFFFFFF for d in range(-64, 65)]
    return words


class SoftplusReferenceTests(unittest.TestCase):
    def test_committed_fixture(self):
        source, source_contract, witness = fixture()
        self.assertEqual(source, source_text())
        self.assertEqual(source_contract, json.loads((PACKAGE / 'contract.json').read_text()))
        self.assertEqual(source_contract, contract())
        self.assertEqual(witness, small_witness())
        self.assertIn(b'arith.cmpf ogt, %x, %threshold', source)
        self.assertIn(b'"fp32-exp-approx/v1"', source)
        self.assertIn(b'"fp32-log1p-approx/v1"', source)

    def test_trace_matches_shared_fixture_traces(self):
        shared = fixture_trace()
        for raw in samples(count=1000):
            self.assertEqual(reference_word(raw), shared(raw), f'{raw:08x}')

    def test_exceptional_values(self):
        self.assertEqual(reference_word(0x7F800000), 0x7F800000)            # +inf
        self.assertEqual(reference_word(0xFF800000), 0)                     # -inf -> +0
        self.assertEqual(reference_word(0x41A00001), 0x41A00001)            # just above 20: identity
        # 20 itself takes log1p(exp(20)) = 20 + 2.1e-9, which rounds to 20; 10 shows the log side.
        self.assertEqual(reference_word(0x41A00000), 0x41A00000)
        self.assertNotEqual(reference_word(0x41200000), 0x41200000)
        self.assertEqual(reference_word(0x7F7FFFFF), 0x7F7FFFFF)            # largest finite: identity
        for nan in (0x7FC00000, 0xFFC00000, 0x7FA12345, 0xFFA12345):
            self.assertEqual(reference_word(nan), 0x7FC00000)
        # Both zeros give ln 2 (PyTorch: log1p(exp(+-0)) = log1p(1)).
        self.assertEqual(reference_word(0), reference_word(0x80000000))
        self.assertLess(abs(float(as_float(reference_word(0))) - 0.6931471805599453), 2e-7)

    def test_source_bound(self):
        """The whole-expression bound stated in the package numerical policy."""
        worst = Fraction(0)
        for raw in samples():
            if is_nan(raw) or raw & 0x7FFFFFFF == 0x7F800000:
                continue
            x = exact(raw)
            y = reference_word(raw)
            if x > 20:
                self.assertEqual(y, raw)
                continue
            self.assertFalse(is_nan(y) or y & 0x7FFFFFFF == 0x7F800000, f'{raw:08x}')
            reference = softplus(x)
            error = abs(exact(y) - reference)
            if x < -87:
                self.assertEqual(y, 0)
                self.assertLessEqual(reference, UNDERFLOW_ABSOLUTE)
            else:
                self.assertLessEqual(error, RELATIVE * reference, f'{raw:08x}')
                worst = max(worst, error / reference)
            # The pinned evaluator criterion against the exact function.
            self.assertLessEqual(error, Fraction(1, 10000) + Fraction(1, 10000) * reference)
        self.assertLess(worst, Fraction(1, 1 << 21))


if __name__ == '__main__':
    unittest.main()
