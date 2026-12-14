"""Independent Swish traces, upstream provenance and the source-bound error budget."""
from fractions import Fraction
import hashlib
import json
import math
import random
import struct
import sys
from pathlib import Path
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / 'bench/common/fp32_fixtures'))
from bench.kernelbench.l1.activation.swish.workload import (
    PACKAGE, FULL, EDGE_WORDS, as_float, bits, fixture, reference_word, approx_exp, approx_div,
)
from bench.kernelbench.l1.activation.swish.oracle import Oracle
from fp32_approx_fixtures import exp_trace, div_trace, exact, exp_decimal


def word(value):
    return struct.unpack('<I', struct.pack('<f', value))[0]


class SwishReferenceTests(unittest.TestCase):
    def test_package_traces_equal_the_shared_approximate_fixtures(self):
        generator = random.Random(332)
        words = list(EDGE_WORDS) + [generator.getrandbits(32) for _ in range(20000)]
        for raw in words:
            self.assertEqual(approx_exp(raw), exp_trace(raw), hex(raw))
            self.assertEqual(approx_div(0x3F800000, raw), div_trace(0x3F800000, raw), hex(raw))

    def test_exceptional_and_saturated_inputs(self):
        self.assertEqual(reference_word(0), 0)
        self.assertEqual(reference_word(0x80000000), 0x80000000)
        self.assertEqual(reference_word(0x7F800000), 0x7F800000)
        self.assertEqual(reference_word(0xFF800000), 0x7FC00000)  # -inf * 0
        for raw in (0x7FC12345, 0xFFC12345, 0x7FA12345, 0xFFA12345):
            self.assertEqual(reference_word(raw), 0x7FC00000)
        # exp(-x) flushes to +0 below the declared threshold: the output is x times the quotient 1/1.
        self.assertEqual(approx_exp(0xC2D00000), 0)
        # exp(-x) is infinite: the reciprocal class is +0 and the output is a signed zero.
        self.assertEqual(reference_word(0xC2D00000), 0x80000000)

    def test_declared_bounds_imply_the_evaluator_criterion(self):
        """|Y - x*sigmoid(x)| <= 6e-7*|x*sigmoid(x)| + 2^-20*|x|*s*(1-s) + tiny, checked exactly."""
        peak = max(abs(x) / (1 + math.exp(-x)) / (1 + math.exp(x))
                   for x in (i / 1000 for i in range(-20000, 20001)))
        self.assertLess(peak, 0.2241)
        generator = random.Random(25)
        samples = [word(k / 16777216) for k in generator.sample(range(1 << 24), 4000)]
        samples += [generator.getrandbits(32) for _ in range(4000)]
        samples += [word(generator.uniform(-100, 100)) for _ in range(4000)]
        for raw in samples:
            if (raw >> 23) & 0xFF == 0xFF:
                continue
            x = exact(raw)
            if abs(x) > 100:
                continue
            reference = x / (1 + exp_decimal(-x))
            y = exact(reference_word(raw))
            budget = Fraction(6, 10**7) * abs(reference) + Fraction(2241, 10**4) / (1 << 20) + Fraction(1, 1 << 100)
            self.assertLessEqual(abs(y - reference), budget, hex(raw))
            self.assertLessEqual(abs(reference - y), Fraction(1, 10**4) + Fraction(1, 10**4) * abs(y))

    def test_full_fixture(self):
        source, contract, witness = fixture(FULL)
        self.assertIn(b'memref<1610612736xf32>', source)
        self.assertIn(b'{kcert.arithmetic = "fp32-exp-approx/v1"}', source)
        self.assertIn(b'{kcert.arithmetic = "fp32-div-approx/v1"}', source)
        self.assertEqual(contract['scalars'][0]['upper'], FULL)
        self.assertEqual(witness['arguments'][2]['integer'], 0)


if __name__ == '__main__':
    unittest.main()
