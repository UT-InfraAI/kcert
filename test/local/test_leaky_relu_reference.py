"""Actual nearest-even product ties in the shared activation fixtures."""
from fractions import Fraction
import struct
import unittest

from bench.kernelbench.l1.activation.leaky_relu.workload import SLOPE_BITS, reference_word


def value(raw):
    return Fraction(struct.unpack('<f', struct.pack('<I', raw))[0])


class LeakyReferenceTests(unittest.TestCase):
    def test_pinned_slope_product_is_an_exact_halfway_value(self):
        product = value(0x3FA00000) * value(SLOPE_BITS)
        self.assertEqual(product, (value(0x3C4CCCCC) + value(0x3C4CCCCD)) / 2)
        self.assertEqual(reference_word(0xBFA00000), 0xBC4CCCCC)
        self.assertEqual(reference_word(0x3FA00000), 0x3FA00000)

    def test_second_activation_subnormal_ties_round_to_even(self):
        self.assertEqual(reference_word(4, 0x3E000000, positive=True), 0)
        self.assertEqual(reference_word(12, 0x3E000000, positive=True), 2)
