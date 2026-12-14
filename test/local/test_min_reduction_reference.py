"""Independent examples for the ordered minimum storage-bit oracle."""
import hashlib
from pathlib import Path
import unittest

from bench.kernelbench.l1.pool_reduce.min_reduction.reference import min_bits


class MinReferenceTests(unittest.TestCase):
    def test_distinct_minimum_at_each_row_and_strided_column(self):
        bits = [0xc0800000, 0x3f800000, 0x3f800000, 0x3f800000,
                0x3f800000, 0xc0400000, 0x3f800000, 0x3f800000,
                0x3f800000, 0x3f800000, 0xc0000000, 0x3f800000,
                0x3f800000, 0x3f800000, 0x3f800000, 0xbf800000]
        self.assertEqual(min_bits(bits, 1), [0xc0800000, 0xc0400000, 0xc0000000, 0xbf800000])

    def test_first_nan_keeps_original_payload_and_sign(self):
        self.assertEqual(min_bits([0x3f800000, 0xffa00123, 0x7fc00456, 0xff800000],
                                  1, rows=4, columns=1, pitch=4), [0xffa00123])

    def test_first_zero_empty_active_and_one_row(self):
        bits = [0x80000000, 0, 0, 0x80000000]
        self.assertEqual(min_bits(bits, 1, rows=2, columns=2, pitch=4), [0x80000000, 0])
        self.assertEqual(min_bits(bits, 0, rows=2, columns=2, pitch=4), [])
        self.assertEqual(min_bits(bits, 1, rows=1, columns=2, pitch=4), [0x80000000, 0])


if __name__ == "__main__":
    unittest.main()
