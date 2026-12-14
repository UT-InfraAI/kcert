"""Independent rounding, source provenance, and unchanged full-shape domain."""
import hashlib
import json
import random
import struct
import unittest

from bench.kernelbench.l1.activation.hardsigmoid.workload import (
    PACKAGE, FULL, EDGE_WORDS, ONE_SIXTH_BITS, fixture, reference_word,
)


def f32(value):
    return struct.unpack('<f', struct.pack('<f', value))[0]


def word(value):
    return struct.unpack('<I', struct.pack('<f', value))[0]


class HardSigmoidReferenceTests(unittest.TestCase):
    def test_endpoints_neighbors_and_exceptional_values(self):
        for raw in (0, 0x80000000):
            self.assertEqual(reference_word(raw), 0x3F000000)
        for raw in (0xC0400000, 0xC0400001, 0xFF800000, 0xFF7FFFFF):
            self.assertEqual(reference_word(raw), 0)
        for raw in (0x40400000, 0x40400001, 0x7F800000, 0x7F7FFFFF):
            self.assertEqual(reference_word(raw), 0x3F800000)
        for raw in (0x7FC12345, 0xFFC12345, 0x7FA12345, 0xFFA12345):
            self.assertEqual(reference_word(raw), 0x7FC00000)
        self.assertGreater(reference_word(0xC03FFFFF), 0)

    def test_pinned_reciprocal_multiplication_is_distinct_from_division(self):
        self.assertEqual(ONE_SIXTH_BITS, word(1 / 6))
        self.assertEqual(reference_word(word(0.125)), 0x3F055556)
        self.assertEqual(word(f32(0.125 + 3) / 6), 0x3F055555)

    def test_integer_oracle_against_separately_rounded_binary64(self):
        generator = random.Random(120)
        reciprocal = struct.unpack('<f', struct.pack('<I', ONE_SIXTH_BITS))[0]
        for raw in EDGE_WORDS + tuple(generator.getrandbits(32) for _ in range(3000)):
            if raw & 0x7FFFFFFF > 0x7F800000:
                continue
            value = struct.unpack('<f', struct.pack('<I', raw))[0]
            shifted = f32(value + 3)
            expected = word(max(0.0, min(6.0, shifted)) * reciprocal)
            self.assertEqual(reference_word(raw), expected, hex(raw))

    def test_original_shape(self):
        source, contract, caller = fixture(FULL)
        self.assertIn(f'memref<{FULL}xf32>'.encode(), source)
        self.assertEqual(FULL, 1610612736)
        self.assertEqual(source.count(b'arith.addf'), 1)
        self.assertEqual(source.count(b'arith.mulf'), 1)
        self.assertNotIn(b'arith.divf', source)
        self.assertEqual(contract['scalars'][0]['upper'], FULL)
        self.assertEqual(contract['buffers'][0]['initialized'][0]['length'], ['constant', 6442450944])
        self.assertEqual(caller['arguments'][2]['integer'], 0)
        self.assertEqual(caller['allocations'][0]['size'], FULL * 4 + 32)


if __name__ == '__main__':
    unittest.main()
