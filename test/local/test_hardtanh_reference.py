"""Independent clamp edge cases, provenance and full-domain fixture checks."""
import hashlib
import json
from pathlib import Path
import random
import struct
import unittest

from bench.kernelbench.l1.activation.hardtanh.workload import (
    PACKAGE, FULL, EDGE_WORDS, fixture, reference_word,
)


class HardTanhReferenceTests(unittest.TestCase):
    def test_threshold_neighbors_and_exceptional_bits(self):
        expected = {
            0: 0, 0x80000000: 0x80000000,
            0x3F7FFFFF: 0x3F7FFFFF, 0x3F800000: 0x3F800000, 0x3F800001: 0x3F800000,
            0xBF7FFFFF: 0xBF7FFFFF, 0xBF800000: 0xBF800000, 0xBF800001: 0xBF800000,
            1: 1, 0x80000001: 0x80000001,
            0x7F800000: 0x3F800000, 0xFF800000: 0xBF800000,
            0x7FA12345: 0x7FA12345, 0xFFA12345: 0xFFA12345,
        }
        for source, result in expected.items():
            self.assertEqual(reference_word(source), result)

    def test_integer_oracle_agrees_with_independent_finite_comparisons(self):
        generator = random.Random(80)
        for raw in EDGE_WORDS + tuple(generator.getrandbits(32) for _ in range(2000)):
            if raw & 0x7FFFFFFF > 0x7F800000:
                continue
            value = struct.unpack('<f', struct.pack('<I', raw))[0]
            expected = -1.0 if value < -1.0 else 1.0 if value > 1.0 else value
            self.assertEqual(reference_word(raw), struct.unpack('<I', struct.pack('<f', expected))[0])

    def test_full_active_domain(self):
        source, contract, caller = fixture(FULL)
        self.assertIn(f'memref<{FULL}xf32>'.encode(), source)
        self.assertEqual(source.count(b'cmpf ole'), 2)
        self.assertIn(b'%maximum, %lo', source)
        self.assertEqual(contract['scalars'][0]['upper'], FULL)
        self.assertEqual(contract['buffers'][0]['initialized'][0]['length'], ['constant', FULL * 4])
        self.assertEqual([b['alignment'] for b in contract['buffers']], [4, 4])
        self.assertEqual(caller['arguments'][2]['integer'], 0)
        self.assertEqual(caller['allocations'][0]['size'], FULL * 4 + 32)


if __name__ == '__main__':
    unittest.main()
