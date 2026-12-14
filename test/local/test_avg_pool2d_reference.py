import copy
import hashlib
import json
import math
from pathlib import Path
import random
import struct
import unittest

from bench.kernelbench.l1.pool_reduce.avg_pool2d.reference import (
    check_observation, divide, expected_observation, is_nan, output_shape, pool_bits)
from bench.kernelbench.l1.pool_reduce.avg_pool2d.workload import FULL, PACKAGE, SMALL, fixture


def bits(x):
    try:
        return struct.unpack('<I', struct.pack('<f', x))[0]
    except OverflowError:
        return 0xFF800000 if x < 0 else 0x7F800000


class AveragePool2dReferenceTests(unittest.TestCase):
    def test_division_against_independent_host_arithmetic(self):
        rng = random.Random(159)
        pairs = [(rng.getrandbits(32), rng.getrandbits(32)) for _ in range(10000)]
        pairs += [(x, 0x42F20000) for x in (1, 3, 0x007FFFFF, 0x00800000, 0x7F7FFFFF, 0x80000001)]
        for left, right in pairs:
            a = struct.unpack('<f', struct.pack('<I', left))[0]
            b = struct.unpack('<f', struct.pack('<I', right))[0]
            if not math.isfinite(a) or not math.isfinite(b) or b == 0:
                continue
            self.assertEqual(divide(left, right), bits(a/b), (hex(left), hex(right)))

    def test_exceptional_division_and_rounding(self):
        for a, b, expected in [(0, 0xBF800000, 0x80000000), (0x80000000, 0xBF800000, 0),
            (1, 0x40000000, 0), (3, 0x40000000, 2), (0x80000001, 0x40000000, 0x80000000),
            (0x3F800000, 0, 0x7F800000), (0xBF800000, 0, 0xFF800000),
            (0x7F800000, 0xBF800000, 0xFF800000), (0xBF800000, 0x7F800000, 0x80000000),
            (0x7F7FFFFF, 1, 0x7F800000)]:
            self.assertEqual(divide(a, b), expected)
        for a, b in [(0, 0), (0x7F800000, 0xFF800000), (0x7F800001, 0x3F800000)]:
            self.assertTrue(is_nan(divide(a, b)))
        # A rounded reciprocal changes this ordinary finite result by one ULP.
        raw = 0x4411F3B8
        reciprocal = struct.unpack('<f', struct.pack('<I', bits(1/121)))[0]
        value = struct.unpack('<f', struct.pack('<I', raw))[0]
        self.assertEqual(divide(raw, bits(121)), 0x409A6542)
        self.assertEqual(bits(value*reciprocal), 0x409A6541)

    def test_original_shape_and_pinned_inputs(self):
        self.assertEqual(output_shape(FULL[1:]), (186, 186))
        source, contract, witness = fixture(FULL, compact=True)
        self.assertIn(b'arith.divf %sum, %divisor', source)
        self.assertIn(b'memref<4294967296xf32>', source)
        self.assertEqual(contract['scalars'][0]['upper'], 1024)
        self.assertEqual(witness['arguments'][2]['integer'], 0)
        self.assertEqual(witness['allocations'][0]['size'], 17179869184+32)
        self.assertEqual(witness['allocations'][1]['size'], 141705216+32)

    def test_window_order_and_ignored_trailing_coordinates(self):
        words = [bits(1)]*(SMALL[0]*SMALL[1]*SMALL[2])
        expected = pool_bits(words, SMALL)
        self.assertEqual(expected, [bits(1)]*8)
        for c in range(SMALL[0]):
            for y in range(SMALL[1]):
                for x in range(SMALL[2]):
                    if y >= 22 or x >= 22:
                        words[(c*SMALL[1]+y)*SMALL[2]+x] = 0x7FA00001
        self.assertEqual(pool_bits(words, SMALL), expected)
        words = [bits(0)]*121
        words[:3] = [bits(16777216), bits(1), bits(-16777216)]
        self.assertEqual(pool_bits(words, (1, 11, 11)), [0])
        self.assertEqual(pool_bits(words, (1, 11, 11), active=0), [])

    def test_nan_scope_and_full_framing(self):
        _, _, caller = fixture(SMALL)
        expected = expected_observation(caller, SMALL)
        check_observation(expected, expected, 8)
        actual = copy.deepcopy(expected)
        actual['allocations'][1]['bytes'][:4] = struct.pack('<I', 0xFFA00123)
        expected['allocations'][1]['bytes'][:4] = struct.pack('<I', 0x7FC00000)
        check_observation(actual, expected, 8)
        for identity, offset in [(0, 0), (1, 32), (2, 0)]:
            bad = copy.deepcopy(actual); bad['allocations'][identity]['bytes'][offset] ^= 1
            with self.assertRaises(AssertionError):
                check_observation(bad, expected, 8)
        inactive = copy.deepcopy(caller); inactive['arguments'][2]['integer'] = 1
        expected = expected_observation(inactive, SMALL)
        bad = copy.deepcopy(expected); bad['allocations'][1]['bytes'][16] ^= 1
        with self.assertRaises(AssertionError):
            check_observation(bad, expected, 4)


if __name__ == '__main__':
    unittest.main()
