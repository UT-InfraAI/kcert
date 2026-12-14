import random
import struct
import unittest
from bench.kernelbench.l1.pool_reduce.avg_pool1d.reference import add, eighth, is_nan, pool_words
from bench.kernelbench.l1.pool_reduce.avg_pool1d.workload import fixture, FULL


def value(raw):
    return struct.unpack('<f', struct.pack('<I', raw))[0]


def bits(x):
    try:
        return struct.unpack('<I', struct.pack('<f', x))[0]
    except OverflowError:
        return 0xFF800000 if x < 0 else 0x7F800000


class AveragePoolReferenceTests(unittest.TestCase):
    def test_independent_finite_rne_crosscheck(self):
        rng = random.Random(123)
        for _ in range(3000):
            a, b = rng.getrandbits(32), rng.getrandbits(32)
            if a & 0x7F800000 == 0x7F800000 or b & 0x7F800000 == 0x7F800000:
                continue
            self.assertEqual(add(a, b), bits(value(a) + value(b)))
            self.assertEqual(eighth(a), bits(value(a) / 8))

    def test_rounding_exceptional_and_padding_edges(self):
        self.assertEqual(add(0x80000000, 0x80000000), 0x80000000)
        self.assertEqual(add(0, 0x80000000), 0)
        self.assertEqual(add(0x3F800000, 0x33800000), 0x3F800000)
        self.assertEqual(add(0x3F800001, 0x33800000), 0x3F800002)
        self.assertEqual(add(0x7F7FFFFF, 0x7F7FFFFF), 0x7F800000)
        self.assertTrue(is_nan(add(0x7F800000, 0xFF800000)))
        self.assertTrue(is_nan(add(0x7FA12345, 0)))
        self.assertEqual(eighth(0x80000001), 0x80000000)
        self.assertEqual(pool_words([0x3F800000] * 8, 8, 1),
                         [bits(n / 8) for n in (4, 5, 6, 7, 8, 7, 6, 5, 4)])
        self.assertEqual(pool_words([0x80000000] * 8, 8, 1), [0] * 9)

    def test_original_shape_contract_retains_complete_domain(self):
        source, contract, caller = fixture(*FULL, compact=True)
        self.assertIn(b'memref<536870912xf32>', source)
        self.assertIn(b'memref<536879104xf32>', source)
        self.assertEqual(contract['scalars'][0]['upper'], 8192)
        self.assertEqual(caller['arguments'][2]['integer'], 0)
        self.assertEqual(contract['buffers'][0]['initialized'][0]['length'][1], 2147483648)


if __name__ == '__main__':
    unittest.main()
