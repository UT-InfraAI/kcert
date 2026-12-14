import struct
import unittest
from bench.kernelbench.l1.pool_reduce.max_pool1d.reference import pool_bits, output_length
from bench.kernelbench.l1.pool_reduce.max_pool1d.fixture import fixture


class PoolTests(unittest.TestCase):
    def test_original_output_length(self):
        self.assertEqual(output_length(65536), 65523)
        self.assertEqual(output_length(14), 1)

    def test_padding_and_dilation(self):
        bits = [struct.unpack('<I', struct.pack('<f', -float(i+1)))[0] for i in range(24)]
        result = pool_bits(bits, 1, 24)
        self.assertEqual(result[0], bits[2])  # positions 0 and 1 are dilation holes
        self.assertEqual(result[-1], bits[6])
        self.assertEqual(len(result), 11)

    def test_zero_ties_and_last_nan(self):
        self.assertEqual(pool_bits([0x80000000, 0], 1, 2, 2, 1, 0, 1), [0x80000000])
        self.assertEqual(pool_bits([0, 0x80000000], 1, 2, 2, 1, 0, 1), [0])
        self.assertEqual(pool_bits([0x7f800001, 0x3f800000, 0xffc00003], 1, 3, 3, 1, 0, 1), [0xffc00003])
        self.assertEqual(pool_bits([0xff800000]*14, 1, 14), [0xff800000])

    def test_full_domain_and_compact_probe(self):
        source, contract, witness = fixture(12288, 65536, compact=True)
        self.assertIn(b'memref<805306368xf32>', source)
        self.assertIn(b'memref<805146624xf32>', source)
        self.assertEqual(contract['scalars'][0]['upper'], 12288)
        self.assertEqual(witness['arguments'][2]['integer'], 0)
        self.assertEqual(contract['buffers'][0]['initialized'][0]['length'], ['constant', 3221225472])


if __name__ == '__main__': unittest.main()
