import struct
import unittest

from bench.kernelbench.l1.pool_reduce.max_pool2d.fixture import fixture
from bench.kernelbench.l1.pool_reduce.max_pool2d.reference import output_shape, pool_bits


def bits(values):
    return list(struct.unpack('<' + str(len(values)) + 'I', struct.pack('<' + str(len(values)) + 'f', *values)))


class Pool2dOracleTests(unittest.TestCase):
    def test_original_output_and_full_caller_domain(self):
        self.assertEqual(output_shape(512, 512), (511, 511))
        source, contract, witness = fixture(2048, 512, 512, compact=True)
        self.assertIn(b'memref<536870912xf32>', source)
        self.assertIn(b'memref<534775808xf32>', source)
        self.assertEqual(contract['scalars'][0], {'argument': 2, 'lower': 0, 'upper': 2048})
        self.assertEqual(contract['buffers'][0]['initialized'][0]['length'], ['constant', 2147483648])
        self.assertEqual(contract['buffers'][1]['initialized'], [])
        self.assertEqual(witness['arguments'][2]['integer'], 0)

    def test_negative_padded_edges_and_corners(self):
        result = pool_bits(bits([-float(i+1) for i in range(20)]), 1, 4, 5)
        self.assertEqual(result, bits([-1, -1, -2, -3, -1, -1, -2, -3, -6, -6, -7, -8]))

    def test_signed_zero_ties_and_last_nan_in_row_major_order(self):
        parameters = {'window': (2, 2), 'padding': (0, 0)}
        self.assertEqual(pool_bits([0x80000000, 0, 0xbf800000, 0xc0000000], 1, 2, 2, **parameters), [0x80000000])
        self.assertEqual(pool_bits([0, 0x80000000, 0xbf800000, 0xc0000000], 1, 2, 2, **parameters), [0])
        self.assertEqual(pool_bits([0x7fc00123, 0x3f800000, 0xffc00456, 0x7f800789], 1, 2, 2, **parameters), [0x7f800789])

    def test_rectangular_stride_dilation_ignores_hole_rows(self):
        values = [100.0 if row % 2 == 0 else -float(row*7+column+1)
                  for row in range(5) for column in range(7)]
        result = pool_bits(bits(values), 1, 5, 7, window=(2, 3), stride=(2, 1),
                           padding=(1, 1), dilation=(2, 1))
        self.assertEqual(len(result), 21)
        self.assertEqual(result[0], bits([-8])[0])
        self.assertEqual(result[7], bits([-8])[0])
        self.assertEqual(result[-1], bits([-27])[0])
        self.assertTrue(all(struct.unpack('<f', struct.pack('<I', value))[0] < 0 for value in result))

    def test_channel_prefixes_do_not_mix_planes(self):
        source_bits = bits([-1]*20 + [2]*20)
        self.assertEqual(pool_bits(source_bits, 0, 4, 5), [])
        self.assertEqual(pool_bits(source_bits, 1, 4, 5), bits([-1]*12))
        self.assertEqual(pool_bits(source_bits, 2, 4, 5), bits([-1]*12 + [2]*12))


if __name__ == '__main__':
    unittest.main()
