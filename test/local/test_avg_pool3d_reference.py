"""AvgPool3d oracle: padding skips, D/H/W order, exact division by 27, framing and pinned inputs."""
import copy
import hashlib
import json
import unittest

from bench.kernelbench.l1.pool_reduce.avg_pool2d.reference import divide
from bench.kernelbench.l1.pool_reduce.avg_pool3d.large_reference import crosscheck
from bench.kernelbench.l1.pool_reduce.avg_pool3d.reference import (check_observation, divisor, expected_observation,
                                                             output_shape, pool_bits)
from bench.kernelbench.l1.pool_reduce.avg_pool3d.workload import FULL, PACKAGE, SMALL, fixture, value_cases

ONE = dict(window=(1, 1, 3), stride=(1, 1, 1), padding=(0, 0, 0))


class AvgPool3dReferenceTests(unittest.TestCase):
    def test_ordered_sum_then_division(self):
        # (2^24 + 1) + 1 rounds twice to 2^24; the reversed order would give 2^24 + 2.
        self.assertEqual(pool_bits([0x4B800000, 0x3F800000, 0x3F800000], (1, 1, 1, 3), sum_only=True, **ONE),
                         [0x4B800000])
        self.assertEqual(pool_bits([0x3F800000, 0x3F800000, 0x4B800000], (1, 1, 1, 3), sum_only=True, **ONE),
                         [0x4B800001])
        self.assertEqual(pool_bits([0x40400000]*3, (1, 1, 1, 3), **ONE), [0x40400000])
        self.assertEqual(divisor(), 0x41D80000)

    def test_padding_contributes_nothing_and_divisor_counts_it(self):
        words = [0x3F800000]*(4*4*4)
        result = pool_bits(words, (1, 4, 4, 4))
        # The first window sees 2*2*2 valid ones and still divides by 27.
        self.assertEqual(result[0], divide(0x41000000, 0x41D80000))
        # An interior window of a 5-cubed volume sees all 27 values.
        self.assertEqual(pool_bits([0x3F800000]*125, (1, 5, 5, 5))[13], 0x3F800000)
        # All-negative-zero input yields +0 because the carry starts at +0.
        self.assertEqual(set(pool_bits([0x80000000]*64, (1, 4, 4, 4))), {0})

    def test_framing_and_inactive_prefix(self):
        _, _, caller = fixture()
        caller['arguments'][2]['integer'] = 1
        before = copy.deepcopy(caller)
        actual = expected_observation(caller, SMALL)
        self.assertEqual(caller, before)
        for i in (0, 2):
            self.assertEqual(actual['allocations'][i]['bytes'], caller['allocations'][i]['bytes'])
        active_bytes = 36*4
        self.assertEqual(actual['allocations'][1]['bytes'][active_bytes:],
                         caller['allocations'][1]['bytes'][active_bytes:])
        corrupt = copy.deepcopy(actual)
        corrupt['allocations'][1]['bytes'][active_bytes] ^= 1
        with self.assertRaises(AssertionError):
            check_observation(corrupt, actual, 36)

    def test_original_dimensions_and_saved_fixtures(self):
        self.assertEqual(output_shape(FULL[1:]), (64, 64, 128))
        source, contract, witness = fixture(FULL, compact=True)
        self.assertIn(b'memref<2147483648xf32>', source)
        self.assertIn(b'memref<268435456xf32>', source)
        self.assertIn(b'arith.divf %sum, %divisor', source)
        self.assertEqual(contract['scalars'][0]['upper'], 512)
        self.assertEqual(contract['buffers'][0]['initialized'][0]['length'], ['constant', 8589934592])
        self.assertEqual(witness['arguments'][2]['integer'], 0)
        for directory, shape, compact in [(PACKAGE, SMALL, False), (PACKAGE/'full', FULL, True)]:
            s, c, w = fixture(shape, compact=compact)
            self.assertEqual(s, (directory/'source.mlir').read_bytes())
            self.assertEqual(c, json.loads((directory/'contract.json').read_text()))
            self.assertEqual(w, json.loads((directory/'witness.json').read_text()))

    def test_vectorized_oracle_matches_integer_oracle(self):
        self.assertEqual(crosscheck()['status'], 'pass')

    def test_invalid_inputs(self):
        with self.assertRaises(ValueError):
            pool_bits([0], (1, 4, 4, 4))
        with self.assertRaises(ValueError):
            pool_bits([0]*64, (1, 4, 4, 4), 2)
        with self.assertRaisesRegex(ValueError, 'unsigned FP32'):
            pool_bits([-1], (1, 1, 1, 1), window=(1, 1, 1), stride=(1, 1, 1), padding=(0, 0, 0))
        with self.assertRaises(ValueError):
            fixture((0, 5, 6, 8))
        with self.assertRaises(ValueError):
            fixture(FULL)
        with self.assertRaisesRegex(ValueError, 'compact full-capacity'):
            value_cases(FULL)


if __name__ == '__main__':
    unittest.main()
