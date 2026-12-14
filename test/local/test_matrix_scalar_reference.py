"""Independent multiplication oracle and complete caller framing checks."""
import struct
import unittest

from bench.kernelbench.l1.gemm.matrix_scalar.workload import (
    FULL, SCALAR_BITS, compact_caller, dense_caller, expected_allocations, fixture, reference_word)


class MatrixScalarReferenceTests(unittest.TestCase):
    def test_known_products_rounding_and_exceptions(self):
        cases = [(0x3F800000, SCALAR_BITS, SCALAR_BITS),
                 (1, 0x3F000000, 0), (3, 0x3F000000, 2),
                 (0x80000000, 0xBF800000, 0),
                 (0x7F7FFFFF, 0x40000000, 0x7F800000),
                 (0xFF800000, 0xBF800000, 0x7F800000),
                 (0, 0x7F800000, 0x7FC00000),
                 (0x7FA12345, SCALAR_BITS, 0x7FC00000)]
        for left, right, expected in cases:
            with self.subTest(left=left, right=right):
                self.assertEqual(reference_word(left, right), expected)
        self.assertEqual(struct.pack('<f', 3.14), SCALAR_BITS.to_bytes(4, 'little'))

    def test_input_inactive_output_and_tails_remain_exact(self):
        caller = dense_caller(active=5)
        result = expected_allocations(caller)
        self.assertEqual(result[:2], caller['allocations'][:2])
        self.assertEqual(result[2]['bytes'][20:], caller['allocations'][2]['bytes'][20:])
        self.assertEqual(expected_allocations(dense_caller(active=0)), dense_caller(active=0)['allocations'])

    def test_scalar_reads_the_actual_alias(self):
        caller = dense_caller(active=1, words=(0x40000000,), alias_inputs=True)
        output = expected_allocations(caller)[2]['bytes']
        self.assertEqual(bytes(output[:4]), struct.pack('<f', 4.0))

    def test_full_capacity_retains_whole_domain_without_dense_buffers(self):
        text, contract, caller = fixture(FULL)
        self.assertIn(b'memref<1073741824xf32>', text)
        self.assertEqual(contract['scalars'][0]['upper'], FULL)
        self.assertEqual(caller['allocations'][0]['size'], 4294967296+32)
        self.assertEqual(caller['arguments'][3]['integer'], 0)
        self.assertEqual(compact_caller(active=FULL)['arguments'][3]['integer'], FULL)


if __name__ == '__main__':
    unittest.main()
