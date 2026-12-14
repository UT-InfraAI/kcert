"""Finite AWQ reference checks, independent of compiler admission."""
import math
from pathlib import Path
import struct
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from bench.quant.awq_dequantize.suite import dequantize, load, make_caller, pack_lanes, unpack_lanes


class AWQReferenceTests(unittest.TestCase):
    def test_known_pack_order_and_top_bit(self):
        self.assertEqual(pack_lanes(list(range(8))), 0x75316420)
        self.assertEqual(unpack_lanes(0x75316420), list(range(8)))
        self.assertEqual(pack_lanes(list(range(8, 16))), 0xFDB9ECA8)
        self.assertEqual(unpack_lanes(0xFDB9ECA8), list(range(8, 16)))

    def test_storage_rounding_subnormal_and_overflow(self):
        word = pack_lanes([1, 2, 3, 4, 5, 6, 7, 15])
        zero = pack_lanes([0]*8)
        scales = [2**-24]*7+[65504.0]
        result = struct.unpack('<8e', dequantize([word], [zero], scales))
        self.assertEqual(result[:7], tuple(i*2**-24 for i in range(1, 8)))
        self.assertEqual(result[7], math.inf)

    def test_invalid_fixture_inputs(self):
        for lanes in ([0]*7, [0]*7+[16], [0]*7+[-1], [0]*7+[True]):
            with self.assertRaises(ValueError):
                pack_lanes(lanes)
        for word in (-1, 2**32, True):
            with self.assertRaises(ValueError):
                unpack_lanes(word)
        for rows in (-1, 257, True):
            with self.assertRaises(ValueError):
                make_caller(rows)
        with self.assertRaises(ValueError):
            dequantize([0], [], [])
        with self.assertRaises(ValueError):
            dequantize([0], [0], [float('nan')]*8)

    def test_saved_inputs_match_generated_fixture(self):
        for fmt in ('f16', 'f32'):
            _, contract, witness = load(fmt)
            self.assertEqual(witness, make_caller(fmt=fmt))
            self.assertEqual(contract['scalars'], [{'argument': 4, 'lower': 0, 'upper': 256}])
            self.assertEqual(contract['separations'], [[0, 3], [1, 3], [2, 3]])


if __name__ == '__main__':
    unittest.main()
