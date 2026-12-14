import hashlib
import json
import random
import struct
import unittest

import numpy as np

from bench.kernelbench.l1.conv.depthwise_conv2d.reference import (
    QNAN, depthwise, fma, is_nan, multiply_then_add)
from bench.kernelbench.l1.conv.depthwise_conv2d.workload import PACKAGE, UPSTREAM, fixture, pinned_problem


def f32(bits):
    return np.frombuffer(struct.pack('<I', bits), dtype='<f4')[0]


def bits(x):
    return int(np.asarray(x, dtype='<f4').view('<u4'))


def round_to_odd_fma(a, b, c):
    """Host FP64 exact product, TwoSum and round-to-odd, then one FP32 rounding."""
    p = np.float64(f32(a)) * np.float64(f32(b))
    z = np.float64(f32(c))
    with np.errstate(all='ignore'):
        s = p + z
        bp = s - z
        lo = (p - (s - bp)) + (z - bp)
        if np.isfinite(s) and lo != 0 and not int(np.asarray(s).view(np.int64)) & 1:
            s = np.nextafter(s, np.inf if lo > 0 else -np.inf)
        return bits(np.float32(s))


class DepthwiseReferenceTests(unittest.TestCase):
    def test_two_rounding_control_against_numpy(self):
        rng = random.Random(269)
        with np.errstate(all='ignore'):
            for _ in range(20000):
                a, b, c = (rng.getrandbits(32) for _ in range(3))
                expected = bits(f32(a) * f32(b) + f32(c))
                got = multiply_then_add(a, b, c)
                if is_nan(expected):
                    self.assertTrue(is_nan(got))
                else:
                    self.assertEqual(got, expected, (hex(a), hex(b), hex(c)))

    def test_fma_against_round_to_odd(self):
        rng = random.Random(82)
        triples = [tuple(rng.getrandbits(32) for _ in range(3)) for _ in range(20000)]
        # Narrow exponents make cancellation and fused rounding frequent.
        narrow = lambda: (rng.getrandbits(1) << 31) | ((rng.randrange(100, 140)) << 23) | rng.getrandbits(23)
        triples += [(narrow(), narrow(), narrow()) for _ in range(20000)]
        differs = 0
        for a, b, c in triples:
            expected = round_to_odd_fma(a, b, c)
            got = fma(a, b, c)
            if is_nan(expected):
                self.assertTrue(is_nan(got))
            else:
                self.assertEqual(got, expected, (hex(a), hex(b), hex(c)))
                differs += got != multiply_then_add(a, b, c)
        self.assertGreater(differs, 1000)

    def test_exceptional_fma(self):
        one, inf, ninf = 0x3F800000, 0x7F800000, 0xFF800000
        for a, b, c, expected in [
                (0x80000000, one, 0, 0), (0x80000000, one, 0x80000000, 0x80000000),
                (0x80000000, 0x80000000, 0x80000000, 0), (one, 0xBF800000, one, 0),
                (inf, 0, 0, QNAN), (0, ninf, one, QNAN), (inf, one, ninf, QNAN),
                (inf, 0xBF800000, 0, ninf), (one, one, inf, inf), (QNAN, 0, 0, QNAN),
                (0x7F7FFFFF, 0x40000000, 0, inf), (1, 0x3F000000, 0, 0), (3, 0x3F000000, 0, 2),
                (0x80000001, 0x3F000000, 0, 0x80000000)]:
            got = fma(a, b, c)
            if is_nan(expected):
                self.assertTrue(is_nan(got))
            else:
                self.assertEqual(got, expected, (hex(a), hex(b), hex(c)))

    def test_window_order_and_channel_mapping(self):
        rng = random.Random(3)
        inputs = [bits(np.float32(rng.uniform(0, 1))) for _ in range(4 * 5 * 6)]
        weights = [bits(np.float32(rng.uniform(-1, 1))) for _ in range(18)]
        out = depthwise(inputs, weights, 4, 2, 5, 6)
        self.assertEqual(len(out), 4 * 3 * 4)
        p, oh, ow = 3, 2, 1
        acc = 0
        for kh in range(3):
            for kw in range(3):
                acc = fma(weights[9 + 3 * kh + kw], inputs[p * 30 + (oh + kh) * 6 + ow + kw], acc)
        self.assertEqual(out[p * 12 + oh * 4 + ow], acc)

    def test_package_matches_generator_and_pins(self):
        source, contract, witness = fixture(4, 2, 5, 6)
        self.assertEqual((PACKAGE / 'source.mlir').read_bytes(), source)
        self.assertEqual(json.loads((PACKAGE / 'contract.json').read_text()), contract)
        self.assertEqual(json.loads((PACKAGE / 'witness.json').read_text()), witness)


if __name__ == '__main__':
    unittest.main()
