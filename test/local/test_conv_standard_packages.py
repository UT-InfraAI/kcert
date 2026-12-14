"""The standard-convolution packages (#50/#54/#55/#56/#59/#60/#62/#63/#66/#76/#80): generator, oracle, pins."""
import hashlib
import json
import random
import struct
import sys
import unittest
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from bench.kernelbench.l1.conv.conv_standard import workload, reference
from bench.kernelbench.l1.conv.conv_standard.workload import Conv, VARIANTS, ORDER
from bench.kernelbench.l1.conv.conv1d.tf32_workload import tf32_fixture, rna


def word(value):
    return struct.unpack('<I', struct.pack('<f', value))[0]


def floats(words):
    return np.array(words, dtype=np.uint32).view(np.float32).astype(np.float64)


def numpy_conv(g, x, w, b):
    """Independent FP64 convolution of the TF32-rounded operands (zero padding, strided dilated slices)."""
    x = floats([rna(v) for v in x]).reshape(g.batches, g.ic, *g.spatial)
    w = floats([rna(v) for v in w]).reshape(g.oc, g.ic, *g.kernel)
    x = np.pad(x, [(0, 0), (0, 0)] + [(p, p) for p in g.padding])
    out = np.zeros((g.batches, g.oc, *g.out))
    for k in np.ndindex(*g.kernel):
        window = x[(slice(None), slice(None)) + tuple(
            slice(ki * d, ki * d + st * (o - 1) + 1, st) for ki, d, st, o in zip(k, g.dilation, g.stride, g.out))]
        out += np.einsum('bi...,oi->bo...', window, w[(slice(None), slice(None)) + k])
    if g.bias:
        out += floats(b).reshape(1, g.oc, *([1] * g.dims))
    return out.reshape(-1)


class ConvStandardTests(unittest.TestCase):
    def test_one_dimensional_plain_source_is_the_conv1d_tf32_source(self):
        for shape in ((4, 2, 2, 6), (32, 16, 8, 70)):
            rows, oc, ic, length = shape
            g = Conv(rows, oc, ic, (length,), (3,))
            self.assertEqual(workload.fixture(g), tf32_fixture(*shape))

    def test_sources_carry_their_structure(self):
        for problem in ORDER:
            v = VARIANTS[problem]
            text = workload.source(workload.small_shapes(problem)[0]).decode()
            self.assertEqual(text.count('math.fma %wr, %xr, %acc'), 1)
            self.assertEqual('arith.select %inside' in text, any(v['padding']))
            self.assertEqual('arith.remui %shifted_' in text, any(v['padding']))
            self.assertEqual('arith.addf %sum, %bias_value' in text, v['bias'])
            self.assertEqual('%step_' in text, max(v['stride']) > 1)
            self.assertEqual('%dilation_' in text, max(v['dilation']) > 1)

    def test_oracle_matches_an_independent_fp64_convolution(self):
        rng = random.Random(2026)
        for problem in ORDER:
            for g in workload.small_shapes(problem):
                with self.subTest(problem=problem, shape=g.key()):
                    x = [word(rng.uniform(0, 1)) for _ in range(g.inputs)]
                    w = [word(rng.uniform(-0.1, 0.1)) for _ in range(g.weights)]
                    b = [word(rng.uniform(-0.1, 0.1)) for _ in range(g.oc)] if g.bias else None
                    got = floats(reference.conv(g, x, w, b))
                    expected = numpy_conv(g, x, w, b)
                    self.assertEqual(got.shape, expected.shape)
                    # One FP32 rounding per term: well inside terms * 2^-23 relative to the absolute sum.
                    self.assertTrue(np.all(np.abs(got - expected) <= g.terms * 2.0 ** -22 * (1 + np.abs(expected))))

    def test_padded_taps_are_skipped_not_multiplied(self):
        g = workload.small_shapes(80)[0]
        x = [0x7F800000] * g.inputs   # an infinite input would give inf * w; only inside taps may see it
        w = [word(1.0)] * g.weights
        self.assertTrue(all(o == 0x7F800000 for o in reference.conv(g, x, w)))
        w = [0] * g.weights
        self.assertTrue(all(reference.is_nan(o) for o in reference.conv(g, x, w)))
        x = [0] * g.inputs
        w = [0x7F800000] * g.weights  # inf weight * 0 input is NaN at inside taps
        self.assertTrue(all(reference.is_nan(o) for o in reference.conv(g, x, w)))

    def test_original_geometries(self):
        expected = {50: (55, 55), 54: (62, 62, 62), 55: (510, 1022), 56: (508, 250), 59: (254, 254, 10),
                    60: (62, 60, 58), 62: (508, 504), 63: (1022, 1022), 66: (14, 124, 122), 76: (174758,),
                    80: (508, 496)}
        for problem in ORDER:
            self.assertEqual(Conv.original(problem).out, expected[problem])


if __name__ == '__main__':
    unittest.main()
