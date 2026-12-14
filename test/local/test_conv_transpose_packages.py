"""The transposed-convolution packages (17 KernelBench L1 problems, #431): generator, oracle, pins."""
import difflib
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
from bench.kernelbench.l1.conv.conv_transpose_common import workload, reference
from bench.kernelbench.l1.conv.conv_transpose_common.workload import ConvTranspose, VARIANTS, ORDER
from bench.kernelbench.l1.conv.conv_standard import workload as standard
from bench.kernelbench.l1.conv.conv1d.tf32_workload import rna


def word(value):
    return struct.unpack('<I', struct.pack('<f', value))[0]


def floats(words):
    return np.array(words, dtype=np.uint32).view(np.float32).astype(np.float64)


def numpy_conv_transpose(g, x, w):
    """Independent FP64 scatter form of the transposed convolution (PyTorch definition) of the rounded operands."""
    x = floats([rna(v) for v in x]).reshape(g.batches, g.groups, g.icg, *g.spatial)
    w = floats([rna(v) for v in w]).reshape(g.groups, g.icg, g.ocg, *g.kernel)
    full = [(L - 1) * s + d * (k - 1) + 1 + q for L, s, d, k, q in
            zip(g.spatial, g.stride, g.dilation, g.kernel, g.output_padding)]
    out = np.zeros((g.batches, g.groups, g.ocg, *full))
    for k in np.ndindex(*g.kernel):
        target = (slice(None),) * 3 + tuple(slice(ki * d, ki * d + s * (L - 1) + 1, s) for ki, d, s, L in
                                            zip(k, g.dilation, g.stride, g.spatial))
        out[target] += np.einsum('bgi...,gio->bgo...', x, w[(slice(None),) * 3 + k])
    crop = (slice(None),) * 3 + tuple(slice(p, p + o) for p, o in zip(g.padding, g.out))
    return out[crop].reshape(-1)


class ConvTransposeTests(unittest.TestCase):
    def test_original_geometries(self):
        expected = {57: (1026, 1026), 58: (18, 36, 70), 61: (66, 66, 66), 64: (65538,), 65: (514, 518),
                    68: (66, 68, 68), 69: (130, 260), 70: (98, 98, 98), 71: (514, 1026), 72: (24, 48, 96),
                    73: (63, 127, 255), 74: (131084,), 75: (257, 766), 77: (33, 65, 65), 78: (512, 1024),
                    79: (262145,), 81: (318, 638)}
        self.assertEqual(set(expected), set(ORDER))
        for problem in ORDER:
            self.assertEqual(ConvTranspose.original(problem).out, expected[problem])

    def test_oracle_matches_an_independent_fp64_scatter(self):
        rng = random.Random(2026)
        for problem in ORDER:
            for g in workload.small_shapes(problem):
                with self.subTest(problem=problem, shape=g.key()):
                    x = [word(rng.uniform(0, 1)) for _ in range(g.inputs)]
                    w = [word(rng.uniform(-0.1, 0.1)) for _ in range(g.weights)]
                    got = floats(reference.conv_transpose(g, x, w))
                    expected = numpy_conv_transpose(g, x, w)
                    self.assertEqual(got.shape, expected.shape)
                    self.assertTrue(np.all(np.abs(got - expected) <= g.terms * 2.0 ** -22 * (1 + np.abs(expected))))

    def test_stride_one_sources_differ_from_the_direct_convolution_only_in_the_weight_address(self):
        expected = [
            '-        %weight_base = arith.muli %channel, {taps} : index',
            '+        %weight_base = arith.muli %channel, {taps_name} : index',
            '-            %weight_index = arith.addi %weight_base, %t : index',
            '+            %weight_row = arith.muli %ic, %weight_stride : index',
            '+            %tap_next = arith.addi %tap, %one : index',
            '+            %flip_product = arith.muli %tap_next, %last_tap : index',
            '+            %flipped = arith.remui %flip_product, {taps_name} : index',
            '+            %weight_local = arith.addi %weight_row, %flipped : index',
            '+            %weight_index = arith.addi %weight_base, %weight_local : index',
        ]
        for problem in ORDER:
            g = ConvTranspose.original(problem)
            if g.strided or g.groups != 1:
                with self.assertRaises(ValueError):
                    g.equivalent_conv()
                continue
            with self.subTest(problem=problem):
                conv = g.equivalent_conv()
                self.assertEqual(conv.out, g.out)
                a = standard.source(conv).decode().splitlines()
                b = workload.source(g).decode().splitlines()
                diff = [line for line in difflib.unified_diff(a, b, lineterm='', n=0)
                        if line[:1] in '+-' and line[:3] not in ('+++', '---')]
                taps_name = '%kernel_width' if g.dims == 1 else '%taps'
                kernel = f'conv{g.dims}d' if g.dims > 1 else 'conv1d'
                fixed = [line.format(taps='%terms', taps_name=taps_name) for line in expected]
                header = [line for line in diff if 'gpu.func' in line]
                self.assertEqual(len(header), 2)
                self.assertIn(f'@{kernel}(', header[0])
                self.assertIn(f'@conv_transpose{g.dims}d(', header[1])
                constants = [line for line in diff if 'arith.constant' in line]
                self.assertEqual(constants, [f'+      %last_tap = arith.constant {g.taps - 1} : index',
                                             f'+      %weight_stride = arith.constant {g.oc * g.taps} : index'])
                rest = [line for line in diff if line not in header and line not in constants]
                self.assertEqual(sorted(rest), sorted(fixed))

    def test_sources_carry_their_structure(self):
        for problem in ORDER:
            g = workload.small_shapes(problem)[0]
            text = workload.source(g).decode()
            self.assertEqual(text.count('math.fma %wr, %xr, %acc'), 1)
            self.assertEqual('arith.select %inside' in text, any(g.equivalent_padding) or g.strided)
            self.assertEqual('%step_' in text, g.strided)
            self.assertEqual('%group_channels' in text, g.groups > 1)
            self.assertEqual('%dilation_' in text, max(g.dilation) > 1)
            self.assertIn('%flipped = arith.remui %flip_product, ', text)
            self.assertNotIn('arith.subi', text)

    def test_absent_terms_are_skipped_not_multiplied(self):
        for problem in (72, 81, 78):
            g = workload.small_shapes(problem)[0]
            x = [0x7F800000] * g.inputs
            w = [word(1.0)] * g.weights
            out = reference.conv_transpose(g, x, w)
            # Outputs with no contributing term stay +0; the others are +inf.
            self.assertTrue(all(o in (0, 0x7F800000) for o in out))
            self.assertIn(0x7F800000, out)
            w = [0] * g.weights
            self.assertTrue(all(o == 0 or reference.is_nan(o) for o in reference.conv_transpose(g, x, w)))


if __name__ == '__main__':
    unittest.main()
