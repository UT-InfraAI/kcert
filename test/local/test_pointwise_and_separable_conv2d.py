"""Package pins and source structure of KernelBench L1 #87 (pointwise) and #86 (depthwise-separable)."""
import hashlib
import json
import random
import struct
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from bench.kernelbench.l1.conv.pointwise_conv2d import workload as pointwise  # noqa: E402
from bench.kernelbench.l1.conv.depthwise_separable_conv2d import workload as separable, reference  # noqa: E402
from bench.kernelbench.l1.conv.depthwise_conv2d.reference import fma  # noqa: E402


def word(value):
    return struct.unpack('<I', struct.pack('<f', value))[0]


class PinTests(unittest.TestCase):
    def test_fixtures_are_pinned(self):
        self.assertEqual(json.loads((pointwise.PACKAGE / 'problem.json').read_text())['upstream']['source_sha256'],
                         '5608fbde926998ce10992790b9c1b09a15481cbd005472b0ad54d70db41eb1d8')
        self.assertEqual(json.loads((separable.PACKAGE / 'problem.json').read_text())['upstream']['source_sha256'],
                         'cee48ffdb13900385835c6390154a3886bd9ad8b84154ae1d37f0148cd8feabe')
        source, _, _ = pointwise.fixture()
        self.assertEqual((pointwise.PACKAGE / 'source.mlir').read_bytes(), source)
        (dw, _, _), (pw, _, _) = separable.stages()
        self.assertEqual((separable.PACKAGE / 'depthwise.mlir').read_bytes(), dw)
        self.assertEqual((separable.PACKAGE / 'pointwise.mlir').read_bytes(), pw)


class SourceTests(unittest.TestCase):
    def test_separable_pointwise_stage_reads_the_depthwise_output_layout(self):
        (_, dwc, _), (_, pwc, _) = separable.original_stages()
        d_bytes = separable.PLANES * separable.LENGTH * 4
        self.assertEqual(dwc['buffers'][0]['initialized'][0]['length'], ['constant', d_bytes])
        self.assertEqual(pwc['buffers'][0]['initialized'][0]['length'], ['constant', d_bytes])

    def test_wrapped_load_coordinates_equal_the_padded_coordinates_inside_the_plane(self):
        for height in (1, 2, 5, 512):
            for out_h in range(height):
                for kh in range(3):
                    padded = out_h + kh
                    if 1 <= padded <= height:
                        self.assertEqual((padded + height - 1) % height, padded - 1)
                    self.assertLess((padded + height - 1) % height, height)

    def test_padded_taps_are_skipped_not_multiplied_by_zero(self):
        # An infinite weight on a padded tap would give inf * 0 = NaN if it were an FMA with zero.
        planes, channels, height, width = 1, 1, 3, 4
        inputs = [word(1.0)] * (height * width)
        weights = [0x7F800000] + [word(0.5)] * 8  # tap (0, 0) is infinite
        out = reference.depthwise_padded(inputs, weights, planes, channels, height, width)
        self.assertEqual(out[0], word(0.5 * 4))      # (0,0): taps (1,1),(1,2),(2,1),(2,2) inside; tap (0,0) padded
        self.assertEqual(out[0] & 0x7FFFFFFF, out[0])
        self.assertNotIn(0x7FC00000, out[:width])   # the first row never uses kh = 0
        self.assertEqual(out[width + 1], 0x7F800000)  # interior output uses the infinite tap

    def test_reference_order_is_kh_outer_kw_inner(self):
        rng = random.Random(86)
        planes, channels, height, width = 2, 2, 4, 5
        inputs = [word(rng.uniform(0, 1)) for _ in range(planes * height * width)]
        weights = [word(rng.uniform(-1, 1)) for _ in range(channels * 9)]
        out = reference.depthwise_padded(inputs, weights, planes, channels, height, width)
        p, oh, ow = 1, 2, 3
        acc = 0
        for tap in range(9):
            r, s = oh + tap // 3 - 1, ow + tap % 3 - 1
            if 0 <= r < height and 0 <= s < width:
                acc = fma(weights[(p % channels) * 9 + tap], inputs[p * height * width + r * width + s], acc)
        self.assertEqual(out[p * height * width + oh * width + ow], acc)


if __name__ == '__main__':
    unittest.main()
