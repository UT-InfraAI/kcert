import hashlib
import json
import random
import unittest

import numpy as np

from bench.kernelbench.l1.conv.depthwise_conv2d.reference import depthwise as square_depthwise
from bench.kernelbench.l1.conv.depthwise_conv2d_variants.reference import depthwise, fma
from bench.kernelbench.l1.conv.depthwise_conv2d_variants.workload import (
    PACKAGE, VARIANTS, directory, pinned_problem, variant_fixture)


def bits(x):
    return int(np.asarray(x, dtype='<f4').view('<u4'))


class DepthwiseVariantTests(unittest.TestCase):
    def test_square_kernel_matches_82_oracle(self):
        rng = random.Random(308)
        inputs = [bits(np.float32(rng.uniform(-2, 2))) for _ in range(4 * 5 * 6)]
        weights = [bits(np.float32(rng.uniform(-1, 1))) for _ in range(18)]
        self.assertEqual(depthwise(inputs, weights, 4, 2, 5, 6, 3, 3), square_depthwise(inputs, weights, 4, 2, 5, 6))

    def test_asymmetric_window_order_and_channel_mapping(self):
        rng = random.Random(85)
        for kh, kw in [(3, 1), (3, 7), (2, 5)]:
            height, width = kh + 2, kw + 3
            inputs = [bits(np.float32(rng.uniform(0, 1))) for _ in range(3 * height * width)]
            weights = [bits(np.float32(rng.uniform(-1, 1))) for _ in range(2 * kh * kw)]
            out = depthwise(inputs, weights, 3, 2, height, width, kh, kw)
            oh, ow = height - kh + 1, width - kw + 1
            self.assertEqual(len(out), 3 * oh * ow)
            p, r, c = 2, oh - 1, ow - 1
            acc = 0
            for i in range(kh):
                for j in range(kw):
                    acc = fma(weights[kh * kw * (p % 2) + kw * i + j], inputs[p * height * width + (r + i) * width + c + j], acc)
            self.assertEqual(out[p * oh * ow + r * ow + c], acc)

    def test_package_matches_generator_and_pins(self):
        for variant, v in VARIANTS.items():
            source, contract, witness = variant_fixture(variant)
            d = directory(variant)
            self.assertEqual((d / 'source.mlir').read_bytes(), source)
            self.assertEqual(json.loads((d / 'contract.json').read_text()), contract)
            self.assertEqual(json.loads((d / 'witness.json').read_text()), witness)


if __name__ == '__main__':
    unittest.main()
