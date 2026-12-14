import hashlib
import json
import random
import struct
import unittest

import numpy as np

from bench.kernelbench.l1.conv.conv1d.reference import conv1d, fma, multiply_then_add
from bench.kernelbench.l1.conv.conv1d.workload import (PACKAGE, SMALL, UPSTREAM, fixture, geometry,
                                                        pinned_problem)


def bits(x):
    return int(np.asarray(x, dtype='<f4').view('<u4'))


def f32(word):
    return np.frombuffer(struct.pack('<I', word), dtype='<f4')[0]


class Conv1dReferenceTests(unittest.TestCase):
    def test_channel_tap_order_and_batch_mapping(self):
        rng = random.Random(359)
        rows, oc, ic, length = 6, 3, 3, 5
        g = geometry(rows, oc, ic, length)
        inputs = [bits(np.float32(rng.uniform(0, 1))) for _ in range(g['inputs'])]
        weights = [bits(np.float32(rng.uniform(-1, 1))) for _ in range(g['weights'])]
        out = conv1d(inputs, weights, rows, oc, ic, length)
        self.assertEqual(len(out), g['outputs'])
        r, j = 5, 2  # batch 1, out channel 2
        acc = 0
        for c in range(ic):
            for k in range(3):
                acc = fma(weights[2 * ic * 3 + c * 3 + k], inputs[1 * ic * length + c * length + j + k], acc)
        self.assertEqual(out[r * g['out_length'] + j], acc)
        # A different term order is observable on these values.
        alt = 0
        for k in range(3):
            for c in range(ic):
                alt = fma(weights[2 * ic * 3 + c * 3 + k], inputs[1 * ic * length + c * length + j + k], alt)
        separate = conv1d(inputs, weights, rows, oc, ic, length, step=multiply_then_add)
        self.assertTrue(alt != acc or separate != out)

    def test_package_matches_generator_and_pins(self):
        source, contract, witness = fixture(*SMALL)
        self.assertEqual((PACKAGE / 'source.mlir').read_bytes(), source)
        self.assertEqual(json.loads((PACKAGE / 'contract.json').read_text()), contract)
        self.assertEqual(json.loads((PACKAGE / 'witness.json').read_text()), witness)


if __name__ == '__main__':
    unittest.main()
