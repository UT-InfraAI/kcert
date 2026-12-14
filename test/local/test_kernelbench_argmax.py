"""Check the independent ordering oracle, original domain, and memory framing."""
import copy
import hashlib
import json
import random
import struct
import unittest

import numpy as np

from bench.kernelbench.l1.pool_reduce.argmax.workload import (
    FULL, SMALL, PACKAGE, argmax_bits, caller, expected_observation, fixture, value_cases,
)


class ArgmaxTests(unittest.TestCase):
    def test_first_winner_and_first_nan(self):
        cases = [
            ([0xBF800000, 0xC0000000, 0xBF000000, 0xBF000000], 2),
            ([0xFF800000] * 4, 0),
            ([0x80000000, 0, 0, 0x80000000], 0),
            ([0, 0x80000000, 0x7FC12345, 0xFFA12345], 2),
            ([0x7FA12345, 0x7F800000, 0xFFC12345, 0], 0),
            ([1, 0x80000001, 2, 1], 2),
            ([0xBF800000, 0x7F800000, 0x7F800000, 0xFF800000], 1),
        ]
        for words, expected in cases:
            with self.subTest(words=words):
                self.assertEqual(argmax_bits(words, (1, 4, 1)), [expected])

    def test_against_numpy_for_edge_and_random_storage(self):
        rng = random.Random(122)
        for shape in (SMALL, (3, 7, 9), (2, 1, 5)):
            cases = value_cases(shape)
            for trial in range(30):
                cases[f"random-{trial}"] = [rng.getrandbits(32) for _ in range(np.prod(shape))]
            for label, words in cases.items():
                array = np.asarray(words, dtype=np.uint32).view(np.float32).reshape(shape)
                for active in range(shape[0] + 1):
                    with self.subTest(shape=shape, label=label, active=active):
                        self.assertEqual(argmax_bits(words, shape, active),
                                         np.argmax(array[:active], axis=1).reshape(-1).tolist())

    def test_complete_observation_preserves_input_inactive_output_tails_and_unrelated(self):
        words = value_cases()["maximum-row-3"]
        for active in (0, 1, 2):
            data = caller(words, active=active)
            before = copy.deepcopy(data)
            actual = expected_observation(data)
            self.assertEqual(data, before)
            self.assertEqual(actual["allocations"][0]["bytes"], data["allocations"][0]["bytes"])
            self.assertEqual(actual["allocations"][2]["bytes"], data["allocations"][2]["bytes"])
            output = actual["allocations"][1]["bytes"]
            self.assertEqual(output[:active * 5 * 8], list(struct.pack(f"<{active * 5}q", *([3] * active * 5))))
            self.assertEqual(output[active * 5 * 8:], data["allocations"][1]["bytes"][active * 5 * 8:])

    def test_original_shape_compact_caller_and_fixed_package(self):
        source, contract, witness = fixture(FULL, compact=True)
        self.assertIn(b"memref<2146959360xf32>", source)
        self.assertIn(b"memref<524160xi64>", source)
        self.assertEqual(contract["scalars"][0]["upper"], 128)
        self.assertEqual(contract["buffers"][0]["initialized"][0]["length"], ["constant", 8587837440])
        self.assertEqual(witness["arguments"][2]["integer"], 0)
        self.assertLess(len(json.dumps(witness)), 4000)
        small_source, small_contract, small_witness = fixture()
        self.assertEqual(small_source, (PACKAGE / "source.mlir").read_bytes())
        self.assertEqual(small_contract, json.loads((PACKAGE / "contract.json").read_text()))
        self.assertEqual(small_witness, json.loads((PACKAGE / "witness.json").read_text()))

    def test_reject_invalid_reference_inputs(self):
        for words, shape, active in (([0], (1, 0, 1), 0), ([0], (1, 1, 1), 2),
                                     ([0], (1, 1, 2), 1), ([True], (1, 1, 1), 1),
                                     ([-1], (1, 1, 1), 1), ([1 << 32], (1, 1, 1), 1)):
            with self.subTest(words=words, shape=shape, active=active), self.assertRaises(ValueError):
                argmax_bits(words, shape, active)
        with self.assertRaisesRegex(ValueError, "compact full-capacity"):
            value_cases(FULL)


if __name__ == "__main__":
    unittest.main()
