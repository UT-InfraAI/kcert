"""Independent byte permutation and frame checks for transpose callers."""
import struct
import unittest
from bench.micro.transpose_f32.suite import caller_for, dense_bytes, expected_observation


class TransposeOracleTests(unittest.TestCase):
    def test_non_square_raw_bits_and_guard_bytes(self):
        caller = caller_for(2, 3)
        observed = expected_observation(caller)["allocations"]
        self.assertEqual(bytes(observed[1]["bytes"][:24]), struct.pack("<6I",
            0, 0x80000001, 0x80000000, 0x007fffff, 1, 0x00800000))
        self.assertEqual(bytes(observed[0]["bytes"]), dense_bytes(caller["allocations"][0]))
        self.assertEqual(bytes(observed[1]["bytes"])[24:], dense_bytes(caller["allocations"][1])[24:])
        self.assertEqual(bytes(observed[2]["bytes"]), dense_bytes(caller["allocations"][2]))

    def test_empty_dimensions_and_shape_limit(self):
        for height, width in ((0, 0), (0, 5), (5, 0)):
            caller = caller_for(height, width)
            actual = expected_observation(caller)["allocations"]
            self.assertEqual(bytes(actual[1]["bytes"]), dense_bytes(caller["allocations"][1]))
        for height, width in ((-1, 0), (0, -1), (17, 1), (1, 17)):
            with self.assertRaises(ValueError):
                caller_for(height, width)


if __name__ == "__main__":
    unittest.main()
