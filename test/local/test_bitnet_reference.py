"""BitNet byte layout and signed/scaled arithmetic independent of KDSL."""
import struct
import unittest

from bench.quant.bitnet_ternary.suite import caller, expected_output, pack_codes, reference, source, unpack_codes


class BitnetReferenceTests(unittest.TestCase):
    def test_each_logical_element_reaches_the_expected_decode_byte(self):
        for j in range(16):
            for code in range(4):
                codes = [0]*16
                codes[j] = code
                word = pack_codes(codes)
                # Match the pinned kernel's four shifted byte-vector decodes.
                decoded = [((word >> (2*i)) >> (8*b)) & 3 for i in range(4) for b in range(4)]
                self.assertEqual(decoded, codes)
                self.assertEqual(unpack_codes(word), codes)

    def test_signed_activation_and_bias_are_not_unsigned_arithmetic(self):
        activations = bytes([128, 127, 255, 1]+[0]*12)
        codes = [1, 3, 1, 3]+[2]*12
        self.assertEqual(reference(activations, [pack_codes(codes)], 1, 16, (1., 1.)), struct.pack("<f", 257.))

    def test_rows_are_distinct_and_zero_weight_does_not_change_the_dot(self):
        a = bytes(range(16))
        words = [pack_codes([1]*16), pack_codes([2]*16), pack_codes([3]*16)]
        self.assertEqual(struct.unpack("<3f", reference(a, words, 3, 16, (0.5, 0.25))), (-15., 0., 15.))

    def test_multiply_rounding_retains_the_reciprocal_trace(self):
        a = bytes([9]+[0]*15)
        words = [pack_codes([3]*16)]
        from bench.quant.bitnet_ternary.suite import f32
        actual = reference(a, words, 1, 16, (f32(1/127), 1.))
        self.assertNotEqual(actual, struct.pack("<f", 9/127))

    def test_inactive_outputs_and_guards_remain_initialized(self):
        self.assertEqual(expected_output(16, 32, groups=0), b"\xa5"*64+b"\xd3"*16)
        self.assertEqual(expected_output(16, 32)[-16:], b"\xd3"*16)
        self.assertEqual(caller()["allocations"][0]["size"], 48)

    def test_reject_shapes_and_codes_that_do_not_meet_the_storage_contract(self):
        for n, k in ((1, 16), (16, 17), (16, 2**24)):
            with self.assertRaises(ValueError):
                source(n, k)
        for codes in ([1]*15, [4]*16, [-1]*16):
            with self.assertRaises(ValueError):
                pack_codes(codes)


if __name__ == "__main__":
    unittest.main()
