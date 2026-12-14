"""Independent storage, rounding, layout, and ordered GEMV reference checks."""
from fractions import Fraction
from pathlib import Path
import random
import struct
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from bench.quant.awq_gemv.reference import add, convert, decode, gemv, multiply, round_bits, special, unpack
from bench.quant.awq_gemv.suite import COUNTS, GROUP_SIZE, K, N, expected_observation, fixture_values, load, make_caller, make_contract, source


def struct_round(value, fmt):
    code = "e" if fmt == "f16" else "f"
    try:
        return int.from_bytes(struct.pack("<"+code, value), "little")
    except OverflowError:
        return special(fmt, "inf", value < 0)


def value_of(bits, fmt):
    return struct.unpack("<"+("e" if fmt == "f16" else "f"), bits.to_bytes(2 if fmt == "f16" else 4, "little"))[0]


class AWQGEMVReferenceTests(unittest.TestCase):
    def test_all_finite_half_values_round_trip_exactly(self):
        for bits in range(2**16):
            kind, value, negative = decode(bits, "f16")
            if kind == "finite":
                self.assertEqual(round_bits(value, "f16", negative_zero=negative), bits)
                self.assertEqual(convert(convert(bits, "f16", "f32"), "f32", "f16"), bits)

    def test_ties_subnormals_overflow_and_signed_zero(self):
        self.assertEqual(round_bits(Fraction(1, 2**25), "f16"), 0)
        self.assertEqual(round_bits(Fraction(3, 2**25), "f16"), 2)
        self.assertEqual(round_bits(Fraction(1, 2**24), "f16"), 1)
        self.assertEqual(round_bits(Fraction(2049, 2048), "f16"), 0x3C00)
        self.assertEqual(round_bits(Fraction(2051, 2048), "f16"), 0x3C02)
        self.assertEqual(round_bits(65519, "f16"), 0x7BFF)
        self.assertEqual(round_bits(65520, "f16"), 0x7C00)
        self.assertEqual(round_bits(Fraction(-1, 2**26), "f16"), 0x8000)
        self.assertEqual(add(0x80000000, 0x80000000, "f32"), 0x80000000)
        self.assertEqual(add(0, 0x80000000, "f32"), 0)
        self.assertEqual(multiply(0x80000000, 0x3F800000, "f32"), 0x80000000)

    def test_format_conversion_against_standard_library(self):
        rng = random.Random(147)
        for _ in range(2000):
            bits = rng.randrange(2**32)
            if decode(bits, "f32")[0] != "nan":
                self.assertEqual(convert(bits, "f32", "f16"), struct_round(value_of(bits, "f32"), "f16"))

    def test_special_arithmetic_and_conversion(self):
        for fmt in ("f16", "f32"):
            inf, ninf, nan = special(fmt, "inf"), special(fmt, "inf", True), special(fmt, "nan")
            self.assertEqual(add(inf, ninf, fmt), nan)
            self.assertEqual(multiply(inf, 0, fmt), nan)
            self.assertEqual(add(nan, 0, fmt), nan)
            self.assertEqual(convert(ninf, fmt, "f32"), 0xFF800000)
            self.assertEqual(decode(convert(nan, fmt, "f32"), "f32")[0], "nan")

    def test_order_and_separate_rounding_are_observable(self):
        a, b, c = (round_bits(x, "f32") for x in (2**24, 1, -2**24))
        self.assertEqual(add(add(a, b, "f32"), c, "f32"), 0)
        self.assertEqual(add(a, add(b, c, "f32"), "f32"), round_bits(1, "f32"))
        left = round_bits(1+Fraction(1, 2**23), "f32")
        right = round_bits(1-Fraction(1, 2**23), "f32")
        self.assertEqual(add(multiply(left, right, "f32"), round_bits(-1, "f32"), "f32"), 0)
        self.assertNotEqual(round_bits(-Fraction(1, 2**46), "f32"), 0)
        scales = [round_bits(4096, "f16")]*8
        activations = [round_bits(value, "f16") for value in (4096, Fraction(1, 4096), -4096)]
        self.assertEqual(gemv([0x11111111]*3, [0], scales, activations, rows=3, columns=8), [0]*8)
        activations[1], activations[2] = activations[2], activations[1]
        self.assertEqual(gemv([0x11111111]*3, [0], scales, activations, rows=3, columns=8), [0x3C00]*8)

    def test_pinned_lane_order_and_second_packed_column(self):
        self.assertEqual(unpack(0x75316420), list(range(8)))
        self.assertEqual(unpack(0xFDB9ECA8), list(range(8, 16)))
        weights = [0x75316420, 0xFDB9ECA8]
        output = gemv(weights, [0, 0], [0x3C00]*16, [0x3C00], rows=1)
        self.assertEqual(output, [round_bits(i, "f16") for i in range(16)])

    def test_complete_finite_gemv_against_separately_rounded_reference(self):
        for fmt in ("f16", "f32"):
            weights, zeros, scales, activations = fixture_values(fmt)
            for rows in COUNTS:
                expected = []
                for column in range(N):
                    total = 0.0
                    for row in range(rows):
                        group = row//GROUP_SIZE
                        q, z = (row*3+column*5) % 16, (group*7+column*3) % 16
                        dequant = value_of(struct_round((q-z)*value_of(scales[group*N+column], fmt), fmt), fmt)
                        product = value_of(struct_round(value_of(activations[row], fmt)*dequant, "f32"), "f32")
                        total = value_of(struct_round(total+product, "f32"), "f32")
                    expected.append(struct_round(total, fmt))
                self.assertEqual(gemv(weights, zeros, scales, activations, rows=rows, storage=fmt, result=fmt), expected)

    def test_inactive_outputs_and_complete_allocation_frames(self):
        for fmt, one_column in (("f16", False), ("f32", False), ("f32", True)):
            for rows in COUNTS:
                for vectors in (0, 1):
                    caller = make_caller(rows, vectors, fmt, one_column=one_column)
                    result = expected_observation(caller, fmt, one_column=one_column)["allocations"]
                    self.assertEqual(result[:4], [{"identity": e["identity"], "bytes": e["bytes"]} for e in caller["allocations"][:4]])
                    size = (1 if one_column else N)*(2 if fmt == "f16" else 4)
                    self.assertEqual(result[4]["bytes"][size:], caller["allocations"][4]["bytes"][size:])
                    if not vectors:
                        self.assertEqual(result[4]["bytes"], caller["allocations"][4]["bytes"])
                    elif not rows:
                        self.assertEqual(result[4]["bytes"][:size], [0]*size)

    def test_saved_inputs_match_generated_packages(self):
        for variant, fmt, one_column in (("f16", "f16", False), ("fp32", "f32", False), ("one_column_fp32", "f32", True)):
            original, contract, witness = load(variant)
            self.assertEqual(original, source(fmt, one_column=one_column))
            self.assertEqual(contract, make_contract(fmt, one_column=one_column))
            self.assertEqual(witness, make_caller(0, 0, fmt, one_column=one_column))
            self.assertEqual(contract["separations"], [[i, 4] for i in range(4)])

    def test_invalid_storage_dimensions_and_callers(self):
        for word in (-1, 2**32, True):
            with self.assertRaises(ValueError): unpack(word)
        for rows, vectors in ((-1, 1), (K+1, 1), (True, 1), (1, 2), (1, True)):
            with self.assertRaises(ValueError): make_caller(rows, vectors)
        with self.assertRaises(ValueError): gemv([0], [], [], [0], rows=1)
        with self.assertRaises(ValueError): gemv([0], [0], [0]*8, [0], rows=True, columns=8)
        with self.assertRaises(ValueError): decode(2**16, "f16")


if __name__ == "__main__":
    unittest.main()
