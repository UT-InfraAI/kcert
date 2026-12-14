"""Exact decimal rounding and raw literal retention at the text boundary."""
import struct
import unittest

from kcert._floating_literals import floating_literal_bits


class FloatingLiteralTests(unittest.TestCase):
    def test_bfloat_words_and_rne(self):
        for literal, expected in (
            ("1.00390625", 0x3F80), ("1.01171875", 0x3F82),
            ("3.6734198463196485e-40", 0x0004), ("-0", 0x8000),
            ("0x7FA0", 0x7FA0),
        ):
            with self.subTest(literal=literal):
                self.assertEqual(floating_literal_bits(literal, "bf16"), expected)

    def test_signed_zero_finite_subnormal_infinity_and_payloads(self):
        cases = [('f32', '0.01', 0x3C23D70A), ('f16', '0.01', 0x211F),
                 ('f32', '-0.0', 0x80000000), ('f16', '-0e9', 0x8000),
                 ('f32', '0xFF800000', 0xFF800000), ('f16', '0xFC00', 0xFC00),
                 ('f32', '0x7FA12345', 0x7FA12345), ('f16', '0x7D01', 0x7D01),
                 ('f32', '1e10000', 0x7F800000), ('f16', '-1e-10000', 0x8000),
                 ('f32', '1.401298464324817e-45', 1)]
        for ty, literal, expected in cases:
            with self.subTest(ty=ty, literal=literal):
                self.assertEqual(floating_literal_bits(literal, ty), expected)

    def test_exact_halfway_and_double_rounding_sensitive_decimal(self):
        self.assertEqual(floating_literal_bits('1.000000059604644775390625', 'f32'), 0x3F800000)
        self.assertEqual(floating_literal_bits('1.0000000596046447753906250000000000000000001', 'f32'), 0x3F800001)
        self.assertEqual(floating_literal_bits('1.00146484375', 'f16'), 0x3C02)
        self.assertEqual(floating_literal_bits('0.0000000298023223876953125', 'f16'), 0)
        self.assertEqual(floating_literal_bits('65520', 'f16'), 0x7C00)

    def test_every_half_encoding_and_finite_decimal_roundtrip(self):
        for raw in range(1 << 16):
            self.assertEqual(floating_literal_bits(f'0x{raw:04X}', 'f16'), raw)
            if raw & 0x7C00 != 0x7C00:
                value = struct.unpack('<e', struct.pack('<H', raw))[0]
                self.assertEqual(floating_literal_bits(repr(value), 'f16'), raw)

    def test_every_fp8_encoding_roundtrips_through_hex_and_decimal(self):
        from fractions import Fraction
        for ty, fraction_bits, bias in (('f8E4M3FN', 3, 7), ('f8E5M2', 2, 15)):
            for raw in range(256):
                with self.subTest(ty=ty, raw=raw):
                    self.assertEqual(floating_literal_bits(f'0x{raw:02X}', ty), raw)
                    exponent, fraction = (raw >> fraction_bits) & ((1 << (7 - fraction_bits)) - 1), raw & ((1 << fraction_bits) - 1)
                    top = exponent == (1 << (7 - fraction_bits)) - 1
                    if ty == 'f8E5M2' and top or ty == 'f8E4M3FN' and top and fraction == (1 << fraction_bits) - 1:
                        continue
                    if exponent == 0:
                        value = Fraction(fraction, 1 << fraction_bits) * Fraction(2) ** (1 - bias)
                    else:
                        value = (1 + Fraction(fraction, 1 << fraction_bits)) * Fraction(2) ** (exponent - bias)
                    literal = ('-' if raw & 0x80 else '') + repr(float(value))
                    self.assertEqual(floating_literal_bits(literal, ty), raw)

    def test_e4m3fn_is_finite_to_448_and_rejects_overflow(self):
        self.assertEqual(floating_literal_bits('448', 'f8E4M3FN'), 0x7E)
        self.assertEqual(floating_literal_bits('464', 'f8E4M3FN'), 0x7E)  # tie rounds to the even 448
        self.assertEqual(floating_literal_bits('-240', 'f8E4M3FN'), 0xF7)
        for literal in ('465', '480', '1e400', '-1000'):
            with self.subTest(literal=literal), self.assertRaises(ValueError):
                floating_literal_bits(literal, 'f8E4M3FN')
        self.assertEqual(floating_literal_bits('57344', 'f8E5M2'), 0x7B)
        self.assertEqual(floating_literal_bits('61440', 'f8E5M2'), 0x7C)  # IEEE overflow to infinity

    def test_malformed_out_of_range_and_unknown_format_rejected(self):
        for literal, ty in [('0x10000', 'f16'), ('0x100000000', 'f32'),
                            ('0x-1', 'f32'), ('nan', 'f32'), ('inf', 'f32'),
                            ('1.0', 'f64'), ('0x', 'f16'), ('1e', 'f32'),
                            ('1' * 1025, 'f32')]:
            with self.subTest(literal=literal, ty=ty), self.assertRaises(ValueError):
                floating_literal_bits(literal, ty)


if __name__ == '__main__':
    unittest.main()
