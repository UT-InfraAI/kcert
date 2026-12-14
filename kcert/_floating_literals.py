"""Exact FP8/FP16/BF16/FP32 literal decoding after the pinned MLIR parser.

Decimal inputs round once with integer arithmetic. Hexadecimal inputs retain
the declared format's raw bits, including NaN payloads and signed zeros.
Parser/converter correspondence remains an external compiler premise.
``f8E4M3FN`` has no infinity: its top binade is finite up to 448 and only the
all-ones fraction is NaN. A decimal literal that rounds beyond 448 would
become NaN under MLIR's conversion, so it is rejected instead.
"""
from __future__ import annotations

import re


def _round_ratio(numerator: int, denominator: int) -> int:
    quotient, remainder = divmod(numerator, denominator)
    comparison = 2 * remainder - denominator
    return quotient + (comparison > 0 or comparison == 0 and quotient % 2 == 1)


_FORMATS = {"f8E5M2": (8, 2, 15), "f8E4M3FN": (8, 3, 7),
            "f16": (16, 10, 15), "bf16": (16, 7, 127), "f32": (32, 23, 127)}
_FINITE_ONE_NAN = frozenset({"f8E4M3FN"})


def floating_literal_bits(literal: str, ty: str) -> int:
    if ty not in _FORMATS:
        raise ValueError("Unsupported floating literal format")
    width, fraction, bias = _FORMATS[ty]
    if len(literal) > 1024:
        raise ValueError("Excessive floating literal")
    if re.fullmatch(r"0[xX][0-9a-fA-F]+", literal):
        raw = int(literal[2:], 16)
        if raw >= 1 << width:
            raise ValueError("Floating hexadecimal literal exceeds its format")
        return raw
    match = re.fullmatch(r"([+-]?)([0-9]+)(?:\.([0-9]*))?(?:[eE]([+-]?[0-9]+))?", literal)
    if not match:
        raise ValueError("Expected a decimal or raw hexadecimal floating literal")
    sign = (1 << (width - 1)) if match[1] == "-" else 0
    digits = (match[2] + (match[3] or "")).lstrip("0")
    if not digits:
        return sign
    decimal_power = int(match[4] or 0) - len(match[3] or "")
    # Bound work before constructing decimal powers. Both cutoffs are beyond
    # the supported formats' rounding ranges, even for the longest accepted mantissa.
    if decimal_power > 1024:
        if ty in _FINITE_ONE_NAN:
            raise ValueError(f"Floating literal overflows {ty}")
        return sign | (((1 << (width - fraction - 1)) - 1) << fraction)
    if decimal_power < -2048:
        return sign
    numerator, denominator = int(digits), 1
    if decimal_power >= 0:
        numerator *= 10 ** decimal_power
    else:
        denominator = 10 ** -decimal_power
    exponent = numerator.bit_length() - denominator.bit_length()
    if exponent >= 0:
        exponent -= numerator < (denominator << exponent)
    else:
        exponent -= (numerator << -exponent) < denominator
    exponent = max(exponent, 1 - bias)
    shift = fraction - exponent
    significand = _round_ratio(numerator << max(shift, 0), denominator << max(-shift, 0))
    if significand >= 1 << (fraction + 1):
        significand >>= 1
        exponent += 1
    if ty in _FINITE_ONE_NAN:
        # The top binade (exponent bias + 1) is finite except its all-ones fraction.
        if exponent > bias + 1 or exponent == bias + 1 and significand == (1 << (fraction + 1)) - 1:
            raise ValueError(f"Floating literal overflows {ty}")
    elif exponent > bias:
        return sign | (((1 << (width - fraction - 1)) - 1) << fraction)
    if significand < 1 << fraction:
        return sign | significand
    return sign | ((exponent + bias) << fraction) | (significand - (1 << fraction))
