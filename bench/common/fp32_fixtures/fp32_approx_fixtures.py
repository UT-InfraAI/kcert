"""Independent traces, boundary words and a high-precision oracle for the
declared `fp32-exp-approx/v1` and `fp32-div-approx/v1` profiles.

The traces implement the published graphs directly with host binary32
arithmetic (numpy) and libm `fmaf`; they do not use the compiler. The oracle
uses exact rationals for the quotient and 80-digit decimal arithmetic for
`exp`, independently of the traces, and checks the stated bounds.
"""
from __future__ import annotations
import ctypes
import decimal
from fractions import Fraction
import random
import struct

import numpy as np

EXP_PROFILE = 'fp32-exp-approx/v1'
DIV_PROFILE = 'fp32-div-approx/v1'
EXP_COEFFICIENTS = (0x3AB60B61, 0x3C088889, 0x3D2AAAAB, 0x3E2AAAAB, 0x3F000000, 0x3F800000, 0x3F800000)
_libm = ctypes.CDLL('libm.so.6')
_libm.fmaf.argtypes = [ctypes.c_float] * 3
_libm.fmaf.restype = ctypes.c_float


def as_float(word):
    return np.array([word], dtype='<u4').view('<f4')[0]


def bits(value):
    return int(np.array([value], dtype='<f4').view('<u4')[0])


def fma(a, b, c):
    return np.float32(_libm.fmaf(float(a), float(b), float(c)))


def is_nan(word):
    return word & 0x7FFFFFFF > 0x7F800000


def exp_trace(raw):
    if is_nan(raw):
        return 0x7FC00000
    if raw > 0xC2AE0000:
        return 0
    if 0x42B17218 <= raw < 0x80000000:
        return 0x7F800000
    x = as_float(raw)
    with np.errstate(all='ignore'):
        shifter = fma(x, as_float(0x3FB8AA3B), as_float(0x4B400000))
        integer = shifter + as_float(0xCB400000)
        reduced = fma(integer, as_float(0xBF317218), x)
        polynomial = as_float(EXP_COEFFICIENTS[0])
        for coefficient in EXP_COEFFICIENTS[1:]:
            polynomial = fma(polynomial, reduced, as_float(coefficient))
    return (bits(polynomial) + ((bits(shifter) << 23) & 0xFFFFFFFF)) & 0xFFFFFFFF


def div_trace(numerator, divisor):
    magnitude, sign = divisor & 0x7FFFFFFF, divisor & 0x80000000
    if magnitude > 0x7F800000:
        return 0x7FC00000
    with np.errstate(all='ignore'):
        if magnitude < 0x00800000:
            reciprocal = sign | 0x7F800000
        elif magnitude >= 0x7E000000:
            reciprocal = sign
        else:
            b = as_float(divisor)
            seed = as_float((0x7EF311C3 - divisor) & 0xFFFFFFFF)
            negated = b * np.float32(-1)
            e0 = fma(negated, seed, np.float32(1))
            r1 = fma(seed, e0, seed)
            e1 = fma(negated, r1, np.float32(1))
            t1 = fma(e1, e1, e1)
            reciprocal = bits(fma(r1, t1, r1))
        word = bits(as_float(numerator) * as_float(reciprocal))
    return 0x7FC00000 if is_nan(word) else word


def exact(word):
    """Exact rational value of a finite FP32 word."""
    exponent, fraction = (word >> 23) & 0xFF, word & 0x7FFFFF
    if exponent == 0xFF:
        raise ValueError('not finite')
    value = Fraction(fraction, 1 << 149) if exponent == 0 else Fraction((1 << 23) + fraction) * Fraction(2) ** (exponent - 150)
    return -value if word >> 31 else value


def exp_decimal(value: Fraction):
    """exp(value) to 80 significant decimal digits (correctly rounded by decimal)."""
    with decimal.localcontext() as context:
        context.prec = 80
        argument = decimal.Decimal(value.numerator) / decimal.Decimal(value.denominator)
        return Fraction(argument.exp())


EXP_RELATIVE = Fraction(1, 1 << 20)
EXP_ABSOLUTE = Fraction(1, 1 << 125)
OVERFLOW = Fraction(1 << 128)


def exp_bound_holds(raw, result):
    """The stated contract on a finite input: finite and within the bound, or +inf with exp(x) >= 2^128."""
    x = exact(raw)
    if x > 100:
        # exp(100) > 2^144: only the overflow outcome is permitted.
        return result == 0x7F800000
    if x < -110:
        # exp(-110) < 2^-158: only +0 or a value within 2^-125 is permitted.
        return (result >> 23) & 0xFF != 0xFF and abs(exact(result)) <= EXP_ABSOLUTE
    reference = exp_decimal(x)
    if result == 0x7F800000:
        return reference >= OVERFLOW
    if (result >> 23) & 0xFF == 0xFF:
        return False
    error = abs(exact(result) - reference)
    # 80-digit evaluation: the decimal rounding error is far below the bound's slack.
    return error <= EXP_RELATIVE * reference + EXP_ABSOLUTE


DIV_RELATIVE = Fraction(1, 1 << 21)
DIV_ABSOLUTE = Fraction(1, 1 << 149)
DIV_OVERFLOW = Fraction(1 << 128) * Fraction(2097151, 2097152)


def div_in_domain(numerator, divisor):
    magnitude = divisor & 0x7FFFFFFF
    return ((numerator >> 23) & 0xFF) != 0xFF and 0x00800000 <= magnitude < 0x7E000000


def div_bound_holds(numerator, divisor, result):
    quotient = exact(numerator) / exact(divisor)
    if result in (0x7F800000, 0xFF800000):
        return abs(quotient) >= DIV_OVERFLOW
    if (result >> 23) & 0xFF == 0xFF:
        return False
    return abs(exact(result) - quotient) <= DIV_RELATIVE * abs(quotient) + DIV_ABSOLUTE


def word(value):
    return struct.unpack('<I', struct.pack('<f', value))[0]


EXP_EDGE = [0, 0x80000000, 1, 0x80000001, 0x007FFFFF, 0x807FFFFF, 0x00800000, 0x80800000,
            0x7F7FFFFF, 0xFF7FFFFF, 0x7F800000, 0xFF800000, 0x7FC00000, 0xFFC00000, 0x7FA12345, 0xFF812345,
            0x3F800000, 0xBF800000, 0x3F000000, 0xBF000000, 0x33800000, 0xB3800000,
            0xC2AE0000, 0xC2AE0001, 0xC2ADFFFF, 0x42AE0000, 0x42B17217, 0x42B17218, 0x42B17219,
            0xC2B17218, 0xC2B17217, 0xC2CE8ED0, 0xC2CE8ED1, 0x42D00000, 0xC2D00000,
            0x3EB17218, 0xBEB17218, 0x3EB17217, 0xBEB17217, 0x3F317218, 0xBF317218,
            word(88.0), word(-86.98), word(-86.99), word(88.37), word(88.38), word(0.34657), word(-0.34657),
            word(10.0), word(-10.0), word(1e-8), word(-1e-8)]
DIV_EDGE_DIVISORS = [0, 0x80000000, 1, 0x80000001, 0x007FFFFF, 0x807FFFFF, 0x00800000, 0x80800000,
                     0x00800001, 0x7DFFFFFF, 0xFDFFFFFF, 0x7E000000, 0xFE000000, 0x7F7FFFFF, 0xFF7FFFFF,
                     0x7F800000, 0xFF800000, 0x7FC00000, 0xFFC12345, 0x7F812345,
                     0x3F800000, 0xBF800000, 0x40000000, 0x3FF311C3, 0x3FF311C4, 0x3F7311C3, 0x3F7311C4,
                     0x3F800001, 0x3FFFFFFF, 0x3FC00000, 0x3FBB67AE, 0x3F9DDFD0, 0x3FC7FFFF,
                     word(3.0), word(-7.0), word(1e-30), word(1e30), word(1.5e-38), word(1.2e-38)]
DIV_EDGE_NUMERATORS = [0, 0x80000000, 0x3F800000, 0xBF800000, 1, 0x00800000, 0x7F7FFFFF, 0xFF7FFFFF,
                       0x7F800000, 0xFF800000, 0x7FC00000, word(3.0), word(-2.5e38), word(1e-38)]


def exp_cases(count=4000, seed=343):
    rng = random.Random(seed)
    words = list(EXP_EDGE)
    for _ in range(count):
        words.append(word(rng.uniform(-90.0, 90.0)))
        words.append(rng.getrandbits(32))
    return words


def div_cases(count=4000, seed=343):
    rng = random.Random(seed)
    pairs = [(a, b) for a in DIV_EDGE_NUMERATORS for b in DIV_EDGE_DIVISORS]
    for _ in range(count):
        pairs.append((rng.getrandbits(32), rng.getrandbits(32)))
        pairs.append((word(rng.uniform(-4, 4)), word(rng.uniform(1, 2) * 2.0 ** rng.randint(-126, 124))))
    return pairs
