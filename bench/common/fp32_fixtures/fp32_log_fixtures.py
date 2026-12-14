"""Independent traces, boundary words and a high-precision oracle for the
declared `fp32-log-approx/v1` and `fp32-log1p-approx/v1` profiles (#358).

The traces implement the published graphs directly with host binary32
arithmetic (numpy) and libm `fmaf`; they do not use the compiler. The oracle
uses the exact rational value of each input word and 100-digit decimal `ln`,
independently of the traces, and checks the stated purely relative bounds.
"""
from __future__ import annotations
import ctypes
import decimal
from fractions import Fraction
import random
import struct

import numpy as np

LOG_PROFILE = 'fp32-log-approx/v1'
LOG1P_PROFILE = 'fp32-log1p-approx/v1'
# Q(f) = c0 + c1 f + ... + c7 f^7 and the kernel f + f^2 Q(f).
KERNEL = (0xBEFFFFFB, 0x3EAAAB75, 0xBE800303, 0x3E4C6BFA, 0xBE298F6B, 0x3E18882B, 0xBE13457E, 0x3DB60889)
LN2 = 0x3F317218
SPLIT = 0x3F3504F3
_libm = ctypes.CDLL('libm.so.6')
_libm.fmaf.argtypes = [ctypes.c_float] * 3
_libm.fmaf.restype = ctypes.c_float


def as_float(word):
    return np.array([word & 0xFFFFFFFF], dtype='<u4').view('<f4')[0]


def bits(value):
    return int(np.array([value], dtype='<f4').view('<u4')[0])


def fma(a, b, c):
    return np.float32(_libm.fmaf(float(a), float(b), float(c)))


def is_nan(word):
    return word & 0x7FFFFFFF > 0x7F800000


def _signed(word):
    return word - (1 << 32) if word >= 1 << 31 else word


def _split(word):
    """Integer exponent e and mantissa word with bits(m) = bits - (e << 23)."""
    exponent = _signed((word - SPLIT) & 0xFFFFFFFF) >> 23
    mantissa = (word - ((exponent << 23) & 0xFFFFFFFF)) & 0xFFFFFFFF
    return exponent, mantissa


def _kernel(f):
    s = f * f
    q = as_float(KERNEL[-1])
    for coefficient in reversed(KERNEL[:-1]):
        q = fma(q, f, as_float(coefficient))
    return fma(q, s, f)


def log_trace(raw):
    if raw & 0x7FFFFFFF == 0:
        return 0xFF800000
    if raw > 0x7F800000:
        return 0x7FC00000
    if raw == 0x7F800000:
        return 0x7F800000
    with np.errstate(all='ignore'):
        subnormal = raw < 0x00800000
        x = as_float(raw)
        scaled = bits(x * np.float32(8388608.0)) if subnormal else raw
        exponent, mantissa = _split(scaled)
        exponent_word = (exponent + 0x4B400000) & 0xFFFFFFFF
        bias = np.float32(-12582935.0) if subnormal else np.float32(-12582912.0)
        e = as_float(exponent_word) + bias
        f = as_float(mantissa) + np.float32(-1.0)
        return bits(fma(e, as_float(LN2), _kernel(f)))


def log1p_trace(raw):
    if raw == 0x80000000:
        return raw
    if is_nan(raw) or raw > 0xBF800000:
        return 0x7FC00000
    if raw == 0xBF800000:
        return 0xFF800000
    if raw == 0x7F800000:
        return 0x7F800000
    with np.errstate(all='ignore'):
        x = as_float(raw)
        u = bits(x + np.float32(1.0))
        exponent, mantissa = _split(u)
        exponent_word = (exponent + 0x4B400000) & 0xFFFFFFFF
        e = as_float(exponent_word) + np.float32(-12582912.0)
        f = x if exponent == 0 else as_float(mantissa) + np.float32(-1.0)
        return bits(fma(e, as_float(LN2), _kernel(f)))


def exact(word):
    """Exact rational value of a finite FP32 word."""
    exponent, fraction = (word >> 23) & 0xFF, word & 0x7FFFFF
    if exponent == 0xFF:
        raise ValueError('not finite')
    value = Fraction(fraction, 1 << 149) if exponent == 0 else Fraction((1 << 23) + fraction) * Fraction(2) ** (exponent - 150)
    return -value if word >> 31 else value


def ln_decimal(value: Fraction):
    """ln(value) for value > 0 to 100 significant decimal digits."""
    with decimal.localcontext() as context:
        context.prec = 100
        argument = decimal.Decimal(value.numerator) / decimal.Decimal(value.denominator)
        return Fraction(argument.ln())


LOG_RELATIVE = Fraction(1, 1 << 21)
LOG1P_RELATIVE = Fraction(1, 1 << 20)


def _finite(word):
    return (word >> 23) & 0xFF != 0xFF


def log_bound_holds(raw, result):
    """The stated contract on a finite input x > 0."""
    x = exact(raw)
    if not _finite(result):
        return False
    if x == 1:
        return exact(result) == 0
    reference = ln_decimal(x)
    return abs(exact(result) - reference) <= LOG_RELATIVE * abs(reference)


def log1p_bound_holds(raw, result):
    """The stated contract on a finite input x > -1."""
    x = exact(raw)
    if not _finite(result):
        return False
    if x == 0:
        return exact(result) == 0
    reference = ln_decimal(1 + x)
    return abs(exact(result) - reference) <= LOG1P_RELATIVE * abs(reference)


def log_in_domain(raw):
    return 0 < raw < 0x7F800000


def log1p_in_domain(raw):
    return raw < 0x7F800000 or 0x80000000 <= raw < 0xBF800000


def word(value):
    return struct.unpack('<I', struct.pack('<f', value))[0]


def _neighbors(center):
    return [(center + delta) & 0xFFFFFFFF for delta in (-2, -1, 0, 1, 2)]


LOG_EDGE = sorted(set(
    [0, 0x80000000, 1, 2, 0x00000123, 0x007FFFFF, 0x00400000, 0x00800000, 0x00800001, 0x80000001, 0x807FFFFF,
     0x7F7FFFFF, 0x7F7FFFFE, 0x7F000000, 0x7F800000, 0xFF800000, 0x7FC00000, 0xFFC00000, 0x7F800001, 0xFF812345,
     0xBF800000, 0xBF7FFFFF, 0xFF7FFFFF, 0xC0000000, word(2.718281828), word(10.0), word(1e-30), word(3.0e38)] +
    _neighbors(0x3F800000) + _neighbors(SPLIT) + _neighbors(SPLIT + (1 << 23)) + _neighbors(0x3F000000) +
    _neighbors(0x40000000) + _neighbors(0x3E800000) + _neighbors(0x4B800000)))
LOG1P_EDGE = sorted(set(
    [0, 0x80000000, 1, 0x80000001, 0x007FFFFF, 0x807FFFFF, 0x00800000, 0x80800000,
     0x33000000, 0xB3000000, 0x33800000, 0xB3800000, 0x34000000, 0xB4000000, 0x2F800000, 0xAF800000,
     0x3F800000, 0x40000000, 0x4B800000, 0x4C000000, 0x7F7FFFFF, 0x7F800000, 0xFF800000, 0x7FC00000,
     0xFFC00000, 0x7F800001, 0xFF812345, 0xBF000000, 0xBF000001, 0xBEFFFFFF, 0xFF7FFFFF,
     word(1e-10), word(-1e-10), word(-0.999), word(19.99), word(20.0), word(20.01), word(-20.0), word(87.0)] +
    _neighbors(0xBF800000) + _neighbors(word(float(np.float32(as_float(SPLIT))) - 1.0)) +
    _neighbors(word(2.0 * float(as_float(SPLIT)) - 1.0)) + _neighbors(word(float(as_float(SPLIT)) - 1.0) | 0)))


def log_cases(count=4000, seed=358):
    rng = random.Random(seed)
    words = list(LOG_EDGE)
    for _ in range(count):
        words.append(rng.randrange(1, 0x7F800000))
        words.append(word(rng.uniform(0.25, 4.0)))
        words.append(rng.getrandbits(32))
    return words


def log1p_cases(count=4000, seed=358):
    rng = random.Random(seed)
    words = list(LOG1P_EDGE)
    for _ in range(count):
        words.append(word(rng.uniform(-0.999, 3.0)))
        words.append(word(rng.uniform(-1.0, 1.0) * 2.0 ** rng.randint(-140, 0)))
        words.append(rng.getrandbits(32))
    return words
