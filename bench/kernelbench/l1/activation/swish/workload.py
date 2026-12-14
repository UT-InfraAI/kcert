"""Pinned Swish fixtures and an independent strict FP32 reference trace."""
from __future__ import annotations
import copy
import ctypes
import json
from pathlib import Path
import struct

import numpy as np

PACKAGE = Path(__file__).resolve().parent
SHAPE = (4096, 393216)
FULL = SHAPE[0] * SHAPE[1]
GUARD = 32
# Declared `fp32-exp-approx/v1` Horner coefficients 1/720, ..., 1/2, 1, 1.
EXP_COEFFICIENTS = (0x3AB60B61, 0x3C088889, 0x3D2AAAAB, 0x3E2AAAAB, 0x3F000000, 0x3F800000, 0x3F800000)
EDGE_WORDS = (0, 0x80000000, 0x3F800000, 0xBF800000,
              1, 0x80000001, 0x007FFFFF, 0x807FFFFF,
              0x00800000, 0x80800000, 0x7F7FFFFF, 0xFF7FFFFF,
              0x3F7FFFFF, 0xBF7FFFFF, 0x3F000000, 0xBF000000,
              0x35800000, 0xB5800000, 0x357FFFFF, 0xB57FFFFF,
              0x35800001, 0xB5800001, 0x42D00000, 0xC2D00000,
              0x42CFFFFF, 0xC2CFFFFF, 0x42B20000, 0xC2B20000,
              0x42B1FFFF, 0xC2B1FFFF, 0x42B17217, 0xC2B17218,
              0xC2CE8ED0, 0x42CE8ED1, 0x40A00000, 0xC0A00000,
              0x41200000, 0xC1200000, 0x4B000000, 0xCB000000,
              0x7F800000, 0xFF800000, 0x7FC12345, 0xFFC12345,
              0x7FA12345, 0xFFA12345, 0x33800000, 0xB3800000,
              0x3E800000, 0x3F400000, 0x3DCCCCCD, 0x3F7FFFFE,
              0x3C23D70A, 0x3A83126F, 0x3F19999A, 0x3F333333,
              0x3EAAAAAB, 0xBEAAAAAB, 0x41A00000, 0xC1A00000,
              0x42000000, 0xC2000000, 0x3F666666, 0x3F59999A,
              0xC2AE0000, 0xC2AE0001, 0x42AE0000, 0x42AE0001, 0x42B17218, 0x42B17217,
              0xC2B17218, 0xC2B17217, 0xC2AF0000, 0x42AF0000, 0xC2AD0000, 0x42AD0000)

_libm = ctypes.CDLL('libm.so.6')
_libm.fmaf.argtypes = [ctypes.c_float] * 3
_libm.fmaf.restype = ctypes.c_float


def as_float(word):
    return np.array([word], dtype='<u4').view('<f4')[0]


def bits(value):
    return int(np.array([value], dtype='<f4').view('<u4')[0])


def fma(a, b, c):
    """Single-rounding fused multiply-add from the host C library."""
    return np.float32(_libm.fmaf(float(a), float(b), float(c)))


def approx_exp(raw):
    """Independent trace of the declared `fp32-exp-approx/v1` graph."""
    if raw & 0x7FFFFFFF > 0x7F800000:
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


def approx_div(numerator, divisor):
    """Independent trace of the declared `fp32-div-approx/v1` graph."""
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
    return 0x7FC00000 if word & 0x7FFFFFFF > 0x7F800000 else word


def reference_word(raw):
    """Source trace: x * (1 / (1 + exp(-x))) with the declared approximate
    `fp32-exp-approx/v1` exponential and `fp32-div-approx/v1` division.

    Negation is the exact multiplication by -1 and the addition and the final
    multiplication round once to nearest-even. Arithmetic NaNs are returned
    canonically; the native relation observes output NaNs by class only.
    """
    if type(raw) is not int or not 0 <= raw < 1 << 32:
        raise ValueError('expected an unsigned FP32 encoding')
    if raw & 0x7FFFFFFF > 0x7F800000:
        return 0x7FC00000
    x = as_float(raw)
    with np.errstate(all='ignore'):
        e = as_float(approx_exp(bits(x * np.float32(-1))))
        denominator = np.float32(1) + e
        sigmoid = as_float(approx_div(0x3F800000, bits(denominator)))
        y = x * sigmoid
    word = bits(y)
    return 0x7FC00000 if word & 0x7FFFFFFF > 0x7F800000 else word


def _round_fp32(q):
    """Nearest-even FP32 word of a positive rational, overflowing to +inf."""
    from fractions import Fraction
    if q >= Fraction(2 ** 128) - Fraction(2 ** 103):
        return 0x7F800000
    e = max(q.numerator.bit_length() - q.denominator.bit_length(), -126)
    if Fraction(2) ** e > q:
        e -= 1
    ulp = Fraction(2) ** (max(e, -126) - 23)
    n, rest = divmod(q / ulp, 1)
    if rest > Fraction(1, 2) or (rest == Fraction(1, 2) and n % 2):
        n += 1
    value = n * ulp
    return 0x7F800000 if value >= 2 ** 128 else struct.unpack('<I', struct.pack('<f', float(value)))[0]


def hardware_ex2_witness(t):
    """The consistency witness for hw_ex2 (fp32_ex2_nearest, spec/target/HardwareArithmetic.v):
    the nearest-even FP32 value of 2^t on normal words, +1 on zeros and subnormals,
    +0 for -inf, +inf for +inf and the canonical NaN for NaNs."""
    import decimal
    from fractions import Fraction
    exponent, fraction = (t >> 23) & 0xFF, t & 0x7FFFFF
    if exponent == 0xFF:
        return 0x7FC00000 if fraction else (0 if t >> 31 else 0x7F800000)
    if exponent == 0:
        return 0x3F800000
    q = Fraction((1 << 23) + fraction) * Fraction(2) ** (exponent - 150) * (-1 if t >> 31 else 1)
    if q > 128:
        return 0x7F800000
    if q < -151:
        return 0
    if q.denominator == 1:
        return _round_fp32(Fraction(2) ** q.numerator)
    with decimal.localcontext() as context:
        context.prec = 80
        value = decimal.Decimal(2) ** (decimal.Decimal(q.numerator) / decimal.Decimal(q.denominator))
    return _round_fp32(Fraction(value))


def hardware_reference_word(raw):
    """Model of the hardware source (#370): the source semantics with hw_ex2 and
    hw_rcp realized by the consistency witnesses, as in the extracted CPU model:
    x * mul.rn(1, rcp(1 + ex2(mul.rn(-x, log2 e)))) with rcp the correctly
    rounded FP32 reciprocal. NaN results are canonical."""
    if type(raw) is not int or not 0 <= raw < 1 << 32:
        raise ValueError('expected an unsigned FP32 encoding')
    if raw & 0x7FFFFFFF > 0x7F800000:
        return 0x7FC00000
    x = as_float(raw)
    with np.errstate(all='ignore'):
        t = bits(np.float32(x * np.float32(-1)) * np.float32(as_float(0x3FB8AA3B)))
        e = as_float(hardware_ex2_witness(t))
        denominator = np.float32(1) + e
        r = np.float32(1) / denominator
        sigmoid = np.float32(1) * r
        y = x * sigmoid
    word = bits(y)
    return 0x7FC00000 if word & 0x7FFFFFFF > 0x7F800000 else word


def hardware_policy_holds(raw, result):
    """Derived numerical policy of the hardware source (README): for finite x,
    |Y - y*| <= (2^-19 + 2^-23 |x| sigma(-x)) |y*| + 2^-110 with y* = x / (1 + exp(-x));
    NaN gives a NaN, +inf gives +inf and -inf gives a NaN."""
    import decimal
    from fractions import Fraction
    nan = lambda w: w & 0x7FFFFFFF > 0x7F800000
    if nan(raw):
        return nan(result)
    if raw == 0x7F800000:
        return result == 0x7F800000
    if raw == 0xFF800000:
        return nan(result)
    if (result >> 23) & 0xFF == 0xFF:
        return False
    def exact(word):
        exponent, fraction = (word >> 23) & 0xFF, word & 0x7FFFFF
        value = (Fraction(fraction, 1 << 149) if exponent == 0 else
                 Fraction((1 << 23) + fraction) * Fraction(2) ** (exponent - 150))
        return -value if word >> 31 else value
    with decimal.localcontext() as context:
        context.prec = 80
        D = decimal.Decimal
        q = exact(raw)
        x = D(q.numerator) / D(q.denominator)
        if x > 1000:
            star, sigma = x, D(0)
        elif x < -1000:
            star, sigma = D(0), D(1)
        else:
            star, sigma = x / (1 + (-x).exp()), 1 / (1 + x.exp())
        r = exact(result)
        error = abs(D(r.numerator) / D(r.denominator) - star)
        return error <= (D(2) ** -19 + D(2) ** -23 * abs(x) * sigma) * abs(star) + D(2) ** -110


def compact_caller(capacity, active):
    if type(capacity) is not int or capacity < 1 or not 0 <= active <= capacity:
        raise ValueError('active count must fit positive capacity')
    caller = {'arguments': [{'allocation': i, 'offset': 0, 'extent': capacity, 'stride': 1}
                           for i in (0, 1)] + [{'integer': active}], 'allocations': []}
    pattern = struct.pack('<4f', -1.0, 0.5, -0.125, 0.25)
    for identity in (0, 1):
        base = 4096 + identity * (capacity * 4 + 4096)
        caller['allocations'].append({'identity': identity, 'base': base, 'virtual_base': base,
            'size': capacity * 4 + GUARD, 'live': True, 'readable': identity == 0,
            'writable': identity == 1, 'buffer': {'kind': 'segments', 'segments': [
                {'size': capacity * 4, 'buffer': {'kind': 'pattern',
                                                  'bytes': list(pattern) if identity == 0 else [0xA5]}},
                {'size': GUARD, 'buffer': {'kind': 'pattern', 'bytes': [0xD0 + identity]}}]}})
    caller['windows'] = [{'identity': i, 'start': 0, 'count': min(64, capacity * 4)} for i in (0, 1)]
    caller['windows'] += [{'identity': i, 'start': capacity * 4, 'count': GUARD} for i in (0, 1)]
    return caller


def small_witness(capacity=64):
    words = (list(EDGE_WORDS) * ((capacity + len(EDGE_WORDS) - 1) // len(EDGE_WORDS)))[:capacity]
    data = struct.pack('<' + str(capacity) + 'I', *words)
    allocations = []
    for identity in (0, 1):
        contents = data if identity == 0 else bytes([0xA5]) * (capacity * 4)
        allocations.append({'identity': identity, 'base': 4096 * (identity + 1), 'virtual_base': 4096 * (identity + 1),
                            'size': capacity * 4 + GUARD, 'live': True, 'readable': identity == 0,
                            'writable': identity == 1,
                            'bytes': list(contents) + [0xD0 + identity] * GUARD})
    return {'arguments': [{'allocation': i, 'offset': 0, 'extent': capacity, 'stride': 1}
                          for i in (0, 1)] + [{'integer': capacity}], 'allocations': allocations}


# Source variants: the proved software approximations (#343) and the declared
# hardware approximations under the explicit A100 device premise (#370).
SOURCES = {'approx': 'source.mlir', 'hw': 'source_hw.mlir'}


def fixture(capacity=64, profile='approx'):
    source = (PACKAGE / SOURCES[profile]).read_bytes().replace(b'64xf32', str(capacity).encode() + b'xf32')
    contract = json.loads((PACKAGE / 'contract.json').read_text())
    contract['scalars'][0]['upper'] = capacity
    contract['buffers'][0]['initialized'][0]['length'] = ['constant', capacity * 4]
    witness = (json.loads((PACKAGE / 'witness.json').read_text()) if capacity == 64
               else compact_caller(capacity, 0))
    return source, contract, witness


def expected_allocations(caller):
    result = copy.deepcopy(caller['allocations'])
    active = caller['arguments'][2]['integer']
    words = struct.unpack('<' + str(active) + 'I', bytes(result[0]['bytes'][:4 * active]))
    result[1]['bytes'][:4 * active] = struct.pack('<' + str(active) + 'I',
                                               *(reference_word(word) for word in words))
    return result
