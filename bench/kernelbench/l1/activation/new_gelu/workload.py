"""Pinned NewGELU fixtures, caller descriptors, the CPU-model trace and the
derived numerical policy of the hardware source (#335).

Source (source_hw.mlir), with K1 = 0x3D372713 (0.044715) and K0 = 0x3F4C422A
(sqrt(2/pi)), the FP32 roundings PyTorch uses for the Python doubles:

    a = x*x; p = a*x; b = p*K1; c = x + b; z = c*K0; w = z*(-2)
    E = exp_hw(w); D = E + 1; q = div_hw(2, D)        # q = 1 + tanh(z) = 2/(1+exp(-2z))
    Y = (x*0.5) * q

Every strict operation rounds once to nearest-even. exp_hw(w) is
hw_ex2(mul.rn(w, log2 e)) and div_hw(2, D) is mul.rn(2, hw_rcp(D)), with the
functions of the hardware model. ``hardware_reference_word``
is the CPU model: the same trace with the consistency witnesses (nearest FP32
2^t and the correctly rounded reciprocal). ``hardware_policy_holds`` is the
derived policy (README) that every permitted result, so the device under the
device premise, meets.
"""
from __future__ import annotations
import copy
import decimal
from fractions import Fraction
import json
from pathlib import Path
import struct

import numpy as np

from bench.kernelbench.l1.activation.swish.workload import hardware_ex2_witness, as_float, bits

PACKAGE = Path(__file__).resolve().parent
SHAPE = (8192, 8192)
FULL = SHAPE[0] * SHAPE[1]
GUARD = 4096
LOG2E = 0x3FB8AA3B
K1 = 0x3D372713   # float32(0.044715)       = 0.044714998453855515
K0 = 0x3F4C422A   # float32(sqrt(2 / pi))   = 0.7978845834732056
TWO, ONE, HALF, MINUS_TWO = 0x40000000, 0x3F800000, 0x3F000000, 0xC0000000
CANONICAL_NAN = 0x7FC00000
# 80-digit pi; sqrt(2/pi) and 0.044715 are exact decimal reals in the policy.
PI = decimal.Decimal('3.1415926535897932384626433832795028841971693993751058209749445923078164062862089986')

EDGE_WORDS = (0x00000000, 0x80000000, 0x3F800000, 0xBF800000,
              0x00000001, 0x80000001, 0x007FFFFF, 0x807FFFFF,
              0x00800000, 0x80800000, 0x7F7FFFFF, 0xFF7FFFFF,
              0x3F7FFFFF, 0xBF7FFFFF, 0x3F000000, 0xBF000000,
              0x1F800000, 0x9F800000, 0x1F7FFFFF, 0x9F7FFFFF,   # x^2 at the bottom of the normal range
              0x20000000, 0xA0000000, 0x33800000, 0xB3800000,
              0x40000000, 0xC0000000, 0x40400000, 0xC0400000,
              0x40A00000, 0xC0A00000, 0x41100000, 0xC1100000,
              0x411E0000, 0xC11E0000, 0x41200000, 0xC1200000,   # exp(w) near the top of the range
              0x41280000, 0xC1280000, 0x41A00000, 0xC1A00000,
              0x55C00000, 0xD5C00000, 0x55E00000, 0xD5E00000,   # x^3 overflow near 6.98e12
              0x5F800000, 0xDF800000, 0x501502F9, 0xD01502F9,
              0x7F800000, 0xFF800000, 0x7FC12345, 0xFFC12345,
              0x7FA12345, 0xFFA12345, 0x3F7FFFFE, 0x3E800000,
              0x3DCCCCCD, 0xBDCCCCCD, 0x3F19999A, 0xBF19999A,
              0x3F666666, 0xBF666666, 0x3C23D70A, 0x33FFFFFF)


def f32(word):
    return np.float32(as_float(word))


def hardware_word(raw, ex2=hardware_ex2_witness, rcp=None):
    """Source trace on one input word with given realizations of hw_ex2 and hw_rcp
    (default: the consistency witnesses). NaN results are canonical."""
    if type(raw) is not int or not 0 <= raw < 1 << 32:
        raise ValueError('expected an unsigned FP32 encoding')
    if raw & 0x7FFFFFFF > 0x7F800000:
        return CANONICAL_NAN
    x = f32(raw)
    with np.errstate(all='ignore'):
        square = x * x
        cube = square * x
        inner = x + cube * f32(K1)
        z = inner * f32(K0)
        w = z * f32(MINUS_TWO)
        e = f32(ex2(bits(w * f32(LOG2E))))
        denominator = e + np.float32(1)
        if rcp is None:
            r = np.float32(1) / denominator
            r = f32(CANONICAL_NAN) if r != r else r
        else:
            r = f32(rcp(bits(denominator)))
        complement = np.float32(2) * r
        y = (x * np.float32(0.5)) * complement
    word = bits(y)
    return CANONICAL_NAN if word & 0x7FFFFFFF > 0x7F800000 else word


def hardware_reference_word(raw):
    return hardware_word(raw)


def _exact(word):
    exponent, fraction = (word >> 23) & 0xFF, word & 0x7FFFFF
    value = (Fraction(fraction, 1 << 149) if exponent == 0 else
             Fraction((1 << 23) + fraction) * Fraction(2) ** (exponent - 150))
    return -value if word >> 31 else value


def exact_terms(raw):
    """(y*, z*, 1 - s*) in 80-digit decimals for a finite input word:
    z* = sqrt(2/pi) (x + 0.044715 x^3), s* = 1/(1 + exp(-2 z*)), y* = x s*
    = 0.5 x (1 + tanh z*)."""
    D = decimal.Decimal
    with decimal.localcontext() as context:
        context.prec = 80
        q = _exact(raw)
        x = D(q.numerator) / D(q.denominator)
        z = (2 / PI).sqrt() * (x + D('0.044715') * x ** 3)
        if 2 * z > 20000:            # exp(-2z) < 10^-8600: below the 80-digit resolution
            return x, z, D(0)
        if 2 * z < -20000:           # |y*| < 10^-8000
            return D(0), z, D(1)
        t = (-2 * z).exp()
        return x / (1 + t), z, t / (1 + t)


def policy_bound(raw):
    """2^-19 (1 + |z*| (1 - s*)) |y*| + 2^-110 for a finite input word."""
    D = decimal.Decimal
    with decimal.localcontext() as context:
        context.prec = 80
        star, z, complement = exact_terms(raw)
        return star, (D(2) ** -19 * (1 + abs(z) * complement)) * abs(star) + D(2) ** -110


def hardware_policy_holds(raw, result):
    """Derived numerical policy of the hardware source (README): for finite x,
    |Y - y*| <= 2^-19 (1 + |z*| (1 - s*)) |y*| + 2^-110 and Y finite;
    NaN gives a NaN, +inf gives +inf and -inf gives a NaN."""
    nan = lambda w: w & 0x7FFFFFFF > 0x7F800000
    if nan(raw):
        return nan(result)
    if raw == 0x7F800000:
        return result == 0x7F800000
    if raw == 0xFF800000:
        return nan(result)
    D = decimal.Decimal
    with decimal.localcontext() as context:
        context.prec = 80
        star, bound = policy_bound(raw)
        if (result >> 23) & 0xFF == 0xFF:
            # Overflow: only the infinity of the sign of x, and only where the
            # bound interval reaches the FP32 overflow threshold 2^128 - 2^103.
            return (result & 0x7FFFFFFF == 0x7F800000 and (result >> 31) == (raw >> 31)
                    and abs(star) + bound >= D(2) ** 128 - D(2) ** 103)
        r = _exact(result)
        return abs(D(r.numerator) / D(r.denominator) - star) <= bound


def compact_caller(capacity, active):
    if type(capacity) is not int or capacity < 1 or not 0 <= active <= capacity:
        raise ValueError('active count must fit positive capacity')
    caller = {'arguments': [{'allocation': i, 'offset': 0, 'extent': capacity, 'stride': 1}
                           for i in (0, 1)] + [{'integer': active}], 'allocations': []}
    pattern = struct.pack('<4f', -1.0, 0.5, -0.125, 0.25)
    span = (capacity * 4 + GUARD + 4095) // 4096 * 4096
    for identity in (0, 1):
        base = 4096 + identity * (span + 4096)
        caller['allocations'].append({'identity': identity, 'base': base, 'virtual_base': base,
            'size': capacity * 4 + GUARD, 'live': True, 'readable': identity == 0,
            'writable': identity == 1, 'buffer': {'kind': 'segments', 'segments': [
                {'size': capacity * 4, 'buffer': {'kind': 'pattern',
                                                  'bytes': list(pattern) if identity == 0 else [0xA5]}},
                {'size': GUARD, 'buffer': {'kind': 'pattern', 'bytes': [0xD0 + identity]}}]}})
    caller['windows'] = [{'identity': i, 'start': 0, 'count': min(64, capacity * 4)} for i in (0, 1)]
    caller['windows'] += [{'identity': i, 'start': capacity * 4, 'count': 64} for i in (0, 1)]
    return caller


def small_witness(capacity=64):
    words = (list(EDGE_WORDS) * ((capacity + len(EDGE_WORDS) - 1) // len(EDGE_WORDS)))[:capacity]
    data = struct.pack('<' + str(capacity) + 'I', *words)
    allocations = []
    for identity in (0, 1):
        contents = data if identity == 0 else bytes([0xA5]) * (capacity * 4)
        allocations.append({'identity': identity, 'base': 4096 * (identity + 1), 'virtual_base': 4096 * (identity + 1),
                            'size': capacity * 4 + 32, 'live': True, 'readable': identity == 0,
                            'writable': identity == 1,
                            'bytes': list(contents) + [0xD0 + identity] * 32})
    return {'arguments': [{'allocation': i, 'offset': 0, 'extent': capacity, 'stride': 1}
                          for i in (0, 1)] + [{'integer': capacity}], 'allocations': allocations}


def fixture(capacity=64):
    source = (PACKAGE / 'source_hw.mlir').read_bytes().replace(b'64xf32', str(capacity).encode() + b'xf32')
    contract = json.loads((PACKAGE / 'contract.json').read_text())
    contract['scalars'][0]['upper'] = capacity
    contract['buffers'][0]['initialized'][0]['length'] = ['constant', capacity * 4]
    witness = (json.loads((PACKAGE / 'witness.json').read_text()) if capacity == 64
               else compact_caller(capacity, 0))
    return source, contract, witness


def model_allocations(caller):
    result = copy.deepcopy(caller['allocations'])
    active = caller['arguments'][2]['integer']
    words = struct.unpack('<' + str(active) + 'I', bytes(result[0]['bytes'][:4 * active]))
    result[1]['bytes'][:4 * active] = struct.pack('<' + str(active) + 'I',
                                               *(hardware_reference_word(w) for w in words))
    return result
