"""Pinned Sigmoid fixtures and an independent strict FP32 reference trace.

The source computes PyTorch's CUDA form ``1 / (1 + exp(-x))`` with the declared
``fp32-exp-software/v2`` exponential. The oracle below re-derives that strict
trace from libm ``fmaf`` and NumPy FP32 multiply/add/divide (each one IEEE
nearest-even operation); it imports no compiler code.

``source_hw.mlir`` (#331, profiles of #370) is the same expression with the
declared hardware exponential ``fp32-exp-hw/v1`` and hardware division
``fp32-div-hw/v1``. ``hardware_reference_word`` is its model with the
consistency witnesses; ``hardware_policy_holds`` is its derived numerical
policy (README, "Hardware profiles").
"""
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
PROFILE = 'fp32-exp-software/v2'
# 1/k! for k = 0..10 in increasing degree, as FP32 words (FloatingExpSoftware.v).
COEFFICIENTS = (0x3F800000, 0x3F800000, 0x3F000000, 0x3E2AAAAB, 0x3D2AAAAB, 0x3C088889,
                0x3AB60B61, 0x39500D01, 0x37D00D01, 0x3638EF1D, 0x3493F27E)
EDGE_WORDS = (0, 0x80000000, 0x3F800000, 0xBF800000,
              1, 0x80000001, 0x007FFFFF, 0x807FFFFF,
              0x00800000, 0x80800000, 0x7F7FFFFF, 0xFF7FFFFF,
              0x3F7FFFFF, 0xBF7FFFFF, 0x3F800001, 0xBF800001,
              0x35800000, 0xB5800000, 0x357FFFFF, 0xB57FFFFF, 0x35800001, 0xB5800001,
              0x42D00000, 0xC2D00000, 0x42CFFFFF, 0xC2CFFFFF,
              0x42B20000, 0xC2B20000, 0x42B1FFFF, 0xC2B1FFFF,
              0x41800000, 0xC1800000, 0x41200000, 0xC1200000,
              0x7F800000, 0xFF800000, 0x7FC12345, 0xFFC12345,
              0x7FA12345, 0xFFA12345, 0x3EAAAAAB, 0x3F7FFFFE)

# Hardware-source thresholds: D = 1 + E reaches 2^126 near x = -87.34, E or D
# overflows near x = -88.72, the pre-multiplied exponent leaves the normal
# range, and exp(-x) underflows near x = 87.3 and x = 103.97.
HW_EDGE_WORDS = (0xC2AE0000, 0xC2AEAC50, 0xC2AEAC4F, 0xC2AF0000, 0xC2B17217, 0xC2B17218,
                 0xC2B17219, 0x42AE0000, 0x42AEAC50, 0x42CFF1B5, 0x3F317218, 0x40000000)

_fma = ctypes.CDLL('libm.so.6').fmaf
_fma.argtypes = [ctypes.c_float] * 3
_fma.restype = ctypes.c_float


def _f(raw):
    return np.array([raw], dtype=np.uint32).view(np.float32)[0]


def _w(value):
    return int(np.array([value], dtype=np.float32).view(np.uint32)[0])


def exp_word(raw):
    """Strict trace of the declared v2 engine (fp32_exp_guarded)."""
    magnitude = raw & 0x7FFFFFFF
    if magnitude > 0x7F800000:
        return 0x7FC00000
    if magnitude <= 0x35800000:
        return 0x3F800000
    negative = raw >= 0x80000000
    if negative and magnitude >= 0x42D00000:
        return 0
    if not negative and magnitude >= 0x42B20000:
        return 0x7F800000
    with np.errstate(all='ignore'):
        reduced = np.float32(_f(magnitude) * _f(0x3C000000))
        value = _f(COEFFICIENTS[-1])
        for coefficient in reversed(COEFFICIENTS[:-1]):
            value = np.float32(_fma(float(reduced), float(value), float(_f(coefficient))))
        for _ in range(6):
            value = np.float32(value * value)
        if negative:
            value = np.float32(np.float32(1) / value)
        return _w(np.float32(value * value))


def reference_word(raw):
    """Source trace: y = 1 / (1 + exp(x * -1)); arithmetic NaNs by class."""
    if type(raw) is not int or not 0 <= raw < 1 << 32:
        raise ValueError('expected an unsigned FP32 encoding')
    if raw & 0x7FFFFFFF > 0x7F800000:
        return 0x7FC00000
    e = exp_word(raw ^ 0x80000000)
    with np.errstate(all='ignore'):
        denominator = np.float32(np.float32(1) + _f(e))
        return _w(np.float32(np.float32(1) / denominator))


def compact_caller(capacity, active, *, pattern=None):
    if type(capacity) is not int or capacity < 1 or not 0 <= active <= capacity:
        raise ValueError('active count must fit positive capacity')
    caller = {'arguments': [{'allocation': i, 'offset': 0, 'extent': capacity, 'stride': 1}
                            for i in (0, 1)] + [{'integer': active}], 'allocations': []}
    pattern = pattern or struct.pack('<4f', 0.25, 0.5, 0.125, 0.75)
    for identity in (0, 1):
        data = {'kind': 'pattern', 'bytes': list(pattern) if identity == 0 else [0xA5]}
        base = 4096 + identity * (capacity * 4 + 4096)
        caller['allocations'].append({'identity': identity, 'base': base, 'virtual_base': base,
            'size': capacity * 4 + 32, 'live': True, 'readable': identity == 0,
            'writable': identity == 1, 'buffer': {'kind': 'segments', 'segments': [
                {'size': capacity * 4, 'buffer': data},
                {'size': 32, 'buffer': {'kind': 'pattern', 'bytes': [0xD0 + identity]}}]}})
    caller['windows'] = [{'identity': i, 'start': 0, 'count': min(64, capacity * 4)} for i in (0, 1)]
    caller['windows'] += [{'identity': i, 'start': capacity * 4, 'count': 32} for i in (0, 1)]
    return caller


def dense_witness(capacity=64, edges=EDGE_WORDS):
    """Dense small caller: edge encodings, then seeded words; poisoned output."""
    import random
    rng = random.Random(331)
    words = list(edges) + [rng.getrandbits(32) for _ in range(max(0, capacity - len(edges)))]
    words = words[:capacity]
    caller = {'arguments': [{'allocation': i, 'offset': 0, 'extent': capacity, 'stride': 1}
                            for i in (0, 1)] + [{'integer': capacity}], 'allocations': []}
    for identity in (0, 1):
        body = struct.pack('<' + str(capacity) + 'I', *words) if identity == 0 else bytes([0xA5]) * capacity * 4
        caller['allocations'].append({'identity': identity, 'base': 4096 + identity * 4096,
            'virtual_base': 4096 + identity * 4096, 'size': capacity * 4 + 32, 'live': True,
            'readable': identity == 0, 'writable': identity == 1,
            'bytes': list(body + bytes([0xD0 + identity]) * 32)})
    return caller


# Source variants: the strict v2 study (#351) and the declared hardware profiles (#370).
SOURCES = {'strict': 'source.mlir', 'hw': 'source_hw.mlir'}
WITNESSES = {'strict': 'witness.json', 'hw': 'witness_hw.json'}


def hardware_reference_word(raw):
    """Model of the hardware source: the source semantics with hw_ex2 and hw_rcp
    realized by the consistency witnesses, as in the extracted CPU model:
    mul.rn(1, rcp(RN(1 + ex2(mul.rn(mul.rn(x, -1), log2 e))))) with rcp the
    correctly rounded FP32 reciprocal. NaN results are canonical."""
    from bench.kernelbench.l1.activation.swish.workload import hardware_ex2_witness
    if type(raw) is not int or not 0 <= raw < 1 << 32:
        raise ValueError('expected an unsigned FP32 encoding')
    if raw & 0x7FFFFFFF > 0x7F800000:
        return 0x7FC00000
    with np.errstate(all='ignore'):
        t = _w(np.float32(np.float32(_f(raw) * np.float32(-1)) * _f(0x3FB8AA3B)))
        denominator = np.float32(np.float32(1) + _f(hardware_ex2_witness(t)))
        word = _w(np.float32(np.float32(1) * np.float32(np.float32(1) / denominator)))
    return 0x7FC00000 if word & 0x7FFFFFFF > 0x7F800000 else word


def hardware_policy_holds(raw, result):
    """Derived numerical policy of the hardware source: for finite x,
    |Y - s| <= (2^-19 + 2^-23 |x| (1 - s)) s + 2^-126 with s = 1 / (1 + exp(-x))
    and Y finite; NaN gives a NaN, +inf a finite Y within 2^-19 of 1 and -inf a
    finite Y of magnitude at most 2^-126. Exact decimal arithmetic (80 digits)."""
    import decimal
    from fractions import Fraction
    nan = lambda w: w & 0x7FFFFFFF > 0x7F800000
    if nan(raw):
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
        r = exact(result)
        y = D(r.numerator) / D(r.denominator)
        if raw == 0x7F800000:
            return abs(y - 1) <= D(2) ** -19
        if raw == 0xFF800000:
            return abs(y) <= D(2) ** -126
        q = exact(raw)
        x = D(q.numerator) / D(q.denominator)
        if x > 1000:
            s, complement = D(1), D(0)          # exp(-x) < 10^-400, below the 80-digit resolution
        elif x < -1000:
            s, complement = D(0), D(1)
        else:
            s, complement = 1 / (1 + (-x).exp()), 1 / (1 + x.exp())
        return abs(y - s) <= (D(2) ** -19 + D(2) ** -23 * abs(x) * complement) * s + D(2) ** -126


def fixture(capacity=64, alignment=4, profile='strict'):
    """Source, caller contract and witness; alignment is an explicit contract field."""
    source = (PACKAGE / SOURCES[profile]).read_bytes().replace(b'64xf32', str(capacity).encode() + b'xf32')
    contract = json.loads((PACKAGE / 'contract.json').read_text())
    contract['scalars'][0]['upper'] = capacity
    for buffer in contract['buffers']:
        buffer['alignment'] = alignment
    contract['buffers'][0]['initialized'][0]['length'] = ['constant', capacity * 4]
    witness = (json.loads((PACKAGE / WITNESSES[profile]).read_text()) if capacity == 64
               else compact_caller(capacity, 0))
    return source, contract, witness


def expected_allocations(caller, profile='strict'):
    trace = reference_word if profile == 'strict' else hardware_reference_word
    result = copy.deepcopy(caller['allocations'])
    active = caller['arguments'][2]['integer']
    words = struct.unpack('<' + str(active) + 'I', bytes(result[0]['bytes'][:4 * active]))
    result[1]['bytes'][:4 * active] = struct.pack('<' + str(active) + 'I',
                                                *(trace(word) for word in words))
    return result


if __name__ == '__main__':
    import json
    (PACKAGE / 'witness.json').write_text(json.dumps(dense_witness(), indent=2) + '\n')
    (PACKAGE / 'witness_hw.json').write_text(json.dumps(dense_witness(edges=EDGE_WORDS + HW_EDGE_WORDS), indent=2) + '\n')
