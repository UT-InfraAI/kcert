"""Pinned CUDA HardSigmoid expression, callers, and integer FP32 oracle."""
from __future__ import annotations

import copy
import json
from pathlib import Path
import struct

PACKAGE = Path(__file__).resolve().parent
SHAPE = (4096, 393216)
FULL = SHAPE[0] * SHAPE[1]
ONE_SIXTH_BITS = 0x3E2AAAAB
CANONICAL_NAN = 0x7FC00000
EDGE_WORDS = (
    0, 0x80000000, 0x3E000000, 0xBE000000,
    0x40400000, 0x403FFFFF, 0x40400001,
    0xC0400000, 0xC03FFFFF, 0xC0400001,
    0x3F800000, 0xBF800000, 0x40000000, 0xC0000000,
    1, 0x80000001, 0x007FFFFF, 0x807FFFFF,
    0x00800000, 0x80800000, 0x7F7FFFFF, 0xFF7FFFFF,
    0x7F800000, 0xFF800000, 0x7FC12345, 0xFFC12345,
    0x7FA12345, 0xFFA12345, 0x3EAAAAAB, 0xBEAAAAAB,
    0x3FC00000, 0xBFC00000,
)


def is_nan(raw):
    return raw & 0x7FFFFFFF > 0x7F800000


def _decode(raw):
    exponent, fraction = (raw >> 23) & 255, raw & 0x7FFFFF
    mantissa = fraction | (0x800000 if exponent else 0)
    return (-mantissa if raw >> 31 else mantissa,
            exponent - 150 if exponent else -149)


def _round_scaled(mantissa, exponent):
    """Round the exact integer * 2**exponent to binary32, nearest-even."""
    sign = 0x80000000 if mantissa < 0 else 0
    mantissa = abs(mantissa)
    if not mantissa:
        return sign
    target_exponent = max(mantissa.bit_length() - 24 + exponent, -149)
    shift = target_exponent - exponent
    if shift > 0:
        quotient, remainder = divmod(mantissa, 1 << shift)
        halfway = 1 << (shift - 1)
        mantissa = quotient + (remainder > halfway or
                                remainder == halfway and quotient & 1)
    else:
        mantissa <<= -shift
    if mantissa >= 1 << 24:
        mantissa >>= 1
        target_exponent += 1
    if mantissa < 1 << 23:
        return sign | mantissa
    encoded_exponent = target_exponent + 150
    if encoded_exponent >= 255:
        return sign | 0x7F800000
    return sign | encoded_exponent << 23 | (mantissa - (1 << 23))


def reference_word(raw):
    """RNE(x + 3), ordered clamp to [0, 6], RNE(* binary32(1/6)).

    This follows the pinned PyTorch CUDA implementation. It is not the
    distinct floating expression (x + 3) / 6 or a fused multiply-add.
    Integer arithmetic supplies both rounding steps without runtime helpers.
    Arithmetic NaNs use the model's canonical NaN; native arithmetic NaN
    encodings are compared under the existing source-derived policy.
    """
    if type(raw) is not int or not 0 <= raw < 1 << 32:
        raise ValueError('expected one unsigned FP32 word')
    if is_nan(raw):
        return CANONICAL_NAN
    if raw == 0x7F800000:
        return 0x3F800000
    if raw == 0xFF800000:
        return 0
    mantissa, exponent = _decode(raw)
    common = min(exponent, 0)
    shifted = _round_scaled((mantissa << (exponent - common)) +
                            (3 << -common), common)
    if shifted & 0x80000000:
        shifted = 0
    shifted = min(shifted, 0x40C00000)
    left, left_exponent = _decode(shifted)
    right, right_exponent = _decode(ONE_SIXTH_BITS)
    return _round_scaled(left * right, left_exponent + right_exponent)


def compact_caller(capacity, active, *, input_path=None):
    if capacity < 1 or not 0 <= active <= capacity:
        raise ValueError('active count must fit positive capacity')
    pattern = list(struct.pack('<' + str(len(EDGE_WORDS)) + 'I', *EDGE_WORDS))
    caller = {'arguments': [{'allocation': i, 'offset': 0, 'extent': capacity,
                             'stride': 1} for i in (0, 1)] + [{'integer': active}],
              'allocations': []}
    for i in (0, 1):
        base = 4096 + i * (capacity * 4 + 4096)
        caller['allocations'].append({
            'identity': i, 'base': base, 'virtual_base': base,
            'size': capacity * 4 + 32, 'live': True,
            'readable': i == 0, 'writable': i == 1,
            'buffer': {'kind': 'segments', 'segments': [
                {'size': capacity * 4, 'buffer':
                    {'kind': 'file', 'path': str(Path(input_path).resolve()), 'offset': 0}
                    if i == 0 and input_path else
                    {'kind': 'pattern', 'bytes': pattern if i == 0 else [0xA5]}},
                {'size': 32, 'buffer': {'kind': 'pattern', 'bytes': [0xD0 + i]}}]}})
    caller['windows'] = [{'identity': i, 'start': 0, 'count': min(64, capacity * 4)}
                         for i in (0, 1)]
    caller['windows'] += [{'identity': i, 'start': capacity * 4, 'count': 32}
                          for i in (0, 1)]
    return caller


def fixture(capacity=64):
    source = (PACKAGE / 'source.mlir').read_bytes().replace(
        b'64xf32', str(capacity).encode() + b'xf32')
    contract = json.loads((PACKAGE / 'contract.json').read_text())
    contract['scalars'][0]['upper'] = capacity
    contract['buffers'][0]['initialized'][0]['length'] = ['constant', capacity * 4]
    if capacity == 64:
        caller = json.loads((PACKAGE / 'witness.json').read_text())
    else:
        caller = compact_caller(capacity, 0)
    return source, contract, caller


def expected_allocations(caller):
    result = copy.deepcopy(caller['allocations'])
    active = caller['arguments'][2]['integer']
    words = struct.unpack('<' + str(active) + 'I', bytes(result[0]['bytes'][:4 * active]))
    result[1]['bytes'][:4 * active] = struct.pack('<' + str(active) + 'I',
                                               *(reference_word(word) for word in words))
    return result
