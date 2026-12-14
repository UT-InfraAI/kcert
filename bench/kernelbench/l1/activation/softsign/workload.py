"""Pinned Softsign fixtures and exact rational FP32 reference arithmetic."""
from __future__ import annotations
import copy
import json
from pathlib import Path
import struct

from bench.quant.awq_gemv.reference import add, decode, round_bits

PACKAGE = Path(__file__).resolve().parent
SHAPE = (4096, 393216)
FULL = SHAPE[0] * SHAPE[1]
EDGE_WORDS = (0, 0x80000000, 0x3F800000, 0xBF800000,
              1, 0x80000001, 0x007FFFFF, 0x807FFFFF,
              0x00800000, 0x80800000, 0x7F7FFFFF, 0xFF7FFFFF,
              0x3F7FFFFF, 0xBF7FFFFF, 0x3F800001, 0xBF800001,
              0x3EAAAAAB, 0xBEAAAAAB, 0x4B000000, 0xCB000000,
              0x7F800000, 0xFF800000, 0x7FC12345, 0xFFC12345,
              0x7FA12345, 0xFFA12345, 0x33800000, 0xB3800000)


def reference_word(raw):
    """RNE add and division from exact integer ratios; arithmetic NaNs by class.

    The source's ordered selection can give -0 as magnitude for input +0;
    adding one erases that sign. Finite final results match abs/add/divide,
    including subnormals and the original input zero sign. Inf/Inf and NaN
    yield arithmetic NaN; this oracle makes no payload/signaling-bit promise.
    """
    if type(raw) is not int or not 0 <= raw < 1 << 32:
        raise ValueError('expected an unsigned FP32 encoding')
    kind, value, negative = decode(raw, 'f32')
    if kind != 'finite':
        return 0x7FC00000
    denominator = add(0x3F800000, raw & 0x7FFFFFFF, 'f32')
    _, divisor, _ = decode(denominator, 'f32')
    return round_bits(value / divisor, 'f32', negative_zero=negative)


def compact_caller(capacity, active, *, input_path=None):
    if type(capacity) is not int or capacity < 1 or not 0 <= active <= capacity:
        raise ValueError('active count must fit positive capacity')
    caller = {'arguments': [{'allocation': i, 'offset': 0, 'extent': capacity, 'stride': 1}
                           for i in (0, 1)] + [{'integer': active}], 'allocations': []}
    pattern = struct.pack('<4f', -1.0, 0.5, -0.125, 0.25)
    for identity in (0, 1):
        data = ({'kind': 'file', 'path': str(Path(input_path).resolve()), 'offset': 0}
                if identity == 0 and input_path else
                {'kind': 'pattern', 'bytes': list(pattern) if identity == 0 else [0xA5]})
        base = 4096 + identity * (capacity * 4 + 4096)
        caller['allocations'].append({'identity': identity, 'base': base, 'virtual_base': base,
            'size': capacity * 4 + 32, 'live': True, 'readable': identity == 0,
            'writable': identity == 1, 'buffer': {'kind': 'segments', 'segments': [
                {'size': capacity * 4, 'buffer': data},
                {'size': 32, 'buffer': {'kind': 'pattern', 'bytes': [0xD0 + identity]}}]}})
    caller['windows'] = [{'identity': i, 'start': 0, 'count': min(64, capacity * 4)} for i in (0, 1)]
    caller['windows'] += [{'identity': i, 'start': capacity * 4, 'count': 32} for i in (0, 1)]
    return caller


def fixture(capacity=64):
    source = (PACKAGE / 'source.mlir').read_bytes().replace(b'64xf32', str(capacity).encode() + b'xf32')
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
