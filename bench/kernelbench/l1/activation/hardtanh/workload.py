"""Immutable HardTanh fixtures and an independent integer-only FP32 oracle."""
from __future__ import annotations

import copy
import json
from pathlib import Path
import struct

PACKAGE = Path(__file__).resolve().parent
SHAPE = (4096, 393216)
FULL = SHAPE[0] * SHAPE[1]
MINIMUM_BITS = 0xBF800000
MAXIMUM_BITS = 0x3F800000
EDGE_WORDS = (
    0, 0x80000000, 0x3F000000, 0xBF000000,
    0x3F800000, 0xBF800000, 0x3F7FFFFF, 0x3F800001,
    0xBF7FFFFF, 0xBF800001, 0x40000000, 0xC0000000,
    1, 0x80000001, 0x007FFFFF, 0x807FFFFF,
    0x00800000, 0x80800000, 0x7F7FFFFF, 0xFF7FFFFF,
    0x7F800000, 0xFF800000, 0x7FC12345, 0xFFC12345,
    0x7FA12345, 0xFFA12345, 0x3EAAAAAB, 0xBEAAAAAB,
)


def reference_word(raw):
    """Clamp magnitude above one; preserve every in-range and NaN encoding."""
    if not isinstance(raw, int) or isinstance(raw, bool) or not 0 <= raw < 1 << 32:
        raise ValueError('expected one unsigned FP32 encoding')
    magnitude = raw & 0x7FFFFFFF
    if magnitude > 0x7F800000:
        return raw
    if magnitude > MAXIMUM_BITS:
        return MINIMUM_BITS if raw & 0x80000000 else MAXIMUM_BITS
    return raw


def compact_caller(capacity, active, *, input_path=None, mixed=False):
    if capacity < 1 or not 0 <= active <= capacity:
        raise ValueError('active count must fit a positive capacity')
    pattern = struct.pack('<4f', -2, -0.5, 0.5, 2) if mixed else struct.pack('<4f', 0.125, 0.5, 0.75, 0.25)
    caller = {'arguments': [{'allocation': i, 'offset': 0, 'extent': capacity, 'stride': 1}
                            for i in (0, 1)] + [{'integer': active}], 'allocations': []}
    for i in (0, 1):
        data = ({'kind': 'file', 'path': str(Path(input_path).resolve()), 'offset': 0}
                if i == 0 and input_path else
                {'kind': 'pattern', 'bytes': list(pattern) if i == 0 else [0xA5]})
        base = 4096 + i * (capacity * 4 + 4096)
        caller['allocations'].append({'identity': i, 'base': base, 'virtual_base': base,
            'size': capacity * 4 + 32, 'live': True, 'readable': i == 0, 'writable': i == 1,
            'buffer': {'kind': 'segments', 'segments': [
                {'size': capacity * 4, 'buffer': data},
                {'size': 32, 'buffer': {'kind': 'pattern', 'bytes': [0xD0 + i]}}]}})
    caller['windows'] = [{'identity': i, 'start': 0, 'count': min(64, capacity * 4)} for i in (0, 1)]
    caller['windows'] += [{'identity': i, 'start': capacity * 4, 'count': 32} for i in (0, 1)]
    return caller


def fixture(capacity=64):
    source = (PACKAGE / 'source.mlir').read_bytes().replace(b'64xf32', str(capacity).encode() + b'xf32')
    contract = json.loads((PACKAGE / 'contract.json').read_text())
    contract['scalars'][0]['upper'] = capacity
    contract['buffers'][0]['initialized'][0]['length'] = ['constant', capacity * 4]
    caller = (json.loads((PACKAGE / 'witness.json').read_text()) if capacity == 64
              else compact_caller(capacity, 0))
    return source, contract, caller


def expected_allocations(caller):
    result = copy.deepcopy(caller['allocations'])
    active = caller['arguments'][2]['integer']
    words = struct.unpack('<' + str(active) + 'I', bytes(result[0]['bytes'][:4 * active]))
    result[1]['bytes'][:4 * active] = struct.pack('<' + str(active) + 'I',
                                                *(reference_word(word) for word in words))
    return result
