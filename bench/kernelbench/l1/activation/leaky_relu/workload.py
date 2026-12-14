"""Immutable LeakyReLU fixtures, full-shape generation, and independent oracle."""
from __future__ import annotations

import copy
import json
from pathlib import Path
import struct

PACKAGE = Path(__file__).resolve().parent
SHAPE = (4096, 393216)
FULL = SHAPE[0] * SHAPE[1]
SLOPE_BITS = 0x3C23D70A
EDGE_WORDS = (0, 0x80000000, 0x3F800000, 0xBF800000, 1, 0x80000001,
              0x007FFFFF, 0x807FFFFF, 0x00800000, 0x80800000,
              0x7F800000, 0xFF800000, 0x7FC12345, 0xFFC12345,
              0x7FA12345, 0xFFA12345, 0x7F7FFFFF, 0xFF7FFFFF,
              0x3EAAAAAB, 0xBEAAAAAB, 0x3F000000, 0xBF000000,
              0x3FA00000, 0xBFA00000, 4, 0x80000004, 12, 0x8000000C)


def fixture(capacity=64):
    source = (PACKAGE / 'source.mlir').read_bytes().replace(b'64xf32', str(capacity).encode() + b'xf32')
    contract = json.loads((PACKAGE / 'contract.json').read_text())
    contract['scalars'][0]['upper'] = capacity
    contract['buffers'][0]['initialized'][0]['length'] = ['constant', capacity * 4]
    if capacity == 64:
        witness = json.loads((PACKAGE / 'witness.json').read_text())
    else:
        witness = compact_caller(capacity, 0)
    return source, contract, witness


def compact_caller(capacity, active, *, input_path=None, mixed=False):
    if not 0 <= active <= capacity:
        raise ValueError('active count must fit the original capacity')
    pattern = struct.pack('<4f', -1, 0.5, -0.125, 0.25) if mixed else struct.pack('<4f', 0.125, 0.5, 0.75, 0.25)
    caller = {'arguments': [{'allocation': i, 'offset': 0, 'extent': capacity, 'stride': 1} for i in (0, 1)] + [{'integer': active}], 'allocations': []}
    for i in (0, 1):
        data = {'kind': 'file', 'path': str(Path(input_path).resolve()), 'offset': 0} if i == 0 and input_path else {'kind': 'pattern', 'bytes': list(pattern) if i == 0 else [0xA5]}
        caller['allocations'].append({'identity': i, 'base': 4096 + i * (capacity * 4 + 4096),
            'virtual_base': 4096 + i * (capacity * 4 + 4096), 'size': capacity * 4 + 32,
            'live': True, 'readable': i == 0, 'writable': i == 1,
            'buffer': {'kind': 'segments', 'segments': [{'size': capacity * 4, 'buffer': data},
                       {'size': 32, 'buffer': {'kind': 'pattern', 'bytes': [0xD0 + i]}}]}})
    caller['windows'] = [{'identity': i, 'start': 0, 'count': min(64, capacity * 4)} for i in (0, 1)]
    caller['windows'] += [{'identity': i, 'start': capacity * 4, 'count': 32} for i in (0, 1)]
    return caller


def reference_word(raw, slope=SLOPE_BITS, *, positive=False):
    """Ordered x <= +0; exact transport otherwise; one nearest-even product.

    Two FP32 finite significands have at most 48 product bits. Binary64
    multiplication is exact before the single FP32 packing round.
    """
    exponent, fraction = raw & 0x7F800000, raw & 0x007FFFFF
    if exponent == 0x7F800000 and fraction:
        return raw  # ordered comparison is false, including signaling NaNs
    selected = (not bool(raw & 0x80000000) if positive else bool(raw & 0x80000000)) or raw & 0x7FFFFFFF == 0
    if not selected:
        return raw
    value = struct.unpack('<f', struct.pack('<I', raw))[0]
    multiplier = struct.unpack('<f', struct.pack('<I', slope))[0]
    product = value * multiplier
    try:
        return struct.unpack('<I', struct.pack('<f', product))[0]
    except OverflowError:
        return 0xFF800000 if product < 0 else 0x7F800000


def expected_allocations(caller, slope=SLOPE_BITS, *, positive=False):
    result = copy.deepcopy(caller['allocations'])
    active = caller['arguments'][2]['integer']
    source = result[0]['bytes']
    words = struct.unpack('<' + str(active) + 'I', bytes(source[:4 * active]))
    result[1]['bytes'][:4 * active] = struct.pack('<' + str(active) + 'I', *(reference_word(word, slope, positive=positive) for word in words))
    return result
