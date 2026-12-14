"""Pinned wide-row shape and proposed stable serial max/exp/sum source."""
from __future__ import annotations
import json
from pathlib import Path
import struct

PACKAGE = Path(__file__).resolve().parent
SHAPE = (4096, 393216)
FULL = SHAPE[0] * SHAPE[1]


def contract(capacity, rows):
    return {'schema': 'kcert.source-contract/v1',
        'scalars': [{'argument': 2, 'lower': 0, 'upper': rows}],
        'buffers': [{'argument': 0, 'alignment': 4, 'readable': True, 'writable': False,
                     'initialized': [{'start': ['view_offset', 0], 'length': ['constant', capacity*4]}]},
                    {'argument': 1, 'alignment': 4, 'readable': False, 'writable': True, 'initialized': []}],
        'separations': [[0, 1]]}


def compact_caller(capacity, active_rows=0):
    caller = {'arguments': [{'allocation': i, 'offset': 0, 'extent': capacity, 'stride': 1}
                           for i in (0, 1)] + [{'integer': active_rows}], 'allocations': []}
    for identity in (0, 1):
        base = 4096 + identity*(capacity*4+4096)
        caller['allocations'].append({'identity': identity, 'base': base, 'virtual_base': base,
            'size': capacity*4+32, 'live': True, 'readable': identity == 0, 'writable': identity == 1,
            'buffer': {'kind': 'segments', 'segments': [
                {'size': capacity*4, 'buffer': {'kind': 'pattern', 'bytes':
                    list(struct.pack('<4f', 0.25, -1.0, 2.0, 0.0)) if identity == 0 else [0xA5]}},
                {'size': 32, 'buffer': {'kind': 'pattern', 'bytes': [0xD0+identity]}}]}})
    caller['windows'] = [{'identity': i, 'start': 0, 'count': min(64, capacity*4)} for i in (0, 1)]
    caller['windows'] += [{'identity': i, 'start': capacity*4, 'count': 32} for i in (0, 1)]
    return caller


def fixture(rows=3, width=4):
    if type(rows) is not int or type(width) is not int or min(rows, width) <= 0:
        raise ValueError('positive static row/width sizes required')
    source = (PACKAGE/'source.mlir').read_bytes().replace(b'12xf32', f'{rows*width}xf32'.encode())
    source = source.replace(b'%width = arith.constant 4 : index', f'%width = arith.constant {width} : index'.encode())
    return source, contract(rows*width, rows), compact_caller(rows*width)
