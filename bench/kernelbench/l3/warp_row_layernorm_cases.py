"""Strict FP32 sources and callers for ``loop.warp_row_layernorm``.

The source states the lane folds and oriented addition trees explicitly.  It
uses correctly rounded subtraction, multiplication, division and square root;
there is no hardware reciprocal-square-root or floating-point reassociation.
"""
from __future__ import annotations

import math
import random
import re
import struct

GUARD = 32
POISON = 0xA5


def f32(value):
    return struct.unpack('<I', struct.pack('<f', value))[0]


def word(value):
    return f'0x{f32(value):08X}'


def dimensions(capacity, width, lanes, steps=None):
    if any(type(n) is not int for n in (capacity, width, lanes)):
        raise ValueError('capacity, width and lanes must be integers')
    if capacity < 1 or width < 1 or capacity * width >= 2**31:
        raise ValueError('positive dimensions with fewer than 2^31 elements required')
    if not 1 <= lanes <= 32 or lanes & (lanes - 1) or width % lanes:
        raise ValueError('lanes must be a power of two up to 32 dividing width')
    expected = width // lanes
    if steps is None:
        steps = expected
    if type(steps) is not int or steps != expected or not 1 <= steps <= 64:
        raise ValueError('width must equal lanes * steps, with 1 <= steps <= 64')
    return steps


def source(capacity, width, lanes, steps=None, epsilon=1e-5, name='layernorm_row', *, mean_order='raw'):
    """Return the canonical two-fold, two-tree affine LayerNorm source bytes.

    Buffer arguments are x, gamma, beta, y; the final index argument is the
    active row count.  ``capacity`` describes allocation sizes, not activity.
    """
    steps = dimensions(capacity, width, lanes, steps)
    if mean_order not in ('raw', 'shifted'):
        raise ValueError('mean_order must be raw or shifted')
    if not re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*', name):
        raise ValueError('invalid function name')
    try:
        rounded_epsilon = struct.unpack('<f', struct.pack('<f', epsilon))[0]
    except (TypeError, ValueError, OverflowError):
        raise ValueError('epsilon must be finite, positive FP32') from None
    if not math.isfinite(rounded_epsilon) or rounded_epsilon <= 0:
        raise ValueError('epsilon must be finite, positive FP32')
    m, a = f'memref<{capacity * width}xf32>', f'memref<{width}xf32>'
    p6, p8, p10, p12 = (' ' * n for n in (6, 8, 10, 12))
    lines = ['module attributes {gpu.container_module} {', '  gpu.module @device {',
             f'    gpu.func @{name}(%x: {m}, %gamma: {a}, %beta: {a}, %y: {m}, %rows: index) kernel {{']
    lines += [f'{p6}%{key} = arith.constant {value} : index' for key, value in
              [('zero', 0), ('one', 1), ('columns', width), ('steps', steps), ('step_pitch', lanes)]]
    lines += [f'{p6}%col{lane} = arith.constant {lane} : index' for lane in range(lanes)]
    lines += [f'{p6}%{key} = arith.constant {value} : f32' for key, value in
              [('width_word', word(float(width))), ('positive_zero', '0x00000000'),
               ('unit', '0x3F800000'), ('epsilon', word(epsilon))]]
    lines += [f'{p6}scf.for %row = %zero to %rows step %one {{',
              f'{p8}%base = arith.muli %row, %columns : index',
              f'{p8}scf.for %column = %zero to %columns step %one {{']
    if mean_order == 'shifted':
        lines += [f'{p10}%anchor_index = arith.addi %base, %zero : index',
                  f'{p10}%anchor = memref.load %x[%anchor_index] : {m}']

    def fold(tag, squares):
        results = [f'%{tag}result{j}' for j in range(lanes)]
        carries = [f'%{tag}carry{j}' for j in range(lanes)]
        out = [f'{p10}{", ".join(results)} = scf.for %{tag}step = %zero to %steps step %one iter_args('
               + ', '.join(f'{c} = %positive_zero' for c in carries) + ') -> (' + ', '.join(['f32'] * lanes) + ') {',
               f'{p12}%{tag}offset = arith.muli %{tag}step, %step_pitch : index',
               f'{p12}%{tag}step_base = arith.addi %base, %{tag}offset : index']
        for j in range(lanes):
            out += [f'{p12}%{tag}index{j} = arith.addi %{tag}step_base, %col{j} : index',
                    f'{p12}%{tag}value{j} = memref.load %x[%{tag}index{j}] : {m}']
            value = f'%{tag}value{j}'
            if squares:
                out += [f'{p12}%{tag}delta{j} = arith.subf {value}, %mean : f32',
                        f'{p12}%{tag}square{j} = arith.mulf %{tag}delta{j}, %{tag}delta{j} : f32']
                value = f'%{tag}square{j}'
            elif mean_order == 'shifted':
                out.append(f'{p12}%{tag}delta{j} = arith.subf {value}, %anchor : f32')
                value = f'%{tag}delta{j}'
            out.append(f'{p12}%{tag}next{j} = arith.addf {carries[j]}, {value} : f32')
        out += [f'{p12}scf.yield ' + ', '.join(f'%{tag}next{j}' for j in range(lanes))
                + ' : ' + ', '.join(['f32'] * lanes), f'{p10}}}']
        return out, results

    def tree(tag, level):
        out, depth = [], 0
        while len(level) > 1:
            half, following = len(level) // 2, []
            for j in range(half):
                result = f'%{tag}{depth}_{j}'
                out.append(f'{p10}{result} = arith.addf {level[j]}, {level[j + half]} : f32')
                following.append(result)
            level, depth = following, depth + 1
        return out, level[0]

    first, first_results = fold('s', False)
    first_tree, total = tree('sumtree', first_results)
    lines += first + first_tree
    if mean_order == 'shifted':
        lines += [f'{p10}%mean_delta = arith.divf {total}, %width_word : f32',
                  f'{p10}%mean = arith.addf %anchor, %mean_delta : f32']
    else:
        lines += [f'{p10}%mean = arith.divf {total}, %width_word : f32']
    second, second_results = fold('q', True)
    second_tree, squares = tree('sqtree', second_results)
    lines += second + second_tree + [
        f'{p10}%variance = arith.divf {squares}, %width_word : f32',
        f'{p10}%shifted = arith.addf %variance, %epsilon : f32',
        f'{p10}%root = math.sqrt %shifted : f32',
        f'{p10}%inverse = arith.divf %unit, %root : f32',
        f'{p10}%index = arith.addi %base, %column : index',
        f'{p10}%value = memref.load %x[%index] : {m}',
        f'{p10}%delta = arith.subf %value, %mean : f32',
        f'{p10}%normalized = arith.mulf %delta, %inverse : f32',
        f'{p10}%weight = memref.load %gamma[%column] : {a}',
        f'{p10}%bias = memref.load %beta[%column] : {a}',
        f'{p10}%scaled = arith.mulf %normalized, %weight : f32',
        f'{p10}%result = arith.addf %scaled, %bias : f32',
        f'{p10}memref.store %result, %y[%index] : {m}', f'{p8}}}', f'{p6}}}',
        f'{p6}gpu.return', '    }', '  }', '}']
    return ('\n'.join(lines) + '\n').encode()


def contract(capacity, width, alignment=4):
    if capacity < 1 or width < 1 or capacity * width >= 2**31:
        raise ValueError('unsupported allocation dimensions')
    sizes = [capacity * width, width, width, capacity * width]
    return {'schema': 'kcert.source-contract/v1',
            'scalars': [{'argument': 4, 'lower': 0, 'upper': capacity}],
            'buffers': [{'argument': i, 'alignment': alignment if i == 0 else 4,
                         'readable': i < 3, 'writable': i == 3,
                         'initialized': [{'start': ['view_offset', i], 'length': ['constant', size * 4]}]
                                        if i < 3 else []} for i, size in enumerate(sizes)],
            'separations': [[0, 3], [1, 3], [2, 3]]}


def _record(capacity, width, active, data=None):
    sizes = (capacity * width, width, width, capacity * width)
    record = {'arguments': [{'allocation': i, 'extent': size} for i, size in enumerate(sizes)]
                           + [{'integer': active}], 'allocations': [], 'windows': []}
    for i, size in enumerate(sizes):
        nbytes = size * 4
        allocation = {'identity': i, 'base': (i + 1) << 36, 'virtual_base': (i + 1) << 36,
                      'size': nbytes + GUARD, 'live': True, 'readable': i < 3, 'writable': i == 3}
        if data is None:
            allocation['buffer'] = {'kind': 'segments', 'segments': [
                {'size': nbytes, 'buffer': {'kind': 'pattern', 'bytes': [0 if i < 3 else POISON]}},
                {'size': GUARD, 'buffer': {'kind': 'pattern', 'bytes': [POISON]}}]}
        else:
            allocation['bytes'] = list(data[i] + bytes([POISON]) * GUARD)
        record['allocations'].append(allocation)
        record['windows'].extend({'identity': i, 'start': start, 'count': 16} for start in (0, nbytes))
    return record


def witness(capacity, width):
    contract(capacity, width)
    return _record(capacity, width, 0)


def caller(capacity, width, active=None, seed=324, kind='ordinary'):
    contract(capacity, width)
    active = capacity if active is None else active
    if type(active) is not int or not 0 <= active <= capacity:
        raise ValueError('activity must be between zero and capacity')
    if kind not in ('ordinary', 'finite', 'special', 'constant', 'large_offset'):
        raise ValueError(f'unknown input kind {kind}')
    rng = random.Random(seed)
    x = [f32(rng.uniform(-2, 2)) for _ in range(capacity * width)]
    if kind == 'constant':
        x = [f32(1.25)] * len(x)
    elif kind == 'large_offset':
        x = [f32(1e10)] * len(x)
    elif kind in ('finite', 'special'):
        choices = [0, 0x80000000, 1, 0x80000001, 0x00800000, f32(1), f32(-1)]
        for i in range(0, len(x), 5):
            x[i] = rng.choice(choices)
        if kind == 'special':
            for row, exceptional in enumerate((0x7F800000, 0xFF800000, 0x7FC12345, 0xFFC00001)):
                if row < capacity:
                    x[row * width] = exceptional
    gamma = [f32(rng.uniform(-1, 1)) for _ in range(width)]
    beta = [f32(rng.uniform(-1, 1)) for _ in range(width)]
    pack = lambda words: b''.join(struct.pack('<I', value) for value in words)
    return _record(capacity, width, active,
                   [pack(x), pack(gamma), pack(beta), bytes([POISON]) * (capacity * width * 4)])
