"""Strict FP32 row-softmax sources for ``loop.warp_row_softmax`` (order ``tree``).

Every source has one output loop over ``rows`` (an index argument bounded by the contract) and one
inner loop over the ``width`` columns of a row. Inside, one readonly fold over ``steps`` steps carries
two families of ``lanes`` components (``G = lanes`` a power of two, ``1 <= G <= 32``): the running
maxima ``m_j`` and the running sums ``s_j`` of Level 1's online-partials partial stage
(``online-partials-approx/v1``). Component ``j`` of step ``k`` reads the ``packet`` adjacent words
``row*width + k*G*packet + j*packet + l``. After the fold:

* the maximum tree ``node[j] = maxstep(node[j], node[j+h])``, ``h = G/2, ..., 1`` (Level 1's
  ``max_step``: the later NaN, else the first strictly greater value) gives ``M``;
* the term map ``u_j = s_j * exp(m_j - M)``;
* the sum tree ``node[j] = node[j] + node[j+h]`` gives ``S``;
* the row finish (``reciprocal``: ``inverse = 1 / S``; otherwise none);
* the element code of the output's column: ``q = exp(x - M) / S`` (or ``* inverse``), with
  ``_safe_softmax``'s ``(M <= -inf and -inf <= M) ? +0 : q`` when ``safe``, stored at ``row*width + column``.

``exp`` is ``math.exp {kcert.arithmetic = "fp32-exp-approx/v1"}``. The statistics are recomputed for every
column of the source; the native kernel computes them once per row.

``variant`` builds refusal sources: ``reversed`` swaps one maximum-tree node's operands, ``sequential``
combines the maxima sequentially, ``column`` makes the fold read the output column (times zero)."""
from __future__ import annotations

import random
import struct

GUARD = 16
POISON = 165
NEG_INF = '0xFF800000'
EXP = '{kcert.arithmetic = "fp32-exp-approx/v1"}'


def max_step(out, acc, value, tag, indent):
    return [f'{indent}%gt{tag} = arith.cmpf ogt, {value}, {acc} : f32',
            f'{indent}%un{tag} = arith.cmpf uno, {value}, {value} : f32',
            f'{indent}%or{tag} = arith.select %gt{tag}, {value}, {acc} : f32',
            f'{indent}{out} = arith.select %un{tag}, {value}, %or{tag} : f32']


def source(capacity, width, lanes, steps, packet, safe=False, reciprocal=False, variant=None, name='softmax_row'):
    """``capacity`` rows of ``width = lanes*steps*packet`` columns."""
    if width != lanes * steps * packet:
        raise ValueError('width must be lanes * steps * packet')
    if lanes & (lanes - 1) or not 1 <= lanes <= 32:
        raise ValueError('lanes must be a power of two up to 32')
    total = capacity * width
    m = f'memref<{total}xf32>'
    i6, i8, i10, i12 = ' ' * 6, ' ' * 8, ' ' * 10, ' ' * 12
    lines = ['module attributes {gpu.container_module} {', '  gpu.module @device {',
             f'    gpu.func @{name}(%x: {m}, %y: {m}, %rows: index) kernel {{',
             f'{i6}%zero = arith.constant 0 : index', f'{i6}%one = arith.constant 1 : index',
             f'{i6}%columns = arith.constant {width} : index', f'{i6}%steps = arith.constant {steps} : index',
             f'{i6}%step_pitch = arith.constant {lanes * packet} : index']
    lines += [f'{i6}%col{c} = arith.constant {c} : index' for c in range(lanes * packet)]
    lines += [f'{i6}%negative_infinity = arith.constant {NEG_INF} : f32', f'{i6}%positive_zero = arith.constant 0.0 : f32',
              f'{i6}%unit = arith.constant 1.0 : f32',
              f'{i6}scf.for %row = %zero to %rows step %one {{', f'{i8}%base = arith.muli %row, %columns : index',
              f'{i8}scf.for %column = %zero to %columns step %one {{']
    maxima = [f'%m{j}' for j in range(lanes)]
    sums = [f'%s{j}' for j in range(lanes)]
    carries = [f'%a{j}' for j in range(lanes)] + [f'%b{j}' for j in range(lanes)]
    seeds = ['%negative_infinity'] * lanes + ['%positive_zero'] * lanes
    lines.append(f'{i10}{", ".join(maxima + sums)} = scf.for %step = %zero to %steps step %one iter_args('
                 + ', '.join(f'{c} = {s}' for c, s in zip(carries, seeds)) + ') -> ('
                 + ', '.join(['f32'] * (2 * lanes)) + ') {')
    lines += [f'{i12}%offset = arith.muli %step, %step_pitch : index',
              f'{i12}%step_base = arith.addi %base, %offset : index']
    if variant == 'column':
        lines += [f'{i12}%column_zero = arith.muli %column, %zero : index',
                  f'{i12}%step_column = arith.addi %step_base, %column_zero : index']
    yields_m, yields_s = [], []
    for j in range(lanes):
        start = '%step_column' if variant == 'column' else '%step_base'
        for l in range(packet):
            c = j * packet + l
            lines += [f'{i12}%i{j}_{l} = arith.addi {start}, %col{c} : index',
                      f'{i12}%v{j}_{l} = memref.load %x[%i{j}_{l}] : {m}']
        acc = f'%a{j}'
        for l in range(packet):
            out = f'%an{j}' if l == packet - 1 else f'%mx{j}_{l}'
            lines += max_step(out, acc, f'%v{j}_{l}', f'{j}_{l}', i12)
            acc = out
        lines += [f'{i12}%same{j} = arith.cmpf ole, %an{j}, %a{j} : f32',
                  f'{i12}%rescale_argument{j} = arith.subf %a{j}, %an{j} : f32',
                  f'{i12}%rescale_exp{j} = math.exp %rescale_argument{j} {EXP} : f32',
                  f'{i12}%rescale{j} = arith.select %same{j}, %unit, %rescale_exp{j} : f32',
                  f'{i12}%r{j} = arith.mulf %b{j}, %rescale{j} : f32']
        previous = f'%r{j}'
        for l in range(packet):
            out = f'%bn{j}' if l == packet - 1 else f'%acc{j}_{l}'
            lines += [f'{i12}%lowest{j}_{l} = arith.cmpf ole, %v{j}_{l}, %negative_infinity : f32',
                      f'{i12}%d{j}_{l} = arith.subf %v{j}_{l}, %an{j} : f32',
                      f'{i12}%e{j}_{l} = math.exp %d{j}_{l} {EXP} : f32',
                      f'{i12}%t{j}_{l} = arith.select %lowest{j}_{l}, %positive_zero, %e{j}_{l} : f32',
                      f'{i12}{out} = arith.addf {previous}, %t{j}_{l} : f32']
            previous = out
        yields_m.append(f'%an{j}')
        yields_s.append(f'%bn{j}')
    lines.append(f'{i12}scf.yield {", ".join(yields_m + yields_s)} : {", ".join(["f32"] * (2 * lanes))}')
    lines.append(f'{i10}}}')
    # maximum tree
    level, depth = list(maxima), 0
    if variant == 'sequential' and lanes > 1:
        total_max = level[0]
        for j in range(1, lanes):
            out = f'%chain{j}'
            lines += max_step(out, total_max, level[j], f'c{j}', i10)
            total_max = out
        level = [total_max]
    while len(level) > 1:
        half = len(level) // 2
        nxt = []
        for j in range(half):
            out = f'%mt{depth}_{j}'
            left, right = level[j], level[j + half]
            if variant == 'reversed' and depth == 0 and j == 0:
                left, right = right, left
            lines += max_step(out, left, right, f't{depth}_{j}', i10)
            nxt.append(out)
        level, depth = nxt, depth + 1
    root_max = level[0]
    terms = []
    for j in range(lanes):
        lines += [f'{i10}%td{j} = arith.subf %m{j}, {root_max} : f32',
                  f'{i10}%te{j} = math.exp %td{j} {EXP} : f32',
                  f'{i10}%u{j} = arith.mulf %s{j}, %te{j} : f32']
        terms.append(f'%u{j}')
    level, depth = terms, 0
    while len(level) > 1:
        half = len(level) // 2
        nxt = []
        for j in range(half):
            out = f'%st{depth}_{j}'
            lines.append(f'{i10}{out} = arith.addf {level[j]}, {level[j + half]} : f32')
            nxt.append(out)
        level, depth = nxt, depth + 1
    root_sum = level[0]
    if reciprocal:
        lines.append(f'{i10}%inverse = arith.divf %unit, {root_sum} : f32')
    lines += [f'{i10}%index = arith.addi %base, %column : index',
              f'{i10}%xv = memref.load %x[%index] : {m}',
              f'{i10}%difference = arith.subf %xv, {root_max} : f32',
              f'{i10}%numerator = math.exp %difference {EXP} : f32']
    lines.append(f'{i10}%q = arith.mulf %numerator, %inverse : f32' if reciprocal else
                 f'{i10}%q = arith.divf %numerator, {root_sum} : f32')
    value = '%q'
    if safe:
        lines += [f'{i10}%lo = arith.cmpf ole, {root_max}, %negative_infinity : f32',
                  f'{i10}%hi = arith.cmpf ole, %negative_infinity, {root_max} : f32',
                  f'{i10}%masked = arith.andi %lo, %hi : i1',
                  f'{i10}%safe = arith.select %masked, %positive_zero, %q : f32']
        value = '%safe'
    lines += [f'{i10}memref.store {value}, %y[%index] : {m}', f'{i8}}}', f'{i6}}}', f'{i6}gpu.return', '    }', '  }', '}']
    return ('\n'.join(lines) + '\n').encode()


def single_source(capacity, width, lanes, steps, packet, safe=False, reciprocal=True, name='softmax_row'):
    """The ``single`` order (loop.warp_row_softmax v2, 'reordered'): per column, a readonly maximum fold over
    ``steps`` with ``lanes`` carries (component ``j`` reads the same packets as the ``tree`` order; each word is one
    ``max_step`` from ``-inf``), the maximum tree giving ``M``, a second readonly fold with ``lanes`` carries from
    ``+0`` adding ``e = exp(x - M)`` for the same words in the same order, the sum tree giving ``S``, the row finish
    and the element ``exp(x - M) * inverse`` (or ``/ S``), with ``_safe_softmax``'s select. The native kernel keeps
    each lane's ``e`` words in registers and uses them for the owned outputs (the fold's words are the outputs')."""
    if width != lanes * steps * packet:
        raise ValueError('width must be lanes * steps * packet')
    if lanes & (lanes - 1) or not 1 <= lanes <= 32:
        raise ValueError('lanes must be a power of two up to 32')
    m = f'memref<{capacity * width}xf32>'
    i6, i8, i10, i12 = ' ' * 6, ' ' * 8, ' ' * 10, ' ' * 12
    lines = ['module attributes {gpu.container_module} {', '  gpu.module @device {',
             f'    gpu.func @{name}(%x: {m}, %y: {m}, %rows: index) kernel {{',
             f'{i6}%zero = arith.constant 0 : index', f'{i6}%one = arith.constant 1 : index',
             f'{i6}%columns = arith.constant {width} : index', f'{i6}%steps = arith.constant {steps} : index',
             f'{i6}%step_pitch = arith.constant {lanes * packet} : index']
    lines += [f'{i6}%col{c} = arith.constant {c} : index' for c in range(lanes * packet)]
    lines += [f'{i6}%negative_infinity = arith.constant {NEG_INF} : f32', f'{i6}%positive_zero = arith.constant 0.0 : f32',
              f'{i6}%unit = arith.constant 1.0 : f32',
              f'{i6}scf.for %row = %zero to %rows step %one {{', f'{i8}%base = arith.muli %row, %columns : index',
              f'{i8}scf.for %column = %zero to %columns step %one {{']

    def fold(results, carries, seed, tag, body):
        out = [f'{i10}{", ".join(results)} = scf.for %{tag}step = %zero to %steps step %one iter_args('
               + ', '.join(f'{c} = {seed}' for c in carries) + ') -> (' + ', '.join(['f32'] * lanes) + ') {',
               f'{i12}%{tag}offset = arith.muli %{tag}step, %step_pitch : index',
               f'{i12}%{tag}step_base = arith.addi %base, %{tag}offset : index']
        yields = []
        for j in range(lanes):
            acc = carries[j]
            for l in range(packet):
                t = f'{tag}{j}_{l}'
                out += [f'{i12}%i{t} = arith.addi %{tag}step_base, %col{j * packet + l} : index',
                        f'{i12}%v{t} = memref.load %x[%i{t}] : {m}']
                new = f'%n{t}'
                out += body(new, acc, f'%v{t}', t)
                acc = new
            yields.append(acc)
        out += [f'{i12}scf.yield ' + ', '.join(yields) + ' : ' + ', '.join(['f32'] * lanes), f'{i10}}}']
        return out

    def tree(level, combine, tag):
        out, depth = [], 0
        while len(level) > 1:
            half, nxt = len(level) // 2, []
            for j in range(half):
                node = f'%{tag}{depth}_{j}'
                out += combine(node, level[j], level[j + half], f'{tag}{depth}_{j}')
                nxt.append(node)
            level, depth = nxt, depth + 1
        return out, level[0]

    lines += fold([f'%m{j}' for j in range(lanes)], [f'%a{j}' for j in range(lanes)], '%negative_infinity', 'p',
                  lambda new, acc, v, t: max_step(new, acc, v, t, i12))
    text, root_max = tree([f'%m{j}' for j in range(lanes)], lambda o, a, b, t: max_step(o, a, b, t, i10), 'mt')
    lines += text
    lines += fold([f'%s{j}' for j in range(lanes)], [f'%b{j}' for j in range(lanes)], '%positive_zero', 'q',
                  lambda new, acc, v, t: [f'{i12}%d{t} = arith.subf {v}, {root_max} : f32',
                                          f'{i12}%e{t} = math.exp %d{t} {EXP} : f32',
                                          f'{i12}{new} = arith.addf {acc}, %e{t} : f32'])
    text, root_sum = tree([f'%s{j}' for j in range(lanes)], lambda o, a, b, t: [f'{i10}{o} = arith.addf {a}, {b} : f32'], 'st')
    lines += text
    if reciprocal:
        lines.append(f'{i10}%inverse = arith.divf %unit, {root_sum} : f32')
    lines += [f'{i10}%index = arith.addi %base, %column : index', f'{i10}%xv = memref.load %x[%index] : {m}',
              f'{i10}%difference = arith.subf %xv, {root_max} : f32', f'{i10}%numerator = math.exp %difference {EXP} : f32',
              f'{i10}%q = arith.mulf %numerator, %inverse : f32' if reciprocal else f'{i10}%q = arith.divf %numerator, {root_sum} : f32']
    value = '%q'
    if safe:
        lines += [f'{i10}%lo = arith.cmpf ole, {root_max}, %negative_infinity : f32',
                  f'{i10}%hi = arith.cmpf ole, %negative_infinity, {root_max} : f32',
                  f'{i10}%masked = arith.andi %lo, %hi : i1', f'{i10}%safe = arith.select %masked, %positive_zero, %q : f32']
        value = '%safe'
    lines += [f'{i10}memref.store {value}, %y[%index] : {m}', f'{i8}}}', f'{i6}}}', f'{i6}gpu.return', '    }', '  }', '}']
    return ('\n'.join(lines) + '\n').encode()


def contract(capacity, width, alignment=16):
    total = capacity * width
    return {'schema': 'kcert.source-contract/v1',
            'scalars': [{'argument': 2, 'lower': 0, 'upper': capacity}],
            'buffers': [{'argument': 0, 'alignment': alignment, 'readable': True, 'writable': False,
                         'initialized': [{'start': ['view_offset', 0], 'length': ['constant', total * 4]}]},
                        {'argument': 1, 'alignment': 4, 'readable': False, 'writable': True, 'initialized': []}],
            'separations': [[0, 1]]}


def _allocations(record, sizes, readable, data=None):
    for identity, (size, read) in enumerate(zip(sizes, readable)):
        allocation = {'identity': identity, 'base': (identity + 1) * 0x1000000000,
                      'virtual_base': (identity + 1) * 0x1000000000, 'size': size + GUARD, 'live': True,
                      'readable': read, 'writable': not read}
        if data is None:
            allocation['buffer'] = {'kind': 'segments', 'segments': [
                {'size': size, 'buffer': {'kind': 'pattern', 'bytes': [0 if read else POISON]}},
                {'size': GUARD, 'buffer': {'kind': 'pattern', 'bytes': [POISON]}}]}
        else:
            allocation['bytes'] = list(data[identity] + bytes([POISON]) * (size + GUARD - len(data[identity])))
        record['allocations'].append(allocation)
        record['windows'].extend({'identity': identity, 'start': start, 'count': 16} for start in (0, size))


def witness(capacity, width):
    total = capacity * width
    record = {'arguments': [{'allocation': 0, 'extent': total}, {'allocation': 1, 'extent': total}, {'integer': 0}],
              'allocations': [], 'windows': []}
    _allocations(record, (total * 4, total * 4), (True, False))
    return record


def f32(value):
    return struct.unpack('<I', struct.pack('<f', value))[0]


NEG_INF_WORD, POS_INF_WORD = 0xFF800000, 0x7F800000


def words(capacity, width, rng, kind):
    """Input words: ``ordinary`` uniform [-4, 4); ``special`` adds -inf entries, all -inf rows, a zero row, a
    signed-zero row, +inf, NaN payloads and subnormals; ``finite`` only signed zeros, subnormals and units."""
    out = [f32(rng.uniform(-4.0, 4.0)) for _ in range(capacity * width)]
    if kind == 'ordinary':
        return out
    for row in range(capacity):
        base = row * width
        if kind == 'finite':
            for c in range(0, width, 3):
                out[base + c] = rng.choice([0x00000000, 0x80000000, 0x00000001, 0x80000001, 0x00800000, 0x3F800000, 0xBF800000])
            continue
        if row % 7 == 3:
            out[base:base + width] = [NEG_INF_WORD] * width
            continue
        if row % 7 == 5:
            out[base:base + width] = [0x00000000] * width
            continue
        if row % 7 == 6:
            out[base:base + width] = [0x80000000 if c % 2 else 0x00000000 for c in range(width)]
            continue
        for c in range(0, width, 5):
            out[base + c] = NEG_INF_WORD
        if row % 7 == 1:
            out[base + rng.randrange(width)] = rng.choice([0x7FC00001, 0xFFC12345])
        if row % 7 == 2:
            out[base + rng.randrange(width)] = POS_INF_WORD
        if row % 7 == 4:
            out[base + rng.randrange(width)] = 0x00000003
    return out


def caller(capacity, width, active=None, seed=324, kind='special'):
    rng = random.Random(seed)
    data = [b''.join(struct.pack('<I', w) for w in words(capacity, width, rng, kind)), bytes([POISON]) * (capacity * width * 4)]
    total = capacity * width
    record = {'arguments': [{'allocation': 0, 'extent': total}, {'allocation': 1, 'extent': total},
                            {'integer': capacity if active is None else active}],
              'allocations': [], 'windows': []}
    _allocations(record, (total * 4, total * 4), (True, False), data)
    return record
