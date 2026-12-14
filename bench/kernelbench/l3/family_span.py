"""Elementwise stages with a strided output (extensions.py interface): the span form.

An RNN cell applies its gate activations in place on column slices of the gate GEMM's output
(`sigmoid_(gates[:, 0:256])` of a [10, 1024] row-major buffer: shape [10, 256], stride [1024, 1]) and updates
slices in place with binary ops (GRU: `add_`, `mul_`). The construction stores at `row*pitch + col` with
col < 256 < pitch, which no mapping pass admits (family_cat's probe: loop.parallelize, loop.map_rectangular and
loop.map_output_folds[_tiled] refuse a slot narrower than its pitch). This family stores at %i instead, in one
flat loop over the view's *span* (n = 1 + sum (size_d - 1) * stride_d words from the view's offset):

    old = out[i]                                (the operand itself when in place)
    c_0 = i / s_0, r_0 = i mod s_0, c_d = r_{d-1} / s_d, r_d = r_{d-1} mod s_d    (s: the output strides)
    member = and_{d >= 1} (c_d < size_d)
    w_d = c_d mod size_d                        (in range for every i: each operand load is in bounds unguarded)
    x_j = in_j[sum_d w_d * stride_jd]           (broadcast dimensions stride 0; the in-place operand at %i)
    out[i] = select(member, op(x...), old)

Words of the span outside the view are stored back unchanged, so memory after the stage equals the
construction's word for word, and each member word is the construction kernel's FP32 operation on the same
operand words (lower.unary_body / the binary arith op): every plan is 'ordered'. The extra work (the span is
pitch/cols times the view: 4x for LSTM gates, 3x for GRU) is on stages of a few thousand words.

An operand in the output's storage whose words overlap the span (GRU: `n.mul_(r)`, both slices of one gate
buffer) would be read while other iterations store over it, which loop.parallelize cannot admit; it is first
copied to a workspace (one flat copy, stores at %i) and read there.

Plan: {'kind': 'span', 'block': B, 'grid': G}.
"""
from __future__ import annotations

import math

import lower

FAMILY = 'span'
KINDS = {'span'}
TAIL_OPS = set()
LOWERINGS = {}               # strided outputs are reached through lower.pointwise; chains: CHAIN_OP below
BLOCKS = (128, 256, 512, 1024)


def sorted_view(view):
    """The output view's (sizes, strides) without unit dimensions, if its elements are distinct, outer
    dimensions have larger strides that clear the inner extent, and the innermost stride is 1; else None."""
    dims = [(n, s) for n, s in zip(view['shape'], view['stride']) if n > 1]
    if not dims or dims[-1][1] != 1:
        return None
    extent = 1
    for n, s in reversed(dims):
        if s < extent:
            return None
        extent = s * (n - 1) + extent
    return [n for n, _ in dims], [s for _, s in dims]


def span_words(view):
    return 1 + sum((n - 1) * s for n, s in zip(view['shape'], view['stride']) if n > 1)


def spec(operation, kind, body, constants, views, out, in_place, args=()):
    """The stage facts the kernels are generated from (JSON-able: they are the stage's info)."""
    dims = sorted_view(out)
    if dims is None:
        raise lower.Unsupported(operation, f"strided output {out['shape']} {out['stride']}")
    sizes, strides = dims
    n = span_words(out)
    full = [d for d, size in enumerate(out['shape']) if size > 1]
    operands, buffers = [], []
    for j, v in enumerate(views):
        if in_place and j == 0:
            if (v['storage'], v['storage_offset'], list(v['shape']), list(v['stride'])) != \
                    (out['storage'], out['storage_offset'], list(out['shape']), list(out['stride'])):
                raise lower.Unsupported(operation, 'in-place operand differs from the output view')
            operands.append({'in_place': True})
            buffers.append((v['storage'], v['storage_offset']))
            continue
        rank = len(out['shape'])
        vshape = [1] * (rank - len(v['shape'])) + list(v['shape'])
        vstride = [0] * (rank - len(v['stride'])) + list(v['stride'])
        if any(a not in (1, b) for a, b in zip(vshape, out['shape'])):
            raise lower.Unsupported(operation, 'operand does not broadcast to the output')
        steps = [0 if vshape[d] == 1 else vstride[d] for d in full]
        words = 1 + sum((size - 1) * st for size, st in zip(sizes, steps))
        alias = v['storage'] == out['storage'] and not (
            v['storage_offset'] + words <= out['storage_offset'] or out['storage_offset'] + n <= v['storage_offset'])
        operands.append({'in_place': False, 'strides': steps, 'words': words, 'alias': alias})
        buffers.append((v['storage'], v['storage_offset']))
    return {'family': FAMILY, 'op': kind, 'body': body, 'constants': constants, 'sizes': sizes, 'strides': strides,
            'n': n, 'operands': operands, 'buffers': buffers, 'in_place': in_place, 'out': (out['storage'], out['storage_offset']),
            'out_elements': n, 'args': list(args)}


def contiguous_strides(sizes):
    strides, pitch = [], 1
    for size in reversed(sizes):
        strides.append(pitch)
        pitch *= size
    return strides[::-1]


def copy_kernel(info, j, workspace, block):
    """The aliased operand j gathered to a contiguous workspace of the view's element count (stores at %i)."""
    operand = info['operands'][j]
    sizes, count = info['sizes'], math.prod(info['sizes'])
    pitches = contiguous_strides(sizes)
    lines, terms = [], []
    for d, (size, pitch, step) in enumerate(zip(sizes, pitches, operand['strides'])):
        if not step:
            continue
        q = f'%q{d}'
        lines.append(f'{q} = arith.divui %i, %c{pitch} : index' if pitch > 1 else f'{q} = arith.addi %i, %zero : index')
        if d:
            lines.append(f'%w{d} = arith.remui {q}, %c{size} : index')
            q = f'%w{d}'
        lines.append(f'%t{d} = arith.muli {q}, %c{step} : index')
        terms.append(f'%t{d}')
    index = terms[0] if terms else '%zero'
    for k, t in enumerate(terms[1:]):
        lines.append(f'%s{k} = arith.addi {index}, {t} : index')
        index = f'%s{k}'
    return lower_copy(count, operand['words'], lines, index, tuple(info['buffers'][j]), (workspace, 0), block)


def lower_copy(n, words, index_lines, index, source, destination, block):
    import plans
    return plans.copy_kernel(n, words, index_lines, index, source, destination, block)


def span_source(info, operands):
    """operands: per operand (buffer words, strides or None when read at %i)."""
    sizes, strides, n = info['sizes'], info['strides'], info['n']
    constants = set()

    def c(value):
        constants.add(value)
        return f'%c{value}'

    lines, coords, members = [], [], []
    rem = '%i'
    for d, (size, stride) in enumerate(zip(sizes, strides)):
        if stride > 1:
            lines += [f'%c_{d} = arith.divui {rem}, {c(stride)} : index',
                      f'%r_{d} = arith.remui {rem}, {c(stride)} : index']
            coord, rem = f'%c_{d}', f'%r_{d}'
        else:
            coord = rem
        if d:
            lines += [f'%m_{d} = arith.cmpi ult, {coord}, {c(size)} : index',
                      f'%w_{d} = arith.remui {coord}, {c(size)} : index']
            members.append(f'%m_{d}')
            coord = f'%w_{d}'
        coords.append(coord)
    member = members[0]
    for k, m in enumerate(members[1:]):
        lines.append(f'%mm{k} = arith.andi {member}, {m} : i1')
        member = f'%mm{k}'
    args, loads = [], []
    for j, (words, steps) in enumerate(operands):
        args.append(f'%buf{j}: memref<{words}xf32>')
        if steps is None:
            loads.append(f'%x{j} = memref.load %buf{j}[%i] : memref<{words}xf32>')
            continue
        terms = []
        for d, step in enumerate(steps):
            if step:
                loads.append(f'%a{j}_{d} = arith.muli {coords[d]}, {c(step)} : index')
                terms.append(f'%a{j}_{d}')
        index = terms[0] if terms else '%zero'
        for k, t in enumerate(terms[1:]):
            loads.append(f'%a{j}_s{k} = arith.addi {index}, {t} : index')
            index = f'%a{j}_s{k}'
        loads.append(f'%x{j} = memref.load %buf{j}[{index}] : memref<{words}xf32>')
    if info['in_place']:
        out, old = '%buf0', '%x0'
    else:
        out = f'%buf{len(operands)}'
        args.append(f'{out}: memref<{n}xf32>')
        loads.append(f'%old = memref.load {out}[%i] : memref<{n}xf32>')
        old = '%old'
    root = ['%zero = arith.constant 0 : index', '%one = arith.constant 1 : index']
    root += [f'%c{v} = arith.constant {v} : index' for v in sorted(constants)]
    root += [f'{name} = arith.constant 0x{word:08X} : f32' for name, word in info['constants'].items()]
    body = lines + loads + list(info['body']) + [f'%v = arith.select {member}, %r, {old} : f32',
                                                 f'memref.store %v, {out}[%i] : memref<{n}xf32>']
    text = ('module attributes {gpu.container_module} {\n  gpu.module @device {\n'
            f'    gpu.func @span({", ".join(args)}, %count: index) kernel {{\n'
            + ''.join(f'      {line}\n' for line in root) + '      scf.for %i = %zero to %count step %one {\n'
            + ''.join(f'        {line}\n' for line in body) + '      }\n      gpu.return\n    }\n  }\n}\n')
    return text.encode(), len(root)


def kernels(info, plan, tail, out):
    if tail:
        raise lower.Unsupported(FAMILY, 'fused elementwise tails')
    if info['op'] == 'chain':
        return chain_kernels(info, plan, out)
    n, block = info['n'], plan['block']
    result, workspaces, operands, arguments = [], {}, [], []
    count = math.prod(info['sizes'])
    for j, operand in enumerate(info['operands']):
        if operand['in_place']:
            operands.append((n, None))
            arguments.append(('buffer', *out))
        elif operand['alias']:
            workspace = f"ws:span:{count}"
            workspaces[workspace] = count
            result.append(copy_kernel(info, j, workspace, block))
            operands.append((count, contiguous_strides(info['sizes'])))
            arguments.append(('buffer', workspace, 0))
        else:
            operands.append((operand['words'], operand['strides']))
            arguments.append(('buffer', *info['buffers'][j]))
    source, site = span_source(info, operands)
    written = 0 if info['in_place'] else len(operands)
    sizes = [words for words, _ in operands] + ([] if info['in_place'] else [n])
    buffers = [{'argument': j, 'alignment': 4, 'readable': True, 'writable': j == written,
                'initialized': [{'start': ['view_offset', j], 'length': ['constant', 4 * words]}]}
               for j, words in enumerate(sizes)]
    contract = {'schema': 'kcert.source-contract/v1', 'buffers': buffers,
                'scalars': [{'argument': len(sizes), 'lower': 0, 'upper': n}],
                'separations': [sorted([j, written]) for j in range(len(sizes)) if j != written]}
    if not info['in_place']:
        arguments.append(('buffer', *out))
    witness = lower.witness([(4 * words, j == written) for j, words in enumerate(sizes)], [n])
    result.append(lower.Kernel(
        family=FAMILY, source=source, contract=contract, witness=witness,
        steps=[('loop.parallelize', [site], [plan['grid'], block], [])], arguments=arguments + [('integer', n)],
        notes={'op': info['op'], 'n': n, 'sizes': info['sizes'], 'strides': info['strides']}))
    return result, workspaces


def info(kernel):
    return dict(kernel.span)


def baseline(info):
    return {'kind': 'span', 'block': 256, 'grid': max(1, min(65535, math.ceil(info['n'] / 256)))}


def numerics(plan):
    return 'ordered'


def moves(info, plan, tf32):
    n = info['n']
    return [{'kind': 'span', 'block': b, 'grid': max(1, min(65535, math.ceil(n / b)))} for b in BLOCKS
            if b != plan['block']]


def lower_span(operation, kind, body, constants, views, out, in_place, args=()):
    """The stage's Kernel (its baseline kernels' last, the span loop) carrying the facts as `span`."""
    facts = spec(operation, kind, body, constants, views, out, in_place, args)
    ks, _ = kernels(facts, baseline(facts), [], facts['out'])
    kernel = ks[-1]
    kernel.span = facts
    return kernel


# ---------------------------------------------------------------- in-place chains over one buffer

CHAIN_OP = 'kcert.span_chain'


def member_view(node, values):
    """(kind, body, constants, other view or None, the written view) of an in-place unary or binary elementwise
    node whose written view is 2D row-pitched ([R, C] / [P, 1], C <= P); None otherwise."""
    op = node['op']
    if node['kwargs'] or not isinstance(node['args'][0], dict) or 'tensor' not in node['args'][0]:
        return None
    if op in lower.UNARY_OPS:
        kind = lower.UNARY_OPS[op]
        if kind == 'hardtanh' or len(node['args']) != 1:
            return None
        body, constants = lower.unary_body(kind, None)
        other = None
    elif op in lower.BINARY_OPS and len(node['args']) == 2 and isinstance(node['args'][1], dict) \
            and 'tensor' in node['args'][1]:
        kind = lower.BINARY_OPS[op]
        body, constants = [f'%r = arith.{kind} %x0, %x1 : f32'], {}
        other = values[node['args'][1]['tensor']]
    else:
        return None
    x, out = values[node['args'][0]['tensor']], values[node['outputs']['tensor']]
    if (x['storage'], x['storage_offset'], x['shape'], x['stride']) != \
            (out['storage'], out['storage_offset'], out['shape'], out['stride']):
        return None
    if any(v['dtype'] != 'torch.float32' for v in [out] + ([other] if other else [])):
        return None
    if len(out['shape']) != 2 or out['stride'][1] != 1 or out['shape'][1] > out['stride'][0] or min(out['shape']) < 1:
        return None
    if other is not None:
        if other['storage'] == out['storage'] or len(other['shape']) > 2 or \
                any(a not in (1, b) for a, b in zip(([1] * (2 - len(other['shape'])) + list(other['shape'])), out['shape'])):
            return None
    return kind, body, constants, other, out


def chain_members(sequence, nodes, values, start):
    """The stages from `start` that form one in-place chain: consecutive single-entry in-place elementwise nodes
    on one storage, all [R, C_s] / [P, 1] with the same R and P, inside one row window of P words from the
    lowest offset, at least one of them strided (C_s < P), no other operand in that storage."""
    first = member_view(nodes[sequence[start]['node']], values)
    if first is None:
        return [start]
    storage, rows, pitch = first[4]['storage'], first[4]['shape'][0], first[4]['stride'][0]
    members, offsets = [start], [first[4]['storage_offset']]
    j = start + 1
    while j < len(sequence):
        m = member_view(nodes[sequence[j]['node']], values)
        if m is None or m[4]['storage'] != storage or m[4]['shape'][0] != rows or m[4]['stride'][0] != pitch:
            break
        trial = offsets + [m[4]['storage_offset']]
        views = [member_view(nodes[sequence[k]['node']], values)[4] for k in members] + [m[4]]
        base = min(trial)
        if any(o - base + v['shape'][1] > pitch for o, v in zip(trial, views)):
            break
        members.append(j)
        offsets = trial
        j += 1
    views = [member_view(nodes[sequence[k]['node']], values)[4] for k in members]
    if len(members) < 2 or all(v['shape'][1] == pitch for v in views):
        return [start]
    return members


def renamed(lines, constants, prefix):
    """A member body with its SSA names prefixed and its constants named by word (shared across members)."""
    import re
    names = {name: f'%w{word:08x}' for name, word in constants.items()}
    out = []
    for line in lines:
        def sub(match):
            token = match.group(0)
            if token in names:
                return names[token]
            if token in ('%x0',):
                return f'%{prefix}in'
            return f'%{prefix}{token[1:]}'
        out.append(re.sub(r'%[A-Za-z_][A-Za-z0-9_]*', sub, line))
    return out, {f'%w{word:08x}': word for word in constants.values()}


def chain_spec(node, values):
    """The facts of a merged chain node (lower.stages): rows R, pitch P, the base offset, and per member its op,
    column window [o, o + C), body and other operand."""
    members = [member_view(m, values) for m in node['kwargs']['nodes']]
    if any(m is None for m in members):
        raise lower.Unsupported(CHAIN_OP, 'a member is not an in-place row-pitched elementwise node')
    out = members[0][4]
    rows, pitch = out['shape'][0], out['stride'][0]
    base = min(m[4]['storage_offset'] for m in members)
    spec_members, buffers = [], [(out['storage'], base)]
    for kind, body, constants, other, view in members:
        entry = {'op': kind, 'body': body, 'constants': constants, 'column': view['storage_offset'] - base,
                 'columns': view['shape'][1]}
        if other is not None:
            shape = [1] * (2 - len(other['shape'])) + list(other['shape'])
            stride = [0] * (2 - len(other['stride'])) + list(other['stride'])
            steps = [0 if shape[d] == 1 else stride[d] for d in range(2)]
            entry.update(strides=steps, words=1 + (rows - 1) * steps[0] + (view['shape'][1] - 1) * steps[1])
            buffers.append((other['storage'], other['storage_offset']))
        spec_members.append(entry)
    n = (rows - 1) * pitch + max(m['column'] + m['columns'] for m in spec_members)
    return {'family': FAMILY, 'op': 'chain', 'chain': [m['op'] for m in spec_members], 'rows': rows, 'pitch': pitch,
            'members': spec_members, 'buffers': buffers, 'n': n, 'in_place': True, 'out': (out['storage'], base),
            'out_elements': n}


def chain_source(info):
    n, pitch = info['n'], info['pitch']
    constants, words = set(), {}

    def c(value):
        constants.add(value)
        return f'%c{value}'
    args = [f'%buf0: memref<{n}xf32>']
    body = [f'%row = arith.divui %i, {c(pitch)} : index', f'%col = arith.remui %i, {c(pitch)} : index',
            '%v0 = memref.load %buf0[%i] : memref<' + f'{n}xf32>']
    value, operand = '%v0', 1
    for s, m in enumerate(info['members']):
        p = f'm{s}_'
        o, cols = m['column'], m['columns']
        preds = []
        if o:
            body.append(f'%{p}lo = arith.cmpi uge, %col, {c(o)} : index')
            preds.append(f'%{p}lo')
        if o + cols < pitch:
            body.append(f'%{p}hi = arith.cmpi ult, %col, {c(o + cols)} : index')
            preds.append(f'%{p}hi')
        if len(preds) == 2:
            body.append(f'%{p}m = arith.andi %{p}lo, %{p}hi : i1')
            member = f'%{p}m'
        else:
            member = preds[0] if preds else None
        lines, named = renamed(m['body'], m['constants'], p)
        words.update(named)
        lines = [line.replace(f'%{p}in', value) for line in lines]
        if 'strides' in m:
            # the column within this member's window, wrapped into [0, C) for every i (in-bounds loads)
            shift = (pitch - o) % pitch
            col = '%col'
            if shift:
                body += [f'%{p}sh = arith.addi %col, {c(shift)} : index',
                         f'%{p}sw = arith.remui %{p}sh, {c(pitch)} : index']
                col = f'%{p}sw'
            body.append(f'%{p}wc = arith.remui {col}, {c(cols)} : index')
            terms = []
            if m['strides'][0]:
                body.append(f'%{p}ar = arith.muli %row, {c(m["strides"][0])} : index')
                terms.append(f'%{p}ar')
            if m['strides'][1]:
                body.append(f'%{p}ac = arith.muli %{p}wc, {c(m["strides"][1])} : index')
                terms.append(f'%{p}ac')
            if len(terms) == 2:
                body.append(f'%{p}a = arith.addi {terms[0]}, {terms[1]} : index')
                index = f'%{p}a'
            else:
                index = terms[0] if terms else '%zero'
            body.append(f'%{p}x1 = memref.load %buf{operand}[{index}] : memref<{m["words"]}xf32>')
            args.append(f'%buf{operand}: memref<{m["words"]}xf32>')
            operand += 1
        body += lines
        if member is None:
            value = f'%{p}r'
        else:
            body.append(f'%{p}v = arith.select {member}, %{p}r, {value} : f32')
            value = f'%{p}v'
    body.append(f'memref.store {value}, %buf0[%i] : memref<{n}xf32>')
    body = [line for line in body if line]
    root = ['%zero = arith.constant 0 : index', '%one = arith.constant 1 : index']
    root += [f'%c{v} = arith.constant {v} : index' for v in sorted(constants)]
    root += [f'{name} = arith.constant 0x{word:08X} : f32' for name, word in sorted(words.items())]
    text = ('module attributes {gpu.container_module} {\n  gpu.module @device {\n'
            f'    gpu.func @span_chain({", ".join(args)}, %count: index) kernel {{\n'
            + ''.join(f'      {line}\n' for line in root) + '      scf.for %i = %zero to %count step %one {\n'
            + ''.join(f'        {line}\n' for line in body) + '      }\n      gpu.return\n    }\n  }\n}\n')
    sizes = [n] + [m['words'] for m in info['members'] if 'strides' in m]
    return text.encode(), len(root), sizes


def chain_kernels(info, plan, out):
    source, site, sizes = chain_source(info)
    n = info['n']
    buffers = [{'argument': j, 'alignment': 4, 'readable': True, 'writable': j == 0,
                'initialized': [{'start': ['view_offset', j], 'length': ['constant', 4 * words]}]}
               for j, words in enumerate(sizes)]
    contract = {'schema': 'kcert.source-contract/v1', 'buffers': buffers,
                'scalars': [{'argument': len(sizes), 'lower': 0, 'upper': n}],
                'separations': [[0, j] for j in range(1, len(sizes))]}
    arguments = [('buffer', *out)] + [('buffer', *b) for b in info['buffers'][1:]] + [('integer', n)]
    return [lower.Kernel(family=FAMILY, source=source, contract=contract,
                         witness=lower.witness([(4 * w, j == 0) for j, w in enumerate(sizes)], [n]),
                         steps=[('loop.parallelize', [site], [plan['grid'], plan['block']], [])], arguments=arguments,
                         notes={'op': 'chain', 'chain': info['chain'], 'n': n})], {}


def lower_chain(node, values):
    facts = chain_spec(node, values)
    ks, _ = chain_kernels(facts, baseline(facts), facts['out'])
    kernel = ks[0]
    kernel.span = facts
    return kernel


LOWERINGS[CHAIN_OP] = lower_chain
