"""Single-dimension reductions of the Level 3 sweep (extensions.py interface): `aten.sum.dim_IntList` and
`aten.linalg_vector_norm.default` (ord 2) over one dimension (#46/#47 NetVLAD, #30 SwinV2's cosine attention).

The input view is read as [outer, K, inner] (the dimensions before the reduced one merged into `outer`, those after
it into `inner`; each group must merge into one stride) and the output is contiguous [outer, inner] (keepdim or
not). The source is the middle-dimension form of the Level 1 sum (bench/kernelbench/l1/pool_reduce/sum_reduction): an
outer loop over `outer`, a loop over the `inner` columns, and per output one serial fold over k ascending,
mapped by `loop.map_output_folds` like family_pool.

FP32 semantics are the construction kernel's: from +0, `acc + x` (sum) or `acc + x*x` (norm) over k ascending,
then `math.sqrt` for the norm. The 'tiled' and 'folds' plans keep these operations in this order: 'ordered'.

The 'split' plan (#1367) is 'reordered' (gated at the 1e-4 tolerance), for a contiguous reduced dimension
(stride 1) of length K = J*C: Level 1's blocked L2 order (bench/kernelbench/l1/norm/l2norm): each row read as a
row-major [J, C] block, `partial[o, i, c] = sum_j x[o, i, j*C + c]` (squared for the norm) from +0 over j ascending
into a workspace, then per output `sum_c partial[o, i, c]` from +0 over c ascending (and `math.sqrt` for the norm).
Both kernels are this module's own middle-dimension source: adjacent owners read adjacent words (coalesced), where
the ordered plan gives each output one serial fold over its whole row (#46/#47 stage 14: 2048 folds of 16384).

A mean splits the same way (#1471): the partial sums, then per output `sum_c partial[o, i, c]` from +0 over c
ascending and one `divf` by the whole reduced extent K (notes 'divisor'), where the ordered mean divides its single
fold by K. family_pool offers it for the global average pooling of an NCHW tensor (mean over [2, 3]: #24's
[2, 96, 112, 112], 192 folds of 12,544 on 2 blocks), as 'reordered'.
"""
from __future__ import annotations

import math

import lower

FAMILY = 'reduce'
KINDS = {'reduce'}
TAIL_OPS: set = set()
SUM = 'aten.sum.dim_IntList'
NORM = 'aten.linalg_vector_norm.default'
BLOCKS = (32, 64, 128, 256, 512)
GRID_LIMIT = 65535


def merged_dims(shape, stride):
    """[(size, stride)] of the dimensions of size > 1, adjacent ones merged where their strides allow."""
    dims = []
    for size, step in zip(shape, stride):
        if size == 1:
            continue
        if dims and dims[-1][1] == step * size:
            dims[-1] = (dims[-1][0] * size, step)
        else:
            dims.append((size, step))
    return dims


def merged(shape, stride):
    """(size, stride) of dimensions that merge into one strided dimension, or None."""
    dims = [(s, st) for s, st in zip(shape, stride) if s > 1]
    if not dims:
        return 1, 0
    size, step = dims[-1]
    for s, st in reversed(dims[:-1]):
        if st != step * size:
            return None
        size *= s
    return size, step


def reduction(node, values):
    op = node['op']
    x = lower.tensor(values, node['args'][0])
    out = values[node['outputs']['tensor']]
    lower.require_f32(op, x, out)
    args = list(node['args'][1:])
    if op == NORM:
        order = args[0] if args else node['kwargs'].get('ord', 2)
        dims = args[1] if len(args) > 1 else node['kwargs'].get('dim')
        keepdim = args[2] if len(args) > 2 else node['kwargs'].get('keepdim', False)
        extra = {k for k in node['kwargs'] if k not in ('ord', 'dim', 'keepdim')} or args[3:]
        if float(order) != 2.0:
            raise lower.Unsupported(op, f'ord {order}')
        kind = 'norm2'
    else:
        dims = args[0] if args else node['kwargs'].get('dim')
        keepdim = args[1] if len(args) > 1 else node['kwargs'].get('keepdim', False)
        extra = {k for k in node['kwargs'] if k not in ('dim', 'keepdim')} or args[2:]
        kind = 'sum'
    if extra:
        raise lower.Unsupported(op, f'arguments {extra}')
    return reduce_kernel(op, kind, x, out, dims)


def reduce_kernel(op, kind, x, out, dims):
    rank = len(x['shape'])
    dims = dims if isinstance(dims, list) else [dims]
    dims = sorted({d % rank for d in dims}) if rank else []
    if not dims or dims != list(range(dims[0], dims[-1] + 1)) or \
            (len(dims) > 1 and sum(x['shape'][d] > 1 for d in dims) > 1):
        raise lower.Unsupported(op, f'dims {dims}')      # one reduced run (several only when all but one are units)
    lo, hi = dims[0], dims[-1] + 1
    reduced = merged_dims(x['shape'][lo:hi], x['stride'][lo:hi]) or [(1, 0)]
    od, idims = merged_dims(x['shape'][:lo], x['stride'][:lo]), merged_dims(x['shape'][hi:], x['stride'][hi:])
    (k, sk), = reduced
    outer, inner = math.prod(s for s, _ in od), math.prod(s for s, _ in idims)
    if not lower.contiguous(out['shape'], out['stride']) or math.prod(out['shape']) != outer * inner:
        raise lower.Unsupported(op, f"output layout {out['shape']} {out['stride']}")
    if min(outer, inner, k) < 1 or x['storage'] == out['storage'] or any(st < 0 for _, st in od + idims) or sk < 0:
        raise lower.Unsupported(op, 'empty or aliased')
    if inner == 1:      # one column per row: map the rows as the columns of one outer step (every thread busy)
        od, idims, outer, inner = [], od, 1, outer
    extent = 1 + sum((s - 1) * st for s, st in od + idims) + (k - 1) * sk
    if extent >= 2 ** 31:
        # #31's mean over the heads of [2, 4, 16384, 16384]: one launch per outer index, each below 2^31 words
        part = 1 + sum((s - 1) * st for s, st in idims) + (k - 1) * sk
        if len(od) != 1 or part >= 2 ** 31:
            raise lower.Unsupported(op, 'more than 2^31 input words')
        (count, step), = od
        base = {'op': kind, 'outer': 1, 'inner': inner, 'k': k, 'od': [], 'id': [list(t) for t in idims], 'sk': sk,
                'extent': part}
        notes = dict(base, per_outer=[count, step])
        first = stage_kernel(base, baseline(base), (x['storage'], x['storage_offset']),
                             (out['storage'], out['storage_offset']))
        first.notes = notes
        return first
    notes = {'op': kind, 'outer': outer, 'inner': inner, 'k': k, 'od': [list(t) for t in od],
             'id': [list(t) for t in idims], 'sk': sk, 'extent': extent}
    kernel = stage_kernel(notes, baseline(notes), (x['storage'], x['storage_offset']),
                          (out['storage'], out['storage_offset']))
    return kernel


LOWERINGS = {SUM: reduction, NORM: reduction}


def source(notes):
    outer, inner, k = notes['outer'], notes['inner'], notes['k']
    n_in, n_out = notes['extent'], outer * inner
    constants = [('zero', 0), ('one', 1), ('inner', inner), ('lanes', k), ('sk', notes['sk'])]
    values = {}

    def index(v):
        if v not in values:
            values[v] = f'%k{v}'
            constants.append((f'k{v}', v))
        return values[v]

    def address(counter, dims_, prefix):
        """Lines computing %{prefix}_addr = sum over dims of coordinate * stride (last dim fastest)."""
        out_lines, terms, pitch = [], [], 1
        for j in reversed(range(len(dims_))):
            size, step = dims_[j]
            q = counter if pitch == 1 else f'%{prefix}_q{j}'
            if pitch > 1:
                out_lines.append(f'{q} = arith.divui {counter}, {index(pitch)} : index')
            if j > 0:
                out_lines.append(f'%{prefix}_c{j} = arith.remui {q}, {index(size)} : index')
                coord = f'%{prefix}_c{j}'
            else:
                coord = q
            out_lines.append(f'%{prefix}_t{j} = arith.muli {coord}, {index(step)} : index')
            terms.append(f'%{prefix}_t{j}')
            pitch *= size
        if not terms:
            return [f'%{prefix}_addr = arith.addi %zero, %zero : index']
        acc = terms[0]
        for j, t in enumerate(terms[1:]):
            out_lines.append(f'%{prefix}_s{j} = arith.addi {acc}, {t} : index')
            acc = f'%{prefix}_s{j}'
        return out_lines + [f'%{prefix}_addr = arith.addi {acc}, %zero : index']
    outer_lines, inner_lines = address('%outer', notes['od'], 'o'), address('%position', notes['id'], 'p')
    if notes['op'] == 'mean':
        index(0)
    lines = None
    lines = [f'      %{name} = arith.constant {value} : index' for name, value in constants]
    lines.append('      %zero_float = arith.constant 0x00000000 : f32')
    if notes['op'] == 'mean':
        # the whole reduced extent: K for the ordered mean, J*C for the final kernel of a split mean (#1471)
        lines.append(f"      %divisor = arith.constant 0x{lower.f32(float(notes.get('divisor', k))):08X} : f32")
    site = len(lines)
    body = ['%lane_offset = arith.muli %lane, %sk : index', '%address = arith.addi %column_base, %lane_offset : index',
            f'%loaded = memref.load %input[%address] : memref<{n_in}xf32>']
    if notes['op'] in ('norm2', 'sumsq'):
        body += ['%square = arith.mulf %loaded, %loaded : f32', '%next = arith.addf %acc, %square : f32']
    else:
        body += ['%next = arith.addf %acc, %loaded : f32']
    body.append('scf.yield %next : f32')
    lines += ['      scf.for %outer = %zero to %count step %one {',
              *[f'        {line}' for line in outer_lines],
              '        %base = arith.addi %o_addr, %zero : index',
              '        %out_base = arith.muli %outer, %inner : index',
              '        scf.for %position = %zero to %inner step %one {',
              *[f'          {line}' for line in inner_lines],
              '          %column_offset = arith.addi %p_addr, %zero : index',
              '          %column_base = arith.addi %base, %column_offset : index',
              '          %total = scf.for %lane = %zero to %lanes step %one iter_args(%acc = %zero_float) -> (f32) {']
    lines += [f'            {line}' for line in body]
    lines.append('          }')
    result = '%total'
    if notes['op'] in ('norm2', 'rootsum'):
        lines.append('          %root = math.sqrt %total : f32')
        result = '%root'
    elif notes['op'] == 'mean':
        lines.append('          %quotient = arith.divf %total, %divisor : f32')
        result = '%quotient'
    lines += ['          %out_index = arith.addi %out_base, %position : index',
              f'          memref.store {result}, %output[%out_index] : memref<{n_out}xf32>',
              '        }', '      }', '      gpu.return']
    text = ('module attributes {gpu.container_module} {\n  gpu.module @device {\n'
            f'    gpu.func @reduce(%input: memref<{n_in}xf32>, %output: memref<{n_out}xf32>, %count: index) kernel {{\n'
            + '\n'.join(lines) + '\n    }\n  }\n}\n')
    return text.encode(), site, [(4 * n_in, False), (4 * n_out, True)]


def stage_kernel(notes, plan, x, out):
    text, site, buffers = source(notes)
    contract = {'schema': 'kcert.source-contract/v1',
                'buffers': [{'argument': i, 'alignment': 4, 'readable': i == 0, 'writable': written,
                             'initialized': [{'start': ['view_offset', i], 'length': ['constant', size]}] if i == 0 else []}
                            for i, (size, written) in enumerate(buffers)],
                'scalars': [{'argument': 2, 'lower': 0, 'upper': notes['outer']}],
                'separations': [[0, 1]]}
    if plan['map'] == 'tiled':
        step = ('loop.map_output_folds_tiled', [site], [plan['groups'], plan['block'], plan['tiles']], ['static_launch'])
    else:
        step = ('loop.map_output_folds', [site], [plan['groups'], plan['block']], [])
    return lower.Kernel(family=FAMILY, source=text, contract=contract,
                        witness=lower.witness(buffers, [notes['outer']]), steps=[step],
                        arguments=[('buffer', *x), ('buffer', *out), ('integer', notes['outer'])], notes=dict(notes))


def info(kernel):
    buffers = [a[1:] for a in kernel.arguments if a[0] == 'buffer']
    notes = {k: v for k, v in kernel.notes.items() if k != 'recipe'}
    return {'family': FAMILY, **notes, 'x': buffers[0], 'out': buffers[1],
            'out_elements': notes['outer'] * notes['inner'] * (notes['per_outer'][0] if notes.get('per_outer') else 1)}


def plan_for(notes, block, mapping='tiled'):
    inner, outer = notes['inner'], notes['outer']
    tiles = min(math.ceil(inner / block), 64)
    groups = max(1, min(outer, GRID_LIMIT // tiles, 8192 // tiles if tiles > 1 else outer))
    if mapping == 'tiled':
        return {'kind': 'reduce', 'map': 'tiled', 'groups': groups, 'block': block, 'tiles': tiles}
    return {'kind': 'reduce', 'map': 'folds', 'groups': groups, 'block': block}


def baseline(info):
    block = next((b for b in BLOCKS if b >= info['inner']), BLOCKS[-1])
    return plan_for(info, block)


SPLITS = (16, 32, 64, 128, 256)
SPLIT_BLOCKS = (128, 256)


def swapped(notes):
    """The reduce_kernel inner == 1 swap (rows as the columns of one outer step), applied to built notes."""
    if notes['inner'] == 1 and notes['outer'] > 1:
        return dict(notes, od=[], id=notes['od'], outer=1, inner=notes['outer'])
    return notes


def split_notes(notes, split):
    """(partial notes, final notes) of the 'split' plan at C = split, or None where it does not apply: a contiguous
    reduced dimension (stride 1) of length J*C with J >= 4, one merged outer dimension, below 2^31 words. A mean
    (#1471) sums the partials and divides the final sum by K = J*C."""
    if notes['op'] not in ('sum', 'norm2', 'mean') or notes.get('per_outer') or notes['sk'] != 1:
        return None
    od, idims = notes['od'], notes['id']
    if notes['outer'] == 1 and not od and len(idims) == 1:
        od, idims = idims, []                    # undo the inner == 1 swap: rows are the outer dimension again
    if len(od) > 1:
        return None
    k = notes['k']
    if k % split or k // split < 4:
        return None
    outer = od[0][0] if od else 1
    inner = math.prod(s for s, _ in idims)
    partial = {'op': 'sumsq' if notes['op'] == 'norm2' else 'sum', 'outer': outer, 'inner': inner * split,
               'k': k // split, 'od': [list(t) for t in od], 'id': [list(t) for t in idims] + [[split, 1]],
               'sk': split, 'extent': notes['extent']}
    final = {'op': {'norm2': 'rootsum', 'mean': 'mean'}.get(notes['op'], 'sum'), 'outer': outer, 'inner': inner,
             'k': split, 'od': [[outer, inner * split]] if outer > 1 else [], 'id': [[inner, split]] if inner > 1 else [],
             'sk': 1, 'extent': outer * inner * split}
    if notes['op'] == 'mean':
        final['divisor'] = k
    return partial, swapped(final)


def split_plan(notes, split, block):
    parts = split_notes(notes, split)
    if parts is None:
        return None
    partial, final = parts
    return {'kind': 'reduce', 'map': 'split', 'split': split, 'part': plan_for(partial, block),
            'final': baseline(final)}


def split_kernels(notes, plan, x, out):
    parts = split_notes(notes, plan['split'])
    if parts is None:
        raise lower.Unsupported(SUM if notes['op'] == 'sum' else NORM, f"split {plan['split']}")
    partial, final = parts
    words = partial['outer'] * partial['inner']
    ws = f'ws:reduce:{words}:partial'
    first = stage_kernel(partial, plan['part'], x, (ws, 0))
    second = stage_kernel(final, plan['final'], (ws, 0), out)
    return [first, second], {ws: words}


def split_mean_plans(notes):
    """The 'split' plans of a mean over one contiguous run of K words per output (family_pool's global average
    pooling, #1471): {'split', 'part', 'final'} at every C of SPLITS and partial block of SPLIT_BLOCKS that applies."""
    result = []
    for split in SPLITS:
        parts = split_notes(notes, split)
        if parts is None:
            continue
        partial, final = parts
        result += [{'split': split, 'part': plan_for(partial, block), 'final': baseline(final)} for block in SPLIT_BLOCKS]
    return result


def kernels(info, plan, tail, out):
    if tail:
        raise lower.Unsupported('reduce', 'fused elementwise tails')
    notes = {k: info[k] for k in ('op', 'outer', 'inner', 'k', 'od', 'id', 'sk', 'extent')}
    if plan['map'] == 'split':
        return split_kernels(dict(notes, per_outer=info.get('per_outer')), plan, info['x'], out)
    if info.get('per_outer'):
        count, step = info['per_outer']
        x = info['x']
        return [stage_kernel(notes, plan, (x[0], x[1] + q * step), (out[0], out[1] + q * info['inner']))
                for q in range(count)], {}
    return [stage_kernel(notes, plan, info['x'], out)], {}


def numerics(plan):
    return 'reordered' if plan['map'] == 'split' else 'ordered'


def moves(info, plan, tf32):
    result = [plan_for(info, b, m) for b in BLOCKS for m in ('tiled', 'folds')]
    result += [p for p in (split_plan(info, s, b) for s in SPLITS for b in SPLIT_BLOCKS) if p is not None]
    if plan['map'] == 'tiled':
        result += [dict(plan, groups=g) for g in (plan['groups'] // 2, plan['groups'] * 2)
                   if 1 <= g <= info['outer'] and g * plan['tiles'] <= GRID_LIMIT]
    return [p for p in result if p != plan]
