"""Concatenation family (`aten.cat.default`, `aten.stack.default`) of the Level 3 sweep (extensions.py interface).

The construction lowers a cat of P inputs to P stages (one per input: a strided copy into its slot of the output,
the `clone` template). A copy into a slot stores at `q*pitch + j` with the slot narrower than the pitch, and no
mapping pass admits that store (probed: loop.parallelize, loop.map_rectangular, loop.map_output_folds[_tiled] all
refuse it as unproved-premise, for `pitch*q` and `q*pitch` alike). So the family lowers the node *whole*
(WHOLE: the record's P entries become one stage) with plain stores, in one of two modes:

  {'kind': 'cat', 'mode': 'gather', 'block': B, 'grid': G}
      one flat loop over the contiguous output, storing at %i. Output element i of a cat along dimension d
      (sizes outer x C x inner, C = sum of the inputs' C_p): q = i / (C*inner), c = (i / inner) mod C,
      r = i mod inner; input p owns c in [lo_p, hi_p) and its word is
      x_p[q*C_p*inner + ((c + K_p) mod C_p)*inner + r], K_p = -lo_p mod C_p. The remainder keeps every input's
      address inside that input for every c, so each load is in bounds without a guard. Every input is loaded
      and a `select` chain on c < hi_p keeps the owner's word: an index `select` has no admission rule, and an
      `scf.if` chain that loads only from the owner is admitted but refused by loop.parallelize (unproved-premise).
      So the gather reads P words per output: for small activations (GoogLeNet's 28x28 and smaller planes).
  {'kind': 'cat', 'mode': 'copies', 'block': B}
      one flat copy launch per (outer index q, input p): C_p*inner contiguous words from x_p + q*C_p*inner to
      out + (q*C + lo_p)*inner (the buffer arguments carry the offsets, the stores are at %i): every word read
      once, outer*P launches (one build per distinct width).

  {'kind': 'cat', 'mode': 'chunks', 'size': G, 'block': B}
      when outer = 1 (a cat or stack along the first non-unit dimension: every input is one contiguous slot of
      the output): one gather launch per run of G consecutive inputs, over that run's slots (the buffer
      arguments carry the slot offset, the stores are at %i). A stack of P inputs (RNN outputs: P = 512) is
      P/G launches with G loads per output word instead of P launches or P loads.

`aten.stack.default` along dimension d of P inputs of shape S is the cat along d of the inputs viewed as
S[:d] + [1] + S[d:]: widths [1] * P, the same three modes (the construction lowers it to P slot copies, which
WHOLE merges as for cat).

A copy publishes the input words unchanged, as the construction's copies do: every plan is 'ordered'
(bit-identical).
"""
from __future__ import annotations

import math

import lower
from family_conv import Body, HEADER, FOOTER, indent, flat_contract, flat_witness

FAMILY = 'cat'
KINDS = {'cat'}
TAIL_OPS = set()
OP = 'aten.cat.default'
STACK = 'aten.stack.default'
WHOLE = {OP, STACK}
BLOCKS = (128, 256, 512, 1024)
GRIDS = (432, 864, 1728, 3456, 6912)
COPY_LAUNCHES = 64              # the copies mode is offered up to this many launches
CHUNKS = (4, 8, 16, 32, 64)     # inputs per gather launch in the chunks mode
GATHER_INPUTS = 64              # one gather over all inputs up to this many (kernel parameter space, P loads)


def concatenate(node, values):
    operation = node['op']
    tensors = node['args'][0]
    dim = node['args'][1] if len(node['args']) > 1 else node['kwargs'].get('dim', 0)
    views = [lower.tensor(values, t) for t in tensors]
    out = values[node['outputs']['tensor']]
    lower.require_f32(operation, out, *views)
    rank = len(out['shape'])
    dim %= rank
    broadcast = []
    for v in views + [out]:
        if len(v['shape']) != rank:
            raise lower.Unsupported(operation, f"layout {v['shape']} {v['stride']}")
        if lower.contiguous(v['shape'], v['stride']):
            broadcast.append(False)
        elif v is not out and dim > 0 and all(s == 0 for s in v['stride'][:dim]) and \
                lower.contiguous(v['shape'][dim:], v['stride'][dim:]):
            broadcast.append(True)      # expanded over the outer dimensions (ViT's cls token): one slot, re-read
        elif v is not out and all(s >= 0 for s in v['stride']):
            broadcast.append(None)      # strided (Swin's patch merging x[:, 0::2, 1::2, :]): the coordinate gather
        else:
            raise lower.Unsupported(operation, f"layout {v['shape']} {v['stride']}")
    broadcast = broadcast[:len(views)]
    if any(v['storage'] == out['storage'] for v in views):
        raise lower.Unsupported(operation, 'an input aliases the output')
    outer, inner = math.prod(out['shape'][:dim]), math.prod(out['shape'][dim + 1:])
    widths = [v['shape'][dim] for v in views]
    if sum(widths) != out['shape'][dim] or any(v['shape'][:dim] != out['shape'][:dim] or
                                                v['shape'][dim + 1:] != out['shape'][dim + 1:] for v in views):
        raise lower.Unsupported(operation, 'inconsistent shapes')
    if any(w == 0 for w in widths):
        raise lower.Unsupported(operation, 'empty input')
    notes = {'outer': outer, 'inner': inner, 'widths': widths}
    if any(b is None for b in broadcast):
        notes['strided'] = {'shape': list(out['shape']), 'dim': dim,
                            'views': [[list(v['shape']), list(v['stride'])] for v in views]}
        [kernel] = strided_kernels(notes, {'kind': 'cat', 'mode': 'strided', 'block': 256},
                                   [(v['storage'], v['storage_offset']) for v in views],
                                   (out['storage'], out['storage_offset']))
        kernel.values = [node['outputs']['tensor']]
        return kernel
    if any(broadcast):
        notes['broadcast'] = broadcast
    [kernel] = gather_kernels(notes, gather_plan(notes), [(v['storage'], v['storage_offset']) for v in views],
                              (out['storage'], out['storage_offset']))
    kernel.values = [node['outputs']['tensor']]
    return kernel


def stack(node, values):
    """`aten.stack.default`: the cat of the inputs with a unit dimension inserted at `dim` (widths [1] * P)."""
    operation = node['op']
    tensors = node['args'][0]
    dim = node['args'][1] if len(node['args']) > 1 else node['kwargs'].get('dim', 0)
    views = [lower.tensor(values, t) for t in tensors]
    out = values[node['outputs']['tensor']]
    lower.require_f32(operation, out, *views)
    shape = list(views[0]['shape'])
    rank = len(shape) + 1
    dim %= rank
    if any(list(v['shape']) != shape or not lower.contiguous(v['shape'], v['stride']) for v in views):
        raise lower.Unsupported(operation, 'inputs of different shapes or strided inputs')
    if list(out['shape']) != shape[:dim] + [len(views)] + shape[dim:] or not lower.contiguous(out['shape'], out['stride']):
        raise lower.Unsupported(operation, f"output layout {out['shape']} {out['stride']}")
    if any(v['storage'] == out['storage'] for v in views):
        raise lower.Unsupported(operation, 'an input aliases the output')
    if not views or math.prod(shape) == 0:
        raise lower.Unsupported(operation, 'empty stack')
    notes = {'outer': math.prod(shape[:dim]), 'inner': math.prod(shape[dim:]), 'widths': [1] * len(views)}
    inputs = [(v['storage'], v['storage_offset']) for v in views]
    plan = baseline(notes)
    if plan['mode'] == 'gather':
        [kernel] = gather_kernels(notes, plan, inputs, (out['storage'], out['storage_offset']))
    else:            # the stage's identity: a gather kernel per chunk is built by kernels(); keep the facts here
        kernel = lower.Kernel(family=FAMILY, source=b'', contract={}, witness={}, steps=[],
                              arguments=[('buffer', *x) for x in inputs] + [('buffer', out['storage'], out['storage_offset'])],
                              notes=dict(notes))
    kernel.values = [node['outputs']['tensor']]
    return kernel


LOWERINGS = {OP: concatenate, STACK: stack}


def gather_source(notes):
    body = Body()
    outer, inner, widths = notes['outer'], notes['inner'], notes['widths']
    total = sum(widths)
    n_out = outer * total * inner
    broadcast = notes.get('broadcast') or [False] * len(widths)
    sizes = [(1 if b else outer) * w * inner for w, b in zip(widths, broadcast)]
    lines = [f'%q = arith.divui %i, {body.index(total * inner)} : index',
             f'%cr = arith.divui %i, {body.index(inner)} : index',
             f'%c = arith.remui %cr, {body.index(total)} : index',
             f'%r = arith.remui %i, {body.index(inner)} : index']
    lo = 0
    for p, w in enumerate(widths):
        k = (-lo) % w
        lines += [f'%sh{p} = arith.addi %c, {body.index(k) if k else "%zero"} : index',
                  f'%lc{p} = arith.remui %sh{p}, {body.index(w)} : index',
                  f'%cb{p} = arith.muli %lc{p}, {body.index(inner)} : index']
        lines += [f'%ab{p} = arith.addi %cb{p}, %zero : index'] if broadcast[p] else \
                 [f'%qb{p} = arith.muli %q, {body.index(w * inner)} : index',
                  f'%ab{p} = arith.addi %qb{p}, %cb{p} : index']
        lines += [
                  f'%ad{p} = arith.addi %ab{p}, %r : index',
                  f'%x{p} = memref.load %in_{p}[%ad{p}] : memref<{sizes[p]}xf32>']
        lo += w
    value = f'%x{len(widths) - 1}'
    for p in reversed(range(len(widths) - 1)):
        hi = sum(widths[:p + 1])
        lines += [f'%lt{p} = arith.cmpi ult, %c, {body.index(hi)} : index',
                  f'%v{p} = arith.select %lt{p}, %x{p}, {value} : f32']
        value = f'%v{p}'
    lines.append(f'memref.store {value}, %output[%i] : memref<{n_out}xf32>')
    root = body.root()
    parameters = ', '.join(f'%in_{p}: memref<{s}xf32>' for p, s in enumerate(sizes))
    text = (HEADER + f'    gpu.func @cat({parameters}, %output: memref<{n_out}xf32>, %count: index) kernel {{\n'
            + indent(root, 6) + '      scf.for %i = %zero to %count step %one {\n' + indent(lines, 8) + '      }\n' + FOOTER)
    return text.encode(), len(root), sizes, n_out


def copy_source(n):
    text = (HEADER + f'    gpu.func @cat_copy(%input: memref<{n}xf32>, %output: memref<{n}xf32>, %count: index) kernel {{\n'
            '      %zero = arith.constant 0 : index\n      %one = arith.constant 1 : index\n'
            '      scf.for %i = %zero to %count step %one {\n'
            f'        %x = memref.load %input[%i] : memref<{n}xf32>\n'
            f'        memref.store %x, %output[%i] : memref<{n}xf32>\n      }}\n' + FOOTER)
    return text.encode(), 2


def gather_kernels(notes, plan, inputs, out):
    source, site, sizes, n_out = gather_source(notes)
    roles = [(s, 'in') for s in sizes] + [(n_out, 'out')]
    return [lower.Kernel(family=FAMILY, source=source, contract=flat_contract(roles, n_out), witness=flat_witness(roles),
                         steps=[('loop.parallelize', [site], [plan['grid'], plan['block']], [])],
                         arguments=[('buffer', *x) for x in inputs] + [('buffer', *out), ('integer', n_out)],
                         notes=dict(notes))]


def copy_kernels(notes, plan, inputs, out):
    outer, inner, widths = notes['outer'], notes['inner'], notes['widths']
    total, block = sum(widths), plan['block']
    kernels, lo = [], 0
    broadcast = notes.get('broadcast') or [False] * len(widths)
    for (storage, offset), w, b in zip(inputs, widths, broadcast):
        n = w * inner
        source, site = copy_source(n)
        roles = [(n, 'in'), (n, 'out')]
        for q in range(outer):
            kernels.append(lower.Kernel(
                family='cat_copy', source=source, contract=flat_contract(roles, n), witness=flat_witness(roles),
                steps=[('loop.parallelize', [site], [min(65535, math.ceil(n / block)), block], [])],
                arguments=[('buffer', storage, offset + (0 if b else q * n)), ('buffer', out[0], out[1] + (q * total + lo) * inner),
                           ('integer', n)], notes={'n': n}))
        lo += w
    return kernels


def strided_kernels(notes, plan, inputs, out):
    """One flat loop over the contiguous output; input p read at its strided address with the cat coordinate
    (c + K_p) mod w_p (K_p = -lo_p mod w_p, as the gather mode), and a select chain on c < hi_p."""
    import family_misc
    info_ = notes['strided']
    shape, dim = info_['shape'], info_['dim']
    inputs_, lo = [], 0
    for (storage, offset), (vshape, vstride), w in zip(inputs, info_['views'], notes['widths']):
        view = {'storage': storage, 'storage_offset': offset, 'shape': vshape, 'stride': vstride}
        inputs_.append((view, 'f32', {dim: ((-lo) % w, w)}))
        lo += w
    body, value, hi = [], f'%x{len(inputs_) - 1}', 0
    bounds = []
    for p, w in enumerate(notes['widths'][:-1]):
        hi += w
        bounds.append(hi)
    for p in reversed(range(len(bounds))):
        body += [f'%lt{p} = arith.cmpi ult, %crd{dim}, %hi{p} : index',
                 f'%v{p} = arith.select %lt{p}, %x{p}, {value} : f32']
        value = f'%v{p}'
    constants = [f'%hi{p} = arith.constant {h} : index' for p, h in enumerate(bounds)]
    kernel = family_misc.flat_kernel('aten.cat.default', 'cat_strided', shape,
                                     {'storage': out[0], 'storage_offset': out[1]}, 'f32', inputs_, body, value,
                                     constants=constants)
    n = math.prod(shape)
    kernel.steps = [('loop.parallelize', list(kernel.steps[0][1]), [max(1, min(65535, math.ceil(n / plan['block']))),
                                                                    plan['block']], [])]
    kernel.family = FAMILY
    kernel.notes = dict(notes)
    return [kernel]


def chunk_kernels(notes, plan, inputs, out):
    """outer = 1: one gather per run of plan['size'] consecutive inputs, over that run's slots of the output."""
    inner, widths, size = notes['inner'], notes['widths'], plan['size']
    kernels, lo = [], 0
    for start in range(0, len(widths), size):
        part = {'outer': 1, 'inner': inner, 'widths': widths[start:start + size]}     # outer 1: no broadcast
        n = sum(part['widths']) * inner
        grid = max(1, min(65535, math.ceil(n / plan['block'])))
        kernels += gather_kernels(part, {'grid': grid, 'block': plan['block']}, inputs[start:start + size],
                                  (out[0], out[1] + lo * inner))
        lo += sum(part['widths'])
    return kernels


def info(kernel):
    buffers = [a[1:] for a in kernel.arguments if a[0] == 'buffer']
    notes = {k: v for k, v in kernel.notes.items() if k != 'recipe'}
    return {'family': FAMILY, **notes, 'inputs': buffers[:-1], 'out': buffers[-1],
            'out_elements': notes['outer'] * sum(notes['widths']) * notes['inner']}


def gather_plan(notes):
    n = notes['outer'] * sum(notes['widths']) * notes['inner']
    return {'kind': 'cat', 'mode': 'gather', 'block': 256, 'grid': max(1, min(65535, math.ceil(n / 256)))}


def gather_ok(notes):
    return len(notes['widths']) <= GATHER_INPUTS


def chunks_ok(notes):
    return notes['outer'] == 1 and len(notes['widths']) > min(CHUNKS)


def copies_ok(notes):
    return notes['outer'] * len(notes['widths']) <= COPY_LAUNCHES


COPY_WORDS = 1 << 18            # the baseline copies when every copy launch moves at least this many words


def baseline(info):
    """Copies when the launches are few and large (every word read once: #6's 224x224 planes, 1.44 ms against
    the gather's P reads), else the one-launch gather (#7's 28x28 and smaller planes, where 40 copy launches of
    some 50k words cost about 0.1 ms per cat and the beam's 1% rule does not take a 0.08 ms swap)."""
    if info.get('strided'):
        return {'kind': 'cat', 'mode': 'strided', 'block': 256}
    large = min(info['widths']) * info['inner'] >= COPY_WORDS
    if copies_ok(info) and large:
        return {'kind': 'cat', 'mode': 'copies', 'block': 256}
    if gather_ok(info) and len(info['widths']) <= 16:
        return gather_plan(info)
    if chunks_ok(info):           # many inputs (an RNN's stack of every timestep): 16 inputs per launch
        return {'kind': 'cat', 'mode': 'chunks', 'size': 16, 'block': 256}
    if gather_ok(info):
        return gather_plan(info)
    return {'kind': 'cat', 'mode': 'copies', 'block': 256}


def kernels(info, plan, tail, out):
    if tail:
        raise lower.Unsupported('cat', 'fused elementwise tails')
    notes = {k: info[k] for k in ('outer', 'inner', 'widths', 'broadcast', 'strided') if k in info}
    build = {'copies': copy_kernels, 'gather': gather_kernels, 'chunks': chunk_kernels,
             'strided': strided_kernels}[plan['mode']]
    return build(notes, plan, info['inputs'], out), {}


def numerics(plan):
    return 'ordered'


def moves(info, plan, tf32):
    n = info['out_elements']
    result = []
    if info.get('strided'):
        return [dict(plan, block=b) for b in BLOCKS if b != plan['block']]
    if plan['mode'] == 'gather':
        for block in BLOCKS:
            for grid in sorted({math.ceil(n / block), *GRIDS}):
                if grid <= 65535 and (block, grid) != (plan['block'], plan['grid']):
                    result.append(dict(plan, block=block, grid=grid))
    else:
        result += [dict(plan, block=b) for b in BLOCKS if b != plan['block']]
    if plan['mode'] == 'chunks':
        result += [dict(plan, size=s) for s in CHUNKS if s != plan['size'] and s < len(info['widths'])]
    if plan['mode'] != 'copies' and copies_ok(info):
        result.append({'kind': 'cat', 'mode': 'copies', 'block': 256})
    if plan['mode'] != 'gather' and gather_ok(info):
        result.append(gather_plan(info))
    if plan['mode'] != 'chunks' and chunks_ok(info):
        result.append({'kind': 'cat', 'mode': 'chunks', 'size': 16, 'block': 256})
    return result
