"""Small data-movement and mask operations of the Level 3 sweep (extensions.py interface), each one flat loop over
its contiguous output (`loop.parallelize`), with the construction kernels' operations:

  aten.ones.default (bool)        store 1 : i8
  aten.zeros_like.default (f32)   store +0
  aten.tril.default (bool)        select(col <= row + diagonal, x, 0 : i8)
  aten.bitwise_not.default (bool) xori x, 1 : i8
  aten.constant_pad_nd.default    per padded dimension (low l, high h) of an input of extent S: inside when
                                  l <= c < l + S, the input coordinate (c + S - l) mod S (an index subtraction has
                                  no admission rule; the construction spells it the same way), select(inside, x, v)
  aten.roll.default               per rolled dimension of extent S by s: the input coordinate (c + (-s mod S)) mod S
  aten.exp.default                lives in lower.py (unary body 'exp')
  aten.cumsum.default             family 'misc' kind 'scan': rows of the last dimension; the input packed row-major
                                  into a workspace when strided (a copy); then per row a carried column loop from -0,
                                  `acc + x`, storing each partial (the Level 1 row scan, bench/kernelbench/l1/pool_reduce/cumsum)
                                  mapped by loop.parallelize over rows, or loop.stage_row_scans [R, K] when the row
                                  length is a multiple of 32.

Inputs are read at their strided addresses (div/rem coordinates of the output index, no modular wrap of the
buffer). Every plan keeps the operations: 'ordered'.
"""
from __future__ import annotations

import math

import lower
from family_conv import Body, HEADER, FOOTER, indent

FAMILY = 'misc'
KINDS = {'misc', 'scan'}
TAIL_OPS: set = set()
BLOCKS = (128, 256, 512)
WIDTH = {'f32': 4, 'i8': 1}
DTYPE = {'torch.float32': 'f32', 'torch.bool': 'i8'}


def dtype(op, v):
    if v['dtype'] not in DTYPE:
        raise lower.Unsupported(op, f"dtype {v['dtype']}")
    return DTYPE[v['dtype']]


def coordinate_source(name, shape, out_type, loads, body, result):
    """One flat loop over the contiguous output of `shape`: coordinates %crd<d> of %i (not %c<d>: those name
    the index constants of Body.index); loads = [(words, type,
    [(d, stride, shift, extent)])]: input j at sum_d coordinate'(d) * stride, coordinate' = c_d, or
    (c_d + shift) mod extent when extent is set; body lines may use %crd<d>, %x<j>; `result` is stored."""
    b = Body()
    lines, pitch = [], 1
    rank = len(shape)
    for d in reversed(range(rank)):
        q = f'%i' if pitch == 1 else f'%q{d}'
        if pitch > 1:
            lines.append(f'%q{d} = arith.divui %i, {b.index(pitch)} : index')
        lines.append(f'%crd{d} = arith.remui {q}, {b.index(shape[d])} : index' if d > 0 else
                     (f'%crd{d} = arith.addi {q}, %zero : index'))
        pitch *= shape[d]
    for j, (words, ty, terms) in enumerate(loads):
        acc = None
        for t, (d, stride, shift, extent) in enumerate(terms):
            coord = f'%crd{d}'
            if extent:
                lines += [f'%s{j}_{t} = arith.addi %crd{d}, {b.index(shift) if shift else "%zero"} : index',
                          f'%w{j}_{t} = arith.remui %s{j}_{t}, {b.index(extent)} : index']
                coord = f'%w{j}_{t}'
            lines.append(f'%m{j}_{t} = arith.muli {coord}, {b.index(stride)} : index')
            if acc is None:
                acc = f'%m{j}_{t}'
            else:
                lines.append(f'%a{j}_{t} = arith.addi {acc}, %m{j}_{t} : index')
                acc = f'%a{j}_{t}'
        if acc is None:
            acc = '%zero'
        lines.append(f'%x{j} = memref.load %in{j}[{acc}] : memref<{words}x{ty}>')
    n = math.prod(shape)
    lines += body + [f'memref.store {result}, %output[%i] : memref<{n}x{out_type}>']
    root = b.root()
    params = ''.join(f'%in{j}: memref<{w}x{ty}>, ' for j, (w, ty, _) in enumerate(loads))
    text = (HEADER + f'    gpu.func @{name}({params}%output: memref<{n}x{out_type}>, %count: index) kernel {{\n'
            + indent(root, 6) + '      scf.for %i = %zero to %count step %one {\n' + indent(lines, 8) + '      }\n' + FOOTER)
    return text.encode(), len(root)


def view_terms(v, shape, transforms=None):
    """(words, terms) of view v read at the output coordinates (v broadcast to `shape`)."""
    rank = len(shape)
    vshape = [1] * (rank - len(v['shape'])) + list(v['shape'])
    vstride = [0] * (rank - len(v['stride'])) + list(v['stride'])
    terms, words = [], 1
    for d in range(rank):
        if vshape[d] > 1 and vstride[d]:
            shift, extent = (transforms or {}).get(d, (0, 0))
            terms.append((d, vstride[d], shift, extent))
            words += (vshape[d] - 1) * vstride[d]
    return words, terms


def flat_kernel(op, name, shape, out, out_type, inputs, body, result, constants=(), notes=None):
    """inputs = [(view, type, transforms)]."""
    b_lines = list(constants) + list(body)
    loads = []
    for v, ty, transforms in inputs:
        words, terms = view_terms(v, shape, transforms)
        loads.append((words, ty, terms))
    source, site = coordinate_source(name, shape, out_type, loads, b_lines, result)
    n = math.prod(shape)
    sizes = [(WIDTH[ty] * w, False, ty) for w, ty, _ in loads] + [(WIDTH[out_type] * n, True, out_type)]
    count = len(sizes)
    contract = {'schema': 'kcert.source-contract/v1',
                'buffers': [{'argument': j, 'alignment': WIDTH[ty], 'readable': not w, 'writable': w,
                             'initialized': [{'start': ['view_offset', j], 'length': ['constant', size]}] if not w else []}
                            for j, (size, w, ty) in enumerate(sizes)],
                'scalars': [{'argument': count, 'lower': 0, 'upper': n}],
                'separations': [[j, count - 1] for j in range(count - 1)]}
    arguments = [('buffer', v['storage'], v['storage_offset']) for v, _, _ in inputs] + \
        [('buffer', out['storage'], out['storage_offset']), ('integer', n)]
    block = 256
    return lower.Kernel(family=FAMILY, source=source, contract=contract,
                        witness=lower.witness([(s, w) for s, w, _ in sizes], [n]),
                        steps=[('loop.parallelize', [site], [max(1, min(65535, math.ceil(n / block))), block], [])],
                        arguments=arguments, notes=dict(notes or {}, op=name, n=n))


def output(node, values, op):
    out = values[node['outputs']['tensor']]
    if not lower.contiguous(out['shape'], out['stride']):
        raise lower.Unsupported(op, f"output layout {out['shape']} {out['stride']}")
    return out


def ones(node, values):
    op = node['op']
    out = output(node, values, op)
    ty = dtype(op, out)
    if node['kwargs'].get('dtype') not in ('torch.bool', 'torch.float32', None) or ty != 'i8':
        raise lower.Unsupported(op, f"dtype {node['kwargs'].get('dtype')}")
    return flat_kernel(op, 'ones', list(out['shape']), out, 'i8', [], ['%v = arith.constant 1 : i8'], '%v')


def zeros_like(node, values):
    op = node['op']
    out = output(node, values, op)
    if dtype(op, out) != 'f32' or set(node['kwargs']) - {'pin_memory', 'memory_format'}:
        raise lower.Unsupported(op, 'arguments')
    return flat_kernel(op, 'zeros', list(out['shape']), out, 'f32', [], ['%v = arith.constant 0x00000000 : f32'], '%v')


def tril(node, values):
    op = node['op']
    out = output(node, values, op)
    x = lower.tensor(values, node['args'][0])
    diagonal = int(node['args'][1]) if len(node['args']) > 1 else int(node['kwargs'].get('diagonal', 0))
    ty = dtype(op, x)
    if dtype(op, out) != ty or len(out['shape']) < 2 or diagonal < 0:
        raise lower.Unsupported(op, 'layout or diagonal')
    r, c = len(out['shape']) - 2, len(out['shape']) - 1
    zero = '%zv = arith.constant 0 : i8' if ty == 'i8' else '%zv = arith.constant 0x00000000 : f32'
    body = [zero, f'%rowd = arith.addi %crd{r}, %cdiag : index', f'%keep = arith.cmpi ule, %crd{c}, %rowd : index',
            f'%v = arith.select %keep, %x0, %zv : {ty}']
    return flat_kernel(op, 'tril', list(out['shape']), out, ty, [(x, ty, None)], body, '%v',
                       constants=[f'%cdiag = arith.constant {diagonal} : index'])


def bitwise_not(node, values):
    op = node['op']
    out = output(node, values, op)
    x = lower.tensor(values, node['args'][0])
    if dtype(op, x) != 'i8' or dtype(op, out) != 'i8':
        raise lower.Unsupported(op, 'bool only')
    return flat_kernel(op, 'bitwise_not', list(out['shape']), out, 'i8', [(x, 'i8', None)],
                       ['%one8 = arith.constant 1 : i8', '%v = arith.xori %x0, %one8 : i8'], '%v')


def constant_pad(node, values):
    op = node['op']
    out = output(node, values, op)
    x = lower.tensor(values, node['args'][0])
    pads = list(node['args'][1])
    value = lower.scalar_value(op, node['args'][2] if len(node['args']) > 2 else 0.0)
    if dtype(op, x) != 'f32' or dtype(op, out) != 'f32' or len(pads) % 2 or any(p < 0 for p in pads):
        raise lower.Unsupported(op, f'pads {pads}')
    rank = len(x['shape'])
    transforms, checks = {}, []
    for j in range(len(pads) // 2):
        d = rank - 1 - j
        lo, hi = pads[2 * j], pads[2 * j + 1]
        size = x['shape'][d]
        if out['shape'][d] != size + lo + hi:
            raise lower.Unsupported(op, 'shapes')
        if lo or hi:
            if lo > size:
                raise lower.Unsupported(op, 'padding above the extent')
            transforms[d] = ((size - lo) % size, size)
            checks.append((d, lo, lo + size))
    body, flags = [], []
    for t, (d, lo, hi) in enumerate(checks):
        body += [f'%ge{t} = arith.cmpi uge, %crd{d}, %clo{t} : index', f'%lt{t} = arith.cmpi ult, %crd{d}, %chi{t} : index',
                 f'%inside{t} = arith.andi %ge{t}, %lt{t} : i1']    # not %in<j>: the input parameters
        flags.append(f'%inside{t}')
    acc = flags[0] if flags else None
    for t, f in enumerate(flags[1:]):
        body.append(f'%all{t} = arith.andi {acc}, {f} : i1')
        acc = f'%all{t}'
    constants = [f'%clo{t} = arith.constant {lo} : index' for t, (_, lo, _) in enumerate(checks)] + \
        [f'%chi{t} = arith.constant {hi} : index' for t, (_, _, hi) in enumerate(checks)] + \
        [f'%pv = arith.constant 0x{lower.f32(value):08X} : f32']
    if acc is None:
        body.append('%v = arith.addf %x0, %pv : f32')      # never: no padding means a copy
        raise lower.Unsupported(op, 'no padding')
    body.append(f'%v = arith.select {acc}, %x0, %pv : f32')
    return flat_kernel(op, 'pad', list(out['shape']), out, 'f32', [(x, 'f32', transforms)], body, '%v',
                       constants=constants)


def roll(node, values):
    op = node['op']
    out = output(node, values, op)
    x = lower.tensor(values, node['args'][0])
    shifts = node['args'][1] if len(node['args']) > 1 else node['kwargs'].get('shifts')
    dims = node['args'][2] if len(node['args']) > 2 else node['kwargs'].get('dims')
    shifts, dims = (s if isinstance(s, list) else [s] for s in (shifts, dims))
    if dtype(op, x) != 'f32' or list(out['shape']) != list(x['shape']) or len(shifts) != len(dims):
        raise lower.Unsupported(op, 'arguments')
    rank = len(x['shape'])
    transforms = {}
    for s, d in zip(shifts, dims):
        d %= rank
        size = x['shape'][d]
        transforms[d] = ((-s) % size, size)
    return flat_kernel(op, 'roll', list(out['shape']), out, 'f32', [(x, 'f32', transforms)], [], '%x0')


# ---------------------------------------------------------------- cumsum (row scans)

def scan_source(rows, columns):
    """The Level 1 row scan (kernelbench_cumsum/source.mlir) over a row-major [rows, columns] input."""
    n = rows * columns
    text = (HEADER + f'    gpu.func @cumsum(%input: memref<{n}xf32>, %output: memref<{n}xf32>, %rows: index) kernel {{\n'
            '      %zero = arith.constant 0 : index\n      %one = arith.constant 1 : index\n'
            f'      %columns = arith.constant {columns} : index\n      %initial = arith.constant -0.0 : f32\n'
            '      scf.for %row = %zero to %rows step %one {\n'
            '        %base = arith.muli %row, %columns : index\n'
            '        %last = scf.for %column = %zero to %columns step %one iter_args(%acc = %initial) -> (f32) {\n'
            '          %index = arith.addi %base, %column : index\n'
            f'          %x = memref.load %input[%index] : memref<{n}xf32>\n'
            '          %next = arith.addf %acc, %x : f32\n'
            f'          memref.store %next, %output[%index] : memref<{n}xf32>\n'
            '          scf.yield %next : f32\n        }\n      }\n' + FOOTER)
    return text.encode(), 4


def cumsum(node, values):
    op = node['op']
    out = output(node, values, op)
    x = lower.tensor(values, node['args'][0])
    dim = node['args'][1] if len(node['args']) > 1 else node['kwargs'].get('dim')
    if dtype(op, x) != 'f32' or dtype(op, out) != 'f32' or list(x['shape']) != list(out['shape']) or \
            set(node['kwargs']) - {'dim'}:
        raise lower.Unsupported(op, 'arguments')
    rank = len(x['shape'])
    if dim % rank != rank - 1:
        raise lower.Unsupported(op, f'dim {dim} (last dimension only)')
    columns = x['shape'][-1]
    rows = math.prod(x['shape'][:-1])
    if columns % 32:
        if columns > SHORT_SCAN:
            raise lower.Unsupported(op, f'{columns} columns: neither a multiple of 32 (loop.stage_row_scans) nor short')
        return short_cumsum(node, values, x, out, columns)
    notes = {'rows': rows, 'columns': columns, 'packed': not lower.contiguous(x['shape'], x['stride']),
             'view': {'shape': list(x['shape']), 'stride': list(x['stride'])},
             'x': [x['storage'], x['storage_offset']]}       # the stage's input (ks[-1] reads the packed workspace)
    kernel = lower.Kernel(family=FAMILY, source=b'', contract={}, witness={}, steps=[],
                          arguments=[('buffer', x['storage'], x['storage_offset']),
                                     ('buffer', out['storage'], out['storage_offset'])], notes=dict(notes, op='cumsum'))
    ks, _ = kernels(info(kernel), baseline(info(kernel)), [], (out['storage'], out['storage_offset']))
    ks[-1].notes = dict(notes, op='cumsum')
    ks[-1].family = FAMILY
    return ks[-1]


SHORT_SCAN = 16


def short_cumsum(node, values, x, out, columns):
    """cumsum over a last dimension of C < 32 columns (#48/#49's [2048, 8, 3]; loop.stage_row_scans needs whole
    32-column tiles and loop.parallelize does not admit the carried row loop): one flat loop over the contiguous
    output; output (r, c) loads its row's C words (input j is the view at offset + j*stride with a stride-0 last
    dimension) and forms the row scan's partials from -0, acc_j = acc_(j-1) + x_j for j ascending (the Level 1 row
    scan's operations and order, kernelbench_cumsum), then selects acc_c: v = acc_(C-1), then v = select(c <= j,
    acc_j, v) for j descending. Every output word is the scan's word: 'ordered'."""
    rank = len(x['shape'])
    step = x['stride'][-1]
    inputs = []
    for j in range(columns):
        v = dict(x, storage_offset=x['storage_offset'] + j * step, stride=list(x['stride'][:-1]) + [0])
        inputs.append((v, 'f32', None))
    body = ['%acc_init = arith.constant -0.0 : f32', '%acc0 = arith.addf %acc_init, %x0 : f32']
    body += [f'%acc{j} = arith.addf %acc{j - 1}, %x{j} : f32' for j in range(1, columns)]
    value = f'%acc{columns - 1}'
    constants = []
    for j in reversed(range(columns - 1)):
        constants.append(f'%col{j} = arith.constant {j} : index')
        body += [f'%le{j} = arith.cmpi ule, %crd{rank - 1}, %col{j} : index',
                 f'%sel{j} = arith.select %le{j}, %acc{j}, {value} : f32']
        value = f'%sel{j}'
    return flat_kernel(node['op'], 'cumsum_short', list(out['shape']), out, 'f32', inputs, body, value,
                       constants=constants, notes={'columns': columns})


def scan_kernels(info, plan, out):
    rows, columns = info['rows'], info['columns']
    n = rows * columns
    result, workspaces, x = [], {}, info['x']
    if info['packed']:
        ws = f'ws:scan-pack:{n}'
        view = info['view']
        values = {'__src': {'storage': x[0], 'storage_offset': x[1], 'shape': view['shape'], 'stride': view['stride'],
                            'dtype': 'torch.float32'},
                  '__dst': {'storage': ws, 'storage_offset': 0, 'shape': view['shape'],
                            'stride': [math.prod(view['shape'][d + 1:]) for d in range(len(view['shape']))],
                            'dtype': 'torch.float32'}}
        copy = lower.pointwise({'op': 'aten.clone.default', 'args': [{'tensor': '__src'}], 'kwargs': {},
                                'outputs': {'tensor': '__dst'}}, values)
        copy.family = 'scan_pack'
        result.append(copy)
        workspaces[ws] = n
        x = (ws, 0)
    source, site = scan_source(rows, columns)
    if plan['map'] == 'staged':
        step = ('loop.stage_row_scans', [site], [plan['rows'], plan['chunks']], [])
    else:
        step = ('loop.parallelize', [site], [max(1, min(65535, math.ceil(rows / plan['block']))), plan['block']], [])
    contract = {'schema': 'kcert.source-contract/v1',
                'buffers': [{'argument': 0, 'alignment': 4, 'readable': True, 'writable': False,
                             'initialized': [{'start': ['view_offset', 0], 'length': ['constant', 4 * n]}]},
                            {'argument': 1, 'alignment': 4, 'readable': False, 'writable': True, 'initialized': []}],
                'scalars': [{'argument': 2, 'lower': 0, 'upper': rows}], 'separations': [[0, 1]]}
    result.append(lower.Kernel(family='scan', source=source, contract=contract,
                               witness=lower.witness([(4 * n, False), (4 * n, True)], [rows]), steps=[step],
                               arguments=[('buffer', *x), ('buffer', *out), ('integer', rows)],
                               notes={'rows': rows, 'columns': columns}))
    return result, workspaces


def index_rows(node, values):
    """x[idx] for a [T, C] FP32 table and one int64 index vector of N (SwinV2's relative position bias): per
    output (n, c) the construction's select fold over the T rows: j = idx[n] (+ T when negative), then from +0,
    acc = (j == t) ? x[t*C + c] : acc for t ascending. Rows by columns, loop.map_output_folds."""
    op = node['op']
    out = output(node, values, op)
    x = lower.tensor(values, node['args'][0])
    indices = node['args'][1]
    if not isinstance(indices, list) or len(indices) != 1 or not isinstance(indices[0], dict):
        raise lower.Unsupported(op, 'one index tensor')
    idx = lower.tensor(values, indices[0])
    if dtype(op, x) != 'f32' or idx['dtype'] != 'torch.int64' or len(x['shape']) != 2 or len(idx['shape']) != 1 or \
            not lower.contiguous(x['shape'], x['stride']) or not lower.contiguous(idx['shape'], idx['stride']):
        raise lower.Unsupported(op, 'layout')
    (t, c), (n,) = x['shape'], idx['shape']
    if list(out['shape']) != [n, c]:
        raise lower.Unsupported(op, 'shapes')
    text = (HEADER + f'    gpu.func @index_rows(%table: memref<{t * c}xf32>, %idx: memref<{n}xi64>, '
            f'%output: memref<{n * c}xf32>, %count: index) kernel {{\n'
            '      %zero = arith.constant 0 : index\n      %one = arith.constant 1 : index\n'
            f'      %columns = arith.constant {c} : index\n      %rows = arith.constant {t} : index\n'
            f'      %t64 = arith.constant {t} : i64\n      %z64 = arith.constant 0 : i64\n'
            '      %initial = arith.constant 0x00000000 : f32\n'
            '      scf.for %outer = %zero to %count step %one {\n'
            f'        %j0 = memref.load %idx[%outer] : memref<{n}xi64>\n'
            '        %neg = arith.cmpi slt, %j0, %z64 : i64\n        %jt = arith.addi %j0, %t64 : i64\n'
            '        %j = arith.select %neg, %jt, %j0 : i64\n'
            '        %out_base = arith.muli %outer, %columns : index\n'
            '        scf.for %position = %zero to %columns step %one {\n'
            '          %v = scf.for %lane = %zero to %rows step %one iter_args(%acc = %initial) -> (f32) {\n'
            '            %lane64 = arith.index_castui %lane : index to i64\n'
            '            %hit = arith.cmpi eq, %j, %lane64 : i64\n'
            '            %row = arith.muli %lane, %columns : index\n'
            '            %address = arith.addi %row, %position : index\n'
            f'            %x = memref.load %table[%address] : memref<{t * c}xf32>\n'
            '            %next = arith.select %hit, %x, %acc : f32\n            scf.yield %next : f32\n          }\n'
            '          %out_index = arith.addi %out_base, %position : index\n'
            f'          memref.store %v, %output[%out_index] : memref<{n * c}xf32>\n'
            '        }\n      }\n' + FOOTER).encode()
    sizes = [(4 * t * c, False, 4), (8 * n, False, 8), (4 * n * c, True, 4)]
    contract = {'schema': 'kcert.source-contract/v1',
                'buffers': [{'argument': j, 'alignment': a, 'readable': not w, 'writable': w,
                             'initialized': [{'start': ['view_offset', j], 'length': ['constant', size]}] if not w else []}
                            for j, (size, w, a) in enumerate(sizes)],
                'scalars': [{'argument': 3, 'lower': 0, 'upper': n}], 'separations': [[0, 2], [1, 2]]}
    block = 32
    return lower.Kernel(family=FAMILY, source=text, contract=contract,
                        witness=lower.witness([(s, w) for s, w, _ in sizes], [n]),
                        steps=[('loop.map_output_folds', [7], [n, block], [])],
                        arguments=[('buffer', x['storage'], x['storage_offset']),
                                   ('buffer', idx['storage'], idx['storage_offset']),
                                   ('buffer', out['storage'], out['storage_offset']), ('integer', n)],
                        notes={'op': 'index_rows', 'n': n * c, 'rows': n})


LOWERINGS = {'aten.index.Tensor': index_rows, 'aten.ones.default': ones, 'aten.zeros_like.default': zeros_like, 'aten.tril.default': tril,
             'aten.bitwise_not.default': bitwise_not, 'aten.constant_pad_nd.default': constant_pad,
             'aten.roll.default': roll, 'aten.cumsum.default': cumsum}


def info(kernel):
    buffers = [a[1:] for a in kernel.arguments if a[0] == 'buffer']
    notes = {k: v for k, v in kernel.notes.items() if k != 'recipe'}
    if notes.get('op') == 'cumsum':
        return {'family': FAMILY, **notes, 'x': tuple(notes['x']), 'out': buffers[-1],
                'out_elements': notes['rows'] * notes['columns']}
    return {'family': FAMILY, **notes, 'kernel': kernel, 'out': buffers[-1], 'out_elements': notes['n']}


def baseline(info):
    if info.get('op') == 'cumsum':     # loop.parallelize refuses the carried row loop (unproved-premise)
        return {'kind': 'scan', 'map': 'staged', 'rows': 2, 'chunks': 1}
    return {'kind': 'misc', 'block': 256}


def kernels(info, plan, tail, out):
    if tail:
        raise lower.Unsupported('misc', 'fused tails')
    if plan['kind'] == 'scan':
        return scan_kernels(info, plan, out)
    k = info['kernel']
    n = info['n']
    if info.get('op') == 'index_rows':
        return [k], {}
    steps = [('loop.parallelize', list(k.steps[0][1]), [max(1, min(65535, math.ceil(n / plan['block']))), plan['block']], [])]
    args = list(k.arguments)
    args[-2] = ('buffer', *out)
    return [lower.Kernel(family=FAMILY, source=k.source, contract=k.contract, witness=k.witness, steps=steps,
                         arguments=args, notes=k.notes)], {}


def numerics(plan):
    return 'ordered'


def moves(info, plan, tf32):
    if plan['kind'] == 'scan':
        result = [{'kind': 'scan', 'map': 'staged', 'rows': r, 'chunks': c} for r in (2, 4, 8)
                  for c in (1, 2) if info['columns'] % (32 * c) == 0]
        return [p for p in result if p != plan]
    if info.get('op') == 'index_rows':
        return []
    return [{'kind': 'misc', 'block': b} for b in BLOCKS if b != plan['block']]
