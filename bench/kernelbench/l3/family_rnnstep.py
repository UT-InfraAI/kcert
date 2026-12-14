"""Single-launch tanh recurrence step of a concat RNN cell (extensions.py interface; issue #1368, A100 L3 #34).

`lower.split_concat_recurrence` rewrites the record of a VanillaRNN that computes, per timestep,
`h' = tanh(cat(x_t, h) W^T + b)` and `o_t = h' W_o^T + b_o` and returns `stack(o)` into
  - one hoisted input projection `gx = X W_x^T + b` over all timesteps (an ordinary addmm; W_x = W[:, :I]),
  - one stage per timestep of the synthetic node RNN_STEP_OP: `h' = tanh(h W_h^T + gx_t)` (W_h = W[:, I:], a
    column slice of the same weight read at its own row pitch I + H), storing h' into row block t of one
    [T * B, H] buffer,
  - one hoisted output projection over that buffer straight into the stacked output (an ordinary addmm).
This module lowers the step. Each output (row b, column j) is

    dot = FP32 fold of h[b, k] * W_h[j, k] over k  (math.fma, from +0)
    pre = dot + gx_t[b, j]
    h'  = tanh(pre)                                  (lower.unary_body('tanh'), fp32-exp-approx/v1)

The step's source has the row loop / column loop / fold / scalar tail / one store form shared by
`loop.map_output_folds` and `loop.warp_fold_tree`; gx is loaded in the column prefix, before the fold.

Plans (both a single launch per timestep, every word from the sealed compiler):
  {'kind': 'rnn_step_folds', 'block': B}                  the serial fold (one carry, k ascending), one thread per
                                                          output, loop.map_output_folds [grid, B]: 'ordered'
                                                          (the family's baseline)
  {'kind': 'rnn_step_warp', 'lanes': L, 'warps': W}       32 carries (carry j reads k = 32 L s + L j + l, l < L, in
                                                          step order s), the explicit tree s[j] + s[j + h],
                                                          h = 16 .. 1, one warp per output, loop.warp_fold_tree
                                                          [32, W]: 'reordered' (checked against the baseline within
                                                          the 1e-4 tolerance); the tanh epilogue is lane-uniform
"""
from __future__ import annotations

import math

import lower

FAMILY = 'rnn_step'
KINDS = {'rnn_step_folds', 'rnn_step_warp'}
TAIL_OPS = set()
RNN_STEP_OP = 'kcert.rnn_tanh_step'
BLOCKS = (64, 128, 256, 512)
WARPS = (1, 2, 4, 8, 16)
LANES = (1, 2, 4, 8)
HEADER = 'module attributes {gpu.container_module} {\n  gpu.module @device {\n'
FOOTER = '      gpu.return\n    }\n  }\n}\n'


def words(shape):
    """Buffer words of the step's operands: h [B, K] row-major, W_h rows of K words `pitch` apart, gx and out [B, N]."""
    b, n, k, pitch = shape
    return {'h': b * k, 'w': (n - 1) * pitch + k, 'g': b * n, 'out': b * n}


def source(shape, form='serial', lanes=1):
    """The step source. `form` 'serial': one carry from +0 over k ascending, gx loaded in the column prefix.
    'warp': the loop.warp_fold_tree form, whose prefixes admit no loads and whose epilogue admits no loads: family 0
    is the dot (component j owns k = width * s + lanes * j + l, l < lanes), family 1 carries gx through the fold
    (component j yields gx when its first column constant is 0, else +0, loading gx in the fold's shared part), and
    the epilogue adds the two tree roots. Family 1's tree is gx + (+0) + ... : gx exactly, except that -0 becomes
    +0."""
    b, n, k, pitch = shape
    w = words(shape)
    warp = form == 'warp'
    components = 32 if warp else 1
    lanes = lanes if warp else 1
    families = 2 if warp else 1
    width = components * lanes
    if k % width:
        raise lower.Unsupported(RNN_STEP_OP, f'K = {k} is not a multiple of {width}')
    tanh, constants = lower.unary_body('tanh', None)
    m = {name: f'memref<{size}xf32>' for name, size in w.items()}
    lines = [f'    gpu.func @rnn_step(%h: {m["h"]}, %w: {m["w"]}, %g: {m["g"]}, %out: {m["out"]}, %rows: index) kernel {{',
             '      %zero = arith.constant 0 : index', '      %one = arith.constant 1 : index',
             f'      %columns = arith.constant {n} : index', f'      %steps = arith.constant {k // width} : index',
             f'      %step_pitch = arith.constant {width} : index', f'      %h_pitch = arith.constant {k} : index',
             f'      %w_pitch = arith.constant {pitch} : index']
    lines += [f'      %column{c} = arith.constant {c} : index' for c in range(width)]
    lines += ['      %initial = arith.constant 0.0 : f32']
    lines += [f'      {name} = arith.constant 0x{word:08X} : f32' for name, word in sorted(constants.items())]
    tags = ['acc', 'gacc'][:families]
    carries = [f'%{tag}{j}' for tag in tags for j in range(components)]
    results = [f'%res_{tag}{j}' for tag in tags for j in range(components)]
    lines += ['      scf.for %row = %zero to %rows step %one {',
              '        %h_base = arith.muli %row, %h_pitch : index',
              '        %out_base = arith.muli %row, %columns : index',
              '        scf.for %col = %zero to %columns step %one {',
              '          %w_base = arith.muli %col, %w_pitch : index',
              '          %g_index = arith.addi %out_base, %col : index']
    if not warp:
        lines.append(f'          %gx = memref.load %g[%g_index] : {m["g"]}')
    lines += [f'          {", ".join(results)} = scf.for %step = %zero to %steps step %one iter_args('
              + ', '.join(f'{c} = %initial' for c in carries) + ') -> (' + ', '.join(['f32'] * len(carries)) + ') {',
              '            %offset = arith.muli %step, %step_pitch : index',
              '            %h_step = arith.addi %h_base, %offset : index',
              '            %w_step = arith.addi %w_base, %offset : index']
    if warp:
        lines.append(f'            %gx = memref.load %g[%g_index] : {m["g"]}')
    final = {tag: [] for tag in tags}
    for j in range(components):
        current = f'%acc{j}'
        for l in range(lanes):
            c = j * lanes + l
            lines += [f'            %hi{c} = arith.addi %h_step, %column{c} : index',
                      f'            %wi{c} = arith.addi %w_step, %column{c} : index',
                      f'            %hv{c} = memref.load %h[%hi{c}] : {m["h"]}',
                      f'            %wv{c} = memref.load %w[%wi{c}] : {m["w"]}',
                      f'            %sum{c} = math.fma %hv{c}, %wv{c}, {current} : f32']
            current = f'%sum{c}'
        final['acc'].append(current)
        if warp:
            lines += [f'            %first{j} = arith.cmpi eq, %column{j * lanes}, %zero : index',
                      f'            %gsel{j} = arith.select %first{j}, %gx, %initial : f32']
            final['gacc'].append(f'%gsel{j}')
    lines += ['            scf.yield ' + ', '.join(v for tag in tags for v in final[tag]) + ' : ' +
              ', '.join(['f32'] * len(carries)), '          }']
    roots = []
    for tag in tags:
        level, depth = [f'%res_{tag}{j}' for j in range(components)], 0
        while len(level) > 1:
            half = len(level) // 2
            nxt = []
            for j in range(half):
                lines.append(f'          %tree_{tag}{depth}_{j} = arith.addf {level[j]}, {level[j + half]} : f32')
                nxt.append(f'%tree_{tag}{depth}_{j}')
            level, depth = nxt, depth + 1
        roots.append(level[0])
    lines.append(f'          %x0 = arith.addf {roots[0]}, {roots[1] if warp else "%gx"} : f32')
    lines += ['          ' + line for line in tanh]
    lines += ['          %out_index = arith.addi %out_base, %col : index',
              f'          memref.store %r, %out[%out_index] : {m["out"]}', '        }', '      }']
    return (HEADER + '\n'.join(lines) + '\n' + FOOTER).encode()


def contract(shape):
    b, n, k, pitch = shape
    w = words(shape)
    readable = lambda argument, size: {'argument': argument, 'alignment': 4, 'readable': True, 'writable': False,
                                       'initialized': [{'start': ['view_offset', argument], 'length': ['constant', 4 * size]}]}
    return {'schema': 'kcert.source-contract/v1', 'scalars': [{'argument': 4, 'lower': 0, 'upper': b}],
            'buffers': [readable(0, w['h']), readable(1, w['w']), readable(2, w['g']),
                        {'argument': 3, 'alignment': 4, 'readable': False, 'writable': True, 'initialized': []}],
            'separations': [[0, 3], [1, 3], [2, 3]]}


def witness_of(shape):
    w = words(shape)
    return lower.witness([(4 * w['h'], False), (4 * w['w'], False), (4 * w['g'], False), (4 * w['out'], True)],
                         [shape[0]])


def kernel(info, plan):
    shape = tuple(info['shape'])
    b, n = shape[0], shape[1]
    if plan['kind'] == 'rnn_step_folds':
        text = source(shape, 'serial')
        steps = [('loop.map_output_folds', [lower.root_loop_site(text)],
                  [max(1, math.ceil(b * n / plan['block'])), plan['block']], [])]
    elif plan['kind'] == 'rnn_step_warp':
        text = source(shape, 'warp', plan['lanes'])
        steps = [('loop.warp_fold_tree', [], [32, plan['warps']], [])]
    else:
        raise ValueError(plan['kind'])
    return lower.Kernel(family='rnn_step', source=text, contract=contract(shape), witness=witness_of(shape), steps=steps,
                        arguments=[('buffer', *info['h']), ('buffer', *info['w']), ('buffer', *info['g']),
                                   ('buffer', *info['out']), ('integer', b)],
                        notes={'shape': list(shape)})


def lower_step(node, values):
    """The baseline kernel of one RNN_STEP_OP node: args [h [B, K], W_h^T [K, N] at row pitch P, gx [B, N]],
    output [B, N]; every view row-major except W_h^T (stride [1, P])."""
    h, w, g = (lower.tensor(values, a) for a in node['args'])
    out = values[node['outputs']['tensor']]
    lower.require_f32(RNN_STEP_OP, h, w, g, out)
    b, k = h['shape']
    n = w['shape'][1]
    pitch = w['stride'][1]
    if not lower.contiguous(h['shape'], h['stride']) or w['shape'] != [k, n] or w['stride'][0] != 1 or pitch < k or \
            g['shape'] != [b, n] or not lower.contiguous(g['shape'], g['stride']) or \
            out['shape'] != [b, n] or not lower.contiguous(out['shape'], out['stride']):
        raise lower.Unsupported(RNN_STEP_OP, 'operand layout')
    info = {'shape': [b, n, k, pitch], 'h': (h['storage'], h['storage_offset']), 'w': (w['storage'], w['storage_offset']),
            'g': (g['storage'], g['storage_offset']), 'out': (out['storage'], out['storage_offset'])}
    return kernel(info, baseline(info))


LOWERINGS = {RNN_STEP_OP: lower_step}


def info(kernel_):
    buffers = [a[1:] for a in kernel_.arguments if a[0] == 'buffer']
    shape = kernel_.notes['shape']
    return {'family': FAMILY, 'shape': shape, 'h': buffers[0], 'w': buffers[1], 'g': buffers[2], 'out': buffers[3],
            'out_elements': shape[0] * shape[1]}


def baseline(info_):
    return {'kind': 'rnn_step_folds', 'block': 128}


def kernels(info_, plan, tail, out):
    if tail:
        raise lower.Unsupported(RNN_STEP_OP, 'no fused tail')
    if info_.get('separate_h_prev') and info_['h'][0] == out[0]:
        b, _, k, _ = info_['shape']
        n_elem = b * k
        h_prev = 'rnn_step_h_prev'
        h_storage, h_offset = info_['h']
        copy_node = {
            'op': 'aten.clone.default',
            'args': [{'tensor': '__h_in'}],
            'kwargs': {},
            'outputs': {'tensor': '__h_prev'},
        }
        copy_values = {
            '__h_in': {'storage': h_storage, 'storage_offset': h_offset, 'shape': [n_elem], 'stride': [1], 'dtype': 'torch.float32'},
            '__h_prev': {'storage': h_prev, 'storage_offset': 0, 'shape': [n_elem], 'stride': [1], 'dtype': 'torch.float32'},
        }
        copy_k = lower.pointwise(copy_node, copy_values)
        step_k = kernel(dict(info_, h=(h_prev, 0), out=out), plan)
        return [copy_k, step_k], {h_prev: n_elem}
    return [kernel(dict(info_, out=out), plan)], {}


def numerics(plan):
    return 'ordered' if plan['kind'] == 'rnn_step_folds' else 'reordered'


def interleave_even_odd_kernel(even_st, odd_st, out_st, n_steps, step_elems, block=256):
    """Pack even timesteps [0, 2, ...] and odd timesteps [1, 3, ...] back into [n_steps * step_elems]."""
    import family_conv as fc
    n_even = (n_steps + 1) // 2
    n_odd = n_steps // 2
    even_words = n_even * step_elems
    odd_words = n_odd * step_elems
    total = n_steps * step_elems

    def lines(body):
        c_step = body.index(step_elems)
        c2 = body.index(2)
        c1 = body.index(1)
        out = [
            f'%t = arith.divui %i, {c_step} : index',
            f'%off = arith.remui %i, {c_step} : index',
            f'%half = arith.divui %t, {c2} : index',
            f'%odd = arith.remui %t, {c2} : index',
            f'%is_odd = arith.cmpi eq, %odd, {c1} : index',
            f'%base = arith.muli %half, {c_step} : index',
            f'%idx = arith.addi %base, %off : index',
        ]
        if odd_words < even_words:
            c0 = body.index(0)
            c_odd = body.index(odd_words)
            out += [
                f'%ok_odd = arith.cmpi ult, %idx, {c_odd} : index',
                f'%idx_odd = arith.select %ok_odd, %idx, {c0} : index',
                f'%ve = memref.load %even[%idx] : memref<{even_words}xf32>',
                f'%vo = memref.load %odd_buf[%idx_odd] : memref<{odd_words}xf32>',
            ]
        else:
            out += [
                f'%ve = memref.load %even[%idx] : memref<{even_words}xf32>',
                f'%vo = memref.load %odd_buf[%idx] : memref<{odd_words}xf32>',
            ]
        out += [
            '%v = arith.select %is_odd, %vo, %ve : f32',
            f'memref.store %v, %out[%i] : memref<{total}xf32>',
        ]
        return out

    body = fc.Body()
    text_lines = lines(body)
    root = body.root()
    buffers = [('even', even_words, 'in'), ('odd_buf', odd_words, 'in'), ('out', total, 'out')]
    params = ', '.join(f'%{b}: memref<{w}xf32>' for b, w, _ in buffers)
    src = (fc.HEADER + f'    gpu.func @rnn_interleave({params}, %count: index) kernel {{\n'
           + fc.indent(root, 6)
           + '      scf.for %i = %zero to %count step %one {\n'
           + fc.indent(text_lines, 8) + '      }\n' + fc.FOOTER)
    sizes = [(w, role) for _, w, role in buffers]
    site = len(root)
    steps = [('loop.parallelize', [site], [min(65535, math.ceil(total / block)), block], [])]
    if step_elems % 4 == 0 and total % 4 == 0:
        steps.append(('loop.vectorize', [site + 7], [4], []))
    return lower.Kernel(
        family='rnn_interleave',
        source=src.encode(),
        contract=fc.flat_contract(sizes, total),
        witness=fc.flat_witness(sizes),
        steps=steps,
        arguments=[('buffer', even_st, 0), ('buffer', odd_st, 0), ('buffer', out_st, 0), ('integer', total)],
        notes={'n_steps': n_steps, 'step_elems': step_elems},
    )


def moves(info_, plan, tf32):
    k = info_['shape'][2]
    result = []
    if plan['kind'] == 'rnn_step_folds':
        result += [{'kind': 'rnn_step_folds', 'block': b} for b in BLOCKS if b != plan['block']]
        result += [{'kind': 'rnn_step_warp', 'lanes': 1, 'warps': 4}]
    else:
        result += [dict(plan, warps=w) for w in WARPS if w != plan['warps']]
        result += [dict(plan, lanes=l) for l in LANES if l != plan['lanes'] and k % (32 * l) == 0]
        result += [{'kind': 'rnn_step_folds', 'block': 128}]
    return result
