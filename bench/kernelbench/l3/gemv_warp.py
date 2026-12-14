"""Small-M GEMV through the merged `loop.warp_fold_tree` pass (issue #1472, Gap 2; tuner only).

    out[r, c] = tail(bias[c] + sum_k x[r, k] * W[c, k])        r < M <= ROWS_MAX, c < N, W rows K-contiguous

One warp per output (r, c). The source is family_rnnstep's 'warp' form (#1368, `rnn_step_warp`), which the sealed
compiler already admits: inside a row loop over the caller-bound M rows and a column loop over N, a fold of K / W
steps (W = 32 * lanes) carries 32 components; component j folds from +0, in step order s, the positions
k = W * s + lanes * j + l (l < lanes) with math.fma; the 32 roots are joined by the explicit tree s[j] + s[j + h],
h = 16 .. 1. With a bias, a second family carries bias[c] through the fold (component 0 yields it, the others +0:
the bias exactly, except that -0 becomes +0), loaded in the fold's shared part; the epilogue adds the two roots and
applies the fused unary tail (lower.tail_lines: the construction kernels' ReLU, ReLU6/hardtanh, sigmoid or tanh
operations), all lane-uniform. Numerics 'reordered': the dot is the 32-lane fold plus the tree, not the
construction's single fold (the beam checks each group at the 1e-4 tolerance against the ordered baseline, as for
rnn_step_warp).

Used by family_conv ('conv_gemv_warp': a 1x1 convolution at 1x1 spatial size, x = [B, IC], W = [OC, IC], out =
[B, OC]) and plans.py ('gemm_warp': an addmm with a Linear weight, x [M, K] at row pitch a_pitch, W = [N, K]).
Both are moves only, never a baseline. K must be a multiple of 32 * lanes; other K keep their plans (a K tail is
not expressible in this form; issue #1472 design note).
"""
from __future__ import annotations

import os

import lower

ROWS_MAX = 8                  # M rows (the issue's M <= 8): #24's SE convolutions and the batch-2 classifier heads
                              # (#9, #24, #28); not the batch-10 heads or RNN steps (thousands of M = 10 stages)
WARPS = (1, 2, 4, 8, 16)      # warps per block (loop.warp_fold_tree [32, warps])
LANES = (1, 2, 4, 8)          # consecutive positions per component and step
START = {'lanes': 1, 'warps': 4}
HEADER = 'module attributes {gpu.container_module} {\n  gpu.module @device {\n'
FOOTER = '      gpu.return\n    }\n  }\n}\n'
# #1519 (on by default at the maintainer's decision, 2026-11-30; KCERT_GEMV_CLASSIFIER=0 turns it off): the same form
# at ROWS_MAX < M <= CLASSIFIER_ROWS_MAX, offered only on the stages classifier_stages() marks: an addmm with a Linear
# weight in a model without weight reuse (no recurrence: the RNNs' move lists are unchanged), whose weight no other
# node reads and fits CLASSIFIER_MAX_BYTES (every output row re-reads it, so it must stay cache-resident). It adds a
# move: the default cutoff (ROWS_MAX) of every other stage and every baseline plan are unchanged.
CLASSIFIER_ROWS_MAX = 16
CLASSIFIER = os.environ.get('KCERT_GEMV_CLASSIFIER', '1') != '0'
CLASSIFIER_MAX_BYTES = int(os.environ.get('KCERT_GEMV_CLASSIFIER_MAX_BYTES', str(16 << 20)))


def admissible(m, k, lanes=1, rows_max=ROWS_MAX):
    return 1 <= m <= rows_max and k >= 32 * lanes and k % (32 * lanes) == 0


def classifier_stages(nodes, values, infos):
    """#1519's source-derived guard: {stage: True} for the addmm stages with a Linear weight at ROWS_MAX < M <=
    CLASSIFIER_ROWS_MAX, K a multiple of 32 and a weight of at most CLASSIFIER_MAX_BYTES, in a model where no
    parameter storage is read by two graph nodes (a recurrent model reads its step weights once per step: #35-#42
    read them 512 times), so the stage is the one reader of its weight. `nodes`, `infos`: the executor's stages."""
    params = {v['storage'] for v in values.values() if (v.get('label') or '').startswith('parameter:')}
    readers = {}
    for node in nodes:
        read = {values[a['tensor']]['storage'] for a in node['args'] if isinstance(a, dict) and 'tensor' in a}
        for storage in read & params:
            readers.setdefault(storage, set()).add(node['index'])
    if any(len(r) > 1 for r in readers.values()):
        return {}
    result = {}
    for i, info in enumerate(infos):
        if info.get('family') != 'gemm' or not info.get('b_transposed') or info['b'][0] not in params:
            continue
        m, n, k = info['m'], info['n'], info['k']
        if ROWS_MAX < m <= CLASSIFIER_ROWS_MAX and admissible(m, k, rows_max=CLASSIFIER_ROWS_MAX) and \
                4 * n * k <= CLASSIFIER_MAX_BYTES:
            result[i] = True
    return result


def lanes_of(k):
    return [l for l in LANES if k % (32 * l) == 0]


def words(m, n, k, x_pitch):
    return {'x': (m - 1) * x_pitch + k, 'w': n * k, 'bias': n, 'out': m * n}


def source(m, n, k, x_pitch, lanes, bias, tail, name='gemv_warp', rows_max=ROWS_MAX):
    """The warp-form GEMV source (see the module docstring); `tail` is a list of unary tail names."""
    width = 32 * lanes
    if not admissible(m, k, lanes, rows_max):
        raise lower.Unsupported(name, f'M = {m}, K = {k}: not M <= {rows_max} and K a multiple of {width}')
    w = words(m, n, k, x_pitch)
    ty = {key: f'memref<{size}xf32>' for key, size in w.items()}
    params = [f'%x: {ty["x"]}', f'%w: {ty["w"]}'] + ([f'%bias: {ty["bias"]}'] if bias else []) + \
        [f'%out: {ty["out"]}', '%rows: index']
    tail_body, constants, result = lower.tail_lines(list(tail), '%x0', owner=name)
    lines = [f'    gpu.func @{name}({", ".join(params)}) kernel {{',
             '      %zero = arith.constant 0 : index', '      %one = arith.constant 1 : index',
             f'      %columns = arith.constant {n} : index', f'      %steps = arith.constant {k // width} : index',
             f'      %step_pitch = arith.constant {width} : index', f'      %x_pitch = arith.constant {x_pitch} : index',
             f'      %w_pitch = arith.constant {k} : index']
    lines += [f'      %column{c} = arith.constant {c} : index' for c in range(width)]
    lines += ['      %initial = arith.constant 0.0 : f32']
    lines += [f'      %{cname} = arith.constant 0x{word:08X} : f32' for cname, word in constants]
    tags = ['acc', 'bacc'] if bias else ['acc']
    carries = [f'%{tag}{j}' for tag in tags for j in range(32)]
    results = [f'%res_{tag}{j}' for tag in tags for j in range(32)]
    lines += ['      scf.for %row = %zero to %rows step %one {',
              '        %x_base = arith.muli %row, %x_pitch : index',
              '        %out_base = arith.muli %row, %columns : index',
              '        scf.for %col = %zero to %columns step %one {',
              '          %w_base = arith.muli %col, %w_pitch : index',
              f'          {", ".join(results)} = scf.for %step = %zero to %steps step %one iter_args('
              + ', '.join(f'{c} = %initial' for c in carries) + ') -> (' + ', '.join(['f32'] * len(carries)) + ') {',
              '            %offset = arith.muli %step, %step_pitch : index',
              '            %x_step = arith.addi %x_base, %offset : index',
              '            %w_step = arith.addi %w_base, %offset : index']
    if bias:
        lines.append(f'            %bv = memref.load %bias[%col] : {ty["bias"]}')
    final = {tag: [] for tag in tags}
    for j in range(32):
        current = f'%acc{j}'
        for l in range(lanes):
            c = j * lanes + l
            lines += [f'            %xi{c} = arith.addi %x_step, %column{c} : index',
                      f'            %wi{c} = arith.addi %w_step, %column{c} : index',
                      f'            %xv{c} = memref.load %x[%xi{c}] : {ty["x"]}',
                      f'            %wv{c} = memref.load %w[%wi{c}] : {ty["w"]}',
                      f'            %sum{c} = math.fma %xv{c}, %wv{c}, {current} : f32']
            current = f'%sum{c}'
        final['acc'].append(current)
        if bias:
            lines += [f'            %first{j} = arith.cmpi eq, %column{j * lanes}, %zero : index',
                      f'            %bsel{j} = arith.select %first{j}, %bv, %initial : f32']
            final['bacc'].append(f'%bsel{j}')
    lines += ['            scf.yield ' + ', '.join(v for tag in tags for v in final[tag]) + ' : ' +
              ', '.join(['f32'] * len(carries)), '          }']
    roots = []
    for tag in tags:
        level, depth = [f'%res_{tag}{j}' for j in range(32)], 0
        while len(level) > 1:
            half = len(level) // 2
            nxt = []
            for j in range(half):
                lines.append(f'          %tree_{tag}{depth}_{j} = arith.addf {level[j]}, {level[j + half]} : f32')
                nxt.append(f'%tree_{tag}{depth}_{j}')
            level, depth = nxt, depth + 1
        roots.append(level[0])
    if bias:
        lines.append(f'          %x0 = arith.addf {roots[0]}, {roots[1]} : f32')
        value = '%x0'
    else:
        value = roots[0]
    if tail:
        lines += ['          ' + line.replace('%x0', value) for line in tail_body]
        value = result
    lines += ['          %out_index = arith.addi %out_base, %col : index',
              f'          memref.store {value}, %out[%out_index] : {ty["out"]}', '        }', '      }']
    return (HEADER + '\n'.join(lines) + '\n' + FOOTER).encode()


def contract(m, n, k, x_pitch, bias):
    w = words(m, n, k, x_pitch)
    readable = lambda argument, size: {'argument': argument, 'alignment': 4, 'readable': True, 'writable': False,
                                       'initialized': [{'start': ['view_offset', argument],
                                                        'length': ['constant', 4 * size]}]}
    buffers = [readable(0, w['x']), readable(1, w['w'])] + ([readable(2, w['bias'])] if bias else [])
    out = len(buffers)
    buffers.append({'argument': out, 'alignment': 4, 'readable': False, 'writable': True, 'initialized': []})
    return {'schema': 'kcert.source-contract/v1', 'scalars': [{'argument': out + 1, 'lower': 0, 'upper': m}],
            'buffers': buffers, 'separations': [[i, out] for i in range(out)]}


def kernel(family, m, n, k, x_pitch, x, weight, bias, out, plan, tail, notes):
    """The lower.Kernel of one GEMV group; `bias` is (storage, offset) or None."""
    if plan.get('lanes', 1) not in LANES or plan.get('warps') not in WARPS:
        raise lower.Unsupported(family, f'warp plan {plan}')
    rows_max = CLASSIFIER_ROWS_MAX if plan.get('classifier') else ROWS_MAX
    text = source(m, n, k, x_pitch, plan['lanes'], bias is not None, tail, name=family, rows_max=rows_max)
    w = words(m, n, k, x_pitch)
    sizes = [(4 * w['x'], False), (4 * w['w'], False)] + ([(4 * w['bias'], False)] if bias is not None else []) + \
        [(4 * w['out'], True)]
    arguments = [('buffer', *x), ('buffer', *weight)] + ([('buffer', *bias)] if bias is not None else []) + \
        [('buffer', *out), ('integer', m)]
    return lower.Kernel(family=family, source=text, contract=contract(m, n, k, x_pitch, bias is not None),
                        witness=lower.witness(sizes, [m]), steps=[('loop.warp_fold_tree', [], [32, plan['warps']], [])],
                        arguments=arguments, notes={**notes, 'gemv': [m, n, k], 'tail': list(tail)})


def moves(plan, k):
    """One move from a warp plan: another warp count, or another lane count that divides K."""
    result = [dict(plan, warps=w) for w in WARPS if w != plan['warps']]
    result += [dict(plan, lanes=l) for l in lanes_of(k) if l != plan['lanes']]
    return result
