"""Softmax family of the Level 3 sweep (extensions.py interface): `aten._softmax.default` and
`aten._safe_softmax.default` over the last, contiguous dimension of an FP32 tensor (R rows of length L).

FP32 semantics are the construction kernels' (outputs/l3-source-constructions/kernels/<id>/source.mlir). The
construction lowers each node to two sequence entries (PARTS = True):
- part 0, stats (one output per row, count R): max = fold from -inf of `x > acc or x != x ? x : acc` over the row
  ascending; total = fold from +0 of `acc + exp(x - max)` in the same order, exp the declared fp32-exp-approx/v1;
  stores max and total into the record storages softmax_<node>_maximum and softmax_<node>_total.
- part 1, apply (one output per element, count R*L): y = exp(x - max[row]) / total[row]; _safe_softmax then
  selects +0 where max[row] == -inf (`max <= -inf and -inf <= max`), the construction's comparison.
The sources below keep those operations and their order and change only the addressing: plain row*L + k and
row = i / L instead of the construction's modular addresses, which no mapping pass admits.

Plans:
  {'kind': 'softmax_stats', 'groups', 'block', 'unroll', 'narrow'[, 'lanes']}   one owner per row, both folds serial
      (loop.map_output_folds [groups, block]: one block per row, one active thread; with 'lanes' true
      loop.map_output_folds_lanes [rows / block, 1, block, 1]: block rows per block, one per thread); 'ordered'
      (bitwise the construction's chain).
  {'kind': 'softmax_split', 'split': S, 'block', 'unroll'}   'reordered' (gated at the 1e-4 tolerance): owners
      (row, s) fold the row's elements s, s+S, ... into partial maxima (the construction's max operation), a per-row
      ordered fold of the S partials gives max; the same chunks fold exp(x - max) into partial sums, a per-row
      ordered fold from +0 gives total. Four kernels with two ws: workspaces of R*S words (group scratch).
  {'kind': 'softmax_online', 'steps': T, 'lanes': P, 'unroll', 'threads'}   'reordered': Level 1's online-partials
      statistics (bench/kernelbench/l1/norm/softmax/online, `online-partials-approx/v1`) at the tree
      (R, L, T, P, rows2 = packets): stage 1 is that package's `partial` source unchanged (each row a row-major
      [T, L/T] block in packets of P adjacent columns; per packet a two-carry fold over the T steps: the ordered
      max, the rescale `(m' <= m) ? 1 : exp(m - m')`, then `s * f + t_0 + ... + t_{P-1}` with
      `t = (x <= -inf) ? +0 : exp(x - m')`; one exp per element), mapped with loop.map_output_folds_lanes
      (threads / packets rows of `packets` lanes per block); stage 2 is `combine_source`: per row the package's
      rowmax_a, rowmax_b, sum_a and sum_b at rows2 = packets (width2 = 1) in one owner, the same operations in the
      same order, storing max and total (sum_b's `+0 + t`, without the package's reciprocal: the apply stage keeps
      the construction's division). Two kernels with ws: workspaces pm, ps of R*packets words.
  {'kind': 'softmax_apply', 'grid', 'block', 'vector'[, 'reciprocal']}   one flat parallel loop (loop.parallelize,
      'vector': then loop.vectorize [4] on the mapped loop, the same operations per element); 'ordered'. With
      'reciprocal' true (a user-approved move; the division stays the baseline) the element is Level 1 #23's
      normalize, inverse = 1 / total[row] then y = exp(x - max) * inverse, 'reordered' (gated at 1e-4); the kernel
      notes name Level 1's bound (RECIPROCAL_BOUND). inverse is computed in the apply stage itself, not stored by the
      stats stage: the beam checks and times each group alone on the baseline's resident max and total and pairs
      any stats plan with any apply plan, so a reciprocal written by a stats plan could not be relied on, and the
      stats group's gated output is the total. The words are the same as from a once-per-row reciprocal (one
      deterministic division of the same operands).
  {'kind': 'softmax_row', 'lanes': G, 'steps': T, 'packet': P, 'warps', 'reciprocal'}   role 'whole' only (in the
      beam a *joined* group over the node's stats and apply stages: whole_info, whole_plan, engine.join),
      'reordered': one pass (loop.warp_row_softmax [G, warps] 'tree'). Each row is a row-major [T, G*P] block; packet j
      of every step belongs to component j. Per component a two-carry fold of Level 1's partial step; the maxima
      combined by the explicit tree node[j] = maxstep(node[j], node[j+h]), h = G/2..1; the terms
      u_j = s_j * exp(m_j - M); their sum by the explicit tree node[j] + node[j+h]; then per element
      exp(x - M) / S (or * inverse with 'reciprocal': inverse = 1 / S once per row, Level 1's normalize), with
      _safe_softmax's select. The native kernel keeps G adjacent lanes of a warp per row, exchanges both trees with
      oriented XOR shuffles, and never writes the maximum and total storages: only the joined group's own apply
      part reads them, so no later stage needs them.
      With 'order': 'single' (packet 1/2/4, loop.warp_row_softmax [G, warps] 'single'; the default): per component a
      one-carry maximum fold (Level 1's max_step from -inf), the maximum tree giving M, a second one-carry fold of
      exp(x - M) over the same words from +0, the sum tree giving S, then exp(x - M) * inverse (or / S); the native
      kernel loads each lane's words once, keeps e = exp(x - M) per word in registers and stores e * inverse, so the
      row costs one exp per element (torch's softmax_warp_forward order with a reciprocal).
  {'kind': 'softmax_whole', 'stats': plan, 'apply': plan}   role 'whole': the two-pass plans as one group, the
      ordered alternative of a joined group (its 'ordered' fallback under the model gate).
The stats stage's info['out'] is the total storage (R words); it also writes the maximum storage, which the beam's
group check restores through written_regions.
"""
from __future__ import annotations

import math
import os

import lower
from bench.kernelbench.l1.norm.softmax.online import workload as online_workload
from family_bn import FOOTER, HEADER, contract, indent, module  # noqa: F401  (shared MLIR scaffolding)

FAMILY = 'softmax'
KINDS = {'softmax_stats', 'softmax_split', 'softmax_online', 'softmax_apply', 'softmax_whole', 'softmax_row'}
TAIL_OPS: set = set()
OPS = ('aten._softmax.default', 'aten._safe_softmax.default')
PARTS = True
GRID_LIMIT = 65535
NEG_INF = '0xFF800000'
ZERO = '0x00000000'
ONE = '0x3F800000'
# Level 1 #23's numerical policy, whose normalize the reciprocal apply plan uses
RECIPROCAL_BOUND = ('bench/kernelbench/l1/norm/softmax/online/NumericalPolicy.v (softmax_online_bound), README '
                    '"Numerical policy" step 4: inverse rounds once, y adds one product')
EXP = lower.EXP


def softmax(node, values, part=0):
    op = node['op']
    args = list(node['args'])
    x = values[args[0]['tensor']]
    dim = args[1] if len(args) > 1 else node['kwargs'].get('dim', -1)
    if op == 'aten._softmax.default' and (args[2] if len(args) > 2 else False):
        raise lower.Unsupported(op, 'half_to_float')
    out = values[node['outputs']['tensor']]
    lower.require_f32(op, x, out)
    rank = len(x['shape'])
    if dim not in (-1, rank - 1):
        raise lower.Unsupported(op, f'dim {dim} of rank {rank}')
    for v in (x, out):
        if list(v['shape']) != list(x['shape']) or not lower.contiguous(v['shape'], v['stride']):
            raise lower.Unsupported(op, f"layout {v['shape']} {v['stride']}")
    if x['storage'] == out['storage']:
        raise lower.Unsupported(op, 'in place')
    length = x['shape'][-1]
    rows = math.prod(x['shape']) // length if length else 0
    if length < 1 or length >= 2 ** 31:
        raise lower.Unsupported(op, f'{rows} x {length} elements')
    # 2^31 elements or more (#31: 131072 x 16384): launches over chunks of rows (row_chunks), each below 2^31
    chunks = next((c for c in range(1, rows + 1) if rows % c == 0 and rows // c * length < 2 ** 31), None)
    if chunks is None:
        raise lower.Unsupported(op, f'{rows} x {length} elements')
    if part not in (0, 1):
        raise lower.Unsupported(op, f'construction stage {part} of a softmax (two expected)')
    role = os.environ.get('KCERT_SOFTMAX_ROLE') or ('stats', 'apply')[part]   # 'whole': check_stage.py
    if role not in ('stats', 'apply', 'whole'):
        raise ValueError(f'KCERT_SOFTMAX_ROLE={role}')
    index = node['index']
    buffers = {'x': (x['storage'], x['storage_offset']), 'out': (out['storage'], out['storage_offset']),
               'maximum': (f'softmax_{index}_maximum', 0), 'total': (f'softmax_{index}_total', 0)}
    notes = {'op': 'safe_softmax' if op == 'aten._safe_softmax.default' else 'softmax',
             'role': role, 'rows': rows, 'length': length}
    if chunks > 1:
        notes['chunks'] = chunks
    info_ = make_info(notes, buffers)
    kernels_, _ = kernels(info_, baseline(info_), [], info_['out'])
    kernel = kernels_[-1]
    kernel.notes = dict(notes)
    kernel.softmax_buffers = buffers
    return kernel


LOWERINGS = {op: softmax for op in OPS}


def make_info(notes, buffers):
    stats = notes['role'] == 'stats'
    result = {'family': FAMILY, **notes, 'x': buffers['x'], 'out': buffers['total'] if stats else buffers['out'],
              'out_elements': notes['rows'] if stats else notes['rows'] * notes['length'], 'buffers': dict(buffers)}
    if notes['role'] == 'whole':
        # the storages between the parts: written by the two-pass plans, left unwritten by softmax_row
        result['scratch'] = [buffers['maximum'][0], buffers['total'][0]]
    return result


def info(kernel):
    return make_info(dict(kernel.notes), kernel.softmax_buffers)


def whole_info(info):
    """The info of the whole node, from its stats stage's (engine.whole_info: a group joining both parts); its
    'out' is the apply part's output, the joined group's last stage's."""
    notes = {k: info[k] for k in ('op', 'rows', 'length', 'chunks') if k in info}
    return make_info(dict(notes, role='whole'), info['buffers'])


def whole_plan(info):
    """A joined group's first plan: the one-pass row plan when the row admits one, else none (no join)."""
    return row_default(info['length'])


def make_kernel(name, text, buffers, arguments, count, steps, notes):
    return lower.Kernel(family=FAMILY, source=text.encode(), contract=contract(buffers, count),
                        witness=lower.witness([(size, w) for size, _, w in buffers], [count]),
                        steps=steps, arguments=[('buffer', *a) for a in arguments] + [('integer', count)],
                        notes=dict(notes, kernel=name))


# ---------------------------------------------------------------- sources

def stats_source(rows, length):
    """Two output loops (row, one slot) around the construction's two folds; stores at row + slot."""
    total = rows * length
    x, v = f'memref<{total}xf32>', f'memref<{rows}xf32>'
    params = [f'%x: {x}', f'%maximum: {v}', f'%total: {v}']
    consts = [('zero', 0), ('one', 1), ('len', length), ('fneginf', NEG_INF), ('fzero', ZERO)]
    fold1 = ['%m_a = arith.addi %base, %k : index', f'%m_v = memref.load %x[%m_a] : {x}',
             '%m_gt = arith.cmpf ogt, %m_v, %acc : f32', '%m_nan = arith.cmpf uno, %m_v, %m_v : f32',
             '%m_take = arith.ori %m_gt, %m_nan : i1', '%m_next = arith.select %m_take, %m_v, %acc : f32',
             'scf.yield %m_next : f32']
    fold2 = ['%s_a = arith.addi %base, %k : index', f'%s_v = memref.load %x[%s_a] : {x}',
             '%s_d = arith.subf %s_v, %max : f32', '%s_e = ' + EXP.format(e='%s_d'),
             '%s_next = arith.addf %acc, %s_e : f32', 'scf.yield %s_next : f32']
    body = ['scf.for %row = %zero to %count step %one {', '  %base = arith.muli %row, %len : index',
            '  scf.for %slot = %zero to %one step %one {',
            '    %max = scf.for %k = %zero to %len step %one iter_args(%acc = %fneginf) -> (f32) {']
    body += indent(fold1, 6) + ['    }',
                                '    %sum = scf.for %k = %zero to %len step %one iter_args(%acc = %fzero) -> (f32) {']
    body += indent(fold2, 6) + ['    }', '    %slot_index = arith.addi %row, %slot : index',
                                f'    memref.store %max, %maximum[%slot_index] : {v}',
                                f'    memref.store %sum, %total[%slot_index] : {v}', '  }', '}']
    text, site = module('softmax_stats', params, consts, indent(body, 6))
    buffers = [(4 * total, True, False), (4 * rows, False, True), (4 * rows, False, True)]
    return text, site, buffers


def split_partials_source(rows, length, split, kind):
    """Owners o = row*S + s (S = split) fold the row's elements s, s+S, s+2S, ... (adjacent owners read adjacent
    words): kind 'max' -> the construction's max operation from -inf; kind 'sum' -> +0 + exp(x - max[row])."""
    total, chunk = rows * length, length // split
    x, v, w = f'memref<{total}xf32>', f'memref<{rows}xf32>', f'memref<{rows * split}xf32>'
    params = [f'%x: {x}'] + ([f'%maximum: {v}'] if kind == 'sum' else []) + [f'%partial: {w}']
    consts = [('zero', 0), ('one', 1), ('len', length), ('split', split), ('chunk', chunk),
              ('fneginf', NEG_INF), ('fzero', ZERO)]
    address = ['%p_m = arith.muli %k, %split : index', '%p_a = arith.addi %start, %p_m : index',
               f'%p_v = memref.load %x[%p_a] : {x}']
    if kind == 'max':
        fold = address + ['%p_gt = arith.cmpf ogt, %p_v, %acc : f32', '%p_nan = arith.cmpf uno, %p_v, %p_v : f32',
                          '%p_take = arith.ori %p_gt, %p_nan : i1',
                          '%p_next = arith.select %p_take, %p_v, %acc : f32', 'scf.yield %p_next : f32']
        head, init = [], '%fneginf'
    else:
        fold = address + ['%p_d = arith.subf %p_v, %max : f32', '%p_e = ' + EXP.format(e='%p_d'),
                          '%p_next = arith.addf %acc, %p_e : f32', 'scf.yield %p_next : f32']
        head, init = [f'    %max = memref.load %maximum[%row] : {v}'], '%fzero'
    body = ['scf.for %o = %zero to %count step %one {', '  %row = arith.divui %o, %split : index',
            '  %lane = arith.remui %o, %split : index', '  %base = arith.muli %row, %len : index',
            '  %start = arith.addi %base, %lane : index', '  scf.for %slot = %zero to %one step %one {']
    body += head + [f'    %r = scf.for %k = %zero to %chunk step %one iter_args(%acc = {init}) -> (f32) {{']
    body += indent(fold, 6) + ['    }', '    %slot_index = arith.addi %o, %slot : index',
                               f'    memref.store %r, %partial[%slot_index] : {w}', '  }', '}']
    text, site = module(f'softmax_partial_{kind}', params, consts, indent(body, 6))
    buffers = [(4 * total, True, False)] + ([(4 * rows, True, False)] if kind == 'sum' else []) + \
        [(4 * rows * split, False, True)]
    return text, site, buffers, len(head)


def split_reduce_source(rows, split, kind):
    """Per row: the S partials folded in order (max: the construction's max operation from -inf; sum: +0 + p)."""
    w, v = f'memref<{rows * split}xf32>', f'memref<{rows}xf32>'
    params = [f'%partial: {w}', f'%result: {v}']
    consts = [('zero', 0), ('one', 1), ('split', split), ('fneginf', NEG_INF), ('fzero', ZERO)]
    load = ['%q_a = arith.addi %base, %j : index', f'%q_v = memref.load %partial[%q_a] : {w}']
    if kind == 'max':
        fold = load + ['%q_gt = arith.cmpf ogt, %q_v, %acc : f32', '%q_nan = arith.cmpf uno, %q_v, %q_v : f32',
                       '%q_take = arith.ori %q_gt, %q_nan : i1', '%q_next = arith.select %q_take, %q_v, %acc : f32',
                       'scf.yield %q_next : f32']
        init = '%fneginf'
    else:
        fold = load + ['%q_next = arith.addf %acc, %q_v : f32', 'scf.yield %q_next : f32']
        init = '%fzero'
    body = ['scf.for %row = %zero to %count step %one {', '  %base = arith.muli %row, %split : index',
            '  scf.for %slot = %zero to %one step %one {',
            f'    %r = scf.for %j = %zero to %split step %one iter_args(%acc = {init}) -> (f32) {{']
    body += indent(fold, 6) + ['    }', '    %slot_index = arith.addi %row, %slot : index',
                               f'    memref.store %r, %result[%slot_index] : {v}', '  }', '}']
    text, site = module(f'softmax_reduce_{kind}', params, consts, indent(body, 6))
    return text, site, [(4 * rows * split, True, False), (4 * rows, False, True)]


def apply_source(rows, length, safe, reciprocal=False):
    """The construction's normalize y = exp(x - max) / total; with `reciprocal`, Level 1 #23's normalize
    (online-partials-approx/v1 stage 6 with sum_b's reciprocal): inverse = 1 / total, y = exp(x - max) * inverse."""
    total = rows * length
    x, v = f'memref<{total}xf32>', f'memref<{rows}xf32>'
    params = [f'%x: {x}', f'%maximum: {v}', f'%total: {v}', f'%y: {x}']
    consts = [('zero', 0), ('one', 1), ('len', length)] + ([('fneginf', NEG_INF), ('fzero', ZERO)] if safe else []) + \
        ([('fone', ONE)] if reciprocal else [])
    body = ['scf.for %i = %zero to %count step %one {', '  %row = arith.divui %i, %len : index',
            f'  %max = memref.load %maximum[%row] : {v}', f'  %sum = memref.load %total[%row] : {v}',
            f'  %xv = memref.load %x[%i] : {x}', '  %d = arith.subf %xv, %max : f32', '  %e = ' + EXP.format(e='%d')]
    body += ['  %inverse = arith.divf %fone, %sum : f32', '  %q = arith.mulf %e, %inverse : f32'] if reciprocal else \
        ['  %q = arith.divf %e, %sum : f32']
    result = '%q'
    if safe:
        body += ['  %lo = arith.cmpf ole, %max, %fneginf : f32', '  %hi = arith.cmpf ole, %fneginf, %max : f32',
                 '  %masked = arith.andi %lo, %hi : i1', '  %r = arith.select %masked, %fzero, %q : f32']
        result = '%r'
    body += [f'  memref.store {result}, %y[%i] : {x}', '}']
    text, site = module('softmax_apply', params, consts, indent(body, 6))
    buffers = [(4 * total, True, False), (4 * rows, True, False), (4 * rows, True, False), (4 * total, False, True)]
    return text, site, buffers


def combine_source(rows, packets):
    """Level 1's rowmax_a, rowmax_b, sum_a and sum_b (online/workload.py) at rows2 = packets, width2 = 1, fused into
    one owner per row (a column loop of one): q = ordered max of pm[row, j] from -inf over increasing j; M = the
    ordered max step of (-inf, q); t = +0 + ps[row, j] * exp(pm[row, j] - M) over increasing j; total = +0 + t.
    Stores M and total. The same operations in the same order as the four separate stages."""
    n = rows * packets
    fold_max = indent(online_workload.max_step('%next', '%acc', '%value', ''), 2)
    step_b = [line[2:] for line in online_workload.max_step('%shift', '%initial_max', '%folded_max', 'b')]
    text = HEADER + f"""    gpu.func @softmax_combine(%pm: memref<{n}xf32>, %ps: memref<{n}xf32>, %maximum: memref<{rows}xf32>, %total: memref<{rows}xf32>, %rows: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %fold_rows = arith.constant {packets} : index
      %row_pitch = arith.constant {packets} : index
      %initial_max = arith.constant {NEG_INF} : f32
      %initial_sum = arith.constant 0.0 : f32
      scf.for %row = %zero to %rows step %one {{
        %base = arith.muli %row, %row_pitch : index
        scf.for %column = %zero to %one step %one {{
          %folded_max = scf.for %fold = %zero to %fold_rows step %one iter_args(%acc = %initial_max) -> (f32) {{
            %index = arith.addi %base, %fold : index
            %value = memref.load %pm[%index] : memref<{n}xf32>
""" + '\n'.join(fold_max) + f"""
            scf.yield %next : f32
          }}
""" + '\n'.join(step_b) + f"""
          %folded = scf.for %fold = %zero to %fold_rows step %one iter_args(%acc = %initial_sum) -> (f32) {{
            %index = arith.addi %base, %fold : index
            %partial_max = memref.load %pm[%index] : memref<{n}xf32>
            %partial_sum = memref.load %ps[%index] : memref<{n}xf32>
            %difference = arith.subf %partial_max, %shift : f32
            %scale = math.exp %difference {online_workload.EXP} : f32
            %term = arith.mulf %partial_sum, %scale : f32
            %next = arith.addf %acc, %term : f32
            scf.yield %next : f32
          }}
          %sum = arith.addf %initial_sum, %folded : f32
          %out_index = arith.addi %row, %column : index
          memref.store %shift, %maximum[%out_index] : memref<{rows}xf32>
          memref.store %sum, %total[%out_index] : memref<{rows}xf32>
        }}
      }}
""" + FOOTER
    return text, [(4 * n, True, False), (4 * n, True, False), (4 * rows, False, True), (4 * rows, False, True)]


def _max_step(out, acc, value, tag, pad):
    return [f'{pad}%gt{tag} = arith.cmpf ogt, {value}, {acc} : f32', f'{pad}%un{tag} = arith.cmpf uno, {value}, {value} : f32',
            f'{pad}%or{tag} = arith.select %gt{tag}, {value}, {acc} : f32',
            f'{pad}{out} = arith.select %un{tag}, {value}, %or{tag} : f32']


def row_source(rows, width, lanes, steps_, packet, safe, reciprocal):
    """The loop.warp_row_softmax source (order 'tree'): for row, for column: the 2G-carry fold, the maximum tree, the
    terms, the sum tree, the row finish, and the column's element (the same text as
    test/compiler/warp_row_softmax_cases.source)."""
    total = rows * width
    m = f'memref<{total}xf32>'
    p6, p8, p10, p12 = ' ' * 6, ' ' * 8, ' ' * 10, ' ' * 12
    lines = [f'    gpu.func @softmax_row(%x: {m}, %y: {m}, %rows: index) kernel {{',
             f'{p6}%zero = arith.constant 0 : index', f'{p6}%one = arith.constant 1 : index',
             f'{p6}%columns = arith.constant {width} : index', f'{p6}%steps = arith.constant {steps_} : index',
             f'{p6}%step_pitch = arith.constant {lanes * packet} : index']
    lines += [f'{p6}%col{c} = arith.constant {c} : index' for c in range(lanes * packet)]
    lines += [f'{p6}%negative_infinity = arith.constant {NEG_INF} : f32', f'{p6}%positive_zero = arith.constant 0.0 : f32',
              f'{p6}%unit = arith.constant 1.0 : f32', f'{p6}scf.for %row = %zero to %rows step %one {{',
              f'{p8}%base = arith.muli %row, %columns : index', f'{p8}scf.for %column = %zero to %columns step %one {{']
    maxima, sums = [f'%m{j}' for j in range(lanes)], [f'%s{j}' for j in range(lanes)]
    carries = [f'%a{j}' for j in range(lanes)] + [f'%b{j}' for j in range(lanes)]
    seeds = ['%negative_infinity'] * lanes + ['%positive_zero'] * lanes
    lines.append(f'{p10}{", ".join(maxima + sums)} = scf.for %step = %zero to %steps step %one iter_args('
                 + ', '.join(f'{c} = {v}' for c, v in zip(carries, seeds)) + ') -> (' + ', '.join(['f32'] * (2 * lanes)) + ') {')
    lines += [f'{p12}%offset = arith.muli %step, %step_pitch : index', f'{p12}%step_base = arith.addi %base, %offset : index']
    for j in range(lanes):
        for l in range(packet):
            lines += [f'{p12}%i{j}_{l} = arith.addi %step_base, %col{j * packet + l} : index',
                      f'{p12}%v{j}_{l} = memref.load %x[%i{j}_{l}] : {m}']
        acc = f'%a{j}'
        for l in range(packet):
            out = f'%an{j}' if l == packet - 1 else f'%mx{j}_{l}'
            lines += _max_step(out, acc, f'%v{j}_{l}', f'{j}_{l}', p12)
            acc = out
        lines += [f'{p12}%same{j} = arith.cmpf ole, %an{j}, %a{j} : f32', f'{p12}%rescale_argument{j} = arith.subf %a{j}, %an{j} : f32',
                  f'{p12}%rescale_exp{j} = math.exp %rescale_argument{j} {online_workload.EXP} : f32',
                  f'{p12}%rescale{j} = arith.select %same{j}, %unit, %rescale_exp{j} : f32', f'{p12}%r{j} = arith.mulf %b{j}, %rescale{j} : f32']
        previous = f'%r{j}'
        for l in range(packet):
            out = f'%bn{j}' if l == packet - 1 else f'%acc{j}_{l}'
            lines += [f'{p12}%lowest{j}_{l} = arith.cmpf ole, %v{j}_{l}, %negative_infinity : f32',
                      f'{p12}%d{j}_{l} = arith.subf %v{j}_{l}, %an{j} : f32',
                      f'{p12}%e{j}_{l} = math.exp %d{j}_{l} {online_workload.EXP} : f32',
                      f'{p12}%t{j}_{l} = arith.select %lowest{j}_{l}, %positive_zero, %e{j}_{l} : f32',
                      f'{p12}{out} = arith.addf {previous}, %t{j}_{l} : f32']
            previous = out
    lines.append(f'{p12}scf.yield ' + ', '.join([f'%an{j}' for j in range(lanes)] + [f'%bn{j}' for j in range(lanes)])
                 + ' : ' + ', '.join(['f32'] * (2 * lanes)))
    lines.append(f'{p10}}}')
    level, depth = list(maxima), 0
    while len(level) > 1:
        half, nxt = len(level) // 2, []
        for j in range(half):
            lines += _max_step(f'%mt{depth}_{j}', level[j], level[j + half], f't{depth}_{j}', p10)
            nxt.append(f'%mt{depth}_{j}')
        level, depth = nxt, depth + 1
    root_max = level[0]
    for j in range(lanes):
        lines += [f'{p10}%td{j} = arith.subf %m{j}, {root_max} : f32', f'{p10}%te{j} = math.exp %td{j} {online_workload.EXP} : f32',
                  f'{p10}%u{j} = arith.mulf %s{j}, %te{j} : f32']
    level, depth = [f'%u{j}' for j in range(lanes)], 0
    while len(level) > 1:
        half, nxt = len(level) // 2, []
        for j in range(half):
            lines.append(f'{p10}%st{depth}_{j} = arith.addf {level[j]}, {level[j + half]} : f32')
            nxt.append(f'%st{depth}_{j}')
        level, depth = nxt, depth + 1
    root_sum = level[0]
    if reciprocal:
        lines.append(f'{p10}%inverse = arith.divf %unit, {root_sum} : f32')
    lines += [f'{p10}%index = arith.addi %base, %column : index', f'{p10}%xv = memref.load %x[%index] : {m}',
              f'{p10}%difference = arith.subf %xv, {root_max} : f32',
              f'{p10}%numerator = math.exp %difference {online_workload.EXP} : f32',
              f'{p10}%q = arith.mulf %numerator, %inverse : f32' if reciprocal else f'{p10}%q = arith.divf %numerator, {root_sum} : f32']
    value = '%q'
    if safe:
        lines += [f'{p10}%lo = arith.cmpf ole, {root_max}, %negative_infinity : f32',
                  f'{p10}%hi = arith.cmpf ole, %negative_infinity, {root_max} : f32',
                  f'{p10}%masked = arith.andi %lo, %hi : i1', f'{p10}%safe = arith.select %masked, %positive_zero, %q : f32']
        value = '%safe'
    lines += [f'{p10}memref.store {value}, %y[%index] : {m}', f'{p8}}}', f'{p6}}}']
    return HEADER + '\n'.join(lines) + '\n' + FOOTER


def _inject_subnormal_flush(text: str) -> str:
    """Flush FP32 subnormal softmax outputs (< 2^-126) to +0.0f inside the verified warp-row tail."""
    root_anchor = '    %unit = arith.constant 1.0 : f32\n'
    root_add = (
        '    %unit = arith.constant 1.0 : f32\n'
        '    %min_norm = arith.constant 0x00800000 : f32\n'
        '    %fzero = arith.constant 0.0 : f32\n'
    )
    import re
    m = re.search(r'(?m)^(        %q = arith\.mulf %numerator, %inverse : f32\n)(        memref\.store %q, %y\[%index\] : memref<\d+xf32>\n)', text)
    if root_anchor not in text or m is None:
        return text
    text = text.replace(root_anchor, root_add, 1)
    flush = (
        f'{m.group(1)}'
        '        %is_sub = arith.cmpf ogt, %min_norm, %q : f32\n'
        '        %qf = arith.select %is_sub, %fzero, %q : f32\n'
        + m.group(2).replace('memref.store %q,', 'memref.store %qf,')
    )
    return text.replace(m.group(0), flush, 1)


def single_row_source(rows, width, lanes, steps_, safe, reciprocal, packet=1, flush_subnormal=False):
    """The loop.warp_row_softmax source of order 'single': the text of
    test/compiler/warp_row_softmax_cases.single_source."""
    import warp_row_softmax_cases
    text = warp_row_softmax_cases.single_source(rows, width, lanes, steps_, packet, safe=safe, reciprocal=reciprocal).decode()
    return _inject_subnormal_flush(text) if flush_subnormal else text


def row_trees(length):
    """(lanes, steps, packet) of a row: lanes a power of two up to 32 dividing the row, packets of 4, 2 or 1 words,
    at most 64 elements per lane."""
    result = []
    for lanes in (32, 16, 8, 4, 2, 1):
        if length % lanes:
            continue
        per_lane = length // lanes
        if per_lane > 64:
            continue
        for packet in (4, 2, 1):
            if per_lane % packet == 0:
                result.append((lanes, per_lane // packet, packet))
    return result


def tree_row_default(length):
    """Order 'tree': the largest lane count up to 32 with at least 4 elements per lane (else the smallest admitted
    one); packets of 4 words when a lane holds at least 16 elements (else single words, which adjacent lanes read
    coalesced); eight warps per block; per-row reciprocal. Measured best on #43/#45 (G 32, 4 x 4), #46 (G 8, 6 x 1),
    #47 (G 8, 4 x 1)."""
    trees = row_trees(length)
    if not trees:
        return None
    lanes = [g for g, _, _ in trees]
    wanted = [g for g in lanes if length // g >= 4]
    g = max(wanted) if wanted else min(lanes)
    packet = 4 if length // g >= 16 and (length // g) % 4 == 0 else 1
    t = length // g // packet
    return {'kind': 'softmax_row', 'lanes': g, 'steps': t, 'packet': packet, 'warps': 8, 'reciprocal': True}


def single_packet_trees(length):
    """Checked retained-word plans: packet 1/2/4, at most 512 words per lane.

    The compiler rechecks packet chains, ownership, full coverage and this
    retained-word bound. Existing narrow defaults keep their measured plans.
    """
    if length <= 0:
        return []
    return [(g, length // (g * p), p) for g in (32, 16, 8, 4, 2, 1)
            if length % g == 0 and length // g <= 512
            for p in (1, 4, 2) if length % (g * p) == 0]


def single_trees(length):
    """Backward-compatible (lanes, steps) view of packet-1 single plans."""
    return [(g, t) for g, t, p in single_packet_trees(length) if p == 1]


def row_default(length):
    """Keep measured narrow defaults; admit wide rows through packet ownership.

    Wide defaults use the largest lane segment and packet 4 when divisible;
    they retain at most RESIDENT_WORDS words per lane (wider rows: no default,
    the two-pass plans stay first and the 512-word plan is a move). Numerical/performance promotion
    still uses the existing reordered-plan model gate.
    """
    tree = tree_row_default(length)
    if tree is not None:
        if (tree['lanes'], length // tree['lanes']) in single_trees(length) and length // tree['lanes'] <= RESIDENT_WORDS:
            return {'kind': 'softmax_row', 'order': 'single', 'lanes': tree['lanes'],
                    'steps': length // tree['lanes'], 'packet': 1, 'warps': 8, 'reciprocal': True}
        return tree
    return wide_row_plan(length, RESIDENT_WORDS)


# Words per lane up to which the wide single plan stays in registers: measured 2048 (64 words, 128 registers)
# and 4096 (128 words, 220 registers) at torch parity; 8192 (256 words) and 16384 (512) spill (944 / 4440 stack
# bytes) and run 1.6x / 7x slower than torch (warp-row-wide/HANDOFF.md). Wider plans are moves, not defaults.
RESIDENT_WORDS = 128


def wide_row_plan(length, words):
    """The wide single plan: the most lanes, packet 4 when it divides, at most `words` words per lane."""
    choices = [c for c in single_packet_trees(length) if length // c[0] <= words]
    if not choices:
        return None
    lanes = max(g for g, _, _ in choices)
    packet = 4 if length % (lanes * 4) == 0 else 2 if length % (lanes * 2) == 0 else 1
    return {'kind': 'softmax_row', 'order': 'single', 'lanes': lanes,
            'steps': length // (lanes * packet), 'packet': packet, 'warps': 8, 'reciprocal': True}


def row_kernels(info, plan, out):
    b, rows, length = info['buffers'], info['rows'], info['length']
    lanes, steps_, packet = plan['lanes'], plan['steps'], plan['packet']
    if lanes * steps_ * packet != length or lanes & (lanes - 1) or not 1 <= lanes <= 32:
        raise lower.Unsupported(OPS[0], f'row tree {lanes} x {steps_} x {packet} for width {length}')
    total = rows * length
    single = plan.get('order') == 'single'
    if single:
        if packet not in (1, 2, 4) or steps_ < 1 or steps_ * packet > 512:
            raise lower.Unsupported(OPS[0], 'single order needs packet 1/2/4 and at most 512 words per lane')
        text = single_row_source(rows, length, lanes, steps_, info['op'] == 'safe_softmax',
                                 plan.get('reciprocal', False), packet=packet,
                                 flush_subnormal=bool(plan.get('flush_subnormal', False)))
    else:
        text = row_source(rows, length, lanes, steps_, packet, info['op'] == 'safe_softmax', plan.get('reciprocal', False))
    buffers = [(4 * total, True, False), (4 * total, False, True)]
    steps = []
    if plan.get('unroll') and steps_ >= 2 and not single:
        # the fold: root constants (5 index, G*P lane offsets, 3 f32) precede the row loop; row body [base, column loop]
        steps.append(('loop.unroll_hint', [lanes * packet + 8, 1, 0], [min(plan['unroll'], steps_)], []))
    steps.append(('loop.warp_row_softmax', [], [lanes, plan.get('warps', 8)], ['single' if single else 'tree']))
    notes = {'rows': rows, 'length': length, 'tree': [lanes, steps_, packet], 'order': 'single' if single else 'tree'}
    return [make_kernel('row', text, buffers, [b['x'], out], rows, steps, notes)], {}


def online_kernels(info, plan):
    b, rows, length = info['buffers'], info['rows'], info['length']
    steps_, lanes = plan['steps'], plan['lanes']
    shape = (rows, length, steps_, lanes, 1)
    try:
        _, packets, _ = online_workload.dimensions(*shape)
    except ValueError as error:
        raise lower.Unsupported(OPS[0], f'online tree {shape}: {error}')
    if b['x'][1] % 4:
        raise lower.Unsupported(OPS[0], 'online partials need a 16-byte aligned input view')
    threads = plan.get('threads', 256)
    if packets > threads:
        raise lower.Unsupported(OPS[0], f'{packets} packets per row exceed {threads} threads')
    total = rows * length
    notes = {'rows': rows, 'length': length, 'tree': [steps_, lanes]}
    ws_m, ws_s = f'ws:softmax:{rows * packets}:pm', f'ws:softmax:{rows * packets}:ps'
    outer = 9 + lanes                     # partial_source: 9 + lanes constant lines before the row loop
    fold = [outer, 2, 1]
    steps = [('index.narrow_readonly', fold, [32], [])]
    if plan.get('unroll') and steps_ >= 2:
        steps.append(('loop.unroll_hint', fold, [min(plan['unroll'], steps_)], []))
    lane_rows = max(1, threads // packets)
    steps.append(('loop.map_output_folds_lanes', [outer], [min(GRID_LIMIT, math.ceil(rows / lane_rows)), 1,
                                                           lane_rows, packets], []))
    partial_buffers = [(4 * total, False), (4 * rows * packets, True), (4 * rows * packets, True)]
    partial = lower.Kernel(family=FAMILY, source=online_workload.partial_source(*shape),
                           contract=online_workload.contracts(*shape)[0],
                           witness=lower.witness(partial_buffers, [rows]), steps=steps,
                           arguments=[('buffer', *b['x']), ('buffer', ws_m, 0), ('buffer', ws_s, 0), ('integer', rows)],
                           notes=dict(notes, kernel='online_partial'))
    text, buffers = combine_source(rows, packets)
    # the max fold is narrowed (the sum fold refuses narrowing: its shift is not a load); 128 rows per block
    steps = [('index.narrow_readonly', [6, 1, 0], [32], [])]
    if packets >= 2:
        steps += [('loop.unroll_hint', [6, 1, 0], [min(16, packets)], []),
                  ('loop.unroll_hint', [6, 1, 5], [min(16, packets)], [])]
    steps.append(('loop.map_output_folds_lanes', [6], [min(GRID_LIMIT, math.ceil(rows / 128)), 1, 128, 1], []))
    combine = make_kernel('online_combine', text, buffers, [(ws_m, 0), (ws_s, 0), b['maximum'], b['total']], rows,
                          steps, dict(notes, packets=packets))
    return [partial, combine], {ws_m: rows * packets, ws_s: rows * packets}


def online_trees(length):
    """(steps, lanes) trees of a row: lanes a divisor of L up to 16, steps a divisor of L / lanes, at most 256
    packets per row and at most 128 elements per packet owner."""
    result = []
    for lanes in range(min(16, length), 0, -1):
        if length % lanes:
            continue
        rest = length // lanes
        for steps_ in range(1, rest + 1):
            if rest % steps_ == 0 and rest // steps_ <= 256 and lanes * steps_ <= 128:
                result.append((steps_, lanes))
    return result


def online_default(length):
    """The largest lane count, then the most steps with at most 64 elements per owner (or the fewest beyond)."""
    trees = online_trees(length)
    if not trees:
        return None
    lanes = trees[0][1]
    steps_ = [s for s, p in trees if p == lanes]
    within = [s for s in steps_ if s * lanes <= 64]
    return {'kind': 'softmax_online', 'steps': max(within) if within else min(steps_), 'lanes': lanes, 'unroll': 4,
            'threads': 256}


# ---------------------------------------------------------------- plans -> kernels

def row_chunks(info, plan, out):
    """The plan's kernels once per chunk of rows: each chunk is a softmax of rows / chunks rows whose buffers
    start at the chunk (x and out by its words, the per-row statistics by its rows); the same operations per row."""
    chunks = info['chunks']
    rows = info['rows'] // chunks
    length = info['length']
    result, workspaces = [], {}
    stats = info['role'] == 'stats'
    for c in range(chunks):
        shift = {'x': c * rows * length, 'out': c * rows * length, 'maximum': c * rows, 'total': c * rows}
        buffers = {k: (s, o + shift[k]) for k, (s, o) in info['buffers'].items()}
        sub = dict(info, rows=rows, buffers=buffers, x=buffers['x'], chunks=1,
                   out=buffers['total'] if stats else buffers['out'])
        sub.pop('chunks')
        part, ws = kernels(sub, plan, [], (out[0], out[1] + (c * rows if stats else c * rows * length)))
        result += part
        workspaces.update(ws)
    return result, workspaces


def kernels(info, plan, tail, out):
    if tail:
        raise lower.Unsupported(OPS[0], 'fused tails')
    if info.get('chunks', 1) > 1:
        return row_chunks(info, plan, out)
    b, rows, length = info['buffers'], info['rows'], info['length']
    notes = {'rows': rows, 'length': length}
    if plan['kind'] == 'softmax_stats':
        text, site, buffers = stats_source(rows, length)
        steps = []
        # folds at slot-body positions 0 (%max) and 1 (%sum); narrowing on the first only (as family_bn)
        for path in ([site, 1, 1], [site, 1, 0]):
            if plan['narrow'] and path[2] == 0:
                steps.append(('index.narrow_readonly', path, [32], []))
            if plan['unroll']:
                steps.append(('loop.unroll_hint', path, [plan['unroll']], []))
        if plan.get('lanes'):
            # block rows of one lane each per block (loop.map_output_folds_lanes [G, 1, block, 1]): every thread
            # owns a row, instead of one active thread per block
            steps.append(('loop.map_output_folds_lanes', [site], [min(GRID_LIMIT, math.ceil(rows / plan['block'])), 1,
                                                                  plan['block'], 1], []))
        else:
            steps.append(('loop.map_output_folds', [site], [plan['groups'], plan['block']], []))
        return [make_kernel('stats', text, buffers, [b['x'], b['maximum'], b['total']], rows, steps, notes)], {}
    if plan['kind'] == 'softmax_split':
        split, block = plan['split'], plan['block']
        if length % split:
            raise lower.Unsupported(OPS[0], f'{split} chunks do not divide {length}')
        ws_max, ws_sum = f'ws:softmax:{rows * split}:max', f'ws:softmax:{rows * split}:sum'
        owners = rows * split
        result = []
        for kind, ws, target in (('max', ws_max, b['maximum']), ('sum', ws_sum, b['total'])):
            text, site, buffers, position = split_partials_source(rows, length, split, kind)
            steps = ([('loop.unroll_hint', [site, 1, position], [plan['unroll']], [])] if plan.get('unroll') else []) + \
                [('loop.map_output_folds', [site], [min(GRID_LIMIT, math.ceil(owners / block)), block], [])]
            arguments = [b['x']] + ([b['maximum']] if kind == 'sum' else []) + [(ws, 0)]
            result.append(make_kernel(f'partial_{kind}', text, buffers, arguments, owners, steps, dict(notes, split=split)))
            text, site, buffers = split_reduce_source(rows, split, kind)
            steps = [('loop.map_output_folds', [site], [min(GRID_LIMIT, math.ceil(rows / 128)), 128], [])]
            result.append(make_kernel(f'reduce_{kind}', text, buffers, [(ws, 0), target], rows, steps,
                                      dict(notes, split=split)))
        return result, {ws_max: owners, ws_sum: owners}
    if plan['kind'] == 'softmax_online':
        return online_kernels(info, plan)
    if plan['kind'] == 'softmax_apply':
        reciprocal = plan.get('reciprocal', False)
        text, site, buffers = apply_source(rows, length, info['op'] == 'safe_softmax', reciprocal)
        steps = [('loop.parallelize', [site], [plan['grid'], plan['block']], [])]
        if plan['vector']:
            steps.append(('loop.vectorize', [site + 7], [4], []))   # the flat loop after parallelize's 7-line prefix
        if reciprocal:
            notes = dict(notes, normalize='reciprocal', bound=RECIPROCAL_BOUND)
        return [make_kernel('apply', text, buffers, [b['x'], b['maximum'], b['total'], out], rows * length, steps,
                            notes)], {}
    if plan['kind'] == 'softmax_row':
        if info['role'] != 'whole':
            raise lower.Unsupported(OPS[0], 'the one-pass row plan lowers the whole softmax (role whole)')
        return row_kernels(info, plan, out)
    if plan['kind'] == 'softmax_whole':
        first, workspaces = kernels(info, plan['stats'], [], out)
        second, more = kernels(info, plan['apply'], [], out)
        return first + second, {**workspaces, **more}
    raise ValueError(plan['kind'])


def split_choices(length):
    """Chunk counts S dividing the row with at least 4 elements per chunk, up to 64."""
    return [s for s in (2, 4, 7, 8, 16, 32, 64) if length % s == 0 and length // s >= 4]


def baseline(info):
    if info['role'] == 'whole':
        return {'kind': 'softmax_whole', 'stats': baseline(dict(info, role='stats')),
                'apply': baseline(dict(info, role='apply'))}
    if info['role'] == 'stats':
        return {'kind': 'softmax_stats', 'groups': min(GRID_LIMIT, math.ceil(info['rows'] / 128)), 'block': 128,
                'unroll': 0, 'narrow': False}
    total = info['rows'] * info['length']
    return {'kind': 'softmax_apply', 'block': 256, 'grid': min(GRID_LIMIT, math.ceil(total / 256)), 'vector': False}


def numerics(plan):
    if plan['kind'] == 'softmax_whole':
        return numerics(plan['stats'])
    if plan['kind'] == 'softmax_apply' and plan.get('reciprocal'):
        return 'reordered'
    return 'reordered' if plan['kind'] in ('softmax_split', 'softmax_online', 'softmax_row') else 'ordered'


def moves(info, plan, tf32):
    result = []
    if plan['kind'] == 'softmax_row':
        if plan.get('order') == 'single':
            for lanes, steps_, packet in single_packet_trees(info['length']):
                if (lanes, steps_, packet) != (plan['lanes'], plan['steps'], plan['packet']):
                    result.append(dict(plan, lanes=lanes, steps=steps_, packet=packet))
            tree = tree_row_default(info['length'])
            if tree:
                result.append(dict(tree, warps=plan.get('warps', 8), reciprocal=plan.get('reciprocal', False)))
        else:
            trees = row_trees(info['length'])
            for lanes, steps_, packet in trees:
                if (lanes, steps_, packet) != (plan['lanes'], plan['steps'], plan['packet']):
                    result.append(dict(plan, lanes=lanes, steps=steps_, packet=packet))
            if (plan['lanes'], info['length'] // plan['lanes']) in single_trees(info['length']):
                result.append(dict(plan, order='single', steps=info['length'] // plan['lanes'], packet=1))
        for warps in (4, 8, 16):
            if warps != plan.get('warps', 8):
                result.append(dict(plan, warps=warps))
        result.append(dict(plan, reciprocal=not plan.get('reciprocal', False)))
        result.append(baseline(info))          # the two-pass plans as one group ('ordered')
        return result
    if plan['kind'] == 'softmax_whole':
        row = row_default(info['length']) or wide_row_plan(info['length'], 512)
        return [dict(plan, stats=m) for m in moves(info, plan['stats'], tf32)] + \
            [dict(plan, apply=m) for m in moves(info, plan['apply'], tf32)] + ([row] if row else [])
    rows, length = info['rows'], info['length']
    online = online_default(length)
    if plan['kind'] == 'softmax_online':
        trees = online_trees(length)
        same = sorted(s for s, p in trees if p == plan['lanes'])
        here = same.index(plan['steps']) if plan['steps'] in same else None
        if here is not None:
            for neighbour in (here - 1, here + 1):
                if 0 <= neighbour < len(same):
                    result.append(dict(plan, steps=same[neighbour]))
        for lanes in sorted({p for _, p in trees}):
            if lanes != plan['lanes']:
                # keep the elements per owner when that tree exists, else the fewest steps beyond it
                options = sorted(s for s, p in trees if p == lanes)
                wanted = plan['steps'] * plan['lanes']
                fit = [s for s in options if s * lanes >= wanted] or options[-1:]
                result.append(dict(plan, lanes=lanes, steps=fit[0]))
        for threads in (128, 256):
            if threads != plan.get('threads', 256):
                result.append(dict(plan, threads=threads))
        for unroll in (0, 4, 8):
            if unroll != plan.get('unroll', 0):
                result.append(dict(plan, unroll=unroll))
        # drop trees with more packets per row than threads per block (online_kernels refuses them)
        result = [m for m in result if length // (m['steps'] * m['lanes']) <= m.get('threads', 256)]
        result.append({'kind': 'softmax_stats', 'groups': min(GRID_LIMIT, math.ceil(rows / 128)), 'block': 128,
                       'unroll': 0, 'narrow': False})
        return result
    if plan['kind'] in ('softmax_stats', 'softmax_split'):
        if plan['kind'] == 'softmax_stats':
            for block in (32, 64, 128, 256):
                if block != plan['block']:
                    result.append(dict(plan, block=block, groups=min(GRID_LIMIT, math.ceil(rows / block))))
            for unroll in (0, 4, 8):
                if unroll != plan['unroll']:
                    result.append(dict(plan, unroll=unroll))
            result.append(dict(plan, narrow=not plan['narrow']))
            result.append(dict(plan, lanes=not plan.get('lanes', False)))
        else:
            for block in (64, 128, 256):
                if block != plan['block']:
                    result.append(dict(plan, block=block))
            result.append({'kind': 'softmax_stats', 'groups': min(GRID_LIMIT, math.ceil(rows / 128)), 'block': 128,
                           'unroll': 0, 'narrow': False})
        current = plan.get('split', 1)
        for split in split_choices(length):
            if split != current:
                result.append({'kind': 'softmax_split', 'split': split, 'block': 128, 'unroll': 0})
        if online:
            result.append(online)
        return result
    total = rows * length

    def grid(block, vector):
        return min(GRID_LIMIT, math.ceil(total / (4 if vector else 1) / block))
    for block in (128, 256, 512, 1024):
        if block != plan['block']:
            result.append(dict(plan, block=block, grid=grid(block, plan['vector'])))
    for g in (216, 432, 864, 1728):
        if g < plan['grid']:
            result.append(dict(plan, grid=g))
    result.append(dict(plan, vector=not plan['vector'], grid=grid(plan['block'], not plan['vector'])))
    result.append(dict(plan, reciprocal=not plan.get('reciprocal', False)))
    return result
