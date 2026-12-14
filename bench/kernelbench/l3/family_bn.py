"""Batch-normalization family of the Level 3 sweep (extensions.py interface): `aten.native_batch_norm.default`.

Every surveyed model (#8, #9, #13, #14, #19, #21, #25, and the other Level 3 users) runs batch norm in training
mode on a contiguous NCHW FP32 tensor (a 2D [N, C] input is taken as H = W = 1):

  out = ((x - mean) * invstd) * weight + bias,  mean and biased variance over the N*H*W elements of each channel,
  invstd = 1 / sqrt(var + eps), save_mean = mean, save_invstd = invstd,
  running_mean <- running_mean * (1 - momentum) + mean * momentum                       (in place)
  running_var  <- running_var * (1 - momentum) + ((var * D) / (D - 1)) * momentum         (in place, D = N*H*W)

No stage of any surveyed model reads save_mean or save_invstd; they are written anyway (the apply stage reads them).

FP32 semantics are the construction kernels' (outputs/l3-source-constructions/kernels/<id>/source.mlir):

- stats (one output per channel; the serial order is kept only for small channels, see below):
  sum = +0 + x over k = n*H*W + h*W + w ascending; mean = sum / D;
  sq = +0 + (x - mean)*(x - mean) in the same order; var = sq / D; invstd = 1 / sqrt(var + eps);
  unbiased = (var * D) / (D - 1); running_mean = rm*(1-m) + mean*m; running_var = rv*(1-m) + unbiased*m,
  every constant the FP32 word the construction uses.
- apply (one output per element): ((x - mean[c]) * invstd[c]) * weight[c] + bias[c].

Two sequence entries per node. The construction record lowers each batch-norm node to two stages (the stats kernel
with count C, then the normalize kernel with count N*C*H*W); the lowering receives `part` (PARTS = True): part 0 is
the *stats* stage, part 1 the *apply* stage. KCERT_BN_ROLE=whole makes every lowering the whole operation (stats then
apply, all outputs): that is how check_stage.py tests the composition on one stage. WRITES declares the running
statistics as written operands, which the captured graphs omit.

Stages and plans (every stats plan carries 'base' = [split, moments, chunking] of its stage's baseline):

- stats stage (`info['out']` = save_invstd, C words; it also writes save_mean and, through the update kernel, the
  running statistics; the beam's group check compares save_invstd only):
    {'kind': 'bn_stats', 'split': 0, 'groups', 'block', 'unroll', 'narrow'}   the construction's serial folds,
        one owner per channel (loop.map_output_folds). The baseline only for channels of at most SERIAL_LIMIT
        values: over 501,760 values (#8) its serial FP32 sums miss ATen by 1.5x the tolerance on random data.
    {'kind': 'bn_stats', 'split': S, 'moments': 'two_pass' | 'shifted', 'chunking': 'contiguous' | 'strided',
     'map': 'tiled' | 'folds', 'block', 'unroll', 'reduce_unroll'}   (baseline: two_pass, contiguous, S ~ 256)
        two_pass: partial sums of x over S equal chunks of each channel into a workspace (contiguous chunk s =
        elements [s*L, (s+1)*L) in construction order, L = D/S; strided chunk s = elements s, s+S, s+2S, ...,
        so adjacent owners read adjacent words), then an ordered fold of the S partials -> mean (save_mean);
        partial sums of (x - mean)^2 over the same chunks, then an ordered fold -> var, invstd.
        shifted: one pass with the shift k_c = x[0, c, 0, 0] (the Level 1 BatchNorm study): partials of d = x - k_c
        and d*d in two carries, then m1 = t1/D, var = max(t2/D - m1*m1, +0), mean = k_c + m1.
        For channels of at most SERIAL_LIMIT values the search also offers small shifted splits with the fused
        update (small_split_choices: S in 4..64, chunks of at least 8 values; #1034); the baseline stays serial.
    Every stats plan ends with the update kernel (loop.parallelize over C): running_mean and running_var updated
    in place from save_mean and the biased variance (a workspace) with the construction's operations. With
    'fused_update': True there is no update kernel: the last stats kernel (the serial stats, reduce_var or
    reduce_shifted) updates running_mean[c] and running_var[c] in its owner's epilogue after the folds, with the
    same operations on the same words (#1035: loop.map_output_folds and its tiled form admit one load and one
    later store at the owner's index). One launch fewer per batch norm; the numerics stay those of the plan.
    numerics: 'ordered' when split, moments and chunking equal 'base', else 'reordered'.
- apply stage (`info['out']` = out): {'kind': 'bn_apply', 'grid', 'block', 'vector'} one flat parallel loop
  (loop.parallelize, optionally loop.vectorize [4]); fuses relu and ReLU6 (hardtanh with its bounds) tails
  (lower.unary_body's operations, lower.tail_lines) and the
  residual add_ (a binary tail reading the apply's output as either operand; the other operand is loaded at %i from
  its own buffer, or from the output when the add is in place on it); 'ordered'.
- whole (testing): {'kind': 'bn_whole', 'stats': <stats plan>, 'apply': <apply plan>}.
"""
from __future__ import annotations

import copy
import math
import os
import struct

import lower

FAMILY = 'bn'
KINDS = {'bn_stats', 'bn_apply', 'bn_whole'}
BINARY_TAILS = {'addf'}      # the residual add_ (engine.tail_of: (op, other operand, position))
UNARY_TAILS = {'relu', 'hardtanh'}   # hardtanh (ReLU6) carries its bounds in its tail name (lower.tail_name)
TAIL_OPS = UNARY_TAILS | BINARY_TAILS
OP = 'aten.native_batch_norm.default'

GRID_LIMIT = 65535
FOLD_BLOCKS = (32, 64, 128, 256)
APPLY_BLOCKS = (128, 256, 512, 1024)
UNROLLS = (0, 4, 8, 16)
SPLIT_TARGETS = (64, 128, 256, 512, 1024, 2048, 4096)
MIN_CHUNK = 32

HEADER = 'module attributes {gpu.container_module} {\n  gpu.module @device {\n'
FOOTER = '      gpu.return\n    }\n  }\n}\n'


def word(value):
    return '0x%08X' % struct.unpack('<I', struct.pack('<f', value))[0]


# ---------------------------------------------------------------- lowering of graph nodes

PARTS = True                              # lowered once per construction stage: part 0 statistics, 1 normalization
WRITES = {OP: [3, 4]}                     # running_mean, running_var (the captured graphs list none)


def role_of(part):
    forced = os.environ.get('KCERT_BN_ROLE')
    if forced:
        if forced not in ('whole', 'stats', 'apply'):
            raise ValueError(f'KCERT_BN_ROLE={forced}')
        return forced
    if part not in (0, 1):
        raise lower.Unsupported(OP, f'construction stage {part} of a batch norm (two expected)')
    return ('stats', 'apply')[part]


def batch_norm(node, values, part=0):
    args = list(node['args']) + [None] * (8 - len(node['args']))
    kw = node['kwargs']
    x, weight, bias, running_mean, running_var = (
        values[a['tensor']] if isinstance(a, dict) and 'tensor' in a else None for a in args[:5])
    training = kw.get('training', args[5])
    momentum = kw.get('momentum', args[6])
    eps = kw.get('eps', args[7])
    names = [o['tensor'] for o in node['outputs']]
    out, save_mean, save_invstd = (values[n] for n in names)
    if not training:
        raise lower.Unsupported(OP, 'eval mode not written yet (no surveyed model uses it)')
    if weight is None or bias is None or running_mean is None or running_var is None:
        raise lower.Unsupported(OP, 'missing affine parameters or running statistics')
    lower.require_f32(OP, x, weight, bias, running_mean, running_var, out, save_mean, save_invstd)
    if len(x['shape']) == 4:
        n, c, h, w = x['shape']
    elif len(x['shape']) == 2:
        (n, c), h, w = x['shape'], 1, 1
    else:
        raise lower.Unsupported(OP, f"rank {len(x['shape'])}")
    for v in (x, out):
        if list(v['shape']) != list(x['shape']) or not lower.contiguous(v['shape'], v['stride']):
            raise lower.Unsupported(OP, f"layout {v['shape']} {v['stride']}")
    for v in (weight, bias, running_mean, running_var, save_mean, save_invstd):
        if v['shape'] != [c] or not lower.contiguous(v['shape'], v['stride']):
            raise lower.Unsupported(OP, f"per-channel layout {v['shape']} {v['stride']}")
    if n * h * w < 2:
        raise lower.Unsupported(OP, 'fewer than two values per channel')
    storages = [v['storage'] for v in (x, weight, bias, running_mean, running_var, out, save_mean, save_invstd)]
    if len(set(storages)) != len(storages):
        raise lower.Unsupported(OP, 'aliased operands (in-place batch norm) not written yet')
    if n * c * h * w >= 2 ** 31:
        raise lower.Unsupported(OP, 'more than 2^31 elements')
    role = role_of(part)
    notes = {'op': 'batch_norm', 'role': role, 'n': n, 'c': c, 'h': h, 'w': w,
             'momentum': float(momentum), 'eps': float(eps)}
    buffers = {k: (v['storage'], v['storage_offset']) for k, v in
               (('x', x), ('weight', weight), ('bias', bias), ('running_mean', running_mean),
                ('running_var', running_var), ('out', out), ('save_mean', save_mean), ('save_invstd', save_invstd))}
    info_ = make_info(notes, buffers, names)
    kernels_, _ = kernels(info_, baseline(info_), [], info_['out'])
    kernel = kernels_[-1]
    kernel.notes = dict(notes)
    kernel.values = names
    kernel.bn_buffers = buffers
    return kernel


LOWERINGS = {OP: batch_norm}


def make_info(notes, buffers, names):
    role = notes['role']
    out = buffers['save_invstd'] if role == 'stats' else buffers['out']
    elements = notes['c'] if role == 'stats' else notes['n'] * notes['c'] * notes['h'] * notes['w']
    # a dict (membership test; not a list, so beam.signature ties identical layers whose value names differ)
    unwritten = {n: True for n in {'stats': names[:1], 'apply': names[1:], 'whole': []}[role]}
    return {'family': FAMILY, **notes, 'x': buffers['x'], 'out': out, 'out_elements': elements,
            'buffers': dict(buffers), 'unwritten': unwritten}


def info(kernel):
    notes = {k: v for k, v in kernel.notes.items() if k != 'recipe'}
    return make_info(notes, kernel.bn_buffers, kernel.values)


# ---------------------------------------------------------------- contracts

def contract(buffers, upper):
    """buffers: [(bytes, readable, writable)]; one index scalar after them, in [0, upper]."""
    return {'schema': 'kcert.source-contract/v1',
            'buffers': [{'argument': i, 'alignment': 4, 'readable': r, 'writable': w,
                         'initialized': [{'start': ['view_offset', i], 'length': ['constant', size]}] if r else []}
                        for i, (size, r, w) in enumerate(buffers)],
            'scalars': [{'argument': len(buffers), 'lower': 0, 'upper': upper}],
            'separations': [[i, j] for i in range(len(buffers)) for j in range(i + 1, len(buffers))
                            if buffers[i][2] or buffers[j][2]]}


def make_kernel(name, text, buffers, arguments, count, upper, steps, notes):
    return lower.Kernel(family=FAMILY, source=text.encode(), contract=contract(buffers, upper),
                        witness=lower.witness([(size, w) for size, _, w in buffers], [count]),
                        steps=steps, arguments=[('buffer', *a) for a in arguments] + [('integer', count)],
                        notes=dict(notes, kernel=name))


def dims(info):
    n, c, h, w = info['n'], info['c'], info['h'], info['w']
    return n, c, h * w, n * h * w, n * c * h * w


def constants(info):
    _, _, _, d, _ = dims(info)
    m = info['momentum']
    return [('fzero', '0x00000000'), ('fone', word(1.0)), ('fcount', word(float(d))), ('fdegrees', word(float(d - 1))),
            ('feps', word(info['eps'])), ('fkeep', word(1.0 - m)), ('fmomentum', word(m))]


def finish_lines(mean, var, store_mean=True, update=False):
    """invstd and the stores of the saves and of the biased variance at %slot_index (the construction's stats
    kernel lines after the folds); with `update`, then the in-place running-stat update (update_lines)."""
    lines = ['%shifted = arith.addf ' + var + ', %feps : f32', '%root = math.sqrt %shifted : f32',
             '%invstd = arith.divf %fone, %root : f32', '%slot_index = arith.addi %channel, %slot : index']
    if store_mean:
        lines.append(f'memref.store {mean}, %save_mean[%slot_index] : memref<{{c}}xf32>')
    lines += ['memref.store %invstd, %save_invstd[%slot_index] : memref<{c}xf32>',
              f'memref.store {var}, %variance[%slot_index] : memref<{{c}}xf32>']
    return lines + (update_lines(mean, var, '%slot_index', '{c}') if update else [])


def update_lines(mean, var, index, c):
    """running_mean = rm*(1-m) + mean*m; running_var = rv*(1-m) + ((var*D)/(D-1))*m at `index` (the construction's
    operations): each running statistic loaded once, then stored once, at the same index."""
    v = f'memref<{c}xf32>'
    return ['%total_var = arith.mulf ' + var + ', %fcount : f32', '%unbiased = arith.divf %total_var, %fdegrees : f32',
            f'%old_mean = memref.load %running_mean[{index}] : {v}', '%kept_mean = arith.mulf %old_mean, %fkeep : f32',
            f'%moved_mean = arith.mulf {mean}, %fmomentum : f32', '%new_mean = arith.addf %kept_mean, %moved_mean : f32',
            f'memref.store %new_mean, %running_mean[{index}] : {v}',
            f'%old_var = memref.load %running_var[{index}] : {v}', '%kept_var = arith.mulf %old_var, %fkeep : f32',
            '%moved_var = arith.mulf %unbiased, %fmomentum : f32', '%new_var = arith.addf %kept_var, %moved_var : f32',
            f'memref.store %new_var, %running_var[{index}] : {v}']


RUNNING = ('%running_mean', '%running_var')


def with_running(params, buffers, c, update):
    """The running statistics as the last two (read-write) parameters of a stats kernel that updates them."""
    if not update:
        return params, buffers
    return params + [f'{r}: memref<{c}xf32>' for r in RUNNING], buffers + [(4 * c, True, True)] * 2


def update_source(info):
    """running_mean = rm*(1-m) + mean*m; running_var = rv*(1-m) + ((var*D)/(D-1))*m, in place, one flat loop
    over the channels (the construction's operations, mean from save_mean, var from the variance workspace)."""
    c = info['c']
    v = f'memref<{c}xf32>'
    params = [f'%running_mean: {v}', f'%running_var: {v}', f'%save_mean: {v}', f'%variance: {v}']
    body = ['scf.for %i = %zero to %count step %one {', f'  %var = memref.load %variance[%i] : {v}',
            f'  %mean = memref.load %save_mean[%i] : {v}'] + indent(update_lines('%mean', '%var', '%i', c), 2) + ['}']
    text, site = module('bn_update', params, [('zero', 0), ('one', 1)] + constants(info), indent(body, 6))
    buffers = [(4 * c, True, True), (4 * c, True, True), (4 * c, True, False), (4 * c, True, False)]
    return text, site, buffers


def module(name, params, consts, body):
    lines = [f'      %{k} = arith.constant {v} : index' for k, v in consts if isinstance(v, int)]
    lines += [f'      %{k} = arith.constant {v} : f32' for k, v in consts if isinstance(v, str)]
    site = len(lines)
    text = HEADER + f'    gpu.func @{name}({", ".join(params)}, %count: index) kernel {{\n' + '\n'.join(lines) + '\n' + \
        '\n'.join(body) + '\n' + FOOTER
    return text, site


def indent(lines, spaces):
    return [' ' * spaces + line for line in lines]


def element_address(prefix, chunk=None, strided=False, nhwc=False):
    """Lines computing %{prefix}a, the address of element e of channel %channel in construction order
    (n = e / HW, r = e % HW, address = n*CHW + channel*HW + r; or in NHWC: e*C + channel): e = %k; or e = chunk base + %k
    (contiguous chunks); or e = %k * S + %s (strided chunks: lane s of every group of S consecutive elements, so
    adjacent owners read adjacent words)."""
    k = '%k'
    lines = []
    if strided:
        lines += [f'%{prefix}m = arith.muli %k, %chunks : index', f'%{prefix}k = arith.addi %{prefix}m, %s : index']
        k = f'%{prefix}k'
    elif chunk:
        lines.append(f'%{prefix}k = arith.addi {chunk}, %k : index')
        k = f'%{prefix}k'
    if nhwc:
        return lines + [f'%{prefix}kc = arith.muli {k}, %channels : index',
                        f'%{prefix}a = arith.addi %{prefix}kc, %channel : index']
    return lines + [f'%{prefix}n = arith.divui {k}, %hw : index', f'%{prefix}r = arith.remui {k}, %hw : index',
                    f'%{prefix}nb = arith.muli %{prefix}n, %chw : index',
                    f'%{prefix}pb = arith.addi %{prefix}nb, %plane : index',
                    f'%{prefix}a = arith.addi %{prefix}pb, %{prefix}r : index']


# ---------------------------------------------------------------- stats sources

def ordered_stats_source(info, update=False):
    """The construction's stats kernel as two output loops (channel, one slot) around its two folds (with
    `update`, the running statistics updated in the epilogue)."""
    _, c, hw, d, total = dims(info)
    nhwc = bool(info.get('nhwc'))
    x = f'memref<{total}xf32>'
    params = [f'%x: {x}', f'%save_mean: memref<{c}xf32>', f'%save_invstd: memref<{c}xf32>',
              f'%variance: memref<{c}xf32>']
    consts = [('zero', 0), ('one', 1), ('hw', hw), ('chw', c * hw)] + ([('channels', c)] if nhwc else []) + [('d', d)] + constants(info)
    fold1 = element_address('s_', nhwc=nhwc) + [f'%s_v = memref.load %x[%s_a] : {x}', '%s_next = arith.addf %acc, %s_v : f32',
                                     'scf.yield %s_next : f32']
    fold2 = element_address('q_', nhwc=nhwc) + [f'%q_v = memref.load %x[%q_a] : {x}', '%q_d = arith.subf %q_v, %mean : f32',
                                     '%q_p = arith.mulf %q_d, %q_d : f32', '%q_next = arith.addf %acc, %q_p : f32',
                                     'scf.yield %q_next : f32']
    body = ['scf.for %channel = %zero to %count step %one {', '  %plane = arith.muli %channel, %hw : index',
            '  scf.for %slot = %zero to %one step %one {',
            '    %sum = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {']
    body += indent(fold1, 6) + ['    }', '    %mean = arith.divf %sum, %fcount : f32',
                                '    %sq = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {']
    body += indent(fold2, 6) + ['    }', '    %var = arith.divf %sq, %fcount : f32']
    body += indent([l.format(c=c) for l in finish_lines('%mean', '%var', update=update)], 4) + ['  }', '}']
    buffers = [(4 * total, True, False), (4 * c, False, True), (4 * c, False, True), (4 * c, False, True)]
    params, buffers = with_running(params, buffers, c, update)
    text, site = module('bn_stats', params, consts, indent(body, 6))
    return text, site, buffers


def quad_ok(info, split):
    """Whether a split plan of S = split chunks can take 'strided4' chunking (H*W and the chunk multiples of 4)."""
    if os.environ.get('KCERT_BN_STRIDED4', '1') == '0' or not split:
        return False
    _, _, hw, d, _ = dims(info)
    return d % split == 0 and hw % 4 == 0 and (d // split) % 4 == 0


def aligned_ok(info, plan):
    """Whether a 'strided4' plan can declare x 16-byte aligned (#1502): every quad address is base + 16*(n*CHW/4 +
    c*HW/4 + r4) bytes (H*W % 4 == 0), so a 16-byte-aligned base makes every quad's four words one aligned 16-byte
    run; the base is the resident storage plus x's element offset, so the offset must be a multiple of 4 (the
    storage base is checked at launch: lower.check_alignment). KCERT_BN_ALIGN16=0 withholds it."""
    if os.environ.get('KCERT_BN_ALIGN16', '1') == '0' or plan.get('chunking') != 'strided4':
        return False
    return quad_ok(info, plan['split']) and info['x'][1] % 4 == 0


def quad_fold(kind, x):
    """The fold body of a 'strided4' chunk (#13, maintainer 2026-11-30): quad q = k*S + s, its four elements
    4q .. 4q+3 (one (n, c) plane: H*W % 4 == 0) loaded from four adjacent words and folded in element order, so the
    carries see e = 4q, 4q+1, 4q+2, 4q+3 one after the other."""
    # n = q / (HW/4), r = 4 (q % (HW/4)): the four addresses a0 .. a0+3 stay inside plane (n, c) by their ranges
    lines = ['%p_m = arith.muli %k, %chunks : index', '%p_q = arith.addi %p_m, %s : index',
             '%p_n = arith.divui %p_q, %hw4 : index', '%p_r4 = arith.remui %p_q, %hw4 : index',
             '%p_r = arith.muli %p_r4, %four : index', '%p_nb = arith.muli %p_n, %chw : index',
             '%p_pb = arith.addi %p_nb, %plane : index', '%p_a0 = arith.addi %p_pb, %p_r : index',
             '%p_a1 = arith.addi %p_a0, %one : index', '%p_a2 = arith.addi %p_a0, %two : index',
             '%p_a3 = arith.addi %p_a0, %three : index']
    lines += [f'%p_v{j} = memref.load %x[%p_a{j}] : {x}' for j in range(4)]
    acc, acc2 = '%acc', '%acc2'
    for j in range(4):
        last = j == 3
        if kind == 'sum':
            nxt = '%p_next' if last else f'%p_s{j}'
            lines.append(f'{nxt} = arith.addf {acc}, %p_v{j} : f32')
            acc = nxt
            continue
        lines += [f'%p_d{j} = arith.subf %p_v{j}, %center : f32', f'%p_p{j} = arith.mulf %p_d{j}, %p_d{j} : f32']
        if kind == 'squares':
            nxt = '%p_next' if last else f'%p_s{j}'
            lines.append(f'{nxt} = arith.addf {acc}, %p_p{j} : f32')
            acc = nxt
        else:
            nxt, nxt2 = ('%p_next', '%p_next2') if last else (f'%p_s{j}', f'%p_t{j}')
            lines += [f'{nxt} = arith.addf {acc}, %p_d{j} : f32', f'{nxt2} = arith.addf {acc2}, %p_p{j} : f32']
            acc, acc2 = nxt, nxt2
    return lines


def partials_source(info, split, kind, strided=False):
    """Partials over S chunks of each channel: workspace[channel*S + s] (and a second workspace for the shifted
    form's squares). kind: 'sum' (x), 'squares' ((x - mean[c])^2, mean from save_mean), 'shifted' (d = x - x[c's
    first element]: two carries d and d*d). strided: False (contiguous chunks), True or 'strided' (element s of every
    S), or 'strided4' (quad s of every S quads: four adjacent words per fold step; H*W and L multiples of 4)."""
    _, c, hw, d, total = dims(info)
    nhwc = bool(info.get('nhwc'))
    chunk = d // split
    quad = (strided == 'strided4') and not nhwc
    if quad and (hw % 4 or chunk % 4):
        raise lower.Unsupported(OP, f'strided4 needs H*W ({hw}) and the chunk ({chunk}) to be multiples of 4')
    x, ws = f'memref<{total}xf32>', f'memref<{c * split}xf32>'
    params = [f'%x: {x}'] + ([f'%save_mean: memref<{c}xf32>'] if kind == 'squares' else []) + [f'%partial: {ws}']
    if kind == 'shifted':
        params.append(f'%partial2: {ws}')
    consts = ([('zero', 0), ('one', 1), ('hw', hw), ('chw', c * hw)]
              + ([('channels', c)] if nhwc else [])
              + [('chunk', chunk // 4 if quad else chunk), ('chunks', split), ('per_plane', max(1, hw // chunk))])
    if quad:
        consts += [('two', 2), ('three', 3), ('four', 4), ('hw4', hw // 4)]
    consts.append(('fzero', '0x00000000'))
    # A contiguous chunk inside one (n, c) plane (L divides H*W): its address is computed once per chunk, the fold
    # reads x[chunk address + k] (same elements, same order, no division in the fold).
    in_plane = (not strided) and (not nhwc) and hw % chunk == 0
    if quad:
        fold = quad_fold(kind, x)
    elif in_plane:
        fold = ['%p_a = arith.addi %chunk_address, %k : index', f'%p_v = memref.load %x[%p_a] : {x}']
    else:
        fold = element_address('p_', '%chunk_base', bool(strided), nhwc=nhwc) + [f'%p_v = memref.load %x[%p_a] : {x}']
    if quad:
        fold += ['scf.yield %p_next, %p_next2 : f32, f32' if kind == 'shifted' else 'scf.yield %p_next : f32']
        carries, result = (('iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32)', '%t, %t2') if kind == 'shifted'
                           else ('iter_args(%acc = %fzero) -> (f32)', '%t'))
    elif kind == 'sum':
        fold += ['%p_next = arith.addf %acc, %p_v : f32', 'scf.yield %p_next : f32']
        carries, result = 'iter_args(%acc = %fzero) -> (f32)', '%t'
    elif kind == 'squares':
        fold += ['%p_d = arith.subf %p_v, %center : f32', '%p_p = arith.mulf %p_d, %p_d : f32',
                 '%p_next = arith.addf %acc, %p_p : f32', 'scf.yield %p_next : f32']
        carries, result = 'iter_args(%acc = %fzero) -> (f32)', '%t'
    else:
        fold += ['%p_d = arith.subf %p_v, %center : f32', '%p_p = arith.mulf %p_d, %p_d : f32',
                 '%p_next = arith.addf %acc, %p_d : f32', '%p_next2 = arith.addf %acc2, %p_p : f32',
                 'scf.yield %p_next, %p_next2 : f32, f32']
        carries, result = 'iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32)', '%t, %t2'
    if nhwc:
        # Outer loop over spatial chunks %s (%count = split), inner loop over %channel = 0..C-1:
        # loop.map_output_folds assigns adjacent warp lanes to adjacent channels at the same pixel,
        # giving 100% coalesced 128-byte loads AND coalesced stores (%out_base = %s * %channels).
        body = ['scf.for %s = %zero to %count step %one {',
                '  %chunk_base = arith.muli %s, %chunk : index',
                '  %out_base = arith.muli %s, %channels : index',
                '  scf.for %channel = %zero to %channels step %one {']
        if kind == 'squares':
            body.append(f'    %center = memref.load %save_mean[%channel] : memref<{c}xf32>')
        elif kind == 'shifted':
            body.append(f'    %center = memref.load %x[%channel] : {x}')
        fold_position = len(body) - 4
        body += [f'    {result} = scf.for %k = %zero to %chunk step %one {carries} {{'] + indent(fold, 6) + ['    }',
                 '    %out_index = arith.addi %out_base, %channel : index',
                 f'    memref.store %t, %partial[%out_index] : {ws}']
        if kind == 'shifted':
            body.append(f'    memref.store %t2, %partial2[%out_index] : {ws}')
        body += ['  }', '}']
        text, site = module(f'bn_partials_{kind}', params, consts, indent(body, 6))
        buffers = [(4 * total, True, False)] + ([(4 * c, True, False)] if kind == 'squares' else []) + \
            [(4 * c * split, False, True)] * (2 if kind == 'shifted' else 1)
        return text, site, buffers, fold_position
    body = ['scf.for %channel = %zero to %count step %one {', '  %plane = arith.muli %channel, %hw : index',
            '  %out_base = arith.muli %channel, %chunks : index',
            '  scf.for %s = %zero to %chunks step %one {', '    %chunk_base = arith.muli %s, %chunk : index']
    if in_plane:
        # chunk s = (n, j): n = s / (HW/L), j = s % (HW/L); address n*CHW + c*HW + j*L (+ k < L), bounded per term
        body += ['    %chunk_n = arith.divui %s, %per_plane : index', '    %chunk_j = arith.remui %s, %per_plane : index',
                 '    %chunk_nb = arith.muli %chunk_n, %chw : index', '    %chunk_pb = arith.addi %chunk_nb, %plane : index',
                 '    %chunk_r = arith.muli %chunk_j, %chunk : index',
                 '    %chunk_address = arith.addi %chunk_pb, %chunk_r : index']
    if kind == 'squares':
        body.append(f'    %center = memref.load %save_mean[%channel] : memref<{c}xf32>')
    elif kind == 'shifted':
        shift_idx = '%channel' if nhwc else '%plane'
        body.append(f'    %center = memref.load %x[{shift_idx}] : {x}')
    fold_position = len(body) - 4          # ops of the chunk body before the fold (body[4:])
    body += [f'    {result} = scf.for %k = %zero to %chunk step %one {carries} {{'] + indent(fold, 6) + ['    }',
             '    %out_index = arith.addi %out_base, %s : index', f'    memref.store %t, %partial[%out_index] : {ws}']
    if kind == 'shifted':
        body.append(f'    memref.store %t2, %partial2[%out_index] : {ws}')
    body += ['  }', '}']
    text, site = module(f'bn_partials_{kind}', params, consts, indent(body, 6))
    buffers = [(4 * total, True, False)] + ([(4 * c, True, False)] if kind == 'squares' else []) + \
        [(4 * c * split, False, True)] * (2 if kind == 'shifted' else 1)
    return text, site, buffers, fold_position


def reduce_source(info, split, kind, update=False):
    """Ordered folds of the S partials of each channel. kind: 'mean' (store save_mean), 'var' (var from the
    squares; invstd and running statistics, mean read from save_mean), 'shifted' (both carries)."""
    _, c, hw, d, total = dims(info)
    ws = f'memref<{c * split}xf32>'
    if kind == 'mean':
        params = [f'%partial: {ws}', f'%save_mean: memref<{c}xf32>']
        buffers = [(4 * c * split, True, False), (4 * c, False, True)]
    elif kind == 'var':
        params = [f'%partial: {ws}', f'%save_mean: memref<{c}xf32>', f'%save_invstd: memref<{c}xf32>',
                  f'%variance: memref<{c}xf32>']
        buffers = [(4 * c * split, True, False), (4 * c, True, False), (4 * c, False, True), (4 * c, False, True)]
    else:
        params = [f'%x: memref<{total}xf32>', f'%partial: {ws}', f'%partial2: {ws}', f'%save_mean: memref<{c}xf32>',
                  f'%save_invstd: memref<{c}xf32>', f'%variance: memref<{c}xf32>']
        buffers = [(4 * total, True, False), (4 * c * split, True, False), (4 * c * split, True, False),
                   (4 * c, False, True), (4 * c, False, True), (4 * c, False, True)]
    consts = ([('zero', 0), ('one', 1), ('chunks', split), ('hw', hw)]
              + ([('channels', c)] if info.get('nhwc') else []) + constants(info))
    two = kind == 'shifted'
    if info.get('nhwc'):
        fold = ['%r_kc = arith.muli %k, %channels : index',
                '%r_index = arith.addi %r_kc, %channel : index',
                f'%r_v = memref.load %partial[%r_index] : {ws}',
                '%r_next = arith.addf %acc, %r_v : f32']
    else:
        fold = ['%r_index = arith.addi %row_base, %k : index', f'%r_v = memref.load %partial[%r_index] : {ws}',
                '%r_next = arith.addf %acc, %r_v : f32']
    if two:
        fold += [f'%r_v2 = memref.load %partial2[%r_index] : {ws}', '%r_next2 = arith.addf %acc2, %r_v2 : f32',
                 'scf.yield %r_next, %r_next2 : f32, f32']
        head = '    %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {'
    else:
        fold += ['scf.yield %r_next : f32']
        head = '    %u = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero) -> (f32) {'
    body = ['scf.for %channel = %zero to %count step %one {', '  %row_base = arith.muli %channel, %chunks : index',
            '  scf.for %slot = %zero to %one step %one {']
    if two:
        if info.get('nhwc'):
            body += [f'    %shift = memref.load %x[%channel] : memref<{total}xf32>']
        else:
            body += ['    %plane = arith.muli %channel, %hw : index',
                     f'    %shift = memref.load %x[%plane] : memref<{total}xf32>']
    body += [head] + indent(fold, 6) + ['    }']
    if kind == 'mean':
        body += ['    %mean = arith.divf %u, %fcount : f32', '    %slot_index = arith.addi %channel, %slot : index',
                 f'    memref.store %mean, %save_mean[%slot_index] : memref<{c}xf32>']
    elif kind == 'var':
        body += [f'    %mean = memref.load %save_mean[%channel] : memref<{c}xf32>',
                 '    %var = arith.divf %u, %fcount : f32']
        body += indent([l.format(c=c) for l in finish_lines('%mean', '%var', store_mean=False, update=update)], 4)
    else:
        body += ['    %m1 = arith.divf %u, %fcount : f32', '    %second = arith.divf %u2, %fcount : f32',
                 '    %square = arith.mulf %m1, %m1 : f32', '    %raw = arith.subf %second, %square : f32',
                 '    %nonpositive = arith.cmpf ole, %raw, %fzero : f32',
                 '    %var = arith.select %nonpositive, %fzero, %raw : f32', '    %mean = arith.addf %shift, %m1 : f32']
        body += indent([l.format(c=c) for l in finish_lines('%mean', '%var', update=update)], 4)
    body += ['  }', '}']
    if update and kind == 'mean':
        raise ValueError('the running statistics are updated by the var or shifted reduction')
    params, buffers = with_running(params, buffers, c, update)
    text, site = module(f'bn_reduce_{kind}', params, consts, indent(body, 6))
    return text, site, buffers


# ---------------------------------------------------------------- apply source

def tail_lines(tail, value, others=None, memref=None):
    """lower.tail_lines over the family's tail ops (ReLU, ReLU6/hardtanh with its bounds, the residual add_).
    Returns (lines, constants, result)."""
    lines, consts, value = lower.tail_lines(tail, value, others, memref, kinds=UNARY_TAILS, binary=BINARY_TAILS,
                                            owner=OP)
    return lines, [(name, '0x%08X' % w) for name, w in consts], value


def apply_source(info, tail, out):
    """The apply loop and its tail. A binary tail's other operand is a buffer argument of its own, or the output
    %y itself when it is the group's output (the residual add in place on the other branch's words): %y[%i] is
    then read before it is written, at the same index. Returns (text, site, buffers, extra arguments)."""
    _, c, hw, _, total = dims(info)
    x, v = f'memref<{total}xf32>', f'memref<{c}xf32>'
    params = [f'%x: {x}', f'%save_mean: {v}', f'%save_invstd: {v}', f'%weight: {v}', f'%bias: {v}']
    others, extra_buffers, extra_arguments = {}, [], []
    for i, op in enumerate(tail):
        if isinstance(op, tuple):
            if tuple(op[1]) == tuple(out):
                others[i] = '%y'
            else:
                others[i] = f'%operand{i}'
                params.append(f'%operand{i}: {x}')
                extra_buffers.append((4 * total, True, False))
                extra_arguments.append(tuple(op[1]))
    in_place = '%y' in others.values()
    params.append(f'%y: {x}')
    extra, tconsts, result = tail_lines(tail, '%affine', others, x)
    rna_consts = []
    rna_lines = []
    if info.get('round_tf32_rna'):
        rna_consts = [('rna_mag', 2147483647), ('rna_inf', 2139095040), ('rna_half', 4096),
                      ('rna_keep', -8192), ('rna_canon', 2143289344)]
        rna_lines = [
            f'  %rna_b = arith.bitcast {result} : f32 to i32',
            '  %rna_m = arith.andi %rna_b, %rna_mag : i32',
            '  %rna_n = arith.cmpi ugt, %rna_m, %rna_inf : i32',
            '  %rna_a = arith.addi %rna_b, %rna_half : i32',
            '  %rna_k = arith.andi %rna_a, %rna_keep : i32',
            '  %rna_s = arith.select %rna_n, %rna_canon, %rna_k : i32',
            '  %rna_r = arith.bitcast %rna_s : i32 to f32',
        ]
        result = '%rna_r'
    consts = [('zero', 0), ('one', 1), ('hw', hw), ('channels', c)] + tconsts
    if info.get('nhwc'):
        ch_lines = ['  %channel = arith.remui %i, %channels : index']
    else:
        ch_lines = ['  %plane_index = arith.divui %i, %hw : index',
                    '  %channel = arith.remui %plane_index, %channels : index']
    body = ['scf.for %i = %zero to %count step %one {'] + ch_lines + [f'  %xv = memref.load %x[%i] : {x}',
            f'  %mean = memref.load %save_mean[%channel] : {v}', '  %centered = arith.subf %xv, %mean : f32',
            f'  %invstd = memref.load %save_invstd[%channel] : {v}', '  %normed = arith.mulf %centered, %invstd : f32',
            f'  %w = memref.load %weight[%channel] : {v}', '  %scaled = arith.mulf %normed, %w : f32',
            f'  %b = memref.load %bias[%channel] : {v}', '  %affine = arith.addf %scaled, %b : f32']
    body += indent(extra, 2) + rna_lines + [f'  memref.store {result}, %y[%i] : {x}', '}']
    if rna_consts:
        i32_lines = [f'      %{k} = arith.constant {val} : i32' for k, val in rna_consts]
        text, site = module('bn_apply', params, consts, i32_lines + indent(body, 6))
        site += len(i32_lines)
    else:
        text, site = module('bn_apply', params, consts, indent(body, 6))
    buffers = [(4 * total, True, False)] + [(4 * c, True, False)] * 4 + extra_buffers + [(4 * total, in_place, True)]
    return text, site, buffers, extra_arguments


# ---------------------------------------------------------------- plans -> kernels

def fold_steps(site, fold_paths, plan_unroll, narrow, mapping):
    """Narrowing (on the first fold only: index.narrow_readonly refuses the second fold of the ordered stats
    source) and unroll hints, later folds first, then the mapping."""
    steps = []
    first = min(fold_paths)
    for path in sorted(fold_paths, reverse=True):
        if narrow and path == first:
            steps.append(('index.narrow_readonly', path, [32], []))
        if plan_unroll:
            steps.append(('loop.unroll_hint', path, [plan_unroll], []))
    return steps + [mapping]


def channel_steps(site, folds, groups, block, unroll, narrow):
    """Steps of a (channel, slot) source: folds at [site, 1, f] (f: their positions in the slot body)."""
    return fold_steps(site, [[site, 1, f] for f in folds], unroll, narrow,
                      ('loop.map_output_folds', [site], [groups, block], []))


def stats_kernels(info, plan):
    """The stats kernels of a plan and their workspaces."""
    b = info['buffers']
    n, c, hw, d, total = dims(info)
    notes = {k: info[k] for k in ('n', 'c', 'h', 'w', 'momentum', 'eps')}
    split = plan['split']
    fused = bool(plan.get('fused_update'))
    running = [b['running_mean'], b['running_var']] if fused else []
    variance = (f'ws:bn:{c}:var', 0)
    text, site, buffers = update_source(info)
    update = make_kernel('update', text, buffers, [b['running_mean'], b['running_var'], b['save_mean'], variance],
                         c, c, [('loop.parallelize', [site], [math.ceil(c / 256), min(256, 32 * math.ceil(c / 32))], [])],
                         notes)
    tail = [] if fused else [update]
    if not split:
        text, site, buffers = ordered_stats_source(info, fused)
        # folds: %sum at slot-body position 0, %sq at 2 (after %mean)
        steps = channel_steps(site, [0, 2], plan['groups'], plan['block'], plan['unroll'], plan['narrow'])
        return [make_kernel('stats', text, buffers, [b['x'], b['save_mean'], b['save_invstd'], variance] + running,
                            c, c, steps, notes)] + tail, {variance[0]: c}
    if d % split or d // split < 1:
        raise lower.Unsupported(OP, f'{split} chunks do not divide {d}')
    ws = f'ws:bn:{c * split}:a'
    ws2 = f'ws:bn:{c * split}:b'
    workspaces = {ws: c * split, variance[0]: c}

    def partial_kernel(kind):
        chunking = plan.get('chunking')
        text, site, buffers, position = partials_source(info, split, kind,
                                                        chunking if chunking in ('strided', 'strided4') else False)
        # channel body: %plane, %out_base, chunk loop; chunk body: %chunk_base, [chunk address,] [%center,] fold
        if info.get('nhwc'):
            # NHWC swapped loops: %s outer (%count = split), %channel inner (0..C-1);
            # %chunk_base is at pos 0, %out_base at pos 1, inner loop at pos 2.
            fold = [site, 2, position]
            nhwc_block = min(c, 256) if c >= 32 else 32
            mapping = ('loop.map_output_folds', [site], [min(split, GRID_LIMIT), nhwc_block], [])
            steps = fold_steps(site, [fold], plan['unroll'], True, mapping)
            arguments = [b['x']] + ([b['save_mean']] if kind == 'squares' else []) + [(ws, 0)] + \
                ([(ws2, 0)] if kind == 'shifted' else [])
            return make_kernel(f'partials_{kind}', text, buffers, arguments, split, split, steps, dict(notes, split=split))
        fold = [site, 2, position]
        if plan['map'] == 'tiled':
            block = plan['block']
            if split % block:
                raise lower.Unsupported(OP, f'block {block} does not divide {split} chunks')
            mapping = ('loop.map_output_folds_tiled', [site], [min(c, GRID_LIMIT // (split // block)), block,
                                                              split // block], ['static_launch'])
        else:
            mapping = ('loop.map_output_folds', [site], [min(c, GRID_LIMIT), plan['block']], [])
        steps = fold_steps(site, [fold], plan['unroll'], True, mapping)
        arguments = [b['x']] + ([b['save_mean']] if kind == 'squares' else []) + [(ws, 0)] + \
            ([(ws2, 0)] if kind == 'shifted' else [])
        kernel = make_kernel(f'partials_{kind}', text, buffers, arguments, c, c, steps, dict(notes, split=split))
        if plan.get('aligned') and not info.get('nhwc'):
            # #1502: the caller contract declares x 16-byte aligned; the contract-facts emission then assumes it
            # in the prologue and the backend merges each quad's four loads into one 128-bit load (same words,
            # same fold order: bitwise equal to the plain 'strided4' plan). Checked at launch.
            if plan['aligned'] != 16 or not aligned_ok(info, plan):
                raise lower.Unsupported(OP, f"aligned {plan['aligned']} needs strided4 and x at a multiple of 4 "
                                        f"elements (offset {b['x'][1]})")
            kernel.contract['buffers'][0]['alignment'] = 16
        return kernel

    def reduce_kernel(kind):
        last = fused and kind != 'mean'
        text, site, buffers = reduce_source(info, split, kind, last)
        fold = (1 if info.get('nhwc') else 2) if kind == 'shifted' else 0
        steps = channel_steps(site, [fold], c, 32, plan['reduce_unroll'] if split >= plan['reduce_unroll'] else 0,
                              True)
        arguments = {'mean': [(ws, 0), b['save_mean']],
                     'var': [(ws, 0), b['save_mean'], b['save_invstd'], variance],
                     'shifted': [b['x'], (ws, 0), (ws2, 0), b['save_mean'], b['save_invstd'], variance]}[kind] + \
            (running if last else [])
        return make_kernel(f'reduce_{kind}', text, buffers, arguments, c, c, steps, dict(notes, split=split))

    if plan['moments'] == 'shifted':
        workspaces[ws2] = c * split
        return [partial_kernel('shifted'), reduce_kernel('shifted')] + tail, workspaces
    return [partial_kernel('sum'), reduce_kernel('mean'), partial_kernel('squares'), reduce_kernel('var')] + tail, \
        workspaces


def apply_kernels(info, plan, tail, out):
    b = info['buffers']
    _, c, _, _, total = dims(info)
    text, site, buffers, extra = apply_source(info, tail, out)
    steps = [('loop.parallelize', [site], [plan['grid'], plan['block']], [])]
    if plan['vector']:
        steps.append(('loop.vectorize', [site + 7], [4], []))
    notes = {k: info[k] for k in ('n', 'c', 'h', 'w')}
    return [make_kernel('apply', text, buffers,
                        [b['x'], b['save_mean'], b['save_invstd'], b['weight'], b['bias'], *extra, out],
                        total, total, steps, dict(notes, tail=[t if isinstance(t, str) else t[0] for t in tail]))], {}


def kernels(info, plan, tail, out):
    if plan['kind'] == 'bn_stats':
        if tail:
            raise lower.Unsupported(OP, 'fused tails on the stats stage')
        return stats_kernels(info, plan)
    if plan['kind'] == 'bn_apply':
        return apply_kernels(info, plan, tail, out)
    if plan['kind'] == 'bn_whole':
        first, workspaces = stats_kernels(info, plan['stats'])
        second, _ = apply_kernels(info, plan['apply'], tail, out)
        return first + second, workspaces
    raise ValueError(plan['kind'])


SERIAL_LIMIT = 4096        # channels with at most this many values keep the construction's serial folds
BASE_TARGET = 256


def base_numerics(info):
    """The baseline's FP32 operations: [split, moments, chunking]. The construction's serial order ([0, ...]) only
    for small channels: over N*H*W = 501,760 values its serial FP32 sums miss the ATen result by 1.5x the
    tolerance on random data (#8), while two-pass chunked sums stay within 0.02x."""
    if dims(info)[3] <= SERIAL_LIMIT or not split_choices(info):
        return [0, 'two_pass', 'contiguous']
    choices = split_choices(info)
    return [min(choices, key=lambda s: (abs(math.log(s / BASE_TARGET)), -s)), 'two_pass', 'contiguous']


def serial_plan(info):
    return {'kind': 'bn_stats', 'base': base_numerics(info), 'split': 0, 'moments': 'two_pass',
            'chunking': 'contiguous', 'groups': info['c'], 'block': 32, 'unroll': 8, 'narrow': True}


def stats_baseline(info):
    split = base_numerics(info)[0]
    return split_plan(info, split) if split else serial_plan(info)


def apply_baseline(info):
    total = dims(info)[4]
    return {'kind': 'bn_apply', 'block': 256, 'grid': min(GRID_LIMIT, math.ceil(total / 256)), 'vector': False}


def baseline(info):
    if info['role'] == 'stats':
        return stats_baseline(info)
    if info['role'] == 'apply':
        return apply_baseline(info)
    return {'kind': 'bn_whole', 'stats': stats_baseline(info), 'apply': apply_baseline(info)}


def numerics(plan):
    """'ordered' when the plan applies its stage baseline's operations (plan['base']: split, moments, chunking)."""
    if plan['kind'] == 'bn_whole':
        return numerics(plan['stats'])
    if plan['kind'] == 'bn_stats':
        same = [plan['split'], plan['moments'], plan['chunking']] == plan['base'] or \
            (plan['split'] == 0 and plan['base'][0] == 0)
        return 'ordered' if same else 'reordered'
    return 'ordered'


def split_choices(info):
    """Chunk counts S that divide D with chunks of at least MIN_CHUNK elements: for each target, the divisor of D
    nearest to it (preferring multiples of 32)."""
    _, _, _, d, _ = dims(info)
    divisors = [s for s in range(2, min(d, 8192) + 1) if d % s == 0 and d // s >= MIN_CHUNK]
    result = []
    for target in SPLIT_TARGETS:
        pool = [s for s in divisors if s % 32 == 0] or divisors
        if not pool:
            break
        best = min(pool, key=lambda s: (abs(math.log(s / target)), -s))
        if abs(math.log(best / target)) < 0.7 and best not in result:
            result.append(best)
    return result


SMALL_SPLIT_TARGETS = (4, 8, 16, 32, 64)
SMALL_MIN_CHUNK = 8


def small_split_choices(info):
    """Small shifted splits for channels of at most SERIAL_LIMIT values (#1034), where split_choices offers few or
    none (its chunks must hold MIN_CHUNK = 32 values): chunk counts S in 4..64 that divide D with chunks of at least
    SMALL_MIN_CHUNK values, for each target the divisor nearest to it, without those split_choices already offers.
    Search moves only: the baseline keeps the construction's serial plan. KCERT_BN_SMALL_SPLIT=0 turns them off."""
    if os.environ.get('KCERT_BN_SMALL_SPLIT', '1') == '0':
        return []
    _, _, _, d, _ = dims(info)
    if d > SERIAL_LIMIT:
        return []
    divisors = [s for s in range(4, 65) if d % s == 0 and d // s >= SMALL_MIN_CHUNK]
    taken = set(split_choices(info))
    result = []
    for target in SMALL_SPLIT_TARGETS:
        if not divisors:
            break
        best = min(divisors, key=lambda s: (abs(s - target), s))
        if best not in result and best not in taken:
            result.append(best)
    return result


def split_plan(info, split, moments='two_pass', chunking='contiguous'):
    block = next((b for b in (256, 128, 64, 32) if split % b == 0), None)
    plan = {'kind': 'bn_stats', 'base': base_numerics(info), 'split': split, 'moments': moments,
            'chunking': chunking, 'map': 'tiled', 'block': block, 'unroll': 8, 'reduce_unroll': 8}
    if block is None:
        plan.update(map='folds', block=128)
    return plan


def stats_moves(info, plan):
    result = []
    c = info['c']
    splits = split_choices(info)
    if not plan['split']:
        for g in sorted({c, max(1, c // 2), max(1, c // 4)}):
            if g != plan['groups']:
                result.append(dict(plan, groups=g))
        for b in FOLD_BLOCKS:
            if b != plan['block']:
                result.append(dict(plan, block=b))
        for u in UNROLLS:
            if u != plan['unroll']:
                result.append(dict(plan, unroll=u))
        result.append(dict(plan, narrow=not plan['narrow']))
        result.append(dict(plan, fused_update=not plan.get('fused_update', False)))
        for s in splits:
            for moments in ('two_pass', 'shifted'):
                for chunking in ('contiguous', 'strided'):
                    result.append(dict(split_plan(info, s, moments, chunking),
                                       fused_update=plan.get('fused_update', False)))
        # small channels (#1034): one shifted pass over S small chunks, the running statistics updated in the
        # reduction's epilogue (two launches; the serial plan's one thread folds the channel twice)
        for s in small_split_choices(info):
            for chunking in ('contiguous', 'strided'):
                result.append(dict(split_plan(info, s, 'shifted', chunking), fused_update=True))
        return result
    for s in splits + [s for s in small_split_choices(info) if s not in splits]:
        if s != plan['split']:
            chunking = plan['chunking'] if plan['chunking'] != 'strided4' or quad_ok(info, s) else 'strided'
            p = split_plan(info, s, plan['moments'], chunking)
            result.append(dict(p, unroll=plan['unroll'], reduce_unroll=plan['reduce_unroll'],
                               fused_update=plan.get('fused_update', False)))
    result.append(dict(plan, fused_update=not plan.get('fused_update', False)))
    result.append(dict(plan, moments='shifted' if plan['moments'] == 'two_pass' else 'two_pass'))
    result.append(dict(plan, chunking='strided' if plan['chunking'] == 'contiguous' else 'contiguous'))
    # 'strided4' (#13, 2026-11-30): quad q of every S quads, four adjacent words per fold step in element order, where
    # H*W and the chunk are multiples of 4 (one address computation per four words); with the plan's unroll and
    # with unroll 4. KCERT_BN_STRIDED4=0 withholds it.
    if plan['chunking'] != 'strided4' and quad_ok(info, plan['split']):
        result.append(dict(plan, chunking='strided4'))
        if plan['unroll'] != 4:
            result.append(dict(plan, chunking='strided4', unroll=4))
    elif plan['chunking'] != 'strided4':
        # #1502/#1522: where the plan's split does not tile into quads (#8: S = 1024, chunks of 490), 'strided4' at
        # the nearest split that does, in one move (it was two: a split move, then strided4), keeping the plan's
        # block where it divides the split, unroll and update (#8 on both GPUs: S = 512, -0.007/-0.009 ms per BN)
        quads = [s for s in splits if quad_ok(info, s)]
        if quads:
            s = min(quads, key=lambda s: (abs(math.log(s / plan['split'])), -s))
            p = split_plan(info, s, plan['moments'], 'strided4')
            if plan['map'] == 'tiled' and p['map'] == 'tiled' and s % plan['block'] == 0:
                p['block'] = plan['block']
            result.append(dict(p, unroll=plan['unroll'], reduce_unroll=plan['reduce_unroll'],
                               fused_update=plan.get('fused_update', False)))
    for b in FOLD_BLOCKS + (512,):
        if b != plan['block'] and (plan['map'] == 'folds' or plan['split'] % b == 0):
            result.append(dict(plan, block=b))
    if plan['map'] == 'tiled':
        result.append(dict(plan, map='folds'))
    elif any(plan['split'] % b == 0 for b in FOLD_BLOCKS):
        result.append(dict(plan, map='tiled', block=next(b for b in (256, 128, 64, 32) if plan['split'] % b == 0)))
    for u in UNROLLS:
        if u != plan['unroll']:
            result.append(dict(plan, unroll=u))
    for u in UNROLLS:
        if u != plan['reduce_unroll']:
            result.append(dict(plan, reduce_unroll=u))
    # The construction's serial order is not offered for large channels: it exceeds the tolerance (base_numerics).
    return result


def apply_moves(info, plan):
    total = dims(info)[4]
    result = []
    for vector in (False, True):
        work = math.ceil(total / 4) if vector else total
        for block in APPLY_BLOCKS:
            for grid in sorted({math.ceil(work / block), 216, 432, 864, 1728, 3456}):
                p = {'kind': 'bn_apply', 'block': block, 'grid': min(grid, GRID_LIMIT), 'vector': vector}
                if p['grid'] <= math.ceil(work / block) and p != plan:
                    result.append(p)
    return result


def moves(info, plan, tf32):
    if plan['kind'] == 'bn_stats':
        result = stats_moves(info, plan)
    elif plan['kind'] == 'bn_apply':
        result = apply_moves(info, plan)
    else:
        result = [dict(plan, stats=p) for p in stats_moves(info, plan['stats'])] + \
                 [dict(plan, apply=p) for p in apply_moves(info, plan['apply'])]
    unique = []
    for p in result:
        if p != plan and p not in unique:
            unique.append(p)
    return [copy.deepcopy(p) for p in unique]
