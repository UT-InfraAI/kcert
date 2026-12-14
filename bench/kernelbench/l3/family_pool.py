"""Pooling family of the Level 3 sweep (extensions.py interface): max pooling, average pooling, global mean.

Operations (graph nodes of the construction record):

  aten.max_pool2d_with_indices.default   values (FP32) and indices (int64)
  aten.avg_pool2d.default                no padding (the surveyed models have none)
  aten.mean.dim                          over the last two dimensions of an NCHW tensor (global average pooling)

Every source is the plain output-fold form of the Level 1 pooling packages (bench/kernelbench/l1/pool_reduce/max_pool2d,
kernelbench_avg_pool2d, kernelbench_mean_reduction): two output loops, each output a readonly serial fold over its
window lanes in the construction kernel's order, then one store at the row-major output address.

FP32 semantics are the construction kernel's (outputs/l3-source-constructions/kernels/<id>/source.mlir):

- max: accumulator -inf; lanes in row-major window order; a padded lane contributes exact -inf; the next value is
  `x` when `x > acc` or `x` is NaN, else `acc` (first equal maximum, last NaN's raw bits; PyTorch's CUDA kernel
  makes the same choice). The source uses the six-instruction form of the Level 1 package, which selects the same
  words (`x` NaN -> x; acc NaN -> acc; else x <= acc -> acc, else x), so `floating.ordered_max` can compact it.
  Where no lane of any window can fall outside the input (no padding, no ceil-mode overhang) the lane coordinates
  are plain; a padded lane is otherwise -inf, which never replaces an accumulator, so both forms give the same words.
- indices (when written): a second fold after the values: -1, then for each valid lane the lane's in-plane index
  `y*W + x` when the lane is NaN, or when no index is set yet and the lane equals the maximum (`ole` both ways).
- avg: `acc + x` from +0.0 in row-major window order, then `divf` by the window size (or divisor_override).
- mean over (d0, d1): `acc + x` from +0.0 with the last listed dimension fastest (the construction's order: for
  dims [-1, -2] the fold walks columns of the plane), then `divf` by H*W.

Layouts (one move): 'plane' maps (N*C planes) x (OH*OW outputs); 'flat' maps (N images) x (C*OH*OW outputs), the
channel recovered inside the fold. Mean pooling is always 'flat' ((N) x (C)). Plans keep the operations and their
order, so every plan is 'ordered' (bit-identical to the baseline), except:

- 'split' (#1471), global mean pooling only: family_reduce's two-kernel split of each plane's H*W words (#1367):
  per plane and column c of a row-major [J, C] block, `partial = sum_j x[j*C + c]` from +0 (adjacent threads read
  adjacent words), then per plane `sum_c partial[c]` from +0 and one `divf` by H*W. The single-thread fold of the
  baseline gives #24's [2, 96, 112, 112] mean 192 folds of 12,544 on 2 blocks (0.93 ms on the A100). 'reordered':
  gated at the 1e-4 tolerance against the baseline's words. A move only; the baseline is unchanged.

Max-pool indices are written only when a later stage reads them or the model returns them. No surveyed model
(nor any of the 50) does; the stage info lists the indices value in 'unwritten'. lower(node, values) cannot see
the readers, so writing is forced for a process with KCERT_POOL_INDICES=1 (testing the indices source).
"""
from __future__ import annotations

import copy
import math
import os
import struct

import lower

FAMILY = 'pool'
KINDS = {'pool'}
TAIL_OPS = set()

MAX_OP = 'aten.max_pool2d_with_indices.default'
AVG_OP = 'aten.avg_pool2d.default'
MEAN_OP = 'aten.mean.dim'

BLOCKS = (32, 64, 128, 256, 512, 768, 1024)
UNROLLS = (0, 2, 4, 8, 16)
GRID_LIMIT = 65535


def f32(value):
    return '0x%08X' % struct.unpack('<I', struct.pack('<f', value))[0]


def pair(value, default=None):
    if value is None or value == []:
        return default
    if isinstance(value, int):
        return [value, value]
    value = list(value)
    return value * 2 if len(value) == 1 else value


def argument(node, index, name, default):
    if len(node['args']) > index:
        return node['args'][index]
    return node['kwargs'].get(name, default)


def pooled(size, kernel, stride, pad, dilation, ceil):
    """PyTorch's pooling output size (pooling_output_shape)."""
    numerator = size + 2 * pad - dilation * (kernel - 1) - 1 + (stride - 1 if ceil else 0)
    out = numerator // stride + 1
    if ceil and (out - 1) * stride >= size + pad:
        out -= 1
    return out


def nchw(operation, x):
    if len(x['shape']) != 4 or not lower.contiguous(x['shape'], x['stride']):
        raise lower.Unsupported(operation, f"input layout {x['shape']} {x['stride']}")
    return x['shape']


# ---------------------------------------------------------------- lowering of graph nodes

def max_pool(node, values):
    operation = node['op']
    x = lower.tensor(values, node['args'][0])
    names = [o['tensor'] for o in node['outputs']]
    out, indices = values[names[0]], values[names[1]]
    lower.require_f32(operation, x, out)
    if indices['dtype'] != 'torch.int64':
        raise lower.Unsupported(operation, f"indices dtype {indices['dtype']}")
    n, c, h, w = nchw(operation, x)
    window = pair(argument(node, 1, 'kernel_size', None))
    stride = pair(argument(node, 2, 'stride', []), window)
    padding = pair(argument(node, 3, 'padding', 0), [0, 0])
    dilation = pair(argument(node, 4, 'dilation', 1), [1, 1])
    ceil = bool(argument(node, 5, 'ceil_mode', False))
    if min(*window, *stride, *dilation) <= 0 or min(padding) < 0 or padding[0] > h or padding[1] > w:
        raise lower.Unsupported(operation, 'window parameters')
    oh = pooled(h, window[0], stride[0], padding[0], dilation[0], ceil)
    ow = pooled(w, window[1], stride[1], padding[1], dilation[1], ceil)
    for v in (out, indices):
        if v['shape'] != [n, c, oh, ow] or not lower.contiguous(v['shape'], v['stride']):
            raise lower.Unsupported(operation, f"output layout {v['shape']} {v['stride']}")
    write_indices = os.environ.get('KCERT_POOL_INDICES') == '1'
    notes = {'op': 'max', 'n': n, 'c': c, 'h': h, 'w': w, 'oh': oh, 'ow': ow, 'window': window, 'stride': stride,
             'padding': padding, 'dilation': dilation, 'indices': write_indices,
             'padded': padded(h, w, oh, ow, window, stride, padding, dilation)}
    kernel = stage_kernel(notes, baseline_plan(notes),
                          (x['storage'], x['storage_offset']), (out['storage'], out['storage_offset']),
                          (indices['storage'], indices['storage_offset']) if write_indices else None)
    kernel.values = names
    return kernel


def avg_pool(node, values):
    operation = node['op']
    x = lower.tensor(values, node['args'][0])
    out = values[node['outputs']['tensor']]
    lower.require_f32(operation, x, out)
    n, c, h, w = nchw(operation, x)
    window = pair(argument(node, 1, 'kernel_size', None))
    stride = pair(argument(node, 2, 'stride', []), window)
    padding = pair(argument(node, 3, 'padding', 0), [0, 0])
    ceil = bool(argument(node, 4, 'ceil_mode', False))
    divisor = argument(node, 6, 'divisor_override', None)
    if padding != [0, 0]:
        raise lower.Unsupported(operation, 'padding (count_include_pad divisors) not written yet')
    oh = pooled(h, window[0], stride[0], 0, 1, ceil)
    ow = pooled(w, window[1], stride[1], 0, 1, ceil)
    if padded(h, w, oh, ow, window, stride, padding, [1, 1]):
        raise lower.Unsupported(operation, 'ceil-mode windows past the input not written yet')
    if out['shape'] != [n, c, oh, ow] or not lower.contiguous(out['shape'], out['stride']):
        raise lower.Unsupported(operation, f"output layout {out['shape']} {out['stride']}")
    notes = {'op': 'avg', 'n': n, 'c': c, 'h': h, 'w': w, 'oh': oh, 'ow': ow, 'window': window, 'stride': stride,
             'padding': [0, 0], 'dilation': [1, 1], 'padded': False,
             'divisor': int(divisor) if divisor else window[0] * window[1]}
    kernel = stage_kernel(notes, baseline_plan(notes), (x['storage'], x['storage_offset']),
                          (out['storage'], out['storage_offset']))
    kernel.values = [node['outputs']['tensor']]
    return kernel


def mean(node, values):
    operation = node['op']
    x = lower.tensor(values, node['args'][0])
    out = values[node['outputs']['tensor']]
    lower.require_f32(operation, x, out)
    if len(x['shape']) != 4 or not lower.contiguous(x['shape'], x['stride']):
        # another layout (Swin's channels-last head): the single-run reduction of family_reduce, `acc + x` from +0
        # then divf by the reduced extent, the construction's operations
        if argument(node, 3, 'dtype', None) is not None:
            raise lower.Unsupported(operation, 'dtype argument')
        import family_reduce
        return family_reduce.reduce_kernel(operation, 'mean', x, out, argument(node, 1, 'dim', None))
    n, c, h, w = nchw(operation, x)
    dims = argument(node, 1, 'dim', None)
    keepdim = bool(argument(node, 2, 'keepdim', False))
    if argument(node, 3, 'dtype', None) is not None:
        raise lower.Unsupported(operation, 'dtype argument')
    dims = [d % 4 for d in (dims if isinstance(dims, list) else [dims])]
    if sorted(dims) != [2, 3]:      # another dimension (#31's mean over the heads): family_reduce's mean
        import family_reduce
        return family_reduce.reduce_kernel(operation, 'mean', x, out, dims)
    expect = [n, c, 1, 1] if keepdim else [n, c]
    if out['shape'] != expect or not lower.contiguous(out['shape'], out['stride']):
        raise lower.Unsupported(operation, f"output layout {out['shape']} {out['stride']}")
    # The construction folds with the last listed dimension fastest.
    notes = {'op': 'mean', 'n': n, 'c': c, 'h': h, 'w': w, 'oh': 1, 'ow': 1, 'columns_first': dims == [3, 2]}
    kernel = stage_kernel(notes, baseline_plan(notes), (x['storage'], x['storage_offset']),
                          (out['storage'], out['storage_offset']))
    kernel.values = [node['outputs']['tensor']]
    return kernel


def padded(h, w, oh, ow, window, stride, padding, dilation):
    """Whether some lane of some window falls outside the input."""
    if padding[0] or padding[1]:
        return True
    return ((oh - 1) * stride[0] + (window[0] - 1) * dilation[0] >= h or
            (ow - 1) * stride[1] + (window[1] - 1) * dilation[1] >= w)


LOWERINGS = {MAX_OP: max_pool, AVG_OP: avg_pool, MEAN_OP: mean}


# ---------------------------------------------------------------- sources

def extents(notes, layout):
    """(outer loop extent, inner loop extent) of a layout."""
    planes, outputs = notes['n'] * notes['c'], notes['oh'] * notes['ow']
    return (planes, outputs) if layout == 'plane' else (notes['n'], notes['c'] * outputs)


def source(notes, layout):
    """The output-fold source; returns (text, root site of the outer loop, buffers [(bytes, written, i64)])."""
    kind = notes['op']
    h, w, oh, ow = notes['h'], notes['w'], notes['oh'], notes['ow']
    plane, outputs = h * w, oh * ow
    total_in, total_out = notes['n'] * notes['c'] * plane, notes['n'] * notes['c'] * outputs
    outer, inner = extents(notes, layout)
    flat = layout == 'flat'
    indices = kind == 'max' and notes.get('indices')
    constants = [('zero', 0), ('one', 1), ('height', h), ('width', w), ('plane', plane), ('outputs', outputs),
                 ('inner', inner), ('outer_pitch', plane if not flat else notes['c'] * plane)]
    floats = []
    if kind in ('max', 'avg'):
        constants += [('output_width', ow), ('window_width', notes['window'][1]),
                      ('window_count', notes['window'][0] * notes['window'][1]),
                      ('stride_h', notes['stride'][0]), ('stride_w', notes['stride'][1]),
                      ('dilation_h', notes['dilation'][0]), ('dilation_w', notes['dilation'][1])]
        if notes['padded']:
            constants += [('bias_h', h - notes['padding'][0]), ('bias_w', w - notes['padding'][1]),
                          ('twice_height', 2 * h), ('twice_width', 2 * w)]
    else:
        constants += [('lane_major', h if notes['columns_first'] else w)]
    if kind == 'max':
        floats += [('neg_inf', '0xFF800000')]
    else:
        floats += [('zero_float', '0x00000000'),
                   ('divisor', f32(float(notes['divisor'] if kind == 'avg' else plane)))]
    memref_in, memref_out = f'memref<{total_in}xf32>', f'memref<{total_out}xf32>'
    words = [f'%input: {memref_in}', f'%output: {memref_out}'] + ([f'%indices: memref<{total_out}xi64>'] if indices else [])
    lines = [f'      %{name} = arith.constant {value} : index' for name, value in constants]
    lines += [f'      %{name} = arith.constant {value} : f32' for name, value in floats]
    if indices:
        lines.append('      %unset = arith.constant -1 : i64')
    site = len(lines)
    lines += ['      scf.for %outer = %zero to %count step %one {',
              '        %base = arith.muli %outer, %outer_pitch : index',
              '        %out_base = arith.muli %outer, %inner : index',
              '        scf.for %position = %zero to %inner step %one {']

    def lane_address(prefix):
        """Fold-body lines computing %{prefix}address (and %{prefix}invalid when padded); window pooling."""
        body = []
        if flat:
            body += [f'%{prefix}channel = arith.divui %position, %outputs : index',
                     f'%{prefix}local_out = arith.remui %position, %outputs : index',
                     f'%{prefix}channel_base = arith.muli %{prefix}channel, %plane : index',
                     f'%{prefix}plane_base = arith.addi %base, %{prefix}channel_base : index']
            out_index, plane_base = f'%{prefix}local_out', f'%{prefix}plane_base'
        else:
            out_index, plane_base = '%position', '%base'
        body += [f'%{prefix}row = arith.divui {out_index}, %output_width : index',
                 f'%{prefix}column = arith.remui {out_index}, %output_width : index',
                 f'%{prefix}lane_row = arith.divui %lane, %window_width : index',
                 f'%{prefix}lane_column = arith.remui %lane, %window_width : index',
                 f'%{prefix}start_h = arith.muli %{prefix}row, %stride_h : index',
                 f'%{prefix}start_w = arith.muli %{prefix}column, %stride_w : index',
                 f'%{prefix}offset_h = arith.muli %{prefix}lane_row, %dilation_h : index',
                 f'%{prefix}offset_w = arith.muli %{prefix}lane_column, %dilation_w : index',
                 f'%{prefix}y = arith.addi %{prefix}start_h, %{prefix}offset_h : index',
                 f'%{prefix}x = arith.addi %{prefix}start_w, %{prefix}offset_w : index']
        if notes['padded']:
            body += [f'%{prefix}biased_h = arith.addi %{prefix}y, %bias_h : index',
                     f'%{prefix}biased_w = arith.addi %{prefix}x, %bias_w : index',
                     f'%{prefix}safe_h = arith.remui %{prefix}biased_h, %height : index',
                     f'%{prefix}safe_w = arith.remui %{prefix}biased_w, %width : index',
                     f'%{prefix}safe_row = arith.muli %{prefix}safe_h, %width : index',
                     f'%{prefix}local = arith.addi %{prefix}safe_row, %{prefix}safe_w : index',
                     f'%{prefix}address = arith.addi {plane_base}, %{prefix}local : index',
                     f'%{prefix}top_pad = arith.cmpi ult, %{prefix}biased_h, %height : index',
                     f'%{prefix}bottom_pad = arith.cmpi uge, %{prefix}biased_h, %twice_height : index',
                     f'%{prefix}left_pad = arith.cmpi ult, %{prefix}biased_w, %width : index',
                     f'%{prefix}right_pad = arith.cmpi uge, %{prefix}biased_w, %twice_width : index',
                     f'%{prefix}invalid_h = arith.ori %{prefix}top_pad, %{prefix}bottom_pad : i1',
                     f'%{prefix}invalid_w = arith.ori %{prefix}left_pad, %{prefix}right_pad : i1',
                     f'%{prefix}invalid = arith.ori %{prefix}invalid_h, %{prefix}invalid_w : i1']
        else:
            body += [f'%{prefix}row_base = arith.muli %{prefix}y, %width : index',
                     f'%{prefix}local = arith.addi %{prefix}row_base, %{prefix}x : index',
                     f'%{prefix}address = arith.addi {plane_base}, %{prefix}local : index']
        return body

    if kind == 'max':
        body = lane_address('')
        body.append(f'%loaded = memref.load %input[%address] : {memref_in}')
        if notes['padded']:
            body.append('%v = arith.select %invalid, %neg_inf, %loaded : f32')
        value = '%v' if notes['padded'] else '%loaded'
        body += ['%acc_ordered = arith.cmpf ole, %acc, %acc : f32',
                 f'%keep_acc = arith.cmpf ole, {value}, %acc : f32',
                 f'%picked = arith.select %keep_acc, %acc, {value} : f32',
                 '%retain_nan = arith.select %acc_ordered, %picked, %acc : f32',
                 f'%v_ordered = arith.cmpf ole, {value}, {value} : f32',
                 f'%next = arith.select %v_ordered, %retain_nan, {value} : f32', 'scf.yield %next : f32']
        lines.append('          %result = scf.for %lane = %zero to %window_count step %one iter_args(%acc = %neg_inf) -> (f32) {')
        lines += [f'            {line}' for line in body]
        lines.append('          }')
    elif kind == 'avg':
        body = lane_address('')
        body += [f'%loaded = memref.load %input[%address] : {memref_in}', '%next = arith.addf %acc, %loaded : f32',
                 'scf.yield %next : f32']
        lines.append('          %sum = scf.for %lane = %zero to %window_count step %one iter_args(%acc = %zero_float) -> (f32) {')
        lines += [f'            {line}' for line in body]
        lines += ['          }', '          %result = arith.divf %sum, %divisor : f32']
    else:
        # k = i0 * size(d1) + i1 over the listed dims (d0, d1): the last listed dimension is the fastest.
        fast, slow = ('row', 'column') if notes['columns_first'] else ('column', 'row')
        body = ['%channel_base = arith.muli %position, %plane : index',
                '%plane_base = arith.addi %base, %channel_base : index',
                f'%{slow} = arith.divui %lane, %lane_major : index',
                f'%{fast} = arith.remui %lane, %lane_major : index',
                '%row_base = arith.muli %row, %width : index',
                '%local = arith.addi %row_base, %column : index',
                '%address = arith.addi %plane_base, %local : index',
                f'%loaded = memref.load %input[%address] : {memref_in}', '%next = arith.addf %acc, %loaded : f32',
                'scf.yield %next : f32']
        lines.append('          %sum = scf.for %lane = %zero to %plane step %one iter_args(%acc = %zero_float) -> (f32) {')
        lines += [f'            {line}' for line in body]
        lines += ['          }', '          %result = arith.divf %sum, %divisor : f32']
    lines += ['          %out_index = arith.addi %out_base, %position : index',
              f'          memref.store %result, %output[%out_index] : {memref_out}']
    if indices:
        body = lane_address('i_')
        body.append(f'%i_loaded = memref.load %input[%i_address] : {memref_in}')
        body += ['%i_nan = arith.cmpf uno, %i_loaded, %i_loaded : f32',
                 '%i_unset = arith.cmpi eq, %iacc, %unset : i64',
                 '%i_below = arith.cmpf ole, %i_loaded, %result : f32',
                 '%i_above = arith.cmpf ole, %result, %i_loaded : f32',
                 '%i_equal = arith.andi %i_below, %i_above : i1',
                 '%i_first = arith.andi %i_unset, %i_equal : i1',
                 '%i_take = arith.ori %i_nan, %i_first : i1']
        if notes['padded']:
            body += ['%i_low_h = arith.cmpi uge, %i_biased_h, %height : index',
                     '%i_high_h = arith.cmpi ult, %i_biased_h, %twice_height : index',
                     '%i_low_w = arith.cmpi uge, %i_biased_w, %width : index',
                     '%i_high_w = arith.cmpi ult, %i_biased_w, %twice_width : index',
                     '%i_valid_h = arith.andi %i_low_h, %i_high_h : i1',
                     '%i_valid_w = arith.andi %i_low_w, %i_high_w : i1',
                     '%i_valid = arith.andi %i_valid_h, %i_valid_w : i1',
                     '%i_pick = arith.andi %i_valid, %i_take : i1']
            take = '%i_pick'
        else:
            take = '%i_take'
        # The in-plane index y*W + x of the lane (mathematical coordinates; valid lanes only).
        if notes['padded']:
            body += ['%i_true_h = arith.subi %i_biased_h, %height : index',
                     '%i_true_w = arith.subi %i_biased_w, %width : index',
                     '%i_true_row = arith.muli %i_true_h, %width : index',
                     '%i_flat = arith.addi %i_true_row, %i_true_w : index']
        else:
            body += ['%i_flat = arith.addi %i_row_base, %i_x : index']
        body += ['%i_word = arith.index_castui %i_flat : index to i64',
                 f'%i_next = arith.select {take}, %i_word, %iacc : i64', 'scf.yield %i_next : i64']
        lines.append('          %index = scf.for %lane = %zero to %window_count step %one iter_args(%iacc = %unset) -> (i64) {')
        lines += [f'            {line}' for line in body]
        lines += ['          }', f'          memref.store %index, %indices[%out_index] : memref<{total_out}xi64>']
    lines += ['        }', '      }', '      gpu.return']
    text = ('module attributes {gpu.container_module} {\n  gpu.module @device {\n'
            f'    gpu.func @pool({", ".join(words)}, %count: index) kernel {{\n' + '\n'.join(lines) +
            '\n    }\n  }\n}\n')
    buffers = [(4 * total_in, False, False), (4 * total_out, True, False)] + ([(8 * total_out, True, True)] if indices else [])
    return text.encode(), site, buffers


def contract(buffers, outer):
    return {'schema': 'kcert.source-contract/v1',
            'buffers': [{'argument': i, 'alignment': 8 if wide else 4, 'readable': i == 0, 'writable': written,
                         'initialized': [{'start': ['view_offset', i], 'length': ['constant', size]}] if i == 0 else []}
                        for i, (size, written, wide) in enumerate(buffers)],
            'scalars': [{'argument': len(buffers), 'lower': 0, 'upper': outer}],
            'separations': [[i, j] for i in range(len(buffers)) for j in range(i + 1, len(buffers))]}


# ---------------------------------------------------------------- plans

def baseline_plan(notes):
    """Tiled output folds, a block sized to the inner extent, every plane group resident; narrowed 32-bit lane
    arithmetic, the compact exact max, and a window-fold unroll hint (the Level 1 MaxPool2d schedule)."""
    # Small planes (e.g. a 7x7 window over a 7x7 input: one output per plane) would leave most threads of a block
    # idle; their baseline maps whole images instead.
    small = notes['oh'] * notes['ow'] < 64 and notes['c'] > 1
    layout = 'flat' if notes['op'] == 'mean' or small else 'plane'
    outer, inner = extents(notes, layout)
    block = next((b for b in (32, 64, 128, 256) if b >= inner), 256)
    tiles = min(math.ceil(inner / block), 64)
    groups = max(1, min(outer, GRID_LIMIT // tiles, 8192 // tiles if tiles > 1 else outer))
    lanes = notes['h'] * notes['w'] if notes['op'] == 'mean' else notes['window'][0] * notes['window'][1]
    return {'kind': 'pool', 'layout': layout, 'map': 'tiled', 'groups': groups, 'block': block, 'tiles': tiles,
            'launch': 'static_launch', 'narrow': True, 'omax': notes['op'] == 'max',
            'unroll': max(u for u in UNROLLS if u <= lanes) if lanes > 1 else 0, 'out_unroll': 0}


def steps(notes, plan, site):
    fold = [site, 2, 0]
    result = []
    if plan['narrow']:
        result.append(('index.narrow_readonly', fold, [32], []))
    if plan['omax']:
        result.append(('floating.ordered_max', fold, [], []))
    if plan['unroll']:
        result.append(('loop.unroll_hint', fold, [plan['unroll']], []))
    if plan['out_unroll']:
        result.append(('loop.unroll_hint', [site, 2], [plan['out_unroll']], []))
    if plan['map'] == 'tiled':
        result.append(('loop.map_output_folds_tiled', [site], [plan['groups'], plan['block'], plan['tiles']],
                       [plan['launch']] if plan['launch'] else []))
    else:
        result.append(('loop.map_output_folds', [site], [plan['groups'], plan['block']], []))
    return result


def stage_kernel(notes, plan, x, out, indices=None):
    if plan['layout'] == 'flat' and notes['op'] != 'mean' and notes['c'] == 1:
        raise lower.Unsupported('pool', 'flat layout of one channel')
    text, site, buffers = source(notes, plan['layout'])
    outer, _ = extents(notes, plan['layout'])
    arguments = [('buffer', *x), ('buffer', *out)] + ([('buffer', *indices)] if indices else []) + [('integer', outer)]
    return lower.Kernel(family=FAMILY, source=text, contract=contract(buffers, outer),
                        witness=lower.witness([(size, written) for size, written, _ in buffers], [outer]),
                        steps=steps(notes, plan, site), arguments=arguments, notes=dict(notes))


def info(kernel):
    buffers = [a[1:] for a in kernel.arguments if a[0] == 'buffer']
    notes = {k: v for k, v in kernel.notes.items() if k != 'recipe'}
    names = getattr(kernel, 'values', [])     # the node's output value names (not a shape note)
    result = {'family': FAMILY, **notes, 'x': buffers[0], 'out': buffers[1],
              'out_elements': notes['n'] * notes['c'] * notes['oh'] * notes['ow'],
              'unwritten': names[1:] if notes['op'] == 'max' and not notes.get('indices') else []}
    if notes['op'] == 'max' and notes.get('indices'):
        result['indices_out'] = buffers[2]
    return result


def baseline(info):
    return baseline_plan(info)


def kernels(info, plan, tail, out):
    if tail:
        raise lower.Unsupported('pool', 'fused elementwise tails')
    notes = {k: v for k, v in info.items() if k not in ('family', 'x', 'out', 'out_elements', 'unwritten', 'indices_out')}
    if plan['map'] == 'split':
        if notes['op'] != 'mean':
            raise lower.Unsupported('pool', 'split plan of a window pooling')
        import family_reduce
        return family_reduce.split_kernels(mean_reduce_notes(notes), plan, info['x'], out)
    return [stage_kernel(notes, plan, info['x'], out, info.get('indices_out'))], {}


def mean_reduce_notes(info):
    """A global mean pooling stage as family_reduce notes: N*C rows of H*W contiguous words (one merged outer
    dimension, the reduced run at stride 1)."""
    rows, k = info['n'] * info['c'], info['h'] * info['w']
    return {'op': 'mean', 'outer': rows, 'inner': 1, 'k': k, 'od': [[rows, k]], 'id': [], 'sk': 1, 'extent': rows * k}


def split_plans(info):
    """The 'split' moves of a global mean pooling stage (#1471); none for max and average pooling."""
    if info['op'] != 'mean':
        return []
    import family_reduce
    return [{'kind': 'pool', 'map': 'split', **p} for p in family_reduce.split_mean_plans(mean_reduce_notes(info))]


def numerics(plan):
    return 'reordered' if plan['map'] == 'split' else 'ordered'


def moves(info, plan, tf32):
    """One parameter changed: block, tiles, groups, launch mode, mapping pass, layout, unroll hints, narrowing,
    the compact max; for a global mean also the 'split' plans (#1471), and from a split plan the other splits and
    the baseline."""
    splits = split_plans(info)
    if plan['map'] == 'split':
        return [copy.deepcopy(p) for p in splits + [baseline_plan(info)] if p != plan]
    result = []
    outer, inner = extents(info, plan['layout'])

    def fit(p):
        o, i = extents(info, p['layout'])
        p = dict(p)
        if p['map'] == 'tiled':
            p['tiles'] = max(1, min(p['tiles'], math.ceil(i / p['block'])))
            p['groups'] = max(1, min(p['groups'], o, GRID_LIMIT // p['tiles']))
        else:
            p['groups'] = max(1, min(p['groups'], o, GRID_LIMIT))
        return p

    for b in BLOCKS:
        if b != plan['block'] and (b <= 2 * inner or b == 32):
            result.append(fit(dict(plan, block=b)))
    if plan['map'] == 'tiled':
        full = math.ceil(inner / plan['block'])
        for t in sorted({1, 2, 4, 8, 16, 32, full}):
            if t != plan['tiles'] and t <= full:
                result.append(fit(dict(plan, tiles=t, groups=max(1, min(outer, GRID_LIMIT // t, plan['groups'] * plan['tiles'] // t)))))
        for launch in ('static_launch', ''):
            if launch != plan['launch']:
                result.append(dict(plan, launch=launch))
        result.append(fit(dict(plan, map='folds', launch='', groups=min(outer, GRID_LIMIT))))
    else:
        result.append(fit(dict(plan, map='tiled', tiles=math.ceil(inner / plan['block']), launch='static_launch')))
    # exact divisors of outer too (#13, 2026-11-30): with 8192 planes, fit() clamps groups to GRID_LIMIT // 16 = 4095
    # at tiles = 16, leaving a 2-plane straggler wave; 4096 (at 8 tiles) and 2048 (at 16) divide the planes evenly
    for g in sorted({outer, 216, 432, 864, 1728, 3456, 6912} | {outer // d for d in (2, 4, 8) if outer % d == 0}):
        if g <= outer and g != plan['groups']:
            result.append(fit(dict(plan, groups=g)))
    if info['op'] != 'mean' and info['c'] > 1:
        other = 'flat' if plan['layout'] == 'plane' else 'plane'
        o, i = extents(info, other)
        block = next((b for b in (32, 64, 128, 256) if b >= i), 256)
        tiles = min(math.ceil(i / block), 64)
        result.append(dict(plan, layout=other, map='tiled', block=block, tiles=tiles, launch='static_launch',
                           groups=max(1, min(o, GRID_LIMIT // tiles, 8192 // tiles if tiles > 1 else o))))
    lanes = info['h'] * info['w'] if info['op'] == 'mean' else info['window'][0] * info['window'][1]
    for u in UNROLLS:
        if u != plan['unroll'] and u <= lanes:
            result.append(dict(plan, unroll=u))
    result.append(dict(plan, out_unroll=0 if plan['out_unroll'] else 2))
    result.append(dict(plan, narrow=not plan['narrow']))
    if info['op'] == 'max':
        result.append(dict(plan, omax=not plan['omax']))
    result += splits
    unique = []
    for p in result:
        if p != plan and p not in unique:
            unique.append(p)
    return [copy.deepcopy(p) for p in unique]
