"""Stage source generators of the #486 normalization chains (KernelBench L2 #15 and #79).

The forms are those of the #481 normalization stages (kernelbench_l2_common/norms.py): the output-fold form of
`loop.map_output_folds(_tiled)` (a caller-scalar row loop, an owner loop and an ordered fold from +0 or -inf)
and the flat form of `loop.parallelize`. The additions are:

- a per-element prologue of per-channel operands (`prologue`, [(op, view)]: `addf` bias, `mulf` multiplier), in
  the shift and the moments of a group, so that the statistics are those of the prologue's words;
- `channel_fold`: a fold over the channels of one position with per-channel operands loaded at the lane (#79's
  `max(dim=1)` after the normalization);
- `phase_*`: reads of the phase-stacked transposed-convolution workspace of #15 at the logical NCDHW position.

Every operation is one nearest-even FP32 operation fixed by the source; no pass reorders it.
"""
from __future__ import annotations
from math import prod

from bench.kernelbench.l2.common.sources import Text, f32, _apply, NEG_INF


def _index(v):
    return f'arith.constant {v} : index'


def _module(name, args, body):
    return f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @{name}({", ".join(args)}) kernel {{
{body}      gpu.return
    }}
  }}
}}
'''.encode()


def _prologue_loads(t, prologue, channel, channels):
    operands = {}
    for _, view in prologue:
        if view not in operands:
            operands[view] = t.op(f'{view}_value', f'memref.load %{view}[{channel}] : memref<{channels}xf32>')
    return operands


def first_shift(name, *, groups, group_stride, inputs, channels, prologue):
    """k[g] = prologue(x[g * group_stride]) with the operands of channel g mod channels: the group's first
    element after the prologue, as a one-term fold from +0 (0 + v is v for every non-zero v; the shift is any
    word, so the sign of a zero shift does not matter). Arguments: x, prologue views, k, groups."""
    root = Text(6)
    for n, v in (('zero', 0), ('one', 1), ('group_stride', group_stride), ('channels', channels)):
        root.op(n, _index(v))
    root.op('initial', 'arith.constant 0.0 : f32')
    sites = len(root.lines)
    row = Text(8)
    row.op('base', 'arith.muli %g, %group_stride : index')
    row.op('channel', 'arith.remui %g, %channels : index')
    fold = Text(12)
    operands = _prologue_loads(fold, prologue, '%channel', channels)
    fold.op('index', 'arith.addi %base, %t : index')
    v = fold.op('v', f'memref.load %x[%index] : memref<{inputs}xf32>')
    v = _apply(fold, [(op, view) for op, view in prologue], v, operands, 'pro')
    fold.op('next', f'arith.addf %acc, {v} : f32')
    views = list(dict.fromkeys(view for _, view in prologue))
    args = [f'%x: memref<{inputs}xf32>'] + [f'%{v}: memref<{channels}xf32>' for v in views] + \
        [f'%shift_k: memref<{groups}xf32>', '%groups: index']
    body = f'''{root.text()}      scf.for %g = %zero to %groups step %one {{
{row.text()}        scf.for %slot = %zero to %one step %one {{
          %first = scf.for %t = %zero to %one step %one iter_args(%acc = %initial) -> (f32) {{
{fold.text()}            scf.yield %next : f32
          }}
          %out_index = arith.addi %g, %slot : index
          memref.store %first, %shift_k[%out_index] : memref<{groups}xf32>
        }}
      }}
'''
    view_list = [(inputs, False)] + [(channels, False)] * len(views) + [(groups, True)]
    return _module(name, args, body), view_list, {'map_site': [sites], 'fold_site': [sites, len(row.lines), 0]}


def prologue_moments(name, *, groups, owners, group_stride, count, pitch, inputs, channels, prologue):
    """Two-carry folds of group g (2 index digits of owners: [owners] contiguous words at pitch 1, folded over
    `count` rows of pitch `pitch`): owner j folds, from +0 in increasing k, `d = prologue(x[g*group_stride + j +
    k*pitch]) - k[g]`, carries `+= d` and `+= d*d`, with the operands of channel g mod channels. Owner (g, j)
    stores both carries at g*owners + j. Arguments: x, prologue views, k, s1, s2, groups."""
    root = Text(6)
    for n, v in (('zero', 0), ('one', 1), ('owners', owners), ('count', count), ('pitch', pitch),
                 ('group_stride', group_stride), ('channels', channels)):
        root.op(n, _index(v))
    root.op('initial', 'arith.constant 0.0 : f32')
    sites = len(root.lines)
    row = Text(8)
    row.op('out_base', 'arith.muli %g, %owners : index')
    row.op('gbase', 'arith.muli %g, %group_stride : index')
    row.op('channel', 'arith.remui %g, %channels : index')
    col = Text(10)
    col.op('base', 'arith.addi %gbase, %j : index')
    operands = _prologue_loads(col, prologue, '%channel', channels)
    col.op('shift', f'memref.load %shift_k[%g] : memref<{groups}xf32>')
    fold = Text(12)
    fold.op('offset', 'arith.muli %k, %pitch : index')
    fold.op('index', 'arith.addi %base, %offset : index')
    v = fold.op('v', f'memref.load %x[%index] : memref<{inputs}xf32>')
    v = _apply(fold, prologue, v, operands, 'pro')
    fold.op('d', f'arith.subf {v}, %shift : f32')
    fold.op('q', 'arith.mulf %d, %d : f32')
    fold.op('a_next', 'arith.addf %a, %d : f32')
    fold.op('b_next', 'arith.addf %bb, %q : f32')
    outputs = groups * owners
    views = list(dict.fromkeys(view for _, view in prologue))
    args = [f'%x: memref<{inputs}xf32>'] + [f'%{v}: memref<{channels}xf32>' for v in views] + \
        [f'%shift_k: memref<{groups}xf32>', f'%s1: memref<{outputs}xf32>', f'%s2: memref<{outputs}xf32>', '%groups: index']
    body = f'''{root.text()}      scf.for %g = %zero to %groups step %one {{
{row.text()}        scf.for %j = %zero to %owners step %one {{
{col.text()}          %u1, %u2 = scf.for %k = %zero to %count step %one iter_args(%a = %initial, %bb = %initial) -> (f32, f32) {{
{fold.text()}            scf.yield %a_next, %b_next : f32, f32
          }}
          %out_index = arith.addi %out_base, %j : index
          memref.store %u1, %s1[%out_index] : memref<{outputs}xf32>
          memref.store %u2, %s2[%out_index] : memref<{outputs}xf32>
        }}
      }}
'''
    view_list = [(inputs, False)] + [(channels, False)] * len(views) + [(groups, False), (outputs, True), (outputs, True)]
    return _module(name, args, body), view_list, {'map_site': [sites], 'fold_site': [sites, len(row.lines), len(col.lines)],
                                                  'owners': owners, 'outputs': outputs}


def channel_fold(name, *, rows, channels, plane, prologue, fold='max', constants=()):
    """out[r*plane + s] = fold over c < channels (from -inf, PyTorch's NaN-keeping max) of
    prologue(x[(r*channels + c)*plane + s]), where the prologue's operands are loaded per lane: [channels] views
    at c and [rows*channels] views (group statistics) at r*channels + c. `prologue` is [(op, operand)] with
    operands named in `lane_views` (per channel), `group_views` (per (r, c)) or `constants`.
    Arguments: x, channel views, group views, out, rows."""
    lane_views = list(dict.fromkeys(v for op, v in prologue if isinstance(v, str) and v.startswith('c:')))
    group_views = list(dict.fromkeys(v for op, v in prologue if isinstance(v, str) and v.startswith('g:')))
    inputs, outputs, groups = rows * channels * plane, rows * plane, rows * channels
    root = Text(6)
    for n, v in (('zero', 0), ('one', 1), ('channels', channels), ('plane', plane),
                 ('row_stride', channels * plane)):
        root.op(n, _index(v))
    operands = {}
    for cname, value in constants:
        operands[cname] = root.op(f'c_{cname}', f'arith.constant {f32(value)} : f32')
    if fold != 'max':
        raise ValueError(fold)
    start = root.op('initial', f'arith.constant {NEG_INF} : f32')
    sites = len(root.lines)
    row = Text(8)
    row.op('base', 'arith.muli %r, %row_stride : index')
    row.op('out_base', 'arith.muli %r, %plane : index')
    row.op('group_base', 'arith.muli %r, %channels : index')
    lane = Text(12)
    lane.op('offset', 'arith.muli %c, %plane : index')
    lane.op('row_index', 'arith.addi %base, %offset : index')
    lane.op('index', 'arith.addi %row_index, %s : index')
    lane.op('group', 'arith.addi %group_base, %c : index')
    for v in lane_views:
        operands[v] = lane.op(f'{v[2:]}_value', f'memref.load %{v[2:]}[%c] : memref<{channels}xf32>')
    for v in group_views:
        operands[v] = lane.op(f'{v[2:]}_value', f'memref.load %{v[2:]}[%group] : memref<{groups}xf32>')
    value = lane.op('x', f'memref.load %input[%index] : memref<{inputs}xf32>')
    value = _apply(lane, prologue, value, operands, 'pre')
    acc_ordered = lane.op('acc_ordered', 'arith.cmpf ole, %acc, %acc : f32')
    keep = lane.op('keep_acc', f'arith.cmpf ole, {value}, %acc : f32')
    picked = lane.op('picked', f'arith.select {keep}, %acc, {value} : f32')
    retain = lane.op('retain_nan', f'arith.select {acc_ordered}, {picked}, %acc : f32')
    ordered = lane.op('x_ordered', f'arith.cmpf ole, {value}, {value} : f32')
    nxt = lane.op('next', f'arith.select {ordered}, {retain}, {value} : f32')
    args = [f'%input: memref<{inputs}xf32>'] + [f'%{v[2:]}: memref<{channels}xf32>' for v in lane_views] + \
        [f'%{v[2:]}: memref<{groups}xf32>' for v in group_views] + [f'%output: memref<{outputs}xf32>', '%rows: index']
    body = f'''{root.text()}      scf.for %r = %zero to %rows step %one {{
{row.text()}        scf.for %s = %zero to %plane step %one {{
          %folded = scf.for %c = %zero to %channels step %one iter_args(%acc = {start}) -> (f32) {{
{lane.text()}            scf.yield {nxt} : f32
          }}
          %out_index = arith.addi %out_base, %s : index
          memref.store %folded, %output[%out_index] : memref<{outputs}xf32>
        }}
      }}
'''
    view_list = [(inputs, False)] + [(channels, False)] * len(lane_views) + [(groups, False)] * len(group_views) + \
        [(outputs, True)]
    return _module(name, args, body), view_list, {'map_site': [sites], 'fold_site': [sites, len(row.lines), 0],
                                                  'outputs': outputs, 'lane_views': [v[2:] for v in lane_views],
                                                  'group_views': [v[2:] for v in group_views]}
