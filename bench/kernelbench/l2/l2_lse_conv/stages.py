"""Stage source generators of the #498 conv logsumexp chains that the shared Level 2 generators do not cover.

- `flat_map`: `out[i] = ops(input[i])` in the flat form of `loop.parallelize`, with per-channel and per-group
  operands (#92's GroupNorm, tanh, hardswish and residual words, written once for the channel logsumexp);
- `dot_fold`: `out[r*columns + c] = epilogue(sum_{k<count} a[r*count + k] * b[k*columns + c])`, the products
  `arith.mulf` and the sum from +0 in increasing `k` (`arith.addf`), in the output-fold form of
  `loop.map_output_folds`; the epilogue's operands are constants and [columns] views loaded at `c` (#42's
  `S W` product of the plane sums and the tap sums).

Every operation is one nearest-even FP32 operation fixed by the source; no pass reorders it.
"""
from __future__ import annotations

from bench.kernelbench.l2.common.sources import Text, f32, _apply


def flat_map(name, *, words, plane, channels, ops, constants=(), group_words=None):
    """`out[i] = ops(input[i])` for every `i < count` (the last argument), in the flat form of `loop.parallelize`:
    operands `'c:v'` are [channels] views loaded at `(i / plane) mod channels`, `'g:v'` are [words / group_words]
    views loaded at `i / group_words`, other names are constants or saved values (`sources._apply`).
    Arguments: input, channel views, group views, out, count."""
    def named(prefix):
        found = []
        for _, operand in ops:
            for item in (operand if isinstance(operand, tuple) else (operand,)):
                if isinstance(item, str) and item.startswith(prefix) and item not in found:
                    found.append(item)
        return found
    lane_views, group_views = named('c:'), named('g:')
    groups = words // group_words if group_views else 0
    i = lambda v: f'arith.constant {v} : index'
    root = Text(6)
    root.op('zero', i(0))
    root.op('one', i(1))
    root.op('plane', i(plane))
    root.op('channels', i(channels))
    if group_views:
        root.op('group_words', i(group_words))
    operands = {}
    for cname, value in constants:
        operands[cname] = root.op(f'c_{cname}', f'arith.constant {f32(value)} : f32')
    sites = len(root.lines)
    body = Text(8)
    if lane_views:
        body.op('row', 'arith.divui %i, %plane : index')
        body.op('channel', 'arith.remui %row, %channels : index')
    if group_views:
        body.op('group', 'arith.divui %i, %group_words : index')
    for v in lane_views:
        operands[v] = body.op(f'{v[2:]}_value', f'memref.load %{v[2:]}[%channel] : memref<{channels}xf32>')
    for v in group_views:
        operands[v] = body.op(f'{v[2:]}_value', f'memref.load %{v[2:]}[%group] : memref<{groups}xf32>')
    value = body.op('x', f'memref.load %input[%i] : memref<{words}xf32>')
    value = _apply(body, ops, value, operands, 'op')
    body.raw(f'memref.store {value}, %output[%i] : memref<{words}xf32>')
    args = [f'%input: memref<{words}xf32>'] + [f'%{v[2:]}: memref<{channels}xf32>' for v in lane_views] + \
        [f'%{v[2:]}: memref<{groups}xf32>' for v in group_views] + [f'%output: memref<{words}xf32>', '%count: index']
    text = f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @{name}({", ".join(args)}) kernel {{
{root.text()}      scf.for %i = %zero to %count step %one {{
{body.text()}      }}
      gpu.return
    }}
  }}
}}
'''
    views = [(words, False)] + [(channels, False)] * len(lane_views) + [(groups, False)] * len(group_views) + \
        [(words, True)]
    return text.encode(), views, {'site': sites, 'lane_views': [v[2:] for v in lane_views],
                                  'group_views': [v[2:] for v in group_views]}


def dot_fold(name, *, rows, columns, count, epilogue=(), constants=()):
    """Arguments: a [rows*count], b [count*columns], column views, out [rows*columns], rows."""
    column_views = []
    for _, operand in epilogue:
        for item in (operand if isinstance(operand, tuple) else (operand,)):
            if isinstance(item, str) and item.startswith('c:') and item not in column_views:
                column_views.append(item)
    i = lambda v: f'arith.constant {v} : index'
    root = Text(6)
    for n, v in (('zero', 0), ('one', 1), ('columns', columns), ('count', count)):
        root.op(n, i(v))
    operands = {}
    for cname, value in constants:
        operands[cname] = root.op(f'c_{cname}', f'arith.constant {f32(value)} : f32')
    root.op('initial', 'arith.constant 0.0 : f32')
    sites = len(root.lines)
    tail = Text(10)
    for v in column_views:
        operands[v] = tail.op(f'{v[2:]}_value', f'memref.load %{v[2:]}[%column] : memref<{columns}xf32>')
    result = _apply(tail, epilogue, '%folded', operands, 'post')
    tail.op('out_index', 'arith.addi %out_base, %column : index')
    outputs = rows * columns
    tail.raw(f'memref.store {result}, %output[%out_index] : memref<{outputs}xf32>')
    a_words, b_words = rows * count, count * columns
    args = [f'%a: memref<{a_words}xf32>', f'%b: memref<{b_words}xf32>'] + \
        [f'%{v[2:]}: memref<{columns}xf32>' for v in column_views] + [f'%output: memref<{outputs}xf32>', '%rows: index']
    text = f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @{name}({", ".join(args)}) kernel {{
{root.text()}      scf.for %r = %zero to %rows step %one {{
        %a_base = arith.muli %r, %count : index
        %out_base = arith.muli %r, %columns : index
        scf.for %column = %zero to %columns step %one {{
          %folded = scf.for %k = %zero to %count step %one iter_args(%acc = %initial) -> (f32) {{
            %a_index = arith.addi %a_base, %k : index
            %b_row = arith.muli %k, %columns : index
            %b_index = arith.addi %b_row, %column : index
            %x = memref.load %a[%a_index] : memref<{a_words}xf32>
            %y = memref.load %b[%b_index] : memref<{b_words}xf32>
            %product = arith.mulf %x, %y : f32
            %next = arith.addf %acc, %product : f32
            scf.yield %next : f32
          }}
{tail.text()}        }}
      }}
      gpu.return
    }}
  }}
}}
'''
    views = [(a_words, False), (b_words, False)] + [(columns, False)] * len(column_views) + [(outputs, True)]
    return text.encode(), views, {'map_site': [sites], 'fold_site': [sites, 2, 0], 'outputs': outputs,
                                  'column_views': [v[2:] for v in column_views]}


def pool_lse(name, *, rows, channels, plane, epilogue=(), constants=()):
    """#43's max pool folded into the channel logsumexp (#544): for row `r` (a batch) and pooled position `s` of the
    [D/2, H/2, W/2] grid, with `v_c` the ordered window maximum of `sources.window_pool` (fold 'max', 2 x 2 x 2,
    PyTorch's rule: from -inf, a NaN is kept, lanes row-major over (d, h, w)) of
    `input[(r*channels + c)*DHW + window lane] + conv_bias[c]`, the ordered max `m` of the `v_c` and the ordered FP32
    sum `S` from +0 of `exp(v_c - m)` (recomputing `v_c`), then `out[r*positions + s] = epilogue(log(S) + m)`.
    These are the operations, order and declared approximations of `reductions.channel_lse` applied to the words
    `sources.window_pool` stores, so every output word equals the word of the unfused pool and lse stages.
    Arguments: input, conv_bias, output, rows."""
    from bench.kernelbench.l2.common.reductions import EXP, LOG
    from bench.kernelbench.l2.common.sources import NEG_INF
    D, H, W = plane
    if D % 2 or H % 2 or W % 2:
        raise ValueError('the fused form needs even extents')
    PD, PH, PW = D // 2, H // 2, W // 2
    words, positions = D * H * W, PD * PH * PW
    inputs, outputs = rows * channels * words, rows * positions
    lanes = [ld * H * W + lh * W + lw for ld in range(2) for lh in range(2) for lw in range(2)]
    i = lambda v: f'arith.constant {v} : index'
    root = Text(6)
    for n, v in (('zero', 0), ('one', 1), ('channels', channels), ('positions', positions), ('plane', words),
                 ('row_stride', channels * words), ('pooled_hw', PH * PW), ('pooled_w', PW), ('step_d', 2 * H * W),
                 ('step_h', 2 * W), ('step_w', 2)):
        root.op(n, i(v))
    for k, off in enumerate(lanes[1:], start=1):
        root.op(f'lane_{k}', i(off))
    constant_operands = {}
    for cname, value in constants:
        constant_operands[cname] = root.op(f'c_{cname}', f'arith.constant {f32(value)} : f32')
    root.op('zero_float', 'arith.constant 0.0 : f32')
    root.op('negative_infinity', f'arith.constant {NEG_INF} : f32')
    sites = len(root.lines)
    row = Text(8)
    row.op('base', 'arith.muli %r, %row_stride : index')
    row.op('out_base', 'arith.muli %r, %positions : index')
    col = Text(10)
    col.op('out_d', 'arith.divui %s, %pooled_hw : index')
    col.op('out_rest', 'arith.remui %s, %pooled_hw : index')
    col.op('out_h', 'arith.divui %out_rest, %pooled_w : index')
    col.op('out_w', 'arith.remui %out_rest, %pooled_w : index')
    col.op('start_d', 'arith.muli %out_d, %step_d : index')
    col.op('start_h', 'arith.muli %out_h, %step_h : index')
    col.op('start_w', 'arith.muli %out_w, %step_w : index')
    col.op('start_dh', 'arith.addi %start_d, %start_h : index')
    col.op('window', 'arith.addi %start_dh, %start_w : index')
    col.op('column_base', 'arith.addi %base, %window : index')

    def lane(tag):
        t = Text(12)
        t.op(f'offset_{tag}', 'arith.muli %c, %plane : index')
        t.op(f'index_{tag}_0', f'arith.addi %column_base, %offset_{tag} : index')
        bias = t.op(f'bias_{tag}', f'memref.load %conv_bias[%c] : memref<{channels}xf32>')
        acc = '%negative_infinity'
        for k in range(8):
            if k:
                t.op(f'index_{tag}_{k}', f'arith.addi %index_{tag}_0, %lane_{k} : index')
            x = t.op(f'x_{tag}_{k}', f'memref.load %input[%index_{tag}_{k}] : memref<{inputs}xf32>')
            value = t.op(f'biased_{tag}_{k}', f'arith.addf {x}, {bias} : f32')
            acc_ordered = t.op(f'acc_ordered_{tag}_{k}', f'arith.cmpf ole, {acc}, {acc} : f32')
            keep = t.op(f'keep_acc_{tag}_{k}', f'arith.cmpf ole, {value}, {acc} : f32')
            picked = t.op(f'picked_{tag}_{k}', f'arith.select {keep}, {acc}, {value} : f32')
            retain = t.op(f'retain_nan_{tag}_{k}', f'arith.select {acc_ordered}, {picked}, {acc} : f32')
            ordered = t.op(f'x_ordered_{tag}_{k}', f'arith.cmpf ole, {value}, {value} : f32')
            acc = t.op(f'pooled_{tag}_{k}', f'arith.select {ordered}, {retain}, {value} : f32')
        return t, acc
    first, v = lane('max')
    first.op('greater', f'arith.cmpf ogt, {v}, %running_max : f32')
    first.op('unordered', f'arith.cmpf uno, {v}, {v} : f32')
    first.op('ordered_max', f'arith.select %greater, {v}, %running_max : f32')
    first.op('next_max', f'arith.select %unordered, {v}, %ordered_max : f32')
    second, v = lane('sum')
    second.op('shifted', f'arith.subf {v}, %maximum : f32')
    second.op('exponential', f'math.exp %shifted {EXP} : f32')
    second.op('next_sum', 'arith.addf %running_sum, %exponential : f32')
    tail = Text(10)
    tail.op('logarithm', f'math.log %sum {LOG} : f32')
    result = tail.op('lse', 'arith.addf %logarithm, %maximum : f32')
    result = _apply(tail, epilogue, result, dict(constant_operands), 'post')
    tail.op('out_index', 'arith.addi %out_base, %s : index')
    tail.raw(f'memref.store {result}, %output[%out_index] : memref<{outputs}xf32>')
    args = [f'%input: memref<{inputs}xf32>', f'%conv_bias: memref<{channels}xf32>', f'%output: memref<{outputs}xf32>',
            '%rows: index']
    text = f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @{name}({", ".join(args)}) kernel {{
{root.text()}      scf.for %r = %zero to %rows step %one {{
{row.text()}        scf.for %s = %zero to %positions step %one {{
{col.text()}          %maximum = scf.for %c = %zero to %channels step %one iter_args(%running_max = %negative_infinity) -> (f32) {{
{first.text()}            scf.yield %next_max : f32
          }}
          %sum = scf.for %c = %zero to %channels step %one iter_args(%running_sum = %zero_float) -> (f32) {{
{second.text()}            scf.yield %next_sum : f32
          }}
{tail.text()}        }}
      }}
      gpu.return
    }}
  }}
}}
'''
    views = [(inputs, False), (channels, False), (outputs, True)]
    return text.encode(), views, {'map_site': [sites], 'max_site': [sites, len(row.lines), len(col.lines)],
                                  'sum_site': [sites, len(row.lines), len(col.lines) + 1], 'outputs': outputs,
                                  'positions': positions}
