"""Reduction stages of Level 2 pipelines (#481): ordered folds with per-row operands, and a softmax over a
strided axis with one store per element (the multi-store form of `loop.map_output_folds_tiled`).

- `row_fold`: out[r*columns + c] = epilogue(fold_k prologue(x[r*row_stride + k*pitch + c])). The prologue and
  epilogue operands are per-row views (`row_views`, indexed by `(r / row_div) mod channels`), per-row slice
  views (`slice_views`, indexed by `r / slice_div`) and literals. Folds: 'sum' (from +0, ordered `addf`),
  'min' (torch.min: from +inf, the first NaN is kept), 'max' (from -inf, the first NaN is kept).
- `column_softmax`: for row `b` and column `c`, the softmax over `width` words at `b*width*P + k*P + c`:
  the ordered max (L1 #365: a larger value or a NaN replaces it, from -inf), the ordered FP32 sum from +0 of
  `exp(x - max)` with the declared `fp32-exp-approx/v1` exponential, and `exp(x_k - max) / sum` stored at
  each of the `width` slots.
- `channel_lse` (#498): the logsumexp over a strided channel axis, `log(sum exp(v - max)) + max` with the
  declared exponential and logarithm, with a per-lane prologue (per-channel, per-group and scalar operands) and
  an epilogue.
"""
from __future__ import annotations

from bench.kernelbench.l2.common.sources import Text, f32, _apply, NEG_INF

POS_INF = '0x7F800000'
EXP = '{kcert.arithmetic = "fp32-exp-approx/v1"}'


def _fold_step(t, kind, value):
    if kind == 'sum':
        return t.op('next', f'arith.addf %acc, {value} : f32')
    if kind == 'min':     # L1 #60's min: keep acc when acc <= x; a NaN accumulator stays
        ordered = t.op('acc_ordered', 'arith.cmpf ole, %acc, %acc : f32')
        keep = t.op('keep_acc', f'arith.cmpf ole, %acc, {value} : f32')
        picked = t.op('picked', f'arith.select {keep}, %acc, {value} : f32')
        return t.op('next', f'arith.select {ordered}, {picked}, %acc : f32')
    if kind == 'max':     # the mirror: keep acc when x <= acc; a NaN accumulator stays
        ordered = t.op('acc_ordered', 'arith.cmpf ole, %acc, %acc : f32')
        keep = t.op('keep_acc', f'arith.cmpf ole, {value}, %acc : f32')
        picked = t.op('picked', f'arith.select {keep}, %acc, {value} : f32')
        return t.op('next', f'arith.select {ordered}, {picked}, %acc : f32')
    raise ValueError(kind)


def row_fold(name, *, rows, columns, count, pitch, row_stride, fold='sum', prologue=(), epilogue=(), row_views=(),
             channels=1, row_div=1, slice_views=(), slice_div=1, slices=None, constants=(), divisor=None, inputs=None):
    """Arguments: input, row views, slice views, output, rows."""
    inputs = inputs or rows * row_stride
    outputs = rows * columns
    slices = slices or (rows // slice_div if slice_views else 0)
    i = lambda v: f'arith.constant {v} : index'
    root = Text(6)
    for n, v in (('zero', 0), ('one', 1), ('columns', columns), ('count', count), ('pitch', pitch),
                 ('row_stride', row_stride)):
        root.op(n, i(v))
    if row_views:
        root.op('channels', i(channels))
        if row_div > 1:
            root.op('row_div', i(row_div))
    if slice_views:
        root.op('slice_div', i(slice_div))
    operands = {}
    for cname, value in constants:
        operands[cname] = root.op(f'c_{cname}', f'arith.constant {f32(value)} : f32')
    start = {'sum': '0.0', 'min': POS_INF, 'max': NEG_INF}[fold]
    root.op('initial', f'arith.constant {start} : f32')
    if divisor is not None:
        operands['__divisor'] = root.op('divisor', f'arith.constant {f32(float(divisor))} : f32')
    sites = len(root.lines)
    row = Text(8)
    row.op('base', 'arith.muli %r, %row_stride : index')
    row.op('out_base', 'arith.muli %r, %columns : index')
    if row_views:
        group = row.op('row_group', 'arith.divui %r, %row_div : index') if row_div > 1 else '%r'
        row.op('channel', f'arith.remui {group}, %channels : index')
    if slice_views:
        row.op('slice', 'arith.divui %r, %slice_div : index')
    col = Text(10)
    for view in row_views:
        operands[view] = col.op(f'{view}_value', f'memref.load %{view}[%channel] : memref<{channels}xf32>')
    for view in slice_views:
        operands[view] = col.op(f'{view}_value', f'memref.load %{view}[%slice] : memref<{slices}xf32>')
    lane = Text(12)
    lane.op('offset', 'arith.muli %k, %pitch : index')
    lane.op('row_index', 'arith.addi %base, %offset : index')
    lane.op('index', 'arith.addi %row_index, %column : index')
    value = lane.op('x', f'memref.load %input[%index] : memref<{inputs}xf32>')
    value = _apply(lane, prologue, value, operands, 'pre')
    nxt = _fold_step(lane, fold, value)
    tail = Text(10)
    result = '%folded'
    if divisor is not None:
        result = tail.op('averaged', 'arith.divf %folded, %divisor : f32')
    result = _apply(tail, epilogue, result, operands, 'post')
    tail.op('out_index', 'arith.addi %out_base, %column : index')
    tail.raw(f'memref.store {result}, %output[%out_index] : memref<{outputs}xf32>')
    args = [f'%input: memref<{inputs}xf32>'] + [f'%{v}: memref<{channels}xf32>' for v in row_views] \
        + [f'%{v}: memref<{slices}xf32>' for v in slice_views] + [f'%output: memref<{outputs}xf32>', '%rows: index']
    text = f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @{name}({", ".join(args)}) kernel {{
{root.text()}      scf.for %r = %zero to %rows step %one {{
{row.text()}        scf.for %column = %zero to %columns step %one {{
{col.text()}          %folded = scf.for %k = %zero to %count step %one iter_args(%acc = %initial) -> (f32) {{
{lane.text()}            scf.yield {nxt} : f32
          }}
{tail.text()}        }}
      }}
      gpu.return
    }}
  }}
}}
'''
    views = [(inputs, False)] + [(channels, False)] * len(row_views) + [(slices, False)] * len(slice_views) \
        + [(outputs, True)]
    return text.encode(), views, {'map_site': [sites], 'fold_site': [sites, len(row.lines), len(col.lines)],
                                  'outputs': outputs}


def column_softmax(name, *, rows, width, columns):
    """Softmax over the `width` axis of [rows, width, columns]; arguments: input, output, rows."""
    words = rows * width * columns
    i = lambda v: f'arith.constant {v} : index'
    root = Text(6)
    for n, v in (('zero', 0), ('one', 1), ('width', width), ('columns', columns), ('row_stride', width * columns)):
        root.op(n, i(v))
    for k in range(width):
        root.op(f'slot_{k}', i(k * columns))
    root.op('zero_float', 'arith.constant 0.0 : f32')
    root.op('negative_infinity', f'arith.constant {NEG_INF} : f32')
    sites = len(root.lines)
    stores = Text(10)
    for k in range(width):
        stores.op(f'slot_base_{k}', f'arith.addi %base, %slot_{k} : index')
        stores.op(f'index_{k}', f'arith.addi %slot_base_{k}, %column : index')
        stores.op(f'x_{k}', f'memref.load %input[%index_{k}] : memref<{words}xf32>')
        stores.op(f'shifted_{k}', f'arith.subf %x_{k}, %maximum : f32')
        stores.op(f'e_{k}', f'math.exp %shifted_{k} {EXP} : f32')
        stores.op(f'y_{k}', f'arith.divf %e_{k}, %sum : f32')
        stores.raw(f'memref.store %y_{k}, %output[%index_{k}] : memref<{words}xf32>')
    text = f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @{name}(%input: memref<{words}xf32>, %output: memref<{words}xf32>, %rows: index) kernel {{
{root.text()}      scf.for %r = %zero to %rows step %one {{
        %base = arith.muli %r, %row_stride : index
        scf.for %column = %zero to %columns step %one {{
          %column_base = arith.addi %base, %column : index
          %maximum = scf.for %k = %zero to %width step %one iter_args(%running_max = %negative_infinity) -> (f32) {{
            %offset = arith.muli %k, %columns : index
            %index = arith.addi %column_base, %offset : index
            %x = memref.load %input[%index] : memref<{words}xf32>
            %greater = arith.cmpf ogt, %x, %running_max : f32
            %unordered = arith.cmpf uno, %x, %x : f32
            %ordered_max = arith.select %greater, %x, %running_max : f32
            %next_max = arith.select %unordered, %x, %ordered_max : f32
            scf.yield %next_max : f32
          }}
          %sum = scf.for %k = %zero to %width step %one iter_args(%running_sum = %zero_float) -> (f32) {{
            %offset = arith.muli %k, %columns : index
            %index = arith.addi %column_base, %offset : index
            %x = memref.load %input[%index] : memref<{words}xf32>
            %shifted = arith.subf %x, %maximum : f32
            %exponential = math.exp %shifted {EXP} : f32
            %next_sum = arith.addf %running_sum, %exponential : f32
            scf.yield %next_sum : f32
          }}
{stores.text()}        }}
      }}
      gpu.return
    }}
  }}
}}
'''
    return text.encode(), [(words, False), (words, True)], {'map_site': [sites], 'max_site': [sites, 1, 1],
                                                             'sum_site': [sites, 1, 2]}


LOG = '{kcert.arithmetic = "fp32-log-approx/v1"}'


def channel_lse(name, *, rows, channels, plane, prologue=(), epilogue=(), constants=(), group_div=1, inputs=None):
    """The logsumexp over the channel axis of [rows, channels, plane] (#498): for row `r` and position `s`, with
    `v_c = prologue(input[(r*channels + c)*plane + s])`,
    - the ordered max `m` of the `v_c` (from -inf, L1 #365: a larger value or a NaN replaces it);
    - the ordered FP32 sum `S` from +0 of `exp(v_c - m)` (the declared `fp32-exp-approx/v1`), recomputing `v_c`;
    - `out[r*plane + s] = epilogue(log(S) + m)` with the declared `fp32-log-approx/v1`.
    This is the computed row form of spec/numerics/PolicySoftmaxWords.v (`policy_lse_computed`) with one packet.

    Operands of `prologue` / `epilogue` ([(op, operand)], see `sources._apply`): `'c:v'` a [channels] view loaded at
    `c`, `'g:v'` a [rows*channels/group_div] view loaded at `r*(channels/group_div) + c/group_div` (prologue only),
    `'s:v'` a one-word view, or a constant / saved name. Arguments: input, channel views, group views, scalar views,
    output, rows."""
    def named(ops, prefix):
        found = []
        for _, operand in ops:
            for item in (operand if isinstance(operand, tuple) else (operand,)):
                if isinstance(item, str) and item.startswith(prefix) and item not in found:
                    found.append(item)
        return found
    lane_views, group_views = named(prologue, 'c:'), named(prologue, 'g:')
    scalar_views = list(dict.fromkeys(named(prologue, 's:') + named(epilogue, 's:')))
    if named(epilogue, 'c:') or named(epilogue, 'g:'):
        raise ValueError('the epilogue runs once per position: scalar views and constants only')
    if channels % group_div:
        raise ValueError('groups must divide the channels')
    inputs = inputs or rows * channels * plane
    outputs, groups = rows * plane, rows * channels // group_div
    i = lambda v: f'arith.constant {v} : index'
    root = Text(6)
    for n, v in (('zero', 0), ('one', 1), ('channels', channels), ('plane', plane), ('row_stride', channels * plane)):
        root.op(n, i(v))
    if group_views:
        root.op('row_groups', i(channels // group_div))
        if group_div > 1:
            root.op('group_div', i(group_div))
    constant_operands = {}
    for cname, value in constants:
        constant_operands[cname] = root.op(f'c_{cname}', f'arith.constant {f32(value)} : f32')
    root.op('zero_float', 'arith.constant 0.0 : f32')
    root.op('negative_infinity', f'arith.constant {NEG_INF} : f32')
    sites = len(root.lines)
    row = Text(8)
    row.op('base', 'arith.muli %r, %row_stride : index')
    row.op('out_base', 'arith.muli %r, %plane : index')
    if group_views:
        row.op('group_base', 'arith.muli %r, %row_groups : index')
    col = Text(10)
    col.op('column_base', 'arith.addi %base, %s : index')
    scalar_operands = {v: col.op(f'{v[2:]}_value', f'memref.load %{v[2:]}[%zero] : memref<1xf32>') for v in scalar_views}

    def lane(tag):
        t = Text(12)
        operands = dict(constant_operands, **scalar_operands)
        t.op(f'offset_{tag}', 'arith.muli %c, %plane : index')
        t.op(f'index_{tag}', f'arith.addi %column_base, %offset_{tag} : index')
        if group_views:
            within = t.op(f'within_{tag}', 'arith.divui %c, %group_div : index') if group_div > 1 else '%c'
            t.op(f'group_{tag}', f'arith.addi %group_base, {within} : index')
        for v in lane_views:
            operands[v] = t.op(f'{v[2:]}_{tag}', f'memref.load %{v[2:]}[%c] : memref<{channels}xf32>')
        for v in group_views:
            operands[v] = t.op(f'{v[2:]}_{tag}', f'memref.load %{v[2:]}[%group_{tag}] : memref<{groups}xf32>')
        value = t.op(f'x_{tag}', f'memref.load %input[%index_{tag}] : memref<{inputs}xf32>')
        return t, _apply(t, prologue, value, operands, f'pre_{tag}_')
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
    result = _apply(tail, epilogue, result, dict(constant_operands, **scalar_operands), 'post')
    tail.op('out_index', 'arith.addi %out_base, %s : index')
    tail.raw(f'memref.store {result}, %output[%out_index] : memref<{outputs}xf32>')
    args = [f'%input: memref<{inputs}xf32>'] + [f'%{v[2:]}: memref<{channels}xf32>' for v in lane_views] \
        + [f'%{v[2:]}: memref<{groups}xf32>' for v in group_views] + [f'%{v[2:]}: memref<1xf32>' for v in scalar_views] \
        + [f'%output: memref<{outputs}xf32>', '%rows: index']
    text = f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @{name}({", ".join(args)}) kernel {{
{root.text()}      scf.for %r = %zero to %rows step %one {{
{row.text()}        scf.for %s = %zero to %plane step %one {{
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
    views = [(inputs, False)] + [(channels, False)] * len(lane_views) + [(groups, False)] * len(group_views) \
        + [(1, False)] * len(scalar_views) + [(outputs, True)]
    return text.encode(), views, {'map_site': [sites], 'max_site': [sites, len(row.lines), len(col.lines)],
                                  'sum_site': [sites, len(row.lines), len(col.lines) + 1], 'outputs': outputs,
                                  'lane_views': [v[2:] for v in lane_views], 'group_views': [v[2:] for v in group_views],
                                  'scalar_views': [v[2:] for v in scalar_views]}


def channel_softmax(name, *, rows, width, columns, channel_views=(), constants=(), prologue=(), epilogue=(),
                    reduce=None, reader=None):
    """The softmax of `column_softmax` (over the `width` axis of [rows, width, columns]) with elementwise maps (#498).

    - `prologue`: [(op, operand)] of `sources._apply`, applied to every loaded word `x_k` before the softmax, with the
      same operations in the max, the sum and the output pass, so every pass sees the same word `v_k`;
    - `epilogue`: applied to each softmax word `fl(exp(fl(v_k - max)) / sum)`;
    - `channel_views`: [width] views indexed by the softmax index `k` (a channel's bias or offset), operands of both
      maps; `constants`: [(name, FP32 value)] literal operands;
    - `reduce=None`: the epilogue word is stored at each of the `width` slots (output [rows, width, columns]);
      `reduce='max'`: the output [rows, columns] is the ordered maximum over `k` of the epilogue words (from -inf, a
      larger value or a NaN replaces it, the rule of the softmax maximum), one store per owner.

    The maximum is L1 #365's, the sum the ordered FP32 sum from +0 of `exp(v_k - max)` with the declared
    `fp32-exp-approx/v1` exponential, and the softmax word one FP32 division, as in `column_softmax`.
    Arguments: input, channel views, output, rows. A reader supplies (input views, load), where load emits the
    input word at the logical flat index and may add index constants to the root. A reader (input views, load,
    column) also emits index lines once per position (`column(root)`, after `%column_base`, from `%r` and `%column`)
    and loads by channel: `load(root, body, index, prefix, channel=k, nested=n)`, `index` None in the folds and
    `nested` whether the body is a loop body (a structured load needs one at the position level)."""
    if reduce not in (None, 'max'):
        raise ValueError(reduce)
    words = rows * width * columns
    inputs, load = ([('input', words)], None) if reader is None else reader[:2]
    column = reader[2] if reader is not None and len(reader) > 2 else None
    outputs = words if reduce is None else rows * columns
    i = lambda v: f'arith.constant {v} : index'
    root = Text(6)
    for n, v in (('zero', 0), ('one', 1), ('width', width), ('columns', columns), ('row_stride', width * columns)):
        root.op(n, i(v))
    if reduce is None:
        for k in range(width):
            root.op(f'channel_{k}', i(k))
    root.op('zero_float', 'arith.constant 0.0 : f32')
    root.op('negative_infinity', f'arith.constant {NEG_INF} : f32')
    operands = {}
    for cname, value in constants:
        operands[cname] = root.op(f'c_{cname}', f'arith.constant {f32(value)} : f32')
    def word(t, k, prefix, stored=False, nested=True):
        """The word `v_k` at the SSA index `k`: the load, then the prologue."""
        ops = dict(operands)
        for view in channel_views:
            ops[view] = t.op(f'{prefix}{view}_value', f'memref.load %{view}[{k}] : memref<{width}xf32>')
        index = None
        if column is None or stored:
            offset = t.op(f'{prefix}offset', f'arith.muli {k}, %columns : index')
            index = t.op(f'{prefix}index', f'arith.addi %column_base, {offset} : index')
        if load is None:
            x = t.op(f'{prefix}x', f'memref.load %input[{index}] : memref<{words}xf32>')
        elif column is None:
            x = load(root, t, index, prefix)
        else:
            x = load(root, t, index, prefix, channel=k, nested=nested)
        return _apply(t, prologue, x, ops, f'{prefix}pre'), index, ops

    def output_word(t, k, prefix, stored=False, nested=True):
        v, index, ops = word(t, k, prefix, stored, nested)
        shifted = t.op(f'{prefix}shifted', f'arith.subf {v}, %maximum : f32')
        e = t.op(f'{prefix}e', f'math.exp {shifted} {EXP} : f32')
        y = t.op(f'{prefix}y', f'arith.divf {e}, %sum : f32')
        return _apply(t, epilogue, y, ops, f'{prefix}post'), index

    t = Text(12)
    v, _, _ = word(t, '%k', '')
    t.op('greater', f'arith.cmpf ogt, {v}, %running_max : f32')
    t.op('unordered', f'arith.cmpf uno, {v}, {v} : f32')
    t.op('ordered_max', f'arith.select %greater, {v}, %running_max : f32')
    t.op('next_max', f'arith.select %unordered, {v}, %ordered_max : f32')
    max_pass = t.text()
    t = Text(12)
    v, _, _ = word(t, '%k', '')
    t.op('shifted', f'arith.subf {v}, %maximum : f32')
    t.op('exponential', f'math.exp %shifted {EXP} : f32')
    t.op('next_sum', 'arith.addf %running_sum, %exponential : f32')
    sum_pass = t.text()
    if reduce is None:
        stores = Text(10)
        for k in range(width):
            y, index = output_word(stores, f'%channel_{k}', f's{k}_', stored=True, nested=False)
            stores.raw(f'memref.store {y}, %output[{index}] : memref<{words}xf32>')
        tail = stores.text()
    else:
        t = Text(12)
        y, _ = output_word(t, '%k', '')
        t.op('greater_out', f'arith.cmpf ogt, {y}, %running_out : f32')
        t.op('unordered_out', f'arith.cmpf uno, {y}, {y} : f32')
        t.op('ordered_out', f'arith.select %greater_out, {y}, %running_out : f32')
        t.op('next_out', f'arith.select %unordered_out, {y}, %ordered_out : f32')
        tail = (f'          %reduced = scf.for %k = %zero to %width step %one iter_args(%running_out = '
                f'%negative_infinity) -> (f32) {{\n{t.text()}            scf.yield %next_out : f32\n          }}\n'
                f'          %out_base = arith.muli %r, %columns : index\n'
                f'          %out_index = arith.addi %out_base, %column : index\n'
                f'          memref.store %reduced, %output[%out_index] : memref<{outputs}xf32>\n')
    position = Text(10)
    for line in (column(root) if column is not None else []):
        position.raw(line)
    sites = len(root.lines)
    args = [f'%{v}: memref<{n}xf32>' for v, n in inputs] + [f'%{v}: memref<{width}xf32>' for v in channel_views] \
        + [f'%output: memref<{outputs}xf32>', '%rows: index']
    text = f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @{name}({", ".join(args)}) kernel {{
{root.text()}      scf.for %r = %zero to %rows step %one {{
        %base = arith.muli %r, %row_stride : index
        scf.for %column = %zero to %columns step %one {{
          %column_base = arith.addi %base, %column : index
{position.text()}          %maximum = scf.for %k = %zero to %width step %one iter_args(%running_max = %negative_infinity) -> (f32) {{
{max_pass}            scf.yield %next_max : f32
          }}
          %sum = scf.for %k = %zero to %width step %one iter_args(%running_sum = %zero_float) -> (f32) {{
{sum_pass}            scf.yield %next_sum : f32
          }}
{tail}        }}
      }}
      gpu.return
    }}
  }}
}}
'''
    views = [(n, False) for _, n in inputs] + [(width, False)] * len(channel_views) + [(outputs, True)]
    shift = len(position.lines)
    info = {'map_site': [sites], 'max_site': [sites, 1, 1 + shift], 'sum_site': [sites, 1, 2 + shift],
            'outputs': outputs}
    if reduce:
        info['out_site'] = [sites, 1, 3 + shift]
    return text.encode(), views, info
