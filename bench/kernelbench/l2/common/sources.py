"""Source generators for Level 2 epilogue stages (#481): window pools, row folds and elementwise maps.

Every generator prints an ordinary KDSL source in the forms the registered passes already accept:

- `window_pool`: the output-fold form of `loop.map_output_folds(_tiled)` (L1 #46 AvgPool3d, #157
  MaxPool3d): rows `r` (a caller scalar), output positions `p`, and an ordered fold over the window lanes of
  one input plane. Per lane the loaded value goes through a per-row prologue (bias add, scaling), the fold
  combines it (FP32 sum from +0, or PyTorch's NaN-propagating max from -inf), and the epilogue (division by
  the window count, bias, scaling, clamp) runs on the fold result before the row-major store.
- `segment_fold`: the same form for reductions: each output folds `count` input words at
  `base + k*pitch + column`.

Operation order is fixed by the source; no pass reorders it. Per-row operands (a channel's bias or scale)
are loaded from readonly caller views at `channel = r mod channels`. Scalars that are model parameters are
read from one-word views.
"""
from __future__ import annotations

from math import prod

NEG_INF = '0xFF800000'


def f32(value):
    """An exact FP32 literal: hexadecimal bits for anything that is not a short exact decimal."""
    import struct
    bits = struct.unpack('<I', struct.pack('<f', value))[0]
    if struct.unpack('<f', struct.pack('<I', bits))[0] != value:
        raise ValueError('not an FP32 value')
    text = repr(float(value))
    if 'e' not in text and len(text) <= 12 and float(text) == value:
        return text
    return f'0x{bits:08X}'


class Text:
    """A tiny SSA printer with fresh names."""

    def __init__(self, indent):
        self.lines, self.indent = [], indent

    def op(self, name, text):
        self.lines.append(f'{" " * self.indent}%{name} = {text}\n')
        return f'%{name}'

    def raw(self, text):
        self.lines.append(f'{" " * self.indent}{text}\n')

    def text(self):
        return ''.join(self.lines)


def _apply(t, ops, value, operands, prefix):
    """Apply [(kind, operand)] in order to SSA value `value`; operand is an operand key or literal name."""
    for n, (kind, operand) in enumerate(ops):
        name = f'{prefix}{n}'
        if kind in ('addf', 'mulf', 'divf', 'subf'):
            value = t.op(name, f'arith.{kind} {value}, {operands[operand]} : f32')
        elif kind == 'clamp':     # torch.clamp(min, max): NaN passes (both comparisons are false)
            low, high = operand
            below = t.op(f'{name}_below', f'arith.cmpf ogt, {operands[low]}, {value} : f32')
            raised = t.op(f'{name}_raised', f'arith.select {below}, {operands[low]}, {value} : f32')
            above = t.op(f'{name}_above', f'arith.cmpf ogt, {raised}, {operands[high]} : f32')
            value = t.op(name, f'arith.select {above}, {operands[high]}, {raised} : f32')
        elif kind == 'leaky':
            # PyTorch's leaky_relu (#496): x when x > 0, else x * slope (the slope an FP32 word).
            zero, slope = operand
            positive = t.op(f'{name}_positive', f'arith.cmpf ogt, {value}, {operands[zero]} : f32')
            scaled = t.op(f'{name}_scaled', f'arith.mulf {value}, {operands[slope]} : f32')
            value = t.op(name, f'arith.select {positive}, {value}, {scaled} : f32')
        elif kind == 'sigmoid':
            # The stable sigmoid (#485): with t = -|x| (x itself when x < 0, else the exact product x * -1) and
            # e = exp(t) by the declared fp32-exp-approx/v1 exponential, e / (1 + e) when x < 0, else 1 / (1 + e).
            # The exponential's argument is never positive, so e is finite and in [0, 1].
            zero, one, minus_one = operand
            negative = t.op(f'{name}_negative', f'arith.cmpf ogt, {operands[zero]}, {value} : f32')
            negated = t.op(f'{name}_negated', f'arith.mulf {value}, {operands[minus_one]} : f32')
            argument = t.op(f'{name}_argument', f'arith.select {negative}, {value}, {negated} : f32')
            exponential = t.op(f'{name}_exp', f'math.exp {argument} {{kcert.arithmetic = "fp32-exp-approx/v1"}} : f32')
            denominator = t.op(f'{name}_denominator', f'arith.addf {operands[one]}, {exponential} : f32')
            numerator = t.op(f'{name}_numerator', f'arith.select {negative}, {exponential}, {operands[one]} : f32')
            value = t.op(name, f'arith.divf {numerator}, {denominator} : f32')
        elif kind == 'swish':
            # torch.sigmoid(x) * x (#498): the stable sigmoid above, then one FP32 product sigmoid * x.
            sigmoid = _apply(t, [('sigmoid', operand)], value, operands, f'{name}_s')
            value = t.op(name, f'arith.mulf {sigmoid}, {value} : f32')
        elif kind == 'tanh':
            # The stable tanh (#485): t = -2|x| (x * 2 when x < 0, else x * -2; both exact), e = exp(t) by the
            # declared fp32-exp-approx/v1 exponential, q = (1 - e) / (1 + e) = tanh |x|, then -q (q * -1) when
            # x < 0. The exponential's argument is never positive, so e is finite and in [0, 1].
            zero, one, two, minus_two, minus_one = operand
            negative = t.op(f'{name}_negative', f'arith.cmpf ogt, {operands[zero]}, {value} : f32')
            doubled = t.op(f'{name}_doubled', f'arith.mulf {value}, {operands[two]} : f32')
            negated = t.op(f'{name}_negated', f'arith.mulf {value}, {operands[minus_two]} : f32')
            argument = t.op(f'{name}_argument', f'arith.select {negative}, {doubled}, {negated} : f32')
            exponential = t.op(f'{name}_exp', f'math.exp {argument} {{kcert.arithmetic = "fp32-exp-approx/v1"}} : f32')
            numerator = t.op(f'{name}_numerator', f'arith.subf {operands[one]}, {exponential} : f32')
            denominator = t.op(f'{name}_denominator', f'arith.addf {operands[one]}, {exponential} : f32')
            quotient = t.op(f'{name}_quotient', f'arith.divf {numerator}, {denominator} : f32')
            flipped = t.op(f'{name}_flipped', f'arith.mulf {quotient}, {operands[minus_one]} : f32')
            value = t.op(name, f'arith.select {negative}, {flipped}, {quotient} : f32')
        elif kind == 'save':      # (#498) keep the current value as operand `operand` for a later op (no operation)
            operands[operand] = value
        elif kind == 'relu':      # (#498) torch.relu: 0 when 0 > x, else x (a NaN passes)
            below = t.op(f'{name}_below', f'arith.cmpf ogt, {operands[operand]}, {value} : f32')
            value = t.op(name, f'arith.select {below}, {operands[operand]}, {value} : f32')
        elif kind == 'hardswish':
            # (#498) PyTorch's hardswish, x * min(max(x + 3, 0), 6) / 6: s = x + 3, s = 0 when 0 > s, s = 6 when
            # s > 6, then (x * s) / 6.
            zero, three, six = operand
            shifted = t.op(f'{name}_shifted', f'arith.addf {value}, {operands[three]} : f32')
            below = t.op(f'{name}_below', f'arith.cmpf ogt, {operands[zero]}, {shifted} : f32')
            raised = t.op(f'{name}_raised', f'arith.select {below}, {operands[zero]}, {shifted} : f32')
            above = t.op(f'{name}_above', f'arith.cmpf ogt, {raised}, {operands[six]} : f32')
            gate = t.op(f'{name}_gate', f'arith.select {above}, {operands[six]}, {raised} : f32')
            product = t.op(f'{name}_product', f'arith.mulf {value}, {gate} : f32')
            value = t.op(name, f'arith.divf {product}, {operands[six]} : f32')
        else:
            raise ValueError(kind)
    return value


def window_pool(name, *, rows, channels, plane, window, fold, prologue=(), epilogue=(), row_views=(),
                scalar_views=(), constants=(), divisor=None, slice_views=(), slice_rows=None):
    """A non-overlapping window pool (stride = window, no padding, floor mode) over `rows` planes of `plane`.

    - `row_views`: names of [channels] views loaded per row at `r mod channels` (bias, per-channel scale);
    - `slice_views`: names of [rows / slice_rows] views loaded per row at `r / slice_rows` (GroupNorm statistics);
    - `scalar_views`: names of one-word views (model scalars);
    - `constants`: [(name, FP32 value)] literal operands;
    - `prologue`/`epilogue`: [(op, operand name)] applied per lane before the fold / after it;
    - `fold`: 'sum' (+0 start, ordered addf) or 'max' (PyTorch's max pool: -inf start, last NaN kept);
    - `divisor`: for 'sum', the FP32 window count the result is divided by (avg pool), before the epilogue.

    Arguments: input, row views, scalar views, output, rows."""
    dims = len(plane)
    pooled = tuple(n // k for n, k in zip(plane, window))
    if min(pooled) < 1:
        raise ValueError('empty pool')
    lanes, positions, plane_words = prod(window), prod(pooled), prod(plane)
    inputs, outputs = rows * plane_words, rows * positions
    axes = 'dhw'[3 - dims:]
    i = lambda v: f'arith.constant {v} : index'
    root = Text(6)
    root.op('zero', i(0))
    root.op('one', i(1))
    root.op('channels', i(channels))
    root.op('plane', i(plane_words))
    root.op('positions', i(positions))
    root.op('lanes', i(lanes))
    if slice_views:
        root.op('slice_rows', i(slice_rows))
    for n, a in enumerate(axes[1:], start=1):
        root.op(f'pooled_{a}', i(prod(pooled[n:])))
        root.op(f'window_{a}', i(prod(window[n:])))
        root.op(f'pitch_{a}', i(prod(plane[n:])))
    for n, a in enumerate(axes):
        root.op(f'step_{a}', i(window[n]))
    operands = {}
    for cname, value in constants:
        operands[cname] = root.op(f'c_{cname}', f'arith.constant {f32(value)} : f32')
    if fold == 'sum':
        start = root.op('initial', 'arith.constant 0.0 : f32')
        if divisor is not None:
            operands['__divisor'] = root.op('divisor', f'arith.constant {f32(float(divisor))} : f32')
    elif fold == 'max':
        start = root.op('initial', f'arith.constant {NEG_INF} : f32')
    else:
        raise ValueError(fold)
    sites = len(root.lines)
    body = Text(10)
    for view in row_views:
        operands[view] = body.op(f'{view}_value', f'memref.load %{view}[%channel] : memref<{channels}xf32>')
    for view in scalar_views:
        operands[view] = body.op(f'{view}_value', f'memref.load %{view}[%zero] : memref<1xf32>')
    slices = rows // slice_rows if slice_views else 0
    for view in slice_views:
        operands[view] = body.op(f'{view}_value', f'memref.load %{view}[%slice] : memref<{slices}xf32>')
    lane = Text(12)
    # Output coordinates (row-major over the pooled dims) and lane coordinates (row-major over the window).
    out_rest, lane_rest, coords = '%position', '%lane', []
    for n, a in enumerate(axes):
        if n < dims - 1:
            nxt = axes[n + 1]
            oc = lane.op(f'out_{a}', f'arith.divui {out_rest}, %pooled_{nxt} : index')
            out_rest = lane.op(f'out_rest_{a}', f'arith.remui {out_rest}, %pooled_{nxt} : index')
            lc = lane.op(f'lane_{a}', f'arith.divui {lane_rest}, %window_{nxt} : index')
            lane_rest = lane.op(f'lane_rest_{a}', f'arith.remui {lane_rest}, %window_{nxt} : index')
        else:
            oc, lc = out_rest, lane_rest
        startc = lane.op(f'start_{a}', f'arith.muli {oc}, %step_{a} : index')
        coords.append(lane.op(f'in_{a}', f'arith.addi {startc}, {lc} : index'))
    offset = None
    for n, a in enumerate(axes):
        term = coords[n] if n == dims - 1 else lane.op(f'off_{a}', f'arith.muli {coords[n]}, %pitch_{axes[n + 1]} : index')
        offset = term if offset is None else lane.op(f'sum_{a}', f'arith.addi {offset}, {term} : index')
    address = lane.op('address', f'arith.addi %base, {offset} : index')
    value = lane.op('loaded', f'memref.load %input[{address}] : memref<{inputs}xf32>')
    value = _apply(lane, prologue, value, operands, 'pre')
    if fold == 'sum':
        nxt = lane.op('next', f'arith.addf %acc, {value} : f32')
    else:
        acc_ordered = lane.op('acc_ordered', 'arith.cmpf ole, %acc, %acc : f32')
        keep = lane.op('keep_acc', f'arith.cmpf ole, {value}, %acc : f32')
        picked = lane.op('picked', f'arith.select {keep}, %acc, {value} : f32')
        retain = lane.op('retain_nan', f'arith.select {acc_ordered}, {picked}, %acc : f32')
        ordered = lane.op('x_ordered', f'arith.cmpf ole, {value}, {value} : f32')
        nxt = lane.op('next', f'arith.select {ordered}, {retain}, {value} : f32')
    tail = Text(10)
    result = '%folded'
    if fold == 'sum' and divisor is not None:
        result = tail.op('averaged', 'arith.divf %folded, %divisor : f32')
    result = _apply(tail, epilogue, result, operands, 'post')
    tail.op('out_index', 'arith.addi %out_base, %position : index')
    tail.raw(f'memref.store {result}, %output[%out_index] : memref<{outputs}xf32>')
    args = [f'%input: memref<{inputs}xf32>'] + [f'%{v}: memref<{channels}xf32>' for v in row_views] \
        + [f'%{v}: memref<1xf32>' for v in scalar_views] + [f'%{v}: memref<{slices}xf32>' for v in slice_views] \
        + [f'%output: memref<{outputs}xf32>', '%rows: index']
    row_setup = '        %slice = arith.divui %r, %slice_rows : index\n' if slice_views else ''
    text = f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @{name}({", ".join(args)}) kernel {{
{root.text()}      scf.for %r = %zero to %rows step %one {{
        %channel = arith.remui %r, %channels : index
        %base = arith.muli %r, %plane : index
        %out_base = arith.muli %r, %positions : index
{row_setup}        scf.for %position = %zero to %positions step %one {{
{body.text()}          %folded = scf.for %lane = %zero to %lanes step %one iter_args(%acc = {start}) -> (f32) {{
{lane.text()}            scf.yield {nxt} : f32
          }}
{tail.text()}        }}
      }}
      gpu.return
    }}
  }}
}}
'''
    views = [(inputs, False)] + [(channels, False)] * len(row_views) + [(1, False)] * len(scalar_views) \
        + [(slices, False)] * len(slice_views) + [(outputs, True)]
    loop = 3 + (1 if slice_views else 0)
    return text.encode(), views, {'map_site': [sites], 'fold_site': [sites, loop, len(body.lines)],
                                  'pooled': pooled, 'positions': positions, 'inputs': inputs, 'outputs': outputs}


def segment_fold(name, *, rows, columns, count, pitch, row_stride, fold='sum', epilogue=(), constants=(),
                 divisor=None, inputs=None):
    """out[r*columns + c] = epilogue(fold_{k<count} input[r*row_stride + k*pitch + c]), sum from +0 in k order.

    Arguments: input, output, rows."""
    inputs = inputs or rows * row_stride
    outputs = rows * columns
    i = lambda v: f'arith.constant {v} : index'
    root = Text(6)
    for n, v in (('zero', 0), ('one', 1), ('columns', columns), ('count', count), ('pitch', pitch),
                 ('row_stride', row_stride)):
        root.op(n, i(v))
    operands = {}
    for cname, value in constants:
        operands[cname] = root.op(f'c_{cname}', f'arith.constant {f32(value)} : f32')
    root.op('initial', 'arith.constant 0.0 : f32')
    if divisor is not None:
        root.op('divisor', f'arith.constant {f32(float(divisor))} : f32')
    sites = len(root.lines)
    tail = Text(10)
    result = '%folded'
    if divisor is not None:
        result = tail.op('averaged', 'arith.divf %folded, %divisor : f32')
    result = _apply(tail, epilogue, result, operands, 'post')
    tail.op('out_index', 'arith.addi %out_base, %column : index')
    tail.raw(f'memref.store {result}, %output[%out_index] : memref<{outputs}xf32>')
    if fold != 'sum':
        raise ValueError(fold)
    text = f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @{name}(%input: memref<{inputs}xf32>, %output: memref<{outputs}xf32>, %rows: index) kernel {{
{root.text()}      scf.for %r = %zero to %rows step %one {{
        %base = arith.muli %r, %row_stride : index
        %out_base = arith.muli %r, %columns : index
        scf.for %column = %zero to %columns step %one {{
          %folded = scf.for %k = %zero to %count step %one iter_args(%acc = %initial) -> (f32) {{
            %offset = arith.muli %k, %pitch : index
            %row_index = arith.addi %base, %offset : index
            %index = arith.addi %row_index, %column : index
            %x = memref.load %input[%index] : memref<{inputs}xf32>
            %next = arith.addf %acc, %x : f32
            scf.yield %next : f32
          }}
{tail.text()}        }}
      }}
      gpu.return
    }}
  }}
}}
'''
    return text.encode(), [(inputs, False), (outputs, True)], {'map_site': [sites], 'fold_site': [sites, 2, 0]}
