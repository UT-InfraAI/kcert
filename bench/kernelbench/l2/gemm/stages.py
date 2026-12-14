"""Stage sources of the KernelBench Level 2 GEMM chains (#480).

Every chain is an exact `SourcePipeline` of ordinary serial KDSL sources:

- `gemm`: the ordered FP32 GEMM `C = X W^T` of `contraction.ordered_fp32_tiles` (the transposed-B
  `LayoutShape` of #411), without the bias;
- `flat`: one elementwise loop over the flat output index `i`, mapped by `loop.parallelize`
  (and `loop.vectorize` where it applies);
- `fold`: two output loops `o < outer` and `j < J` with one readonly ordered fold `k < K` over the
  element `o*P + j*Q + k*S`, mapped by `loop.map_output_folds`.

A *value chain* is the elementwise computation that turns the GEMM word at a flat index into the value
a stage consumes. Its first operation is a load; every later operation is one strict FP32 operation
(or a selection, or the declared `fp32-erf-approx/v1` GELU of #398), applied in the PyTorch Model's
order. The same chain description drives the MLIR generator and the NumPy trace in `oracle.py`.

Value-chain operations (`v` is the current value, `i` the flat index of the [rows, N] GEMM output,
`c = i mod N` its column):

| op | meaning |
|---|---|
| `('load', view)` | `v = view[i]` |
| `('add_col', view)` / `('mul_col', view)` | `v = v + view[c]` / `v = v * view[c]` |
| `('mul_first', view)` | `v = view[0] * v` |
| `('minimum_first', view)`, `('sub_first', view)` | `view[0] <= v ? view[0] : v`; `v - view[0]` |
| `('add_first', view)` | `v = v + view[0]` (a one-element parameter, #495) |
| `('add', f)`, `('sub', f)`, `('mul', f)`, `('div', f)` | `v = v op f` with the FP32 constant `f` |
| `('relu',)` | `v <= 0 ? +0 : v` |
| `('leaky', s)` | `v <= 0 ? v * s : v` |
| `('hardtanh', lo, hi)` | `v <= lo ? lo : v`, then `hi <= v ? hi : v` |
| `('minimum', f)` | `f <= v ? f : v` |
| `('gelu',)` | `(v * 0.5) * (1 + erf(v * fl(1/sqrt 2)))`, erf the declared `fp32-erf-approx/v1` |
| `('scaled_residual', s)` | `(v * s) + v` |
| `('double',)` | `v + v` |
| `('normalize', mean, denom, kind, size)` | `(v - mean[g]) / denom[g]`; `g = i / size` (`'flat'`) or `g = c` (`'column'`) |
| `('sq_dev', mean, kind, size)` | `d = v - mean[g]`, then `d * d` (``g`` as for `normalize`) |
| `('affine', gamma, beta)` | `(v * gamma[c]) + beta[c]` |
| `('residual_product', view)` | `(v + view[i]) * view[i]` |
| `('exp_shifted', maximum, size)` | `exp(v - maximum[i / size])`, exp the declared `fp32-exp-approx/v1` |
| `('exp_minus', f)` | `exp(v - f)` with the FP32 constant `f` (a proved shift bound, #542), the same declared exp |
| `('scale_row', view, size)`, `('div_row', view, size)` | `v * view[i / size]`, `v / view[i / size]` |
| `('mish_product',)` | the Model's `v * mish(v)`: `v * (v * tanh(log1p(exp(v))))`, exp and log1p the declared `fp32-exp-approx/v1` and `fp32-log1p-approx/v1`, tanh the stable form of #485 (#498) |
| `('mish',)` | `v * tanh(log1p(exp(v)))`, with the same declared word operations |
| `('tanh',)` | the stable tanh word of #485 |
| `('flush_unit',)` | `a = 2^-126 <= v ? v : +0`, then `a <= 1 ? a : 1` (ordered compares: a NaN gives +0): the word is +0 or a normal in [2^-126, 1], whatever `v` is (#1356; after a sigmoid it changes only words below 2^-126) |
"""
from __future__ import annotations

import struct

HEADER = 'module attributes {gpu.container_module} {\n  gpu.module @device {\n'
FOOTER = '      gpu.return\n    }\n  }\n}\n'
NEG_INF, POS_INF = 0xFF800000, 0x7F800000
SQRT1_2 = 0x3F3504F3
ERF = '{kcert.arithmetic = "fp32-erf-approx/v1"}'
EXP = '{kcert.arithmetic = "fp32-exp-approx/v1"}'
LOG = '{kcert.arithmetic = "fp32-log-approx/v1"}'
LOG1P = '{kcert.arithmetic = "fp32-log1p-approx/v1"}'


def bits(value):
    """The FP32 encoding nearest to ``value`` (ints pass through as raw encodings)."""
    if isinstance(value, int) and not isinstance(value, bool):
        return value
    return struct.unpack('<I', struct.pack('<f', value))[0]


class Emitter:
    """Root constants and unique SSA names for one function."""

    def __init__(self):
        self.index_constants = {0: '%zero', 1: '%one'}
        self.float_constants = {}
        self.counter = 0

    def index(self, value):
        if value not in self.index_constants:
            self.index_constants[value] = f'%c{value}'
        return self.index_constants[value]

    def f32(self, value):
        word = bits(value)
        if word not in self.float_constants:
            self.float_constants[word] = f'%f{word:08x}'
        return self.float_constants[word]

    def fresh(self, base):
        self.counter += 1
        return f'%{base}{self.counter}'

    def root(self):
        lines = [f'{n} = arith.constant {v} : index' for v, n in self.index_constants.items()]
        lines += [f'{n} = arith.constant 0x{w:08X} : f32' for w, n in self.float_constants.items()]
        return lines


class Views:
    """Function arguments: buffers in order, then index scalars."""

    def __init__(self, buffers, scalars):
        self.buffers = list(buffers)      # (name, words)
        self.words = dict(buffers)
        self.scalars = list(scalars)

    def signature(self, name):
        arguments = [f'%{b}: memref<{w}xf32>' for b, w in self.buffers] + [f'%{s}: index' for s in self.scalars]
        return f'    gpu.func @{name}({", ".join(arguments)}) kernel {{'

    def load(self, view, index, result):
        return f'{result} = memref.load %{view}[{index}] : memref<{self.words[view]}xf32>'

    def store(self, view, index, value):
        return f'memref.store {value}, %{view}[{index}] : memref<{self.words[view]}xf32>'


def chain_views(chain):
    """Buffers a value chain reads, in first-use order."""
    names = []
    for op in chain:
        for item in op[1:]:
            if isinstance(item, str) and item not in ('flat', 'column') and item not in names:
                names.append(item)
    return names


def emit_chain(e, views, chain, index, n, lines, cache=None, *, hardware_swish=False):
    """Lines computing the chain at flat ``index`` of a [rows, n] tensor; returns the value name."""
    cache = {} if cache is None else cache

    def column():
        if 'column' not in cache:
            cache['column'] = e.fresh('col')
            lines.append(f'{cache["column"]} = arith.remui {index}, {e.index(n)} : index')
        return cache['column']

    def group(size):
        key = ('group', size)
        if key not in cache:
            cache[key] = e.fresh('grp')
            lines.append(f'{cache[key]} = arith.divui {index}, {e.index(size)} : index')
        return cache[key]

    def operand(view, at):
        name = e.fresh('w')
        lines.append(views.load(view, at, name))
        return name

    def binary(op, a, b):
        name = e.fresh('v')
        lines.append(f'{name} = arith.{op} {a}, {b} : f32')
        return name

    def select_le(a, b, if_true, if_false):
        p, name = e.fresh('p'), e.fresh('v')
        lines.append(f'{p} = arith.cmpf ole, {a}, {b} : f32')
        lines.append(f'{name} = arith.select {p}, {if_true}, {if_false} : f32')
        return name

    v = None
    for op in chain:
        kind = op[0]
        if kind == 'load':
            v = operand(op[1], index)
        elif kind == 'add_col':
            v = binary('addf', v, operand(op[1], column()))
        elif kind == 'mul_col':
            v = binary('mulf', v, operand(op[1], column()))
        elif kind == 'mul_first':
            v = binary('mulf', operand(op[1], '%zero'), v)
        elif kind in ('add', 'sub', 'mul', 'div'):
            v = binary(kind + 'f', v, e.f32(op[1]))
        elif kind == 'relu':
            zero = e.f32(0.0)
            v = select_le(v, zero, zero, v)
        elif kind == 'leaky':
            scaled = binary('mulf', v, e.f32(op[1]))
            v = select_le(v, e.f32(0.0), scaled, v)
        elif kind == 'hardtanh':
            lo, hi = e.f32(op[1]), e.f32(op[2])
            v = select_le(v, lo, lo, v)
            v = select_le(hi, v, hi, v)
        elif kind == 'minimum':
            f = e.f32(op[1])
            v = select_le(f, v, f, v)
        elif kind in ('gelu', 'gelu_hw'):
            v = emit_gelu(e, v, lines, hardware=kind == 'gelu_hw')
        elif kind == 'gelu_tanh':
            v = emit_gelu_tanh(e, v, lines)
        elif kind == 'sub_col':
            v = binary('subf', v, operand(op[1], column()))
        elif kind == 'add_row':
            v = binary('addf', v, operand(op[1], group(op[2])))
        elif kind in ('add_channel', 'mul_channel'):
            # NCHW[D] tensors: row=index/plane, channel=row mod channels.
            channel = e.fresh('channel')
            lines.append(f'{channel} = arith.remui {group(op[3])}, {e.index(op[2])} : index')
            v = binary('addf' if kind == 'add_channel' else 'mulf', v, operand(op[1], channel))
        elif kind in ('sigmoid', 'sigmoid_hw'):
            v = emit_sigmoid(e, v, lines, hardware=kind == 'sigmoid_hw')
        elif kind in ('swish', 'swish_hw'):
            v = binary('mulf', v, emit_sigmoid(e, v, lines, hardware=hardware_swish or kind == 'swish_hw'))
        elif kind == 'flush_unit':
            v = emit_flush_unit(e, v, lines)
        elif kind in ('tanh', 'tanh_hw'):
            v = emit_tanh(e, v, lines, hardware=kind == 'tanh_hw')
        elif kind in ('mish', 'mish_tanh'):
            v = emit_mish(e, v, lines, hardware=kind == 'mish_tanh')
        elif kind in ('sigmoid_residual', 'sigmoid_residual_hw'):
            sigmoid = emit_sigmoid(e, v, lines, hardware=kind == 'sigmoid_residual_hw')
            v = binary('addf', binary('mulf', sigmoid, e.f32(op[1])), v)
        elif kind == 'minimum_first':
            f = operand(op[1], '%zero')
            v = select_le(f, v, f, v)
        elif kind == 'sub_first':
            v = binary('subf', v, operand(op[1], '%zero'))
        elif kind == 'add_first':
            v = binary('addf', v, operand(op[1], '%zero'))
        elif kind == 'scaled_residual':
            v = binary('addf', binary('mulf', v, e.f32(op[1])), v)
        elif kind == 'double':
            v = binary('addf', v, v)
        elif kind == 'normalize':
            _, mean, denom, where, size = op
            g = column() if where == 'column' else group(size)
            v = binary('divf', binary('subf', v, operand(mean, g)), operand(denom, g))
        elif kind == 'sq_dev':
            _, mean, where, size = op
            g = column() if where == 'column' else group(size)
            d = binary('subf', v, operand(mean, g))
            v = binary('mulf', d, d)
        elif kind == 'affine':
            c = column()
            v = binary('addf', binary('mulf', v, operand(op[1], c)), operand(op[2], c))
        elif kind == 'residual_product':
            y = operand(op[1], index)
            v = binary('mulf', binary('addf', v, y), y)
        elif kind == 'exp_shifted':
            d = binary('subf', v, operand(op[1], group(op[2])))
            v = e.fresh('exp')
            lines.append(f'{v} = math.exp {d} {EXP} : f32')
        elif kind == 'exp_minus':
            d = binary('subf', v, e.f32(op[1]))
            v = e.fresh('exp')
            lines.append(f'{v} = math.exp {d} {EXP} : f32')
        elif kind == 'scale_row':
            v = binary('mulf', v, operand(op[1], group(op[2])))
        elif kind == 'div_row':
            v = binary('divf', v, operand(op[1], group(op[2])))
        elif kind == 'mish_product':
            v = binary('mulf', v, emit_mish(e, v, lines))
        elif kind == 'given':           # an SSA value already computed (an epilogue's post operations, #498)
            v = op[1]
        else:
            raise ValueError(f'unknown chain operation {kind}')
    return v


def emit_gelu(e, v, lines, *, hardware=False):
    """PyTorch's exact GELU, ``(v * 0.5) * (1 + erf(v * fl(1/sqrt 2)))``, with the declared erf (L1 #26)."""
    profile = '{kcert.arithmetic = "fp32-erf-hw/v1"}' if hardware else ERF
    z, erf, h, w, y = (e.fresh(b) for b in ('z', 'erf', 'h', 'w', 'g'))
    lines += [f'{z} = arith.mulf {v}, {e.f32(SQRT1_2)} : f32', f'{erf} = math.erf {z} {profile} : f32',
              f'{h} = arith.mulf {v}, {e.f32(0.5)} : f32', f'{w} = arith.addf {e.f32(1.0)}, {erf} : f32',
              f'{y} = arith.mulf {h}, {w} : f32']
    return y


def emit_gelu_tanh(e, v, lines):
    """Tanh-form GELU with strict FP32 surrounding the declared Hopper tanh."""
    squared, scaled, cubic, argument, half, summed, result = (
        e.fresh(name) for name in ('sq', 'coef', 'cubic', 'arg', 'half', 'sum', 'gelu')
    )
    lines += [
        f'{squared} = arith.mulf {v}, {v} : f32',
        f'{scaled} = arith.mulf {squared}, {e.f32(0.044715)} : f32',
        f'{cubic} = math.fma {scaled}, {v}, {v} : f32',
        f'{argument} = arith.mulf {e.f32(0.7978845608028654)}, {cubic} : f32',
    ]
    t = emit_tanh(e, argument, lines, hardware=True)
    lines += [
        f'{half} = arith.mulf {v}, {e.f32(0.5)} : f32',
        f'{summed} = arith.addf {e.f32(1.0)}, {t} : f32',
        f'{result} = arith.mulf {half}, {summed} : f32',
    ]
    return result


def emit_sigmoid(e, v, lines, *, hardware=False):
    """The stable sigmoid (#485): ``t = v < 0 ? v : v * -1``, ``s = exp(t)`` with the declared exp, then
    ``(v < 0 ? s : 1) / (1 + s)``. The exponential's argument is never positive (kernelbench_l2_65/ChainPolicy.v)."""
    neg, m, t, s, d, num, y = (e.fresh(b) for b in ('neg', 'm', 't', 's', 'd', 'num', 'sg'))
    one = e.f32(1.0)
    exp_profile = '{kcert.arithmetic = "fp32-exp-hw/v1"}' if hardware else EXP
    div_profile = ' {kcert.arithmetic = "fp32-div-hw/v1"}' if hardware else ''
    lines += [f'{neg} = arith.cmpf ogt, {e.f32(0.0)}, {v} : f32', f'{m} = arith.mulf {v}, {e.f32(-1.0)} : f32',
              f'{t} = arith.select {neg}, {v}, {m} : f32', f'{s} = math.exp {t} {exp_profile} : f32',
              f'{d} = arith.addf {one}, {s} : f32', f'{num} = arith.select {neg}, {s}, {one} : f32',
              f'{y} = arith.divf {num}, {d}{div_profile} : f32']
    return y


FLUSH_FLOOR = 0x00800000     # 2^-126, the least positive normal FP32 word


def emit_flush_unit(e, v, lines):
    """The premise tail of a flushing sigmoid (#1356): ``a = 2^-126 <= v ? v : +0``, then ``a <= 1 ? a : 1``. Both
    compares are ordered, so a NaN, a negative, a subnormal or -inf gives +0 and +inf gives 1: the stored word is +0
    or a normal in [2^-126, 1] for every ``v``, so it satisfies the guard-free TF32 GEMM's v2 premises (finite,
    |x| < 2^54, zero or normal). After a sigmoid (whose words are in [0, 1]) it changes only the words below 2^-126,
    by less than 2^-126."""
    lo, a, hi, y = (e.fresh(b) for b in ('flo', 'fa', 'fhi', 'fl'))
    one = e.f32(1.0)
    lines += [f'{lo} = arith.cmpf ole, {e.f32(FLUSH_FLOOR)}, {v} : f32',
              f'{a} = arith.select {lo}, {v}, {e.f32(0.0)} : f32',
              f'{hi} = arith.cmpf ole, {a}, {one} : f32', f'{y} = arith.select {hi}, {a}, {one} : f32']
    return y


def emit_tanh(e, v, lines, *, exp_profile=EXP, div_profile='', hardware=False):
    """The stable tanh (#485, `kernelbench_l2_common.sources`): ``t = v < 0 ? v * 2 : v * -2`` (``-2|v|``, exact),
    ``x = exp(t)`` with the declared exp, ``q = (1 - x) / (1 + x)``, then ``v < 0 ? q * -1 : q``. The exponential's
    argument is never positive (kernelbench_l2_82/ChainPolicy.v, `l2_tanh_word`)."""
    if hardware:
        result = e.fresh('th')
        lines.append(f'{result} = math.tanh {v} {{kcert.arithmetic = "h100-tanh-fp32/v1"}} : f32')
        return result
    neg, d, m, t, x, num, den, q, f, y = (e.fresh(b) for b in ('tneg', 'td', 'tm', 'tt', 'tx', 'tn', 'tden', 'tq', 'tf',
                                                                   'th'))
    one = e.f32(1.0)
    lines += [f'{neg} = arith.cmpf ogt, {e.f32(0.0)}, {v} : f32', f'{d} = arith.mulf {v}, {e.f32(2.0)} : f32',
              f'{m} = arith.mulf {v}, {e.f32(-2.0)} : f32', f'{t} = arith.select {neg}, {d}, {m} : f32',
              f'{x} = math.exp {t} {exp_profile} : f32', f'{num} = arith.subf {one}, {x} : f32',
              f'{den} = arith.addf {one}, {x} : f32', f'{q} = arith.divf {num}, {den}{div_profile} : f32',
              f'{f} = arith.mulf {q}, {e.f32(-1.0)} : f32', f'{y} = arith.select {neg}, {f}, {q} : f32']
    return y


def emit_mish(e, v, lines, *, hardware=False):
    """PyTorch's CUDA mish, ``v * tanh(log1p(exp(v)))``: the declared exp and log1p, then the stable tanh (#498)."""
    x, s = e.fresh('mx'), e.fresh('ms')
    lines += [f'{x} = math.exp {v} {EXP} : f32', f'{s} = math.log1p {x} {LOG1P} : f32']
    t = emit_tanh(e, s, lines, hardware=hardware)
    y = e.fresh('mish')
    lines.append(f'{y} = arith.mulf {v}, {t} : f32')
    return y


def indent(lines, spaces):
    return ''.join(' ' * spaces + line + '\n' for line in lines)


def function(name, views, root, body):
    return (HEADER + views.signature(name) + '\n' + indent(root, 6) + body + FOOTER).encode()


def flat_source(name, rows, n, chain, output, *, out_words=None):
    """``output[i] = chain(i)`` for every ``i < count``; ``count`` is the last argument."""
    words = rows * n
    reads = chain_views(chain)
    views = Views([(v, view_words(v, rows, n, chain)) for v in reads] + [(output, out_words or words)], ['count'])
    e = Emitter()
    lines = []
    value = emit_chain(e, views, chain, '%i', n, lines)
    lines.append(views.store(output, '%i', value))
    body = '      scf.for %i = %zero to %count step %one {\n' + indent(lines, 8) + '      }\n'
    root = e.root()
    return function(name, views, root, body), len(root), views


def moments_finish_source(name, rows, n, width, eps, *, moments='moments', shifted='gemm', mean='mean', denom='denom'):
    """#1343: the GroupNorm statistics of slice ``i < count`` (row ``i / G``, group ``i mod G`` of ``width`` columns)
    from the shifted moments ``(S1, S2) = (moments[2i], moments[2i + 1])`` of its words (the partials output of
    `contraction.tf32_mma_gemm_epilogue [grid, W]`, shift the slice's first word ``shifted[i * width]``), exact FP32:
    ``m1 = S1 / W``, ``mean = shift + m1``, ``raw = S2 / W - m1 * m1``, ``var = raw <= 0 ? +0 : raw`` and
    ``denom = sqrt(var + eps)`` (the finish of kernelbench_l2_gemm_groupnorm `group_stats`)."""
    slices = rows * n // width
    views = Views([(moments, 2 * slices), (shifted, rows * n), (mean, slices), (denom, slices)], ['count'])
    e = Emitter()
    w, two, size, eps_word, zero = e.f32(float(width)), e.index(2), e.index(width), e.f32(eps), e.f32(0.0)
    lines = [f'%ia = arith.muli %i, {two} : index', '%ib = arith.addi %ia, %one : index',
             f'%ic = arith.muli %i, {size} : index',
             views.load(moments, '%ia', '%s1'), views.load(moments, '%ib', '%s2'), views.load(shifted, '%ic', '%shift'),
             f'%m1 = arith.divf %s1, {w} : f32', '%mu = arith.addf %shift, %m1 : f32',
             f'%q = arith.divf %s2, {w} : f32', '%m1sq = arith.mulf %m1, %m1 : f32', '%raw = arith.subf %q, %m1sq : f32',
             f'%low = arith.cmpf ole, %raw, {zero} : f32', f'%var = arith.select %low, {zero}, %raw : f32',
             f'%ve = arith.addf %var, {eps_word} : f32', '%sd = math.sqrt %ve : f32',
             views.store(mean, '%i', '%mu'), views.store(denom, '%i', '%sd')]
    body = '      scf.for %i = %zero to %count step %one {\n' + indent(lines, 8) + '      }\n'
    root = e.root()
    return function(name, views, root, body), len(root), views


def broadcast_source(name, rows, columns, row_view, column_view, output):
    """``output[c*rows + r] = row_view[r] + column_view[c]`` for flat ``i = c*rows + r < count``.

    The PyTorch broadcast of a [rows, 1] tensor plus a [1, columns, 1, 1] parameter, whose
    contiguous result is [1, columns, rows, 1].
    """
    views = Views([(row_view, rows), (column_view, columns), (output, rows * columns)], ['count'])
    e = Emitter()
    lines = [f'%r = arith.remui %i, {e.index(rows)} : index', f'%c = arith.divui %i, {e.index(rows)} : index',
             views.load(row_view, '%r', '%x'), views.load(column_view, '%c', '%b'),
             '%y = arith.addf %x, %b : f32', views.store(output, '%i', '%y')]
    body = '      scf.for %i = %zero to %count step %one {\n' + indent(lines, 8) + '      }\n'
    root = e.root()
    return function(name, views, root, body), len(root), views


def view_words(view, rows, n, chain):
    """Static capacity of a chain view: full tensors, per-column vectors, per-group statistics."""
    for op in chain:
        if op[0] == 'load' and op[1] == view or op[0] == 'residual_product' and op[1] == view:
            return rows * n
        if op[0] in ('add_col', 'mul_col', 'sub_col') and op[1] == view or op[0] == 'affine' and view in op[1:]:
            return n
        if op[0] in ('mul_first', 'minimum_first', 'sub_first', 'add_first') and op[1] == view:
            return 1
        if op[0] == 'normalize' and view in op[1:3]:
            return n if op[3] == 'column' else rows * n // op[4]
        if op[0] in ('add_channel', 'mul_channel') and op[1] == view:
            return op[2]
        if op[0] == 'sq_dev' and op[1] == view:
            return n if op[2] == 'column' else rows * n // op[3]
        if op[0] in ('exp_shifted', 'scale_row', 'div_row', 'add_row') and op[1] == view:
            return rows * n // op[2]
    raise ValueError(f'view {view} is not read by the chain')


class Fold:
    """Two output loops ``o < outer`` (caller scalar), ``j < J``; one readonly fold ``k < K`` over element
    ``e = o*P + j*Q + k*S`` (``pair`` doubles the element index and reads ``2e`` and ``2e + 1``), then an
    epilogue and one store per output view at ``o*J + j``.

    ``reader``: ``('chain', chain, n)`` evaluates a value chain at the element of a [rows, n] tensor;
    ``('views', [(name, words)])`` loads the element of one workspace view.
    ``combine``: ``sum`` (from +0, ``acc + v``), ``max`` (from -inf, ``v <= acc ? acc : v``) or ``min``
    (from +inf, ``acc <= v ? acc : v``).
    ``epilogue``: an `emit_epilogue` spec; ``extra_views`` are the views it reads.
    """

    def __init__(self, name, *, outer, J, K, P, Q, S, reader, combine, epilogue, rows, n,
                 pair=False, extra_views=(), outputs=(), out_words=None):
        self.__dict__.update(locals())
        del self.__dict__['self']

    def source(self):
        e = Emitter()
        if self.reader[0] == 'chain':
            reads = [(v, view_words(v, self.rows, self.n, self.reader[1])) for v in chain_views(self.reader[1])]
        else:
            reads = [(v, w) for v, w in self.reader[1]]
        reads += [x for x in self.extra_views if x[0] not in dict(reads)]
        views = Views(reads + [(o, self.out_words) for o in self.outputs], ['outer'])
        P, Q, S, J, K = (e.index(x) for x in (self.P, self.Q, self.S, self.J, self.K))
        row = [f'%base = arith.muli %o, {P} : index', f'%out_base = arith.muli %o, {J} : index']
        column = [f'%jq = arith.muli %j, {Q} : index', '%first = arith.addi %base, %jq : index']
        initial = e.f32({'sum': 0.0, 'max': NEG_INF, 'min': POS_INF}[self.combine])
        body = [f'%kq = arith.muli %k, {S} : index', '%element = arith.addi %first, %kq : index']
        if self.reader[0] == 'chain':
            chain = self.reader[1]
            if self.pair:
                body += [f'%e0 = arith.muli %element, {e.index(2)} : index', '%e1 = arith.addi %e0, %one : index']
                a = emit_chain(e, views, chain, '%e0', self.n, body)
                b = emit_chain(e, views, chain, '%e1', self.n, body)
                p, value = e.fresh('p'), e.fresh('v')
                body += [f'{p} = arith.cmpf ole, {b}, {a} : f32', f'{value} = arith.select {p}, {a}, {b} : f32']
            else:
                value = emit_chain(e, views, chain, '%element', self.n, body)
        else:
            value = e.fresh('x')
            body.append(views.load(self.reader[1][0][0], '%element', value))
        if self.combine == 'sum':
            body.append(f'%next = arith.addf %acc, {value} : f32')
        elif self.combine == 'max':
            body += [f'%keep = arith.cmpf ole, {value}, %acc : f32', f'%next = arith.select %keep, %acc, {value} : f32']
        elif self.combine == 'min':
            body += [f'%keep = arith.cmpf ole, %acc, {value} : f32', f'%next = arith.select %keep, %acc, {value} : f32']
        else:
            raise ValueError(f'unknown combine {self.combine}')
        after = ['%out_index = arith.addi %out_base, %j : index']
        values = emit_epilogue(self.epilogue, e, views, '%total', after)
        if len(values) != len(self.outputs):
            raise ValueError('epilogue values differ from the output views')
        after += [views.store(view, '%out_index', v) for view, v in zip(self.outputs, values)]
        fold = (f'%total = scf.for %k = %zero to {K} step %one iter_args(%acc = {initial}) -> (f32) {{\n'
                + indent(body, 2) + '  scf.yield %next : f32\n}')
        inner = column + fold.split('\n') + after
        text = ('      scf.for %o = %zero to %outer step %one {\n' + indent(row, 8)
                + f'        scf.for %j = %zero to {J} step %one {{\n' + indent(inner, 10)
                + '        }\n      }\n')
        root = e.root()
        return function(self.name, views, root, text), len(root), views


def emit_epilogue(spec, e, views, total, lines):
    """Values stored after a fold of ``t``. ``spec``:

    - ``('plain',)``: ``t``;
    - ``('scale', f)``: ``t * f``;
    - ``('gelu_of_centered',)``: #80's ``x - x.mean(dim=1)`` of a [rows, 1] tensor (a mean of one value
      divides by one), then GELU;
    - ``('mean', D)``: ``t / D``;
    - ``('log_plus', view[, post])``: logsumexp, ``log(t) + view[out]`` with the declared ``fp32-log-approx/v1``
      (#489), then the value-chain operations ``post`` on the result (#498: #22's mish product, #64's activations);
    - ``('denom', D, eps[, (mean, old_mean, old_var, momentum)])``: ``var = t / D`` (the biased variance of
      a sum of squared deviations), ``sqrt(var + eps)``; with running statistics also
      ``old_mean*(1-m) + mean*m`` and ``old_var*(1-m) + ((var*D)/(D-1))*m`` (PyTorch's unbiased update).
    """
    kind = spec[0]
    if kind == 'plain':
        return [total]
    if kind == 'scale':
        name = e.fresh('v')
        lines.append(f'{name} = arith.mulf {total}, {e.f32(spec[1])} : f32')
        return [name]
    if kind == 'gelu_of_centered':
        mean, d = e.fresh('v'), e.fresh('v')
        lines += [f'{mean} = arith.divf {total}, {e.f32(1.0)} : f32', f'{d} = arith.subf {total}, {mean} : f32']
        return [emit_gelu(e, d, lines)]
    if kind == 'mean':
        lines.append(f'%st_mean = arith.divf {total}, {e.f32(float(spec[1]))} : f32')
        return ['%st_mean']
    if kind == 'log_plus':
        lines += [f'%st_log = math.log {total} {LOG} : f32', views.load(spec[1], '%out_index', '%st_max'),
                  '%st_lse = arith.addf %st_log, %st_max : f32']
        if len(spec) > 2 and spec[2]:
            return [emit_chain(e, views, [('given', '%st_lse')] + list(spec[2]), '%out_index', 1, lines)]
        return ['%st_lse']
    if kind == 'mean_gelu':           # #51 (#485): GELU(t / D)
        mean = e.fresh('v')
        lines.append(f'{mean} = arith.divf {total}, {e.f32(float(spec[1]))} : f32')
        return [emit_gelu(e, mean, lines)]
    if kind == 'mean_gelu_scale':     # #98 (#485): GELU(t / D) * f
        mean, scaled = e.fresh('v'), e.fresh('v')
        lines.append(f'{mean} = arith.divf {total}, {e.f32(float(spec[1]))} : f32')
        g = emit_gelu(e, mean, lines)
        lines.append(f'{scaled} = arith.mulf {g}, {e.f32(spec[2])} : f32')
        return [scaled]
    if kind == 'denom':
        count, eps = spec[1], spec[2]
        D = e.f32(float(count))
        lines += [f'%st_var = arith.divf {total}, {D} : f32', f'%st_ve = arith.addf %st_var, {e.f32(eps)} : f32',
                  '%st_denom = math.sqrt %st_ve : f32']
        out = ['%st_denom']
        if len(spec) > 3:
            mean, old_mean, old_var, momentum = spec[3]
            keep, take = e.f32(1.0 - momentum), e.f32(momentum)
            lines += [views.load(mean, '%out_index', '%st_m'), views.load(old_mean, '%out_index', '%st_rm'),
                      views.load(old_var, '%out_index', '%st_rv'),
                      f'%st_rm0 = arith.mulf %st_rm, {keep} : f32', f'%st_rm1 = arith.mulf %st_m, {take} : f32',
                      '%st_rm2 = arith.addf %st_rm0, %st_rm1 : f32',
                      f'%st_uv0 = arith.mulf %st_var, {D} : f32',
                      f'%st_uv1 = arith.divf %st_uv0, {e.f32(float(count - 1))} : f32',
                      f'%st_rv0 = arith.mulf %st_rv, {keep} : f32', f'%st_rv1 = arith.mulf %st_uv1, {take} : f32',
                      '%st_rv2 = arith.addf %st_rv0, %st_rv1 : f32']
            out += ['%st_rm2', '%st_rv2']
        return out
    raise ValueError(f'unknown epilogue {kind}')


def warp_tree_source(name, rows, view, width, output, *, outputs=1, lanes=4, epilogue=('plain',)):
    """``outputs`` values per row, each from ``width = 32 * lanes * steps`` words: for output ``(row, col)``,
    component ``j`` of step ``t`` adds the ``lanes`` adjacent words at ``(row*outputs + col)*width +
    32*lanes*t + lanes*j + l`` in increasing ``l`` to its carry from +0; then the tree ``s[j] = s[j] + s[j + h]``,
    ``h = 16, ..., 1``; then the epilogue. This is the source form of `loop.warp_fold_tree` (one family)."""
    components = 32
    if width % (components * lanes):
        raise ValueError('whole steps required')
    steps = width // (components * lanes)
    e = Emitter()
    words = rows * outputs * width
    views = Views([(view, words), (output, rows * outputs)], ['rows'])
    m = f'memref<{words}xf32>'
    carries = [f'%acc{j}' for j in range(components)]
    results = [f'%res{j}' for j in range(components)]
    root = [f'%columns = arith.constant {outputs} : index', f'%steps = arith.constant {steps} : index',
            f'%step_pitch = arith.constant {components * lanes} : index',
            f'%row_pitch = arith.constant {outputs * width} : index', f'%output_pitch = arith.constant {width} : index']
    root += [f'%column{c} = arith.constant {c} : index' for c in range(components * lanes)]
    root += ['%initial = arith.constant 0.0 : f32']
    body = ['scf.for %row = %zero to %rows step %one {', '  %base = arith.muli %row, %row_pitch : index',
            '  %out_base = arith.muli %row, %columns : index', '  scf.for %col = %zero to %columns step %one {',
            '    %col_offset = arith.muli %col, %output_pitch : index', '    %row_base = arith.addi %base, %col_offset : index',
            f'    {", ".join(results)} = scf.for %step = %zero to %steps step %one iter_args('
            + ', '.join(f'{c} = %initial' for c in carries) + ') -> (' + ', '.join(['f32'] * components) + ') {',
            '      %offset = arith.muli %step, %step_pitch : index', '      %index_base = arith.addi %row_base, %offset : index']
    final = []
    for j in range(components):
        current = carries[j]
        for l in range(lanes):
            c = j * lanes + l
            body += [f'      %index{c} = arith.addi %index_base, %column{c} : index',
                     f'      %x{c} = memref.load %{view}[%index{c}] : {m}',
                     f'      %sum{c} = arith.addf {current}, %x{c} : f32']
            current = f'%sum{c}'
        final.append(current)
    body += ['      scf.yield ' + ', '.join(final) + ' : ' + ', '.join(['f32'] * components), '    }']
    level, depth = results, 0
    while len(level) > 1:
        half = len(level) // 2
        nxt = []
        for j in range(half):
            node = f'%tree{depth}_{j}'
            body.append(f'    {node} = arith.addf {level[j]}, {level[j + half]} : f32')
            nxt.append(node)
        level, depth = nxt, depth + 1
    tail = []
    value = emit_epilogue(epilogue, e, views, level[0], tail)[0]
    body += ['    ' + line for line in tail]
    body += ['    %out_index = arith.addi %out_base, %col : index',
             '    ' + views.store(output, '%out_index', value), '  }', '}']
    lines = e.root()
    lines = lines[:2] + root + lines[2:]
    return function(name, views, lines, indent(body, 6)), len(lines), views


def tree_source(name, rows, view, count, output, epilogue=('plain',)):
    """``output[r]`` = the tree ``s[y] = s[y] + s[y + h]``, ``h = count/2, ..., 1``, over ``view[r*count + y]``,
    then the epilogue, for every ``r < rows`` (a flat loop)."""
    e = Emitter()
    views = Views([(view, rows * count), (output, rows)], ['count'])
    lines = [f'%start = arith.muli %i, {e.index(count)} : index']
    level = []
    for y in range(count):
        at = '%start' if y == 0 else e.fresh('at')
        if y:
            lines.append(f'{at} = arith.addi %start, {e.index(y)} : index')
        value = e.fresh('w')
        lines.append(views.load(view, at, value))
        level.append(value)
    while len(level) > 1:
        half = len(level) // 2
        nxt = []
        for y in range(half):
            node = e.fresh('t')
            lines.append(f'{node} = arith.addf {level[y]}, {level[y + half]} : f32')
            nxt.append(node)
        level = nxt
    value = emit_epilogue(epilogue, e, views, level[0], lines)[0]
    lines.append(views.store(output, '%i', value))
    body = '      scf.for %i = %zero to %count step %one {\n' + indent(lines, 8) + '      }\n'
    root = e.root()
    return function(name, views, root, body), len(root), views
