"""Normalization statistics stages of Level 2 pipelines (#481): the shifted-data moments, combine levels and
statistics of the L1 InstanceNorm/GroupNorm/BatchNorm studies (#288, #305, #306), generalized to any owner
layout and to a convolution bias added in the prologue.

The algorithm is unchanged: every owner folds `d = z - k` and `d*d` from +0 in increasing order, where
`k` is the first element of the normalized group; combine levels fold the partials of each group in
increasing order; the statistics stage folds the last level and computes
`m1 = u1/D`, `var = max(u2/D - m1*m1, +0)`, `mean = k + m1`, `denom = sqrt(var + eps)` (and BatchNorm's
running statistics). Every operation is one nearest-even FP32 operation fixed by the source.
"""
from __future__ import annotations
from math import prod

from bench.kernelbench.l2.common.sources import Text, f32


def nearest(value):
    """The FP32 value nearest to a decimal constant (as PyTorch's FP32 kernels use eps and momentum)."""
    import struct
    return struct.unpack('<f', struct.pack('<f', value))[0]


def _index(v):
    return f'arith.constant {v} : index'


def _digits(t, index, digits, prefix):
    """Mixed-radix decomposition of `index` (outermost digit first) and the address sum of digit * stride."""
    names, rest = [], index
    for n, (radix, stride) in enumerate(digits):
        if n < len(digits) - 1:
            names.append(t.op(f'{prefix}{n}', f'arith.divui {rest}, %{prefix}inner{n} : index'))
            rest = t.op(f'{prefix}rest{n}', f'arith.remui {rest}, %{prefix}inner{n} : index')
        else:
            names.append(rest)
    offset = None
    for n, (radix, stride) in enumerate(digits):
        term = names[n] if stride == 1 else t.op(f'{prefix}off{n}', f'arith.muli {names[n]}, %{prefix}stride{n} : index')
        offset = term if offset is None else t.op(f'{prefix}sum{n}', f'arith.addi {offset}, {term} : index')
    return names, offset


def _digit_constants(root, digits, prefix):
    for n, (radix, stride) in enumerate(digits):
        if n < len(digits) - 1:
            root.op(f'{prefix}inner{n}', _index(prod(r for r, _ in digits[n + 1:])))
        if stride != 1:
            root.op(f'{prefix}stride{n}', _index(stride))


def moments_fold(name, *, groups, digits, group_stride, count, pitch, inputs, mode, shift_stride=None, bias=None,
                 shift_view=False, value_transform=None, value_inputs=()):
    """Two-carry folds: group `g` (bounded by the caller scalar) has `prod(radix)` owners; owner `j` decomposes
    into `digits` [(radix, stride)] (outermost first) and folds `count` words at
    `g*group_stride + sum(digit*stride) + k*pitch` in increasing `k`, both carries from +0.

    - mode 'raw': `d = (x + bias[c]) - shift`, carries `+= d` and `+= d*d`; `shift = x[g*shift_stride] + bias[c0]`
      is the group's first element. `bias` = (channels, gm, gmul, digit position or None): the channel is
      `(g mod gm)*gmul` plus that owner digit, and `c0 = (g mod gm)*gmul`. Without `bias`, `z = x`.
    - mode 'partial': carries `+= t1[i]` and `+= t2[i]` (a combine level).
    - `shift_view`: the shift is `k[g]` of a caller view (a sampled mean, `sample_mean`) instead.

    An optional value_transform adds pure operations after the bias and before subtraction.
    Its readonly value_inputs are named memory views immediately after the bias argument.
    Owner (g, j) stores both carries at `g*owners + j`. Arguments: x (and bias, and k) or t1, t2; then s1, s2,
    groups."""
    owners = prod(r for r, _ in digits)
    root = Text(6)
    for n, v in (('zero', 0), ('one', 1), ('owners', owners), ('count', count), ('pitch', pitch),
                 ('group_stride', group_stride)):
        root.op(n, _index(v))
    if mode == 'raw':
        if not shift_view:
            root.op('shift_stride', _index(shift_stride))
        if bias:
            root.op('gm', _index(bias[1]))
            root.op('gmul', _index(bias[2]))
    _digit_constants(root, digits, 'o')
    root.op('initial', 'arith.constant 0.0 : f32')
    row = Text(8)
    row.op('out_base', 'arith.muli %g, %owners : index')
    row.op('gbase', 'arith.muli %g, %group_stride : index')
    if mode == 'raw':
        if not shift_view:
            row.op('shift_index', 'arith.muli %g, %shift_stride : index')
        if bias:
            row.op('gmod', 'arith.remui %g, %gm : index')
            row.op('bias_base', 'arith.muli %gmod, %gmul : index')
    col = Text(10)
    names, offset = _digits(col, '%j', digits, 'o')
    base = col.op('base', f'arith.addi %gbase, {offset} : index')
    outputs = groups * owners
    fold = Text(12)
    fold.op('offset', 'arith.muli %k, %pitch : index')
    fold.op('index', f'arith.addi {base}, %offset : index')
    if mode == 'raw':
        channels = bias[0] if bias else 0
        if bias:
            bidx = '%bias_base' if bias[3] is None else col.op('bias_index', f'arith.addi %bias_base, {names[bias[3]]} : index')
            col.op('b', f'memref.load %bias[{bidx}] : memref<{channels}xf32>')
        if shift_view:
            col.op('shift', f'memref.load %shift_k[%g] : memref<{groups}xf32>')
        elif bias:
            col.op('s0', f'memref.load %x[%shift_index] : memref<{inputs}xf32>')
            col.op('sb', f'memref.load %bias[%bias_base] : memref<{channels}xf32>')
            col.op('shift', 'arith.addf %s0, %sb : f32')
        else:
            col.op('shift', f'memref.load %x[%shift_index] : memref<{inputs}xf32>')
        fold.op('v', f'memref.load %x[%index] : memref<{inputs}xf32>')
        value = fold.op('z', 'arith.addf %v, %b : f32') if bias else '%v'
        if value_transform is not None:
            value = value_transform(root, fold, value)
        fold.op('d', f'arith.subf {value}, %shift : f32')
        fold.op('q', 'arith.mulf %d, %d : f32')
        fold.op('a_next', 'arith.addf %a, %d : f32')
        fold.op('b_next', 'arith.addf %bb, %q : f32')
        args = [f'%x: memref<{inputs}xf32>'] + ([f'%bias: memref<{channels}xf32>'] if bias else [])
        args += [f'%{name}: memref<{words}xf32>' for name, words in value_inputs]
        args += [f'%shift_k: memref<{groups}xf32>'] if shift_view else []
        views = [(inputs, False)] + ([(channels, False)] if bias else [])
        views += [(words, False) for _, words in value_inputs]
        views += [(groups, False)] if shift_view else []
    else:
        fold.op('p1', f'memref.load %t1[%index] : memref<{inputs}xf32>')
        fold.op('a_next', 'arith.addf %a, %p1 : f32')
        fold.op('p2', f'memref.load %t2[%index] : memref<{inputs}xf32>')
        fold.op('b_next', 'arith.addf %bb, %p2 : f32')
        args = [f'%t1: memref<{inputs}xf32>', f'%t2: memref<{inputs}xf32>']
        views = [(inputs, False), (inputs, False)]
    sites = len(root.lines)
    args += [f'%s1: memref<{outputs}xf32>', f'%s2: memref<{outputs}xf32>', '%groups: index']
    views += [(outputs, True), (outputs, True)]
    text = f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @{name}({", ".join(args)}) kernel {{
{root.text()}      scf.for %g = %zero to %groups step %one {{
{row.text()}        scf.for %j = %zero to %owners step %one {{
{col.text()}          %u1, %u2 = scf.for %k = %zero to %count step %one iter_args(%a = %initial, %bb = %initial) -> (f32, f32) {{
{fold.text()}            scf.yield %a_next, %b_next : f32, f32
          }}
          %out_index = arith.addi %out_base, %j : index
          memref.store %u1, %s1[%out_index] : memref<{outputs}xf32>
          memref.store %u2, %s2[%out_index] : memref<{outputs}xf32>
        }}
      }}
      gpu.return
    }}
  }}
}}
'''
    return text.encode(), views, {'map_site': [sites], 'fold_site': [sites, len(row.lines), len(col.lines)],
                                  'owners': owners, 'outputs': outputs}


def stats(name, *, groups, count, elements, epsilon, inputs, partials, shift_stride=None, bias=None, running=None,
          shift_view=False, image_fragment_slots=None, running_in_place=False):
    """Per group `g`: the two-carry fold of its `count` partials (at `g*count + column`) from +0, then
    `m1 = u1/D`, `var = max(u2/D - m1*m1, +0)`, `mean = shift + m1`, `denom = sqrt(var + eps)` with D = `elements`,
    and the group's first element `shift = x[g*shift_stride] (+ bias[(g mod gm)*gmul])`. With `running` =
    (momentum, keep), BatchNorm's running statistics `rm*keep + mean*momentum` and
    `rv*keep + ((var*D)/(D-1))*momentum` (L1 #306). Arguments: x, (bias), t1, t2, (rm, rv), mean, denom,
    (new_rm, new_rv), groups. With `shift_view` the shift is `k[g]` and the arguments start at k (no x, no bias).
    With `image_fragment_slots`, consume the per-image, per-channel records in image order and then slot order.
    With `running_in_place`, store the updates into the same owned, initialized rm and rv views."""
    if running_in_place and running is None:
        raise ValueError('in-place statistics require a running update')
    root = Text(6)
    names = (('zero', 0), ('one', 1), ('columns', count)) + ((('shift_stride', shift_stride),) if not shift_view else ())
    for n, v in names:
        root.op(n, _index(v))
    if image_fragment_slots is not None:
        if not image_fragment_slots > 0 or count % image_fragment_slots or partials != groups * count:
            raise ValueError('invalid image and fragment layout')
        root.op('fragment_slots', _index(image_fragment_slots))
        root.op('image_stride', _index(groups * image_fragment_slots))
    if bias and not shift_view:
        root.op('gm', _index(bias[1]))
        root.op('gmul', _index(bias[2]))
    root.op('initial', 'arith.constant 0.0 : f32')
    root.op('count_f', f'arith.constant {f32(float(elements))} : f32')
    root.op('epsilon', f'arith.constant {f32(nearest(epsilon))} : f32')
    if running:
        root.op('degrees', f'arith.constant {f32(float(elements - 1))} : f32')
        root.op('momentum', f'arith.constant {f32(nearest(running[0]))} : f32')
        root.op('keep', f'arith.constant {f32(nearest(running[1]))} : f32')
    sites = len(root.lines)
    channels = bias[0] if bias else 0
    if shift_view:
        args, views = [f'%shift_k: memref<{groups}xf32>'], [(groups, False)]
    else:
        args = [f'%x: memref<{inputs}xf32>'] + ([f'%bias: memref<{channels}xf32>'] if bias else [])
        views = [(inputs, False)] + ([(channels, False)] if bias else [])
    args += [f'%t1: memref<{partials}xf32>', f'%t2: memref<{partials}xf32>']
    views += [(partials, False), (partials, False)]
    if running:
        args += [f'%rm: memref<{groups}xf32>', f'%rv: memref<{groups}xf32>']
        views += [(groups, running_in_place), (groups, running_in_place)]
    args += [f'%mean: memref<{groups}xf32>', f'%denom: memref<{groups}xf32>']
    views += [(groups, True), (groups, True)]
    if running and not running_in_place:
        args += [f'%new_rm: memref<{groups}xf32>', f'%new_rv: memref<{groups}xf32>']
        views += [(groups, True), (groups, True)]
    shift = Text(10)
    if not shift_view:
        shift.op('shift_index', 'arith.muli %g, %shift_stride : index')
    if shift_view:
        shift.op('shift', f'memref.load %shift_k[%g] : memref<{groups}xf32>')
    elif bias:
        shift.op('s0', f'memref.load %x[%shift_index] : memref<{inputs}xf32>')
        shift.op('gmod', 'arith.remui %g, %gm : index')
        shift.op('bias_base', 'arith.muli %gmod, %gmul : index')
        shift.op('sb', f'memref.load %bias[%bias_base] : memref<{channels}xf32>')
        shift.op('shift', 'arith.addf %s0, %sb : f32')
    else:
        shift.op('shift', f'memref.load %x[%shift_index] : memref<{inputs}xf32>')
    tail = Text(10)
    tail.op('m1', 'arith.divf %u1, %count_f : f32')
    tail.op('second', 'arith.divf %u2, %count_f : f32')
    tail.op('square', 'arith.mulf %m1, %m1 : f32')
    tail.op('raw', 'arith.subf %second, %square : f32')
    tail.op('nonpositive', 'arith.cmpf ole, %raw, %initial : f32')
    tail.op('variance', 'arith.select %nonpositive, %initial, %raw : f32')
    tail.op('shifted', 'arith.addf %variance, %epsilon : f32')
    tail.op('root', 'math.sqrt %shifted : f32')
    tail.op('average', 'arith.addf %shift, %m1 : f32')
    tail.op('out_index', 'arith.addi %g, %slot : index')
    if running:
        tail.op('old_mean', f'memref.load %rm[%out_index] : memref<{groups}xf32>')
        tail.op('old_var', f'memref.load %rv[%out_index] : memref<{groups}xf32>')
        tail.op('kept_mean', 'arith.mulf %old_mean, %keep : f32')
        tail.op('moved_mean', 'arith.mulf %average, %momentum : f32')
        tail.op('updated_mean', 'arith.addf %kept_mean, %moved_mean : f32')
        tail.op('total', 'arith.mulf %variance, %count_f : f32')
        tail.op('unbiased', 'arith.divf %total, %degrees : f32')
        tail.op('kept_var', 'arith.mulf %old_var, %keep : f32')
        tail.op('moved_var', 'arith.mulf %unbiased, %momentum : f32')
        tail.op('updated_var', 'arith.addf %kept_var, %moved_var : f32')
    tail.raw(f'memref.store %average, %mean[%out_index] : memref<{groups}xf32>')
    tail.raw(f'memref.store %root, %denom[%out_index] : memref<{groups}xf32>')
    if running:
        mean_view, var_view = ('rm', 'rv') if running_in_place else ('new_rm', 'new_rv')
        tail.raw(f'memref.store %updated_mean, %{mean_view}[%out_index] : memref<{groups}xf32>')
        tail.raw(f'memref.store %updated_var, %{var_view}[%out_index] : memref<{groups}xf32>')
    address = Text(12)
    if image_fragment_slots is None:
        address.op('row_index', 'arith.addi %base, %column : index')
        address.op('index', 'arith.addi %row_index, %slot : index')
    else:
        address.op('image', 'arith.divui %column, %fragment_slots : index')
        address.op('within_image', 'arith.remui %column, %fragment_slots : index')
        address.op('image_base', 'arith.muli %image, %image_stride : index')
        address.op('row_index', 'arith.addi %image_base, %base : index')
        address.op('index', 'arith.addi %row_index, %within_image : index')
    group_stride = '%columns' if image_fragment_slots is None else '%fragment_slots'
    text = f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @{name}({", ".join(args + ["%groups: index"])}) kernel {{
{root.text()}      scf.for %g = %zero to %groups step %one {{
        %base = arith.muli %g, {group_stride} : index
        scf.for %slot = %zero to %one step %one {{
{shift.text()}          %u1, %u2 = scf.for %column = %zero to %columns step %one iter_args(%a = %initial, %b = %initial) -> (f32, f32) {{
{address.text()}            %p1 = memref.load %t1[%index] : memref<{partials}xf32>
            %a_next = arith.addf %a, %p1 : f32
            %p2 = memref.load %t2[%index] : memref<{partials}xf32>
            %b_next = arith.addf %b, %p2 : f32
            scf.yield %a_next, %b_next : f32, f32
          }}
{tail.text()}        }}
      }}
      gpu.return
    }}
  }}
}}
'''
    return text.encode(), views, {'map_site': [sites], 'fold_site': [sites, 1, len(shift.lines)]}


def sample_mean(name, *, groups, digits, group_stride, inputs, bias=None, offset=0, value_transform=None,
                value_inputs=()):
    """The shift of a normalized group: the FP32 mean of a fixed sample of it. Group `g` folds from +0, in
    increasing `t`, the words at `g*group_stride + offset + sum(digit*stride)` with `t` decomposed into `digits`
    [(radix, stride)] (outermost first), each plus `bias[(g mod gm)*gmul + digit]` (`bias` = (channels, gm, gmul,
    digit position)), and divides the sum by the sample size. Arguments: x, (bias), value_inputs, k, groups.
    The readonly value_inputs are available to an optional pure value_transform."""
    count = prod(r for r, _ in digits)
    root = Text(6)
    for n, v in (('zero', 0), ('one', 1), ('count', count), ('group_stride', group_stride), ('sample_offset', offset)):
        root.op(n, _index(v))
    if bias:
        root.op('gm', _index(bias[1]))
        root.op('gmul', _index(bias[2]))
    _digit_constants(root, digits, 's')
    root.op('initial', 'arith.constant 0.0 : f32')
    root.op('size', f'arith.constant {f32(float(count))} : f32')
    row = Text(8)
    row.op('gstart', 'arith.muli %g, %group_stride : index')
    row.op('gbase', 'arith.addi %gstart, %sample_offset : index')
    if bias:
        row.op('gmod', 'arith.remui %g, %gm : index')
        row.op('bias_base', 'arith.muli %gmod, %gmul : index')
    fold = Text(12)
    names, address = _digits(fold, '%t', digits, 's')
    fold.op('index', f'arith.addi %gbase, {address} : index')
    fold.op('v', f'memref.load %x[%index] : memref<{inputs}xf32>')
    value = '%v'
    channels = bias[0] if bias else 0
    if bias:
        fold.op('bias_index', f'arith.addi %bias_base, {names[bias[3]]} : index')
        fold.op('b', f'memref.load %bias[%bias_index] : memref<{channels}xf32>')
        value = fold.op('z', 'arith.addf %v, %b : f32')
    if value_transform is not None:
        value = value_transform(root, fold, value)
    sites = len(root.lines)
    fold.op('next', f'arith.addf %acc, {value} : f32')
    args = [f'%x: memref<{inputs}xf32>'] + ([f'%bias: memref<{channels}xf32>'] if bias else [])
    args += [f'%{name}: memref<{words}xf32>' for name, words in value_inputs]
    args += [f'%shift_k: memref<{groups}xf32>', '%groups: index']
    views = [(inputs, False)] + ([(channels, False)] if bias else [])
    views += [(words, False) for _, words in value_inputs] + [(groups, True)]
    text = f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @{name}({", ".join(args)}) kernel {{
{root.text()}      scf.for %g = %zero to %groups step %one {{
{row.text()}        scf.for %slot = %zero to %one step %one {{
          %sum = scf.for %t = %zero to %count step %one iter_args(%acc = %initial) -> (f32) {{
{fold.text()}            scf.yield %next : f32
          }}
          %mean = arith.divf %sum, %size : f32
          %out_index = arith.addi %g, %slot : index
          memref.store %mean, %shift_k[%out_index] : memref<{groups}xf32>
        }}
      }}
      gpu.return
    }}
  }}
}}
'''
    return text.encode(), views, {'map_site': [sites], 'fold_site': [sites, len(row.lines), 0], 'count': count}


def gamma(n, u=2.0 ** -24):
    return n * u / (1 - n * u)


def normalized_bound(L, kappa, mean_over_scale, magnitude, u=2.0 ** -24):
    """The L1 #288 first-order bound on a normalized value `(x - mean)/denom` of the shifted-data source:
    `gamma_{L+1} sqrt(1 + kappa) + u|mu|/S + |y| (1.5 gamma_{L+4} (1 + kappa) + 3.5u)` (L1 #305/#306, with `L`
    the rounded additions on a path; callers add one per inexact division by D)."""
    import math
    return (gamma(L + 1) * math.sqrt(1 + kappa) + u * mean_over_scale
            + magnitude * (1.5 * gamma(L + 4) * (1 + kappa) + 3.5 * u))
