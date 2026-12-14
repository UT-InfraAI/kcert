"""Ordered depthwise convolution on NHWC storage (#1596).

The L3 caller owns NCHW buffers. Both boundary permutations are explicit
kernels so timing a complete group includes their cost.
"""
from __future__ import annotations

import math

import lower
from bench.kernelbench.l1.conv.conv_standard import nhwc
from bench.kernelbench.l1.conv.conv_standard.workload import Conv


def admissible(g):
    return (g.groups == g.ic == g.oc and min(g.batch, g.ic, *g.spatial, *g.out) > 0
            and tuple(g.kernel) in ((3, 3), (5, 5)) and tuple(g.stride) in ((1, 1), (2, 2))
            and tuple(g.dilation) == (1, 1) and min(g.padding) >= 0)


def transpose(family, batch, channels, pixels, src, dst, block):
    # Interchanging channels and pixels in the same exact permutation gives the inverse.
    shape = Conv(batch, 1, channels, (1, pixels), (1, 1), bias=False)
    source = nhwc.transpose_source(shape)
    rows = nhwc.transpose_rows(shape)
    sizes = [(shape.inputs, 'in'), (shape.inputs, 'out')]
    return family.kernel('depthwise_layout', source, family.flat_contract(sizes, rows),
                         family.flat_witness(sizes),
                         [('loop.map_output_folds', [lower.root_loop_site(source)],
                           [min(65535, math.ceil(shape.inputs / block)), block], [])],
                         [('buffer', *src), ('buffer', *dst), ('integer', rows)], {})


def source(g, tail, family):
    """Rows are output pixels and the columns of each row are contiguous channels."""
    b = family.Body()
    oh, ow = g.out
    h, w = g.spatial
    per_image = b.index(oh * ow)
    channels = b.index(g.ic)
    zero = b.f32(0)
    row = [f'%batch = arith.divui %r, {per_image} : index',
           f'%pixel = arith.remui %r, {per_image} : index',
           f'%oy = arith.divui %pixel, {b.index(ow)} : index',
           f'%ox = arith.remui %pixel, {b.index(ow)} : index',
           f'%inputbase = arith.muli %batch, {b.index(h * w * g.ic)} : index',
           f'%outbase = arith.muli %r, {channels} : index']
    term = [f'%ky = arith.divui %tap, {b.index(g.kernel[1])} : index',
            f'%kx = arith.remui %tap, {b.index(g.kernel[1])} : index']
    more, (iy, ix), flag = family.window_lines(b, g, '%oy', '%ox', '%ky', '%kx')
    term += more + [
        f'%iyw = arith.muli {iy}, {b.index(w)} : index',
        f'%xy = arith.addi %iyw, {ix} : index',
        f'%xyc = arith.muli %xy, {channels} : index',
        '%base = arith.addi %inputbase, %xyc : index',
        '%addr = arith.addi %base, %chan : index',
        f'%raw = memref.load %input[%addr] : memref<{g.inputs}xf32>']
    if flag:
        term.append(f'%x = arith.select {flag}, %raw, {zero} : f32')
    term += ['%wi = arith.addi %wbase, %tap : index',
             f'%wt = memref.load %weight[%wi] : memref<{g.weights}xf32>',
             f'%next = math.fma {"%x" if flag else "%raw"}, %wt, %acc : f32']
    value, after = '%sum', []
    if g.bias:
        after += [f'%bv = memref.load %bias[%chan] : memref<{g.oc}xf32>',
                  '%biased = arith.addf %sum, %bv : f32']
        value = '%biased'
    extra, value = family.tail_lines(b, value, tail)
    after += extra + ['%oi = arith.addi %outbase, %chan : index',
                      f'memref.store {value}, %output[%oi] : memref<{g.outputs}xf32>']
    taps = b.index(g.taps)
    bias = f'%bias: memref<{g.oc}xf32>, ' if g.bias else ''
    code = (family.HEADER +
            f'    gpu.func @depthwise_nhwc(%input: memref<{g.inputs}xf32>, %weight: memref<{g.weights}xf32>, '
            f'{bias}%output: memref<{g.outputs}xf32>, %rows: index) kernel {{\n' +
            family.indent(b.root(), 6) +
            '      scf.for %r = %zero to %rows step %one {\n' + family.indent(row, 8) +
            f'        scf.for %chan = %zero to {channels} step %one {{\n'
            f'          %wbase = arith.muli %chan, {taps} : index\n'
            f'          %sum = scf.for %tap = %zero to {taps} step %one iter_args(%acc = {zero}) -> (f32) {{\n' +
            family.indent(term, 12) + '            scf.yield %next : f32\n          }\n' +
            family.indent(after, 10) + '        }\n      }\n' + family.FOOTER)
    return code.encode(), len(b.root())


def scalar_kernels(g, info, plan, tail, out, family):
    if not admissible(g) or info.get('out_pitch', g.oc*g.out_plane) != g.oc*g.out_plane:
        raise lower.Unsupported('conv_depthwise_nhwc', 'requires packed depthwise 3x3 or 5x5, stride 1 or 2')
    block = plan['block']
    x = (f'ws:depthwise-nhwc-in:{g.inputs}', 0)
    y = (f'ws:depthwise-nhwc-out:{g.outputs}', 0)
    code, site = source(g, tail, family)
    sizes = [(g.inputs, 'in'), (g.weights, 'in')] + ([(g.oc, 'in')] if g.bias else []) + [(g.outputs, 'out')]
    buffers = [x, info['b']] + ([info['bias']] if g.bias else []) + [y]
    rows = g.batch * g.out_plane
    stage = family.kernel('depthwise_nhwc', code, family.flat_contract(sizes, rows), family.flat_witness(sizes),
                          [('loop.map_output_folds', [site], [min(65535, math.ceil(g.outputs/block)), block], [])],
                          [('buffer', *buf) for buf in buffers] + [('integer', rows)], {**g.notes(), 'tail': list(tail)})
    return [transpose(family, g.batch, g.ic, g.plane, info['a'], x, block), stage,
            transpose(family, g.batch, g.out_plane, g.oc, y, out, block)], {x[0]: g.inputs, y[0]: g.outputs}


def pair_source(g, tail, family):
    """One flat work item per (image, output row, column pair, channel).
    Two distinct outputs permit the exact lane vectorizer to write both at %i.
    """
    b = family.Body()
    h, w = g.spatial
    oh, ow = g.out
    k = g.kernel[0]
    step = g.stride[0]
    ph, pw = g.padding
    pairs = (ow + 1) // 2
    count = g.batch * oh * pairs * g.ic
    zero = b.f32(0)
    packet = g.ic % 4 == 0
    if packet:
        # Express the common base of all four lanes directly. LLVM can combine
        # the adjacent scalar source loads in the proved expanded lane group,
        # even when the channel count is not a power of two (e.g. 672).
        ops = [f'%group = arith.divui %i, {b.index(4)} : index',
               f'%lane = arith.remui %i, {b.index(4)} : index',
               f'%cp = arith.remui %group, {b.index(g.ic // 4)} : index',
               f'%chanbase = arith.muli %cp, {b.index(4)} : index',
               '%chan = arith.addi %chanbase, %lane : index',
               f'%pixel = arith.divui %group, {b.index(g.ic // 4)} : index']
    else:
        ops = [f'%chan = arith.remui %i, {b.index(g.ic)} : index',
               f'%pixel = arith.divui %i, {b.index(g.ic)} : index']
    ops += [
        f'%pair = arith.remui %pixel, {b.index(pairs)} : index',
        f'%row = arith.divui %pixel, {b.index(pairs)} : index',
        f'%oy = arith.remui %row, {b.index(oh)} : index',
        f'%batch = arith.divui %row, {b.index(oh)} : index',
        f'%sy = arith.muli %oy, {b.index(step)} : index',
        f'%sx = arith.muli %pair, {b.index(2*step)} : index',
        f'%image = arith.muli %batch, {b.index(h*w*g.ic)} : index',
        f'%wbase = arith.muli %chan, {b.index(k*k)} : index',
    ]

    def axis(tag, origin, tap, extent, pad):
        ops.extend([
            f'%{tag}p = arith.addi %{origin}, {b.index(tap)} : index',
            f'%{tag}lo = arith.cmpi uge, %{tag}p, {b.index(pad)} : index',
            f'%{tag}hi = arith.cmpi ult, %{tag}p, {b.index(pad+extent)} : index',
            f'%{tag}ok = arith.andi %{tag}lo, %{tag}hi : i1',
            f'%{tag}shift = arith.addi %{tag}p, {b.index((-pad) % extent)} : index',
            f'%{tag} = arith.remui %{tag}shift, {b.index(extent)} : index',
        ])

    for column in range(k + step):
        axis(f'x{column}', 'sx', column, w, pw)
    sums = [zero, zero]
    for ky in range(k):
        axis(f'y{ky}', 'sy', ky, h, ph)
        ops += [f'%row{ky} = arith.muli %y{ky}, {b.index(w)} : index']
        for column in range(k + step):
            tag = f't{ky}_{column}'
            ops += [f'%{tag}ok = arith.andi %y{ky}ok, %x{column}ok : i1',
                    f'%{tag}xy = arith.addi %row{ky}, %x{column} : index',
                    f'%{tag}site = arith.muli %{tag}xy, {b.index(g.ic)} : index',
                    f'%{tag}base = arith.addi %image, %{tag}site : index',
                    *([f'%{tag}packet = arith.addi %{tag}base, %chanbase : index',
                       f'%{tag}addr = arith.addi %{tag}packet, %lane : index'] if packet else
                      [f'%{tag}addr = arith.addi %{tag}base, %chan : index']),
                    f'%{tag}raw = memref.load %input[%{tag}addr] : memref<{g.inputs}xf32>',
                    f'%{tag} = arith.select %{tag}ok, %{tag}raw, {zero} : f32']
        for kx in range(k):
            t = ky*k + kx
            ops += [f'%wi{t} = arith.addi %wbase, {b.index(t)} : index',
                    f'%w{t} = memref.load %weight[%wi{t}] : memref<{g.weights}xf32>']
            for side in range(2):
                val = f'%sum{side}_{t}'
                ops.append(f'{val} = math.fma %t{ky}_{side*step+kx}, %w{t}, {sums[side]} : f32')
                sums[side] = val
    if g.bias:
        ops.append(f'%biasval = memref.load %bias[%chan] : memref<{g.ic}xf32>')
    for side, output in enumerate(('even', 'odd')):
        val = sums[side]
        if g.bias:
            ops.append(f'%bias{side} = arith.addf {val}, %biasval : f32')
            val = f'%bias{side}'
        extra, val = family.tail_lines(b, val, tail, prefix=f'e{side}_')
        ops += extra + [f'memref.store {val}, %{output}[%i] : memref<{count}xf32>']
    bias = f'%bias: memref<{g.oc}xf32>, ' if g.bias else ''
    code = (family.HEADER +
            f'    gpu.func @depthwise_pair(%input: memref<{g.inputs}xf32>, %weight: memref<{g.weights}xf32>, {bias}'
            f'%even: memref<{count}xf32>, %odd: memref<{count}xf32>, %count: index) kernel {{\n' +
            family.indent(b.root(), 6) + '      scf.for %i = %zero to %count step %one {\n' +
            family.indent(ops, 8) + '      }\n' + family.FOOTER)
    return code.encode(), len(b.root()), count


def unpack_pairs(g, count, even, odd, out, family, block):
    """Gather the valid members of each pair directly into the NCHW caller."""
    b = family.Body()
    oh, ow = g.out
    plane = b.index(oh * ow)
    width = b.index(ow)
    pairs = b.index((ow + 1) // 2)
    channels = b.index(g.oc)
    two = b.index(2)
    body = [
        f'%pixel = arith.remui %i, {plane} : index',
        f'%imagechan = arith.divui %i, {plane} : index',
        f'%image = arith.divui %imagechan, {channels} : index',
        f'%chan = arith.remui %imagechan, {channels} : index',
        f'%x = arith.remui %pixel, {width} : index',
        f'%y = arith.divui %pixel, {width} : index',
        f'%imagebase = arith.muli %image, {b.index(oh)} : index',
        '%row = arith.addi %imagebase, %y : index',
        f'%rowbase = arith.muli %row, {pairs} : index',
        f'%pair = arith.divui %x, {two} : index',
        '%site = arith.addi %rowbase, %pair : index',
        f'%base = arith.muli %site, {channels} : index',
        '%addr = arith.addi %base, %chan : index',
        f'%side = arith.remui %x, {two} : index',
        '%left = arith.cmpi eq, %side, %zero : index',
        f'%a = memref.load %even[%addr] : memref<{count}xf32>',
        f'%b = memref.load %odd[%addr] : memref<{count}xf32>',
        '%value = arith.select %left, %a, %b : f32',
        f'memref.store %value, %out[%i] : memref<{g.outputs}xf32>',
    ]
    src = (family.HEADER +
           f'    gpu.func @unpack_pairs(%even: memref<{count}xf32>, %odd: memref<{count}xf32>, '
           f'%out: memref<{g.outputs}xf32>, %total: index) kernel {{\n' +
           family.indent(b.root(), 6) + '      scf.for %i = %zero to %total step %one {\n' +
           family.indent(body, 8) + '      }\n' + family.FOOTER)
    sizes = [(count, 'in'), (count, 'in'), (g.outputs, 'out')]
    args = [('buffer', *buf) for buf in (even, odd, out)] + [('integer', g.outputs)]
    steps = [('loop.parallelize', [len(b.root())], [min(65535, math.ceil(g.outputs / block)), block], [])]
    return family.kernel('depthwise_unpack_pairs', src.encode(), family.flat_contract(sizes, g.outputs),
                         family.flat_witness(sizes), steps, args, {})


def kernels(g, info, plan, tail, out, family):
    if not admissible(g) or info.get('out_pitch', g.oc * g.out_plane) != g.oc * g.out_plane:
        raise lower.Unsupported('conv_depthwise_nhwc', 'requires packed depthwise 3x3 or 5x5, stride 1 or 2')
    block = plan['block']
    code, site, count = pair_source(g, tail, family)
    nhwc = (f'ws:depthwise-nhwc-in:{g.inputs}', 0)
    even = (f'ws:depthwise-even:{count}', 0)
    odd = (f'ws:depthwise-odd:{count}', 0)
    sizes = [(g.inputs, 'in'), (g.weights, 'in')] + ([(g.oc, 'in')] if g.bias else [])
    sizes += [(count, 'out'), (count, 'out')]
    bufs = [nhwc, info['b']] + ([info['bias']] if g.bias else []) + [even, odd]
    args = [('buffer', *buf) for buf in bufs] + [('integer', count)]
    steps = [('conv.depthwise_nhwc', [site], [min(65535, math.ceil(count / block)), block], [])]
    contract = family.flat_contract(sizes, count)
    if g.ic % 4 == 0:
        # These views are private layout and pair buffers in the L3 program.
        for index in (0, len(sizes) - 2, len(sizes) - 1):
            contract['buffers'][index]['alignment'] = 16
    stage = family.kernel('depthwise_nhwc', code, contract, family.flat_witness(sizes),
                          steps, args, {**g.notes(), 'tail': list(tail), 'required_schedule': True})
    return [transpose(family, g.batch, g.ic, g.plane, info['a'], nhwc, block),
            stage, unpack_pairs(g, count, even, odd, out, family, block)], {
                nhwc[0]: g.inputs, even[0]: count, odd[0]: count}
