"""Space-to-depth strided convolution (family_conv 'conv_s2d'): a stride-s convolution as a stride-1 one.

With stride s (both axes), groups 1, dilation 1 and padding p, the padded input xp (H + 2p rows) is regrouped
into s*s phases per channel,

  y[b, (c, ph, pw), i, j] = xp[b, c, s*i + ph, s*j + pw]      (+0 past the padded extent or in the padding)

for i < H' = ceil((H + 2p) / s), and the filter into

  w'[oc, (c, ph, pw), ki, kj] = w[oc, c, s*ki + ph, s*kj + pw]  (+0 when s*ki + ph >= KH or s*kj + pw >= KW)

for ki < KH' = ceil(KH / s). Then out[b, oc, oh, ow] = sum over (c, ph, pw, ki, kj) of w' * y[b, ., oh + ki, ow + kj],
a stride-1 unpadded convolution of IC*s*s channels with a KH' x KW' kernel, which contraction.ordered_fp32_conv
maps as an implicit GEMM (no im2col workspace). Its chain visits the original terms in another order and adds
fma(y, +0, acc) for the padded taps, each of which returns acc for a finite y (the words are FP32 inputs and the
padding words are +0): 'reordered' (allclose 1e-4 against the construction order). The bias and tail run in the
conv epilogue, as conv_direct.

Kernels: the input regrouping and the filter regrouping (flat, loop.parallelize; padding by `select(inside, x,
+0)` with the address wrapped into the plane, as the Winograd pad), the implicit GEMM, the epilogue.
"""
from __future__ import annotations

import math

import lower

MIN_STRIDE = 2
INDEX_LIMIT = 1 << 31


def factors(g):
    """(s, IC', H', W', KH', KW') of the regrouped convolution."""
    s = g.stride[0]
    hp, wp = g.padded_spatial
    return s, g.ic * s * s, -(-hp // s), -(-wp // s), -(-g.kernel[0] // s), -(-g.kernel[1] // s)


def ok(g):
    if g.groups != 1 or any(d != 1 for d in g.dilation) or g.stride[0] != g.stride[1] or g.stride[0] < MIN_STRIDE:
        return False
    s, ic2, h2, w2, kh2, kw2 = factors(g)
    if (h2 - kh2 + 1, w2 - kw2 + 1) != tuple(g.out):
        return False       # the regrouped extent must give exactly the output (true when s divides the window walk)
    return g.batch * ic2 * h2 * w2 < INDEX_LIMIT and g.outputs < INDEX_LIMIT


def geometry(g, fc):
    s, ic2, h2, w2, kh2, kw2 = factors(g)
    return fc.Geometry(g.batch, ic2, g.oc, (h2, w2), (kh2, kw2), (1, 1), (0, 0), (1, 1), 1, g.bias)


def input_kernel(g, x, ws, block, fc):
    """y[((b*IC + c)*s*s + ph*s + pw)*H'*W' + i*W' + j] = xp[b, c, s*i + ph, s*j + pw]."""
    s, ic2, h2, w2, _, _ = factors(g)
    h, w = g.spatial
    ph_, pw_ = g.padding
    n_y, n_x = g.batch * ic2 * h2 * w2, g.inputs

    def lines(body):
        out = [f'%j = arith.remui %i, {body.index(w2)} : index', f'%r1 = arith.divui %i, {body.index(w2)} : index',
               f'%ii = arith.remui %r1, {body.index(h2)} : index', f'%r2 = arith.divui %r1, {body.index(h2)} : index',
               f'%pw = arith.remui %r2, {body.index(s)} : index', f'%r3 = arith.divui %r2, {body.index(s)} : index',
               f'%ph = arith.remui %r3, {body.index(s)} : index', f'%bc = arith.divui %r3, {body.index(s)} : index',
               f'%hs = arith.muli %ii, {body.index(s)} : index', '%hh = arith.addi %hs, %ph : index',
               f'%ws = arith.muli %j, {body.index(s)} : index', '%ww = arith.addi %ws, %pw : index']
        flags = []
        for a, coord, pad, extent in (('h', '%hh', ph_, h), ('w', '%ww', pw_, w)):
            out += [f'%lo{a} = arith.cmpi uge, {coord}, {body.index(pad)} : index',
                    f'%hi{a} = arith.cmpi ult, {coord}, {body.index(extent + pad)} : index',
                    f'%in{a} = arith.andi %lo{a}, %hi{a} : i1',
                    f'%s{a} = arith.addi {coord}, {body.index(extent - pad)} : index',
                    f'%c{a} = arith.remui %s{a}, {body.index(extent)} : index']
            flags.append(f'%in{a}')
        out += ['%inside = arith.andi %inh, %inw : i1',
                f'%chan = arith.muli %bc, {body.index(h * w)} : index',
                f'%rowo = arith.muli %ch, {body.index(w)} : index', '%a1 = arith.addi %chan, %rowo : index',
                '%address = arith.addi %a1, %cw : index',
                f'%xl = memref.load %x[%address] : memref<{n_x}xf32>',
                f'%xv = arith.select %inside, %xl, {body.f32(0)} : f32',
                f'memref.store %xv, %y[%i] : memref<{n_y}xf32>']
        return out
    return flat_kernel(fc, 'conv_s2d_input', [('x', n_x, 'in'), ('y', n_y, 'out')], lines, n_y, block,
                       [('buffer', *x), ('buffer', *ws)], {**g.notes(), 'stage': 's2d-input'})


def weight_kernel(g, wt, ws, block, fc):
    """w'[((oc*IC + c)*s*s + ph*s + pw)*KH'*KW' + ki*KW' + kj] = w[oc, c, s*ki + ph, s*kj + pw], +0 past the kernel."""
    s, ic2, _, _, kh2, kw2 = factors(g)
    kh, kw = g.kernel
    n_w, n_out = g.weights, g.oc * ic2 * kh2 * kw2

    def lines(body):
        out = [f'%kj = arith.remui %i, {body.index(kw2)} : index', f'%r1 = arith.divui %i, {body.index(kw2)} : index',
               f'%ki = arith.remui %r1, {body.index(kh2)} : index', f'%r2 = arith.divui %r1, {body.index(kh2)} : index',
               f'%pw = arith.remui %r2, {body.index(s)} : index', f'%r3 = arith.divui %r2, {body.index(s)} : index',
               f'%ph = arith.remui %r3, {body.index(s)} : index', f'%occ = arith.divui %r3, {body.index(s)} : index',
               f'%ks = arith.muli %ki, {body.index(s)} : index', '%kh = arith.addi %ks, %ph : index',
               f'%ls = arith.muli %kj, {body.index(s)} : index', '%kw = arith.addi %ls, %pw : index',
               f'%inh = arith.cmpi ult, %kh, {body.index(kh)} : index',
               f'%inw = arith.cmpi ult, %kw, {body.index(kw)} : index', '%inside = arith.andi %inh, %inw : i1',
               f'%ch = arith.remui %kh, {body.index(kh)} : index', f'%cw = arith.remui %kw, {body.index(kw)} : index',
               f'%a0 = arith.muli %occ, {body.index(kh * kw)} : index',
               f'%a1 = arith.muli %ch, {body.index(kw)} : index', '%a2 = arith.addi %a0, %a1 : index',
               '%address = arith.addi %a2, %cw : index',
               f'%wl = memref.load %w[%address] : memref<{n_w}xf32>',
               f'%wv = arith.select %inside, %wl, {body.f32(0)} : f32',
               f'memref.store %wv, %out[%i] : memref<{n_out}xf32>']
        return out
    return flat_kernel(fc, 'conv_s2d_weight', [('w', n_w, 'in'), ('out', n_out, 'out')], lines, n_out, block,
                       [('buffer', *wt), ('buffer', *ws)], {**g.notes(), 'stage': 's2d-weight'})


def flat_kernel(fc, name, buffers, lines, count, block, arguments, notes):
    body = fc.Body()
    text_lines = lines(body)
    root = body.root()
    params = ', '.join(f'%{b}: memref<{w}xf32>' for b, w, _ in buffers)
    source = (fc.HEADER + f'    gpu.func @{name}({params}, %count: index) kernel {{\n' + fc.indent(root, 6) +
              '      scf.for %i = %zero to %count step %one {\n' + fc.indent(text_lines, 8) + '      }\n' + fc.FOOTER)
    sizes = [(w, role) for _, w, role in buffers]
    return fc.kernel(name, source.encode(), fc.flat_contract(sizes, count), fc.flat_witness(sizes),
                     [('loop.parallelize', [len(root)], [min(65535, math.ceil(count / block)), block], [])],
                     arguments + [('integer', count)], notes)


def tiles(g, fc):
    return fc.direct_tiles(geometry(g, fc)) if ok(g) else []


def plans(g, fc):
    t = tiles(g, fc)
    return [{'kind': 'conv_s2d', 'tile': t[0], 'block': 256}] if t else []


def moves(g, plan, fc):
    result = [dict(plan, tile=t) for t in tiles(g, fc) if t != plan['tile']]
    return result + [dict(plan, block=b) for b in fc.BLOCKS if b != plan['block']]


def kernels(g, info, plan, tail, out):
    import family_conv as fc
    if not ok(g) or list(plan['tile']) not in tiles(g, fc):
        raise lower.Unsupported('conv_s2d', 'not a square-strided one-group convolution with an admissible tile')
    g2 = geometry(g, fc)
    n_y = g2.inputs
    n_w = g2.weights
    y_ws, w_ws = f'ws:conv-s2d-x:{n_y}', f'ws:conv-s2d-w:{n_w}'
    ks = [input_kernel(g, info['a'], (y_ws, 0), plan['block'], fc),
          weight_kernel(g, info['b'], (w_ws, 0), plan['block'], fc)]
    info2 = dict(info, a=(y_ws, 0), b=(w_ws, 0))
    more, _ = fc.direct_kernels(g2, info2, plan, tail, out)
    for k in more:
        k.notes = {**k.notes, 'stage': 's2d-' + k.family, 'original': g.notes()}
    return ks + more, {y_ws: n_y, w_ws: n_w}
