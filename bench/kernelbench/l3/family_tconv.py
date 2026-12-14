"""Transposed 2D convolution with stride equal to the kernel (`aten.convolution.default`, transposed=True) of the
Level 3 sweep (extensions.py interface). family_conv.convolution hands transposed nodes here.

Covered: groups 1, padding 0, output padding 0, dilation 1, stride == kernel (#45's UNet up-convolutions, 2x2
stride 2). Then the output windows do not overlap: output (n, oc, y*KH + a, x*KW + b) has exactly one present
term per input channel, x[n, ic, y, x] * w[ic, oc, a, b] (the general relation and its generator are
bench/kernelbench/l1/conv/conv_transpose_common/workload.py; with s == K, P = K-1 and the phase test keep one
flipped tap per axis). So the convolution is, per image n, the GEMM

    C_n[(oc, a, b), (y, x)] = sum over ic ascending of W[ic, (oc, a, b)] * X_n[ic, (y, x)]

with A = the weight read as a transposed [IC, OC*KH*KW] matrix (its contiguous layout) and a row-major B = the
image's NCHW planes, then a gather: out[n, oc, y*KH + a, x*KW + b] = C_n[...] + bias[oc] (tconv_gather).

FP32 semantics: the construction kernel folds `fma(select(present, x, +0), w, acc)` from +0 over k = ic*T + tap
(the absent taps add fma(+0, w, acc)), then `+ bias[oc]`. The strict plan applies the present terms' FMAs in the
same order from +0, then the bias: the same words except where an absent term's +0*w would turn an accumulator
of -0 into +0 (or w is not finite). Every strict plan here applies the same operations in the same order, so
the tile moves are 'ordered' against the family baseline.

Plans:
  {'kind': 'tconv_tiles', 'tile': [BM, BN, BK, WM, WN, LM, blocks], 'block': B}
      per image the ordered FMA GEMM of kernelbench_gemm_layouts (LayoutShape, transposed A) under
      contraction.ordered_fp32_tiles into a [B][OC*T][P] workspace -> tconv_gather. 'ordered'.
  {'kind': 'tconv_single', 'grid': G, 'block': B, 'fold': F}
      [weight: W^T into a [OC*T][IC] workspace] -> the single-pass TF32 GEMM (Tf32Shape NN per image, or with
      'fold' the batched Tf32SharedA of conv_1x1_tf32), contraction.tf32_mma_gemm [G] -> tconv_gather. 'tf32'.
"""
from __future__ import annotations

import math

import lower
import family_conv as C
from bench.kernelbench.l1.gemm.gemm_layouts.workload import LayoutShape
from bench.kernelbench.l1.gemm.tf32_wgmma.workload import Tf32Shape
from bench.kernelbench.l1.gemm.tf32_mma_gemm.batched_workload import Tf32SharedA, batch_fits

FAMILY = 'tconv'
KINDS = {'tconv_tiles', 'tconv_single'}
TAIL_OPS: set = set()
LOWERINGS: dict = {}            # reached through family_conv.convolution (one module owns the aten op)
TF32_POLICY = C.TF32_POLICY
TILES = [(128, 128, 16, 32, 64, 4, 2), (128, 64, 16, 32, 32, 4, 2), (64, 128, 16, 16, 64, 2, 1),
         (64, 64, 16, 32, 32, 4, 1), (64, 128, 8, 32, 64, 4, 2), (32, 64, 16, 16, 32, 2, 1)]
GRIDS = (108, 216, 432, 864)
BLOCKS = C.BLOCKS


def geometry(node, values):
    args = list(node['args']) + [None] * (9 - len(node['args']))
    op = C.OP
    x, w = lower.tensor(values, args[0]), lower.tensor(values, args[1])
    b = values[args[2]['tensor']] if isinstance(args[2], dict) and 'tensor' in args[2] else None
    out = values[node['outputs']['tensor']]
    lower.require_f32(op, x, w, out, *([b] if b else []))
    stride, padding, dilation, transposed, output_padding, groups = args[3:9]
    if node['kwargs'] or not transposed:
        raise lower.Unsupported(op, 'not a transposed convolution')
    if len(x['shape']) != 4 or len(w['shape']) != 4:
        raise lower.Unsupported(op, f"transposed rank {len(x['shape'])} (2D only)")
    for name, v in (('input', x), ('weight', w), ('output', out)):
        if not lower.contiguous(v['shape'], v['stride']):
            raise lower.Unsupported(op, f'transposed: strided {name}')
    if b is not None and (len(b['shape']) != 1 or not lower.contiguous(b['shape'], b['stride'])):
        raise lower.Unsupported(op, 'transposed: bias layout')
    batch, ic, h, wd = x['shape']
    wic, oc, kh, kw = w['shape']
    if groups != 1 or any(padding) or any(output_padding) or any(d != 1 for d in dilation) or \
            list(stride) != [kh, kw]:
        raise lower.Unsupported(op, f'transposed: stride {stride} kernel {[kh, kw]} padding {padding} '
                                    f'output padding {output_padding} dilation {dilation} groups {groups} '
                                    '(only stride == kernel, no padding, groups 1)')
    if wic != ic or list(out['shape']) != [batch, oc, h * kh, wd * kw]:
        raise lower.Unsupported(op, 'transposed: inconsistent shapes')
    notes = {'batch': batch, 'ic': ic, 'oc': oc, 'h': h, 'w': wd, 'kh': kh, 'kw': kw, 'has_bias': b is not None}
    if batch * oc * kh * kw * h * wd >= C.INDEX_LIMIT:
        raise lower.Unsupported(op, 'transposed: more than 2^31 outputs')
    return notes, x, w, b, out


def dims(info):
    """(M = OC*T rows, P columns, K = IC, outputs)."""
    t = info['kh'] * info['kw']
    p = info['h'] * info['w']
    return info['oc'] * t, p, info['ic'], info['batch'] * info['oc'] * t * p


def convolution(node, values):
    notes, x, w, b, out = geometry(node, values)
    info_ = make_info(notes, x, w, b, out)
    ks, _ = kernels(info_, baseline(info_), [], info_['out'])
    k = ks[0]
    k.family = FAMILY
    k.notes = dict(notes)
    k.tconv_buffers = {key: info_[key] for key in ('a', 'b', 'bias', 'out')}
    return k


def make_info(notes, x, w, b, out):
    return {'family': FAMILY, **notes, 'a': (x['storage'], x['storage_offset']),
            'b': (w['storage'], w['storage_offset']),
            'bias': (b['storage'], b['storage_offset']) if b is not None else None,
            'out': (out['storage'], out['storage_offset']),
            'out_elements': notes['batch'] * notes['oc'] * notes['kh'] * notes['kw'] * notes['h'] * notes['w']}


def info(kernel):
    return {'family': FAMILY, **kernel.notes, **kernel.tconv_buffers,
            'out_elements': dims(kernel.notes)[3]}


# ---------------------------------------------------------------- sources

def gather_source(info):
    """out[i] (NCHW, i over the B*OC*OH*OW outputs) = C[n][(oc*KH + a)*KW + b][y*W + x] (+ bias[oc])."""
    body = C.Body()
    m, p, _, n_out = dims(info)
    oh, ow = info['h'] * info['kh'], info['w'] * info['kw']
    lines = [f'%ox = arith.remui %i, {body.index(ow)} : index', f'%r0 = arith.divui %i, {body.index(ow)} : index',
             f'%oy = arith.remui %r0, {body.index(oh)} : index', f'%r1 = arith.divui %r0, {body.index(oh)} : index',
             f'%oc = arith.remui %r1, {body.index(info["oc"])} : index',
             f'%n = arith.divui %r1, {body.index(info["oc"])} : index',
             f'%y = arith.divui %oy, {body.index(info["kh"])} : index',
             f'%a = arith.remui %oy, {body.index(info["kh"])} : index',
             f'%x = arith.divui %ox, {body.index(info["kw"])} : index',
             f'%b = arith.remui %ox, {body.index(info["kw"])} : index',
             f'%t0 = arith.muli %oc, {body.index(info["kh"])} : index', '%t1 = arith.addi %t0, %a : index',
             f'%t2 = arith.muli %t1, {body.index(info["kw"])} : index', '%t3 = arith.addi %t2, %b : index',
             f'%nb = arith.muli %n, {body.index(m)} : index', '%row = arith.addi %nb, %t3 : index',
             f'%rp = arith.muli %row, {body.index(p)} : index', f'%yw = arith.muli %y, {body.index(info["w"])} : index',
             '%s0 = arith.addi %rp, %yw : index', '%src = arith.addi %s0, %x : index',
             f'%v = memref.load %ws[%src] : memref<{n_out}xf32>']
    value = '%v'
    if info['has_bias']:
        lines += [f'%bv = memref.load %bias[%oc] : memref<{info["oc"]}xf32>', '%biased = arith.addf %v, %bv : f32']
        value = '%biased'
    lines.append(f'memref.store {value}, %output[%i] : memref<{n_out}xf32>')
    root = body.root()
    bias_parameter = f', %bias: memref<{info["oc"]}xf32>' if info['has_bias'] else ''
    text = (C.HEADER + f'    gpu.func @tconv_gather(%ws: memref<{n_out}xf32>{bias_parameter}, '
            f'%output: memref<{n_out}xf32>, %count: index) kernel {{\n'
            + C.indent(root, 6) + '      scf.for %i = %zero to %count step %one {\n' + C.indent(lines, 8) + '      }\n'
            + C.FOOTER)
    return text.encode(), len(root)


def weight_source(info):
    """wt[r*IC + ic] = w[ic*M + r]: the [IC, M] weight as a row-major [M, IC] A."""
    body = C.Body()
    m, _, k, _ = dims(info)
    n = m * k
    lines = [f'%ic = arith.remui %i, {body.index(k)} : index', f'%r = arith.divui %i, {body.index(k)} : index',
             f'%im = arith.muli %ic, {body.index(m)} : index', '%src = arith.addi %im, %r : index',
             f'%v = memref.load %weight[%src] : memref<{n}xf32>', f'memref.store %v, %output[%i] : memref<{n}xf32>']
    root = body.root()
    text = (C.HEADER + f'    gpu.func @tconv_weight(%weight: memref<{n}xf32>, %output: memref<{n}xf32>, %count: index) '
            'kernel {\n' + C.indent(root, 6) + '      scf.for %i = %zero to %count step %one {\n' + C.indent(lines, 8)
            + '      }\n' + C.FOOTER)
    return text.encode(), len(root)


# ---------------------------------------------------------------- kernels

def gather_kernel(info, ws, out, block):
    source, site = gather_source(info)
    n_out = dims(info)[3]
    sizes = [(n_out, 'in')] + ([(info['oc'], 'in')] if info['has_bias'] else []) + [(n_out, 'out')]
    arguments = [('buffer', ws, 0)] + ([('buffer', *info['bias'])] if info['has_bias'] else []) + \
        [('buffer', *out), ('integer', n_out)]
    return C.kernel('tconv_gather', source, C.flat_contract(sizes, n_out), C.flat_witness(sizes),
                    [('loop.parallelize', [site], [min(65535, math.ceil(n_out / block)), block], [])],
                    arguments, {'n': n_out, 'bias': info['has_bias']})


def weight_kernel(info, ws, block):
    source, site = weight_source(info)
    m, _, k, _ = dims(info)
    sizes = [(m * k, 'in'), (m * k, 'out')]
    return C.kernel('tconv_weight', source, C.flat_contract(sizes, m * k), C.flat_witness(sizes),
                    [('loop.parallelize', [site], [min(65535, math.ceil(m * k / block)), block], [])],
                    [('buffer', *info['b']), ('buffer', ws, 0), ('integer', m * k)], {'n': m * k})


def gemm_witness(shape, m, n, k):
    sizes = shape.sizes
    return lower.witness([(sizes[0], False), (sizes[1], False), (sizes[2], True)], [m, n, k])


def single_ok(info):
    m, p, k, _ = dims(info)
    return m >= C.SINGLE_MIN and p >= C.SINGLE_MIN and k <= C.SINGLE_K_LIMIT


def foldable(info):
    m, p, _, _ = dims(info)
    return info['batch'] > 1 and batch_fits(m, p, True)


def single_grids(info, fold):
    m, p, _, _ = dims(info)
    tiles = (info['batch'] if fold else 1) * math.ceil(m / 128) * math.ceil(p / 128)
    return sorted({min(tiles, 65535)} | {t for t in GRIDS if t < tiles})


def single_plan(info, fold=None):
    if not single_ok(info):
        return None
    fold = foldable(info) if fold is None else fold
    return {'kind': 'tconv_single', 'grid': [t for t in single_grids(info, fold) if t <= 432][-1], 'block': 256,
            'fold': fold}


def tiles_of(info):
    m, p, _, _ = dims(info)
    return [list(t) for t in TILES if t[0] <= m and t[1] <= p]


def baseline(info):
    t = tiles_of(info)
    if not t:
        raise lower.Unsupported(C.OP, 'transposed: no GEMM tile fits')
    return {'kind': 'tconv_tiles', 'tile': t[0], 'block': 256}


def kernels(info, plan, tail, out):
    if tail:
        raise lower.Unsupported(C.OP, 'transposed: fused tails')
    m, p, k, n_out = dims(info)
    ws = f'ws:tconv-c:{n_out}'
    plane_in = k * p
    result, workspaces = [], {ws: n_out}
    notes = {**{x: info[x] for x in ('batch', 'ic', 'oc', 'h', 'w', 'kh', 'kw', 'has_bias')}, 'plan': plan['kind']}
    if plan['kind'] == 'tconv_tiles':
        shape = LayoutShape(m, p, k, 'l3_tconv', a_transposed=True)
        source, contract, witness = shape.source(arith='fma'), shape.contract(), gemm_witness(shape, m, p, k)
        for n in range(info['batch']):
            result.append(C.kernel('tconv_gemm', source, contract, witness,
                                   [('contraction.ordered_fp32_tiles', [], list(plan['tile']), [])],
                                   [('buffer', *info['b']), ('buffer', info['a'][0], info['a'][1] + n * plane_in),
                                    ('buffer', ws, n * m * p), ('integer', m), ('integer', p), ('integer', k)],
                                   dict(notes, tile=list(plan['tile']))))
    elif plan['kind'] == 'tconv_single':
        if not single_ok(info):
            raise lower.Unsupported('tconv_single', 'not a GEMM tf32_mma_gemm admits')
        wt = f'ws:tconv-wt:{m * k}'
        workspaces[wt] = m * k
        result.append(weight_kernel(info, wt, plan['block']))
        if plan.get('fold'):
            if not foldable(info):
                raise lower.Unsupported('tconv_single', 'batch fold')
            shape = Tf32SharedA(m, p, k, info['batch'])
            result.append(C.kernel('tconv_tf32', shape.source(), shape.contract(), gemm_witness(shape, shape.m, p, k),
                                   [('contraction.tf32_mma_gemm', [], [plan['grid']], [])],
                                   [('buffer', wt, 0), ('buffer', *info['a']), ('buffer', ws, 0),
                                    ('integer', shape.m), ('integer', p), ('integer', k)],
                                   dict(notes, grid=plan['grid'], fold=True), policy=TF32_POLICY))
        else:
            shape = Tf32Shape(m, p, k, 'l3_tconv_tf32', b_transposed=False)
            source, contract, witness = shape.source(), shape.contract(), gemm_witness(shape, m, p, k)
            for n in range(info['batch']):
                result.append(C.kernel('tconv_tf32', source, contract, witness,
                                       [('contraction.tf32_mma_gemm', [], [plan['grid']], [])],
                                       [('buffer', wt, 0), ('buffer', info['a'][0], info['a'][1] + n * plane_in),
                                        ('buffer', ws, n * m * p), ('integer', m), ('integer', p), ('integer', k)],
                                       dict(notes, grid=plan['grid'], fold=False), policy=TF32_POLICY))
    else:
        raise lower.Unsupported(C.OP, f"transposed: plan {plan['kind']}")
    result.append(gather_kernel(info, ws, out, plan['block']))
    return result, workspaces


def numerics(plan):
    return 'tf32' if plan['kind'] == 'tconv_single' else 'ordered'


def moves(info, plan, tf32):
    result = []
    if plan['kind'] == 'tconv_tiles':
        result += [dict(plan, tile=t) for t in tiles_of(info) if t != plan['tile']]
    else:
        fold = bool(plan.get('fold'))
        result += [dict(plan, grid=g) for g in single_grids(info, fold) if g != plan['grid']]
        if foldable(info):
            result.append(single_plan(info, not fold))
    result += [dict(plan, block=b) for b in BLOCKS if b != plan['block']]
    if plan['kind'] != 'tconv_tiles':
        result.append(baseline(info))
    if tf32 and plan['kind'] != 'tconv_single' and single_plan(info) is not None:
        result.append(single_plan(info))
    if not tf32:
        result = [p for p in result if numerics(p) != 'tf32']
    return result
