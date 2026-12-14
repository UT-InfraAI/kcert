"""The volumetric im2col wgmma route of #77 on h100@v0 (study/compiler_requests/tf32-wgmma-conv3d). Flag, default off.

A unit-stride, unpadded ConvTranspose3d is the direct convolution of the input with padding k - 1 on each axis and the
flipped weight. #77 has 8,000 terms per output (125 taps x 64 channels), above the template's 4,608
(Tf32ConvContraction.tg_term_limit), so the route splits the channels in two, as the row-run route does: two direct
volumetric convolutions of 32 channels and 4,000 terms each, whose partial words the combine stage adds.

Stages (allocation names are the pipeline's):
- `transpose` (exact): the tiled rounded NDHWC transpose of x into `ndhwc` (nhwc.transpose_source of the 3D layout,
  rounded: each word tf32-rna/v1 of the caller's);
- `slice0`, `slice1` (exact): the 32-channel halves of `ndhwc`, each a packed NDHWC tensor `nd0`, `nd1`;
- `weight0`, `weight1` (exact): the rounded flipped KRSC weight of each half,
  krsc_i[(oc*TAPS + t)*32 + ic] = tf32-rna/v1(w[((32 i + ic)*OC + oc)*TAPS + (TAPS-1-t)]) with the reversal spelled
  ((t+1)*(TAPS-1)) mod TAPS (index subtraction has no bounded admission rule);
- `conv0`, `conv1` (budget): the volumetric NHWC form of the standard convolution source (`flattened3d`: one channel
  of width W*32, kernel (5, 5, 5*32), stride (1, 1, 32), padding (4, 4, 4*32)), requested as
  contraction.tf32_wgmma [grid] ["conv-premised"] (the guard-free im2col kernel, 320 threads), relation
  tf32-wgmma-conv-output-budget/v1; NCDHW rows of OD*OH*OW words into `y0`, `y1`;
- `combine` (exact): z = ((y0 + y1) + conv_bias) * 2 in FP32, the row-run route's unpack arithmetic in its order;
- the BatchNorm tail of workload.batch_normalize_mean, unchanged.

The conv stage is the printer's volumetric form (emit/WgmmaConvPrinter.v wc3_volumeb, wc_volume_adopted): its A
operand rests on the rank-5 TMA im2col premise (spec/target/TmaIm2col5.v) and its machine is
spec/machine/WgmmaConvVolume.v (approved 2026-11-18); its relation holds under the guard-free input-range
precondition (Tf32PipelineStage.source_api_tf32_wgmma_conv_volume_refinement_views_at). Nothing here is used unless
KCERT_WGMMA_CONV3D=1 (or mapping='wgmma3d') asks for it.
"""
from __future__ import annotations

import os

from bench.kernelbench.l1.conv.conv_standard import nhwc, workload as C
from bench.kernelbench.l2.common import wgmma_conv as W
from bench.kernelbench.l2.common.pipeline import Stage
from bench.kernelbench.l2.l2_conv_norm.workload import flat_stage
from bench.kernelbench.l2.gemm import stages as G

ENV = 'KCERT_WGMMA_CONV3D'
MAPPING = 'wgmma3d'
SLICES = 2
CHANNELS = 32                  # channels per slice: one 32-word chunk per tap
GRID = 114                     # one 320-thread block per SM of the 114-SM H100 PCIe (the guard-free plan's occupancy)
STRINGS = [W.PREMISED_STRING]  # the guard-free kernel: the only block size the volumetric form prints
RNA_I32 = (('%magnitude', 2147483647), ('%infinity', 2139095040), ('%half', 4096), ('%keep', -8192),
           ('%canonical', 2143289344))


def requested() -> bool:
    """Whether KCERT_WGMMA_CONV3D=1 selects this route (default off)."""
    flag = os.environ.get(ENV, '0')
    if flag not in ('0', '1'):
        raise ValueError(f'{ENV} must be 0 or 1, not {flag!r}')
    return flag == '1'


def check(g):
    """The geometries the route serves: a unit-stride, unpadded, one-group 3D transposed convolution whose direct
    form (padding k - 1) is in the rank-5 premise's ranges, with input channels in 32-channel slices and OC in
    {64, 128}."""
    if len(g.spatial) != 3 or g.stride != (1, 1, 1) or any(g.padding) or any(g.output_padding) or g.groups != 1:
        raise ValueError('the volumetric wgmma route serves unit-stride unpadded 3D transposed convolutions')
    if g.ic % CHANNELS or g.ic // CHANNELS != SLICES or g.oc not in (64, 128):
        raise ValueError('the volumetric wgmma route needs 64 input channels and OC in {64, 128}')
    if any(k - 1 > 15 for k in g.kernel):
        raise ValueError('a filter extent outside the rank-5 premise ranges')


def direct(g):
    """The direct convolution of one 32-channel slice: padding k - 1, the flipped weight (C.Conv)."""
    check(g)
    return C.Conv(g.batches * g.oc, g.oc, CHANNELS, g.spatial, g.kernel, padding=tuple(k - 1 for k in g.kernel))


def flattened3d(d):
    """The volumetric NHWC form of a 3D direct convolution of unit width dilation (nhwc.flattened with depth): one
    channel of width W*IC read through windows of width KW*IC at the column stride IC
    (WgmmaConv3dIm2col.wc3_formb)."""
    if d.dims != 3 or d.dilation[2] != 1 or d.stride[:2] != (1, 1):
        raise ValueError('the volumetric NHWC stage reads unit-stride 3D windows with unit width dilation')
    ic = d.ic
    return C.Conv(d.rows, d.oc, 1, (d.spatial[0], d.spatial[1], d.spatial[2] * ic),
                  (d.kernel[0], d.kernel[1], d.kernel[2] * ic), stride=(1, 1, d.stride[2] * ic),
                  padding=(d.padding[0], d.padding[1], d.padding[2] * ic), dilation=(d.dilation[0], d.dilation[1], 1),
                  bias=d.bias)


def transpose_stage(g):
    layout = C.Conv(g.batches * g.oc, g.oc, g.ic, g.spatial, (1, 1, 1))
    return Stage('transpose', nhwc.transpose_source(layout, rounded=True), nhwc.transpose_contract(layout),
                 ['x', 'ndhwc', ('scalar', 'pixels')],
                 [(nhwc.TRANSPOSE_PASS, [], [W.TRANSPOSE_TILE,
                                            min(65535, -(-nhwc.transpose_rows(layout) // W.TRANSPOSE_TILE))], [])])


def slice_stage(g, index, block=256, vector=4):
    """nd_i[p*32 + c] = ndhwc[p*IC + 32 i + c]: the packed 32-channel half (an exact copy of rounded words)."""
    words = g.batches * g.plane * CHANNELS
    name = f'nd{index}'
    views = G.Views([('ndhwc', g.inputs), (name, words)], ['count'])
    e = G.Emitter()
    k = e.index
    body = [
        f'%c = arith.remui %i, {k(CHANNELS)} : index',
        f'%pixel = arith.divui %i, {k(CHANNELS)} : index',
        f'%base = arith.muli %pixel, {k(g.ic)} : index',
        f'%offset = arith.addi %c, {k(index * CHANNELS)} : index',
        '%address = arith.addi %base, %offset : index',
        views.load('ndhwc', '%address', '%word'),
        views.store(name, '%i', '%word'),
    ]
    return flat_stage(f'slice{index}', views, e, body, ['ndhwc', name], 'slice_count', words, block, vector)


def weight_source(g, index):
    taps = g.taps
    words = g.oc * taps * CHANNELS
    name = f'krsc{index}'
    views = G.Views([('w', g.weights), (name, words)], [])
    e = G.Emitter()
    k = e.index
    body = [
        f'%ic = arith.remui %i, {k(CHANNELS)} : index',
        f'%t_oc = arith.divui %i, {k(CHANNELS)} : index',
        f'%t = arith.remui %t_oc, {k(taps)} : index',
        f'%oc = arith.divui %t_oc, {k(taps)} : index',
        '%t_next = arith.addi %t, %one : index',
        f'%t_prod = arith.muli %t_next, {k(taps - 1)} : index',
        f'%flipped = arith.remui %t_prod, {k(taps)} : index',
        f'%channel = arith.addi %ic, {k(index * CHANNELS)} : index',
        f'%row_base = arith.muli %channel, {k(g.oc)} : index',
        '%row = arith.addi %row_base, %oc : index',
        f'%tap_base = arith.muli %row, {k(taps)} : index',
        '%address = arith.addi %tap_base, %flipped : index',
        views.load('w', '%address', '%raw'),
        '%rb = arith.bitcast %raw : f32 to i32',
        '%rm = arith.andi %rb, %magnitude : i32',
        '%rn = arith.cmpi ugt, %rm, %infinity : i32',
        '%ra = arith.addi %rb, %half : i32',
        '%rk = arith.andi %ra, %keep : i32',
        '%rs = arith.select %rn, %canonical, %rk : i32',
        '%rr = arith.bitcast %rs : i32 to f32',
        views.store(name, '%i', '%rr'),
    ]
    k(words)
    root = e.root() + [f'{n} = arith.constant {value} : i32' for n, value in RNA_I32]
    loop = f'      scf.for %i = %zero to {k(words)} step %one {{\n' + G.indent(body, 8) + '      }\n'
    return G.function(f'weight{index}', views, root, loop), len(root), words


def weight_contract(words_in, words_out):
    return {'schema': 'kcert.source-contract/v1', 'scalars': [],
            'buffers': [{'argument': 0, 'alignment': 16, 'readable': True, 'writable': False,
                         'initialized': [{'start': ['view_offset', 0], 'length': ['constant', 4 * words_in]}]},
                        {'argument': 1, 'alignment': 16, 'readable': False, 'writable': True, 'initialized': []}],
            'separations': [[0, 1]]}


def weight_stage(g, index, block=256):
    source, site, words = weight_source(g, index)
    return Stage(f'weight{index}', source, weight_contract(g.weights, words), ['w', f'krsc{index}'],
                 [('loop.parallelize', [site], [min(65535, -(-words // block)), block], [])])


def conv_stage(g, index, grid, input_stage, weight_stage_index):
    flat = flattened3d(direct(g))
    return Stage(f'conv{index}', C.source(flat), C.contract(flat),
                 [f'nd{index}', f'krsc{index}', f'y{index}', ('scalar', 'rows')],
                 [(W.PASS, [], [grid], list(STRINGS))], marker=W.MARKER, policy=C.POLICY,
                 producers=[{'stage': input_stage}, {'stage': weight_stage_index}, None, None])


def combine_stage(g, scale, block, vector):
    """z = ((y0 + y1) + conv_bias[channel]) * scale, channel = (i / OP) mod OC: the NCDHW rows of both halves."""
    buffers = [('y0', g.outputs), ('y1', g.outputs), ('conv_bias', g.oc), ('z', g.outputs)]
    views = G.Views(buffers, ['count'])
    e = G.Emitter()
    k = e.index
    body = [
        f'%row = arith.divui %i, {k(g.out_plane)} : index',
        f'%channel = arith.remui %row, {k(g.oc)} : index',
        views.load('y0', '%i', '%total0'),
        views.load('y1', '%i', '%partial1'),
        '%total1 = arith.addf %total0, %partial1 : f32',
        views.load('conv_bias', '%channel', '%bias'),
        '%biased = arith.addf %total1, %bias : f32',
        f'%scaled = arith.mulf %biased, {e.f32(scale)} : f32',
        views.store('z', '%i', '%scaled'),
    ]
    return flat_stage('combine', views, e, body, [name for name, _ in buffers], 'conv_count', g.outputs, block,
                      vector)


def stages(g, grid, block, vector, scale):
    """The prefix stages of the route and the allocations it adds (before the BatchNorm tail)."""
    check(g)
    d = direct(g)
    words = g.batches * g.plane * CHANNELS
    out = [transpose_stage(g)]
    scratch = [('ndhwc', g.inputs)]
    for index in range(SLICES):
        first = len(out)
        out += [slice_stage(g, index, vector=vector), weight_stage(g, index),
                conv_stage(g, index, grid, first, first + 1)]
        scratch += [(f'nd{index}', words), (f'krsc{index}', d.oc * d.taps * CHANNELS), (f'y{index}', g.outputs)]
    out.append(combine_stage(g, scale, block, vector))
    scratch.append(('z', g.outputs))
    return out, scratch, d


def direct_full(g):
    """Single-slice direct volumetric conv for shapes with K <= 4608 (e.g., L2 #61: K = 27*64 = 1728)."""
    check(g)
    return C.Conv(g.batches * g.oc, g.oc, g.ic, g.spatial, g.kernel, padding=tuple(k - 1 for k in g.kernel))


def weight_full_source(g):
    taps = g.taps
    words = g.oc * taps * g.ic
    name = 'krsc'
    views = G.Views([('w', g.weights), (name, words)], [])
    e = G.Emitter()
    k = e.index
    body = [
        f'%ic = arith.remui %i, {k(g.ic)} : index',
        f'%t_oc = arith.divui %i, {k(g.ic)} : index',
        f'%t = arith.remui %t_oc, {k(taps)} : index',
        f'%oc = arith.divui %t_oc, {k(taps)} : index',
        '%t_next = arith.addi %t, %one : index',
        f'%t_prod = arith.muli %t_next, {k(taps - 1)} : index',
        f'%flipped = arith.remui %t_prod, {k(taps)} : index',
        f'%row_base = arith.muli %ic, {k(g.oc)} : index',
        '%row = arith.addi %row_base, %oc : index',
        f'%tap_base = arith.muli %row, {k(taps)} : index',
        '%address = arith.addi %tap_base, %flipped : index',
        views.load('w', '%address', '%raw'),
        '%rb = arith.bitcast %raw : f32 to i32',
        '%rm = arith.andi %rb, %magnitude : i32',
        '%rn = arith.cmpi ugt, %rm, %infinity : i32',
        '%ra = arith.addi %rb, %half : i32',
        '%rk = arith.andi %ra, %keep : i32',
        '%rs = arith.select %rn, %canonical, %rk : i32',
        '%rr = arith.bitcast %rs : i32 to f32',
        views.store(name, '%i', '%rr'),
    ]
    k(words)
    root = e.root() + [f'{n} = arith.constant {value} : i32' for n, value in RNA_I32]
    loop = f'      scf.for %i = %zero to {k(words)} step %one {{\n' + G.indent(body, 8) + '      }\n'
    return G.function('weight_full', views, root, loop), len(root), words


def stages_full(g, grid, block=256):
    """Single-slice direct volumetric WGMMA prefix for #61 (no channel split or combine needed)."""
    d = direct_full(g)
    w_src, w_site, w_words = weight_full_source(g)
    w_stage = Stage('weight', w_src, weight_contract(g.weights, w_words), ['w', 'krsc'],
                    [('loop.parallelize', [w_site], [min(65535, -(-w_words // block)), block], [])])
    flat = flattened3d(d)
    c_stage = Stage('conv', C.source(flat), C.contract(flat), ['ndhwc', 'krsc', 'y', ('scalar', 'rows')],
                    [(W.PASS, [], [grid], list(STRINGS))], marker=W.MARKER, policy=C.POLICY,
                    producers=[{'stage': 0}, {'stage': 1}, None, None])
    return [transpose_stage(g), w_stage, c_stage], [('ndhwc', g.inputs), ('krsc', w_words), ('y', g.outputs)], d


def activity(g, rows):
    """The scalars of the prefix at `rows` output rows of the conv stages (whole batches)."""
    return {'pixels': g.batches * g.plane, 'slice_count': g.batches * g.plane * CHANNELS, 'conv_count': rows * g.out_plane}


def oracle(torch, g, x, weight):
    """Independent rounded slices and flipped KRSC weights (torch), for the exact stages' words."""
    from bench.kernelbench.l1.conv.conv_standard.experiment_tf32 import rna_tensor
    ndhwc = rna_tensor(torch, x.reshape(g.batches, g.ic, *g.spatial).permute(0, 2, 3, 4, 1).contiguous())
    w = weight.reshape(g.ic, g.oc, *g.kernel)
    result = {'ndhwc': ndhwc.reshape(-1)}
    for i in range(SLICES):
        sel = slice(i * CHANNELS, (i + 1) * CHANNELS)
        result[f'nd{i}'] = ndhwc[..., sel].contiguous().reshape(-1)
        flipped = w[sel].flip((2, 3, 4)).permute(1, 2, 3, 4, 0).contiguous()      # [OC, KD, KH, KW, 32]
        result[f'krsc{i}'] = rna_tensor(torch, flipped).reshape(-1)
    return result
