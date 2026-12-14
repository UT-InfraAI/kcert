"""The pair route: an IC = 16 direct convolution on the im2col form of the wgmma TF32 conv (issue #1065).

The im2col form of the direct wgmma conv (analyses/wgmma/WgmmaConvPlan.v wc_im2colb) needs 32-word K chunks, so an
IC = 16 convolution (L2 #25: [128, 16, 256, 256] -> 64 channels, 3 x 3) falls to the plain form's two-tap stages
(wc_chunk = 16, the #63 plan). The pair route keeps the conv kernel, its plan, its proofs and the TMA im2col premise
unchanged and gives the stage a 32-channel geometry instead.

The NHWC words of an [N, 16, H, W] input (W even) are, unchanged, the NHWC words of an [N, 32, H, W/2] input whose
pixel u holds the two pixels 2u and 2u+1 ("channel" half*16 + ic is channel ic of pixel 2u + half). A K chunk of
that view spans two filter columns of one filter row (kw = 2*kwp + half) and the 16 channels of each. The output
column ow = 2u + a (parity a) reads pixels 2u + a .. 2u + a + KW - 1, which are the pairs u .. u + KWP - 1 with
KWP = KW//2 + 1. So the IC = 16 convolution is the 32-channel direct convolution over the pair view, of kernel
(KH, KWP), with 2*OC output channels a*OC + oc and the pair weight

    w2[a*OC + oc, kh, kwp, half*16 + ic] = w[oc, ic, kh, 2*kwp + half - a]   when 0 <= 2*kwp + half - a < KW, else +0,

its output channel a*OC + oc at pair column u being channel oc of the original at column 2u + a. Each original
product appears once; the other products of the pair stage have a +0 weight word (`pair_terms`: K = KH*KWP*32 =
192 for 3 x 3, against 144 dense and 288 for a zero-padded 32-channel input). OC = 64 becomes 128, so #25's stage is
the m64n128k8 im2col plan (4 stages of 48 KB, one block per SM). The proof that the pair stage's exact sum and
magnitude at (oh, u), channel a*OC + oc are the original convolution's at (oh, 2u + a), channel oc, and that every
published pair word is within the wgmma envelope of the original exact sum, is analyses/numerics/WgmmaPairConv.v
(wpr_exact_pair, wpr_published_direct_wgmma, wpr_output_direct). No hardware premise is added; the stage relation is
tf32-wgmma-conv-output-budget/v1 over the NHWC and pair KRSC words, as for every wgmma conv stage.

Stages (allocation names are the callers'):
- `transpose` (exact): the fused rounded NHWC transpose of x into `nhwc`, unchanged (16 channels);
- `weight` (exact): `pair_krsc_source`, the rounded pair KRSC gather (one loop, loop.parallelize): tf32-rna/v1 of the
  weight word, or +0 for a tap outside the filter (a select of the rounded word, so the store writes a TF32 word);
- `conv` (budget): the standard NHWC conv source of the pair geometry (`pair_conv`), requested as
  contraction.tf32_wgmma [grid] ["conv"]; the im2col form (32-word chunks, OC = 128); into `y`, NCHW rows of
  OH x OW/2 words: y[((b*2*OC + a*OC + oc)*OH + oh)*OW/2 + u] is the original y[b, oc, oh, 2u + a];
- the package's tail, re-indexed to read y at `pair_index` (#25: the channel minimum, `pair_min_source`).

Requirements: IC = 16, stride 1, dilation 1, no width padding, KW odd and W even (so OW = W - KW + 1 is even and
both parities have OW/2 columns), OC in {32, 64} (2*OC in {64, 128}, the im2col form's).
"""
from __future__ import annotations

from bench.kernelbench.l1.conv.conv_standard import nhwc, workload as C
from bench.kernelbench.l1.conv.conv_transpose_common.prelayout import RNA_CONSTANTS, RNA_BODY
from bench.kernelbench.l2.common import wgmma_conv as W
from bench.kernelbench.l2.common.pipeline import Stage

IC = 16
PAIR_IC = 32
BLOCK = 256
PAIR_KRSC_SITE = 12 + 5     # the loop of pair_krsc_source after its 12 constants and the 5 tf32-rna/v1 constants


def check(g):
    """Refuse a geometry outside the pair route (see the module docstring)."""
    if len(g.spatial) != 2 or g.ic != IC:
        raise ValueError('the pair route serves 2D convolutions of 16 input channels')
    if any(s != 1 for s in g.stride) or any(d != 1 for d in g.dilation) or g.padding[1]:
        raise ValueError('the pair route serves stride-1 undilated convolutions without width padding')
    if g.kernel[1] % 2 == 0 or g.spatial[1] % 2:
        raise ValueError('the pair route needs an odd filter width and an even input width')
    if g.oc not in (32, 64):
        raise ValueError('the pair route needs 2*OC in {64, 128} (the im2col form)')


def pair_kw(g) -> int:
    """KWP: the pair columns an output column of either parity reads."""
    return g.kernel[1] // 2 + 1


def pair_conv(g) -> C.Conv:
    """The 32-channel direct convolution over the pair view (C.Conv; its NHWC form is nhwc.flattened)."""
    check(g)
    return C.Conv(2 * g.rows, 2 * g.oc, PAIR_IC, (g.spatial[0], g.spatial[1] // 2), (g.kernel[0], pair_kw(g)),
                  padding=(g.padding[0], 0))


def pair_terms(g) -> int:
    return pair_conv(g).terms


def im2col(g) -> bool:
    """Whether the pair stage selects the im2col form (wgmma_conv.im2col_shape of the pair geometry)."""
    return W.im2col_shape(pair_conv(g))


def pair_krsc_source(g) -> bytes:
    """The rounded pair KRSC gather: for i < 2*OC*KH*KWP*32 with i = ((o2*KH + kh)*KWP + kwp)*32 + c2,
    o2 = a*OC + oc and c2 = half*16 + ic, write tf32-rna/v1(w[((oc*IC + ic)*KH + kh)*KW + kw]) when
    kw = 2*kwp + half - a is a filter column, else +0. The subtraction of a is spelled
    (2*kwp + half + 2*KWP - 1) mod (2*KWP) for a = 1 (index subtraction has no bounded admission rule): for
    2*kwp + half = 0 it gives 2*KWP - 1 >= KW, a tap outside the filter. The load reads column kw mod KW, in bounds
    for every i; its word is discarded outside the filter."""
    d = pair_conv(g)
    n, oc, kh, kw, kwp = d.weights, g.oc, g.kernel[0], g.kernel[1], pair_kw(g)
    return f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @pair_krsc(%weight: memref<{g.weights}xf32>, %krsc: memref<{n}xf32>) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %count = arith.constant {n} : index
      %lanes = arith.constant {PAIR_IC} : index
      %channels = arith.constant {IC} : index
      %pair_columns = arith.constant {kwp} : index
      %rows = arith.constant {kh} : index
      %out_channels = arith.constant {oc} : index
      %columns = arith.constant {kw} : index
      %span = arith.constant {2 * kwp} : index
      %back = arith.constant {2 * kwp - 1} : index
      %outside = arith.constant 0 : i32
{RNA_CONSTANTS}      scf.for %i = %zero to %count step %one {{
        %lane = arith.remui %i, %lanes : index
        %tap = arith.divui %i, %lanes : index
        %pair = arith.remui %tap, %pair_columns : index
        %row_rest = arith.divui %tap, %pair_columns : index
        %row = arith.remui %row_rest, %rows : index
        %o2 = arith.divui %row_rest, %rows : index
        %parity = arith.divui %o2, %out_channels : index
        %oc = arith.remui %o2, %out_channels : index
        %side = arith.divui %lane, %channels : index
        %channel = arith.remui %lane, %channels : index
        %pair2 = arith.addi %pair, %pair : index
        %even_column = arith.addi %pair2, %side : index
        %column_back = arith.addi %even_column, %back : index
        %odd_column = arith.remui %column_back, %span : index
        %odd = arith.cmpi ugt, %parity, %zero : index
        %column = arith.select %odd, %odd_column, %even_column : index
        %inside = arith.cmpi ult, %column, %columns : index
        %read_column = arith.remui %column, %columns : index
        %plane0 = arith.muli %oc, %channels : index
        %plane = arith.addi %plane0, %channel : index
        %line0 = arith.muli %plane, %rows : index
        %line = arith.addi %line0, %row : index
        %base = arith.muli %line, %columns : index
        %index = arith.addi %base, %read_column : index
        %w = memref.load %weight[%index] : memref<{g.weights}xf32>
{RNA_BODY}        %wz = arith.select %inside, %ws, %outside : i32
        %wo = arith.bitcast %wz : i32 to f32
        memref.store %wo, %krsc[%i] : memref<{n}xf32>
      }}
      gpu.return
    }}
  }}
}}
'''.encode()


def pair_krsc_contract(g) -> dict:
    """The caller's weight readonly and initialized, the pair KRSC writable and separated."""
    d = pair_conv(g)
    return {'schema': 'kcert.source-contract/v1', 'scalars': [],
            'buffers': [{'argument': 0, 'alignment': 16, 'readable': True, 'writable': False,
                         'initialized': [{'start': ['view_offset', 0], 'length': ['constant', 4 * g.weights]}]},
                        {'argument': 1, 'alignment': 16, 'readable': False, 'writable': True, 'initialized': []}],
            'separations': [[0, 1]]}


def weight_stage(g, block=BLOCK):
    d = pair_conv(g)
    return Stage('weight', pair_krsc_source(g), pair_krsc_contract(g), ['w', 'krsc'],
                 [('loop.parallelize', [PAIR_KRSC_SITE], [min(65535, -(-d.weights // block)), block], [])])


def conv_stage(g, grid=W.GRID):
    d = pair_conv(g)
    flat = nhwc.flattened(d)
    return Stage('conv', C.source(flat), C.contract(flat), ['nhwc', 'krsc', 'y', ('scalar', 'rows')],
                 [(W.PASS, [], [grid], W.conv_strings(d))], marker=W.MARKER, policy=C.POLICY,
                 producers=[{'stage': 0}, {'stage': 1}, None, None])


def prefix(g, grid=W.GRID, word_fixture=False):
    """transpose, weight, conv over the allocations x, w, nhwc, krsc (the pair KRSC: pair_conv(g).weights words),
    y (the pair layout, g.outputs words) and the scalars pixels, rows (the pair stage's rows: 2*OC per image).
    `word_fixture`: every stage is its plain exact source with no schedule."""
    d = pair_conv(g)
    if not W.im2col_shape(d):
        raise ValueError('the pair geometry does not select the im2col form')
    transpose = Stage('transpose', nhwc.transpose_source(g, rounded=True), nhwc.transpose_contract(g),
                      ['x', 'nhwc', ('scalar', 'pixels')],
                      [(nhwc.TRANSPOSE_PASS, [], [W.TRANSPOSE_TILE,
                                                 min(65535, -(-nhwc.transpose_rows(g) // W.TRANSPOSE_TILE))], [])])
    stages = [transpose, weight_stage(g), conv_stage(g, grid)]
    if word_fixture:
        for stage in stages:
            if stage.name == 'conv':
                stage.marker, stage.policy, stage.producers = None, 'exact', None
            stage.steps = []
    return stages


# ---------------------------------------------------------------------------------------------------------------
# The re-indexed tail

def pair_index(g, column: int) -> int:
    """The offset in an image's pair rows of original channel 0 at output column `column` = oh*OW + ow of the plane:
    (ow mod 2)*OC*PLANE/2 + column/2 (OW even, so column/2 = oh*OW/2 + ow/2); channel oc adds oc*PLANE/2."""
    return (column % 2) * (g.oc * g.out_plane // 2) + column // 2


MIN_LINES = ('''            %offset = arith.muli %k, %pitch : index
            %row_index = arith.addi %base, %offset : index
            %index = arith.addi %row_index, %column : index
''', '''            %offset = arith.muli %k, %pitch : index
            %row_index = arith.addi %base, %offset : index
            %parity = arith.remui %column, %two : index
            %pair = arith.divui %column, %two : index
            %phase = arith.muli %parity, %phase_stride : index
            %phase_index = arith.addi %row_index, %phase : index
            %index = arith.addi %phase_index, %pair : index
''')


def pair_min_source(g, source: bytes) -> bytes:
    """A channel-minimum source of the original geometry (kernelbench_l2_32.workload.min_source and its variants:
    pitch PLANE, conv[(b*OC + k)*PLANE + column]) re-indexed to read the pair layout: pitch PLANE/2 and
    conv[b*OC*PLANE + k*PLANE/2 + pair_index(column)]. The fold, its order and its words are unchanged, so the
    minimum of the pair words is bitwise the minimum of the original layout's. Two root constants are added before
    the row loop (the map_output_folds_tiled site moves by 2)."""
    check(g)
    if g.out[1] % 2:
        raise ValueError('the pair layout needs an even output width')
    text = source.decode()
    pitch = f'      %pitch = arith.constant {g.out_plane} : index\n'
    if text.count(pitch) != 1 or text.count(MIN_LINES[0]) != 1:
        raise ValueError('not a channel-minimum source of this geometry')
    text = text.replace(pitch, f'      %pitch = arith.constant {g.out_plane // 2} : index\n'
                               f'      %two = arith.constant 2 : index\n'
                               f'      %phase_stride = arith.constant {g.oc * g.out_plane // 2} : index\n')
    return text.replace(*MIN_LINES).encode()


MIN_SITE_SHIFT = 2


# ---------------------------------------------------------------------------------------------------------------
# Independent layouts (NumPy or torch arrays)

def _permute(t, *order):
    return t.permute(*order) if hasattr(t, 'permute') else t.transpose(*order)


def pair_input(x, g):
    """The pair view of an NCHW input x [N, 16, H, W] (numpy or torch) as an NCHW [N, 32, H, W/2] array (channel
    half*16 + ic of pixel u is channel ic of pixel 2u + half): the same NHWC words."""
    n, ic, h, w = x.shape
    return _permute(x.reshape(n, ic, h, w // 2, 2), 0, 4, 1, 2, 3).reshape(n, 2 * ic, h, w // 2)


def pair_weight(xp, g, weight):
    """The pair weight [2*OC, 32, KH, KWP] (OIHW) of weight [OC, 16, KH, KW], before rounding; `xp` is numpy or
    torch (an independent mirror of pair_krsc_source's index arithmetic)."""
    kh, kw, kwp, oc = g.kernel[0], g.kernel[1], pair_kw(g), g.oc
    shape = (2 * oc, PAIR_IC, kh, kwp)
    out = weight.new_zeros(shape) if hasattr(weight, 'new_zeros') else xp.zeros(shape, dtype=weight.dtype)
    for a in range(2):
        for p in range(kwp):
            for half in range(2):
                column = 2 * p + half - a
                if 0 <= column < kw:
                    out[a * oc:(a + 1) * oc, half * IC:(half + 1) * IC, :, p] = weight[:, :, :, column]
    return out


def pair_krsc_reference(xp, g, weight):
    """The pair KRSC words before rounding: pair_weight in [2*OC, KH, KWP, 32] order, flattened."""
    w2 = _permute(pair_weight(xp, g, weight), 0, 2, 3, 1)
    return w2.contiguous().reshape(-1) if hasattr(w2, 'contiguous') else xp.ascontiguousarray(w2).reshape(-1)


def logical(g, pair_y):
    """The original-layout output [N, OC, OH, OW] of the pair words pair_y [N, 2*OC, OH, OW/2]:
    y[b, oc, oh, 2u + a] = pair_y[b, a*OC + oc, oh, u]."""
    n, oc = pair_y.shape[0], g.oc
    oh, ow2 = pair_y.shape[2], pair_y.shape[3]
    return _permute(pair_y.reshape(n, 2, oc, oh, ow2), 0, 2, 3, 4, 1).reshape(n, oc, oh, 2 * ow2)


# ---------------------------------------------------------------------------------------------------------------
# Device oracles (torch)

def rounded_pair_krsc(torch, g, weight):
    """The words the pair gather writes: tf32-rna/v1 of the pair KRSC (+0 is a fixed point), flattened."""
    from bench.kernelbench.l1.conv.conv_standard.experiment_tf32 import rna_tensor
    return rna_tensor(torch, pair_krsc_reference(torch, g, weight.contiguous())).reshape(-1)


def pair_oracle(torch, g, x, weight, pair_y):
    """Every pair word within the wgmma native envelope (at the pair stage's K) of the exact sum of its rounded
    products over the pair view and the pair weight (wgmma_conv.conv_oracle on the pair geometry)."""
    d = pair_conv(g)
    report = W.conv_oracle(torch, d, pair_input(x, g), pair_weight(torch, g, weight.contiguous()), pair_y)
    report['pair_terms'] = d.terms
    return report


def placement_check(torch, g, x, weight, logical_y, batches=2):
    """The placement of the pair words: the logical output against conv2d of the rounded original operands (FP64),
    on the first `batches` images, within the pair stage's envelope (its exact sum and magnitude are the
    original's, WgmmaPairConv.wpr_exact_pair). A misplaced word is off by a whole product sum."""
    from bench.kernelbench.l1.conv.conv_standard.experiment_tf32 import rna_tensor
    factor, noise = W.native_envelope(pair_terms(g))
    w = rna_tensor(torch, weight.contiguous()).double()
    worst = 0.0
    for b in range(min(batches, logical_y.shape[0])):
        rounded = rna_tensor(torch, x[b:b + 1].contiguous()).double()
        ideal = torch.nn.functional.conv2d(rounded, w, padding=g.padding)
        mass = torch.nn.functional.conv2d(rounded.abs(), w.abs(), padding=g.padding)
        bound = (factor * mass + noise + 1e-12 * mass) * (1 + 2.0 ** -30)
        difference = (logical_y[b:b + 1].double() - ideal).abs()
        if not bool((difference <= bound).all()):
            raise AssertionError('pair words misplaced: the logical output is outside the direct envelope')
        worst = max(worst, float((difference / bound).max()))
    return {'images': min(batches, logical_y.shape[0]), 'max_error_over_envelope': worst,
            'relation': 'logical pair words against conv2d of the rounded operands'}


def certificate_note(number, g):
    note = W.certificate_note(number, pair_terms(g))
    note.update(pair_terms=pair_terms(g), direct_terms=g.terms, reason=(
        'the package theorem is stated at the mma.sync envelope (tg_published_exact, 10 allowances per k8 '
        'instruction); the wgmma pair stage has 20 at K = ' + str(pair_terms(g)) + '. The pair correspondence and '
        'the per-word bound at the wgmma envelope are proved (analyses/numerics/WgmmaPairConv.v), the package tail '
        'theorem over them is not, so the run is uncertified and acceptance compares with eager.'))
    return note


def plan(g):
    """A short record of the pair stage's plan for reports."""
    d = pair_conv(g)
    return {'route': 'pair (#1065)', 'pair_geometry': {'ic': d.ic, 'oc': d.oc, 'spatial': list(d.spatial),
                                                       'kernel': list(d.kernel), 'out': list(d.out)},
            'terms': d.terms, 'direct_terms': g.terms, 'im2col': W.im2col_shape(d), 'strings': W.conv_strings(d)}



# ---------------------------------------------------------------------------------------------------------------
# The channel minimum folded into the pair stage (#1064 on the pair route; emit/WgmmaConvFoldPrinter.v, 2 groups)

FOLD_RELATION = 'tf32-wgmma-conv-fold-output-budget/v1'
FOLD_GROUPS = 2      # the parity halves: pair channels a*OC + k, k < OC, are original channel k at column 2u + a


def pair_fold_source(g, scale: str = '1.0') -> bytes:
    """The fused pair source (the grouped form of analyses/tf32conv/WgmmaConvFoldRecipe.v, 2 groups): the bias-free
    NHWC conv of nhwc.flattened(pair_conv(g)) with its term fold inside a channel fold over the OC channels of one
    parity group, and one store per original output word:

        for b < images, for j < 2*OP2 (OP2 = OH*OW/2, so 2*OP2 = OP): u = j/2, a = j mod 2,
          minimum[b*OP + j] = the +inf-seeded ordered minimum over k < OC of (conv2(b, a*OC + k, u) + b0[k]) * scale

    with the select of the channel-minimum sources (keep the accumulator when it is NaN or <= the lane). Pair channel
    a*OC + k at pair position u is original channel k at column 2u + a, so b*OP + j is the original layout's word
    (b, oh*OW + 2u' + a) and the words are those of pair_min_source over the pair conv's words, bitwise (the same
    fold, the same order). `scale` is #25's 1.0."""
    d = pair_conv(g)
    flat = nhwc.flattened(d)
    text = C.source(flat).decode()
    outputs = g.batches * g.out_plane
    head, rest = text.split('      scf.for %r = %zero to %rows step %one {\n', 1)
    old_signature = f'%output: memref<{flat.outputs}xf32>, %rows: index'
    if old_signature not in head or f'%out_channels = arith.constant {d.oc} : index' not in head:
        raise ValueError('unexpected convolution source signature')
    head = head.replace(old_signature, f'%b0: memref<{g.oc}xf32>, %output: memref<{outputs}xf32>, %rows: index')
    head += (f'      %scale = arith.constant {scale} : f32\n'
             '      %initial = arith.constant 0x7F800000 : f32\n'
             f'      %group = arith.constant {g.oc} : index\n'
             f'      %groups = arith.constant {FOLD_GROUPS} : index\n'
             f'      %out_pixels = arith.constant {FOLD_GROUPS * d.out_plane} : index\n'
             '      scf.for %batch = %zero to %rows step %one {\n')
    lines = rest.split('\n')
    expected = ['        %batch = arith.divui %r, %out_channels : index',
                '        %channel = arith.remui %r, %out_channels : index',
                '        %base = arith.muli %batch, %batch_stride : index',
                '        %weight_base = arith.muli %channel, %terms : index',
                '        %out_base = arith.muli %r, %out_length : index',
                '        scf.for %position = %zero to %out_length step %one {']
    if lines[:6] != expected:
        raise ValueError('unexpected convolution row loop')
    out = ['        %base = arith.muli %batch, %batch_stride : index',
           '        %image_base = arith.muli %batch, %out_length : index',
           '        %out_base = arith.muli %image_base, %groups : index',
           '        scf.for %pixel = %zero to %out_pixels step %one {',
           '          %position = arith.divui %pixel, %groups : index',
           '          %parity = arith.remui %pixel, %groups : index',
           '          %group_base = arith.muli %parity, %group : index',
           '          %folded = scf.for %k = %zero to %group step %one iter_args(%best = %initial) -> (f32) {',
           '            %channel = arith.addi %group_base, %k : index',
           '            %weight_base = arith.muli %channel, %terms : index']
    i = 6
    if not lines[i].startswith('          %sum = scf.for'):
        raise ValueError('unexpected convolution term loop')
    while not lines[i].startswith('          }'):
        out.append('  ' + lines[i])
        i += 1
    out += ['            }',
            f'            %bias = memref.load %b0[%k] : memref<{g.oc}xf32>',
            '            %biased = arith.addf %sum, %bias : f32',
            '            %scaled = arith.mulf %biased, %scale : f32',
            '            %acc_ordered = arith.cmpf ole, %best, %best : f32',
            '            %keep_acc = arith.cmpf ole, %best, %scaled : f32',
            '            %picked = arith.select %keep_acc, %best, %scaled : f32',
            '            %next_min = arith.select %acc_ordered, %picked, %best : f32',
            '            scf.yield %next_min : f32',
            '          }']
    i += 1
    tail = '\n'.join(lines[i:])
    old_tail = ('          %out_index = arith.addi %out_base, %position : index\n'
                f'          memref.store %sum, %output[%out_index] : memref<{flat.outputs}xf32>')
    if old_tail not in tail:
        raise ValueError('unexpected convolution store')
    tail = tail.replace(old_tail, '          %out_index = arith.addi %out_base, %pixel : index\n'
                                  f'          memref.store %folded, %output[%out_index] : memref<{outputs}xf32>')
    return (head + '\n'.join(out) + '\n' + tail).encode()


def fold_contract(g):
    """The v1 contract with the bias view: NHWC 0, pair KRSC 1, b0 2 (OC words), output 3 (images * OP words, the
    original layout), images 4."""
    from bench.kernelbench.l2.common.pipeline import buffer_contract
    flat = nhwc.flattened(pair_conv(g))
    return buffer_contract([(flat.inputs, False), (flat.weights, False), (g.oc, False),
                            (g.batches * g.out_plane, True)], g.batches)


def fold_stage(g, grid=W.GRID, output='minimum', bias='bias'):
    """The fused pair stage, requested as contraction.tf32_wgmma [grid] [guard-free] (the fold prints only the
    guard-free kernel: KCERT_WGMMA_CONV_PREMISED=1 or KCERT_WGMMA_CONV_PINGPONG=1)."""
    if not W.premised_requested():
        raise ValueError('the pair fold needs the guard-free kernel: KCERT_WGMMA_CONV_PREMISED=1 or '
                         'KCERT_WGMMA_CONV_PINGPONG=1')
    return Stage('fold', pair_fold_source(g), fold_contract(g), ['nhwc', 'krsc', bias, output, ('scalar', 'images')],
                 [(W.PASS, [], [grid], [W.premised_variant()])], marker=W.MARKER, policy=C.POLICY,
                 producers=[{'stage': 0}, {'stage': 1}, 'caller', None, None])


def fold_prefix(g, grid=W.GRID):
    """transpose and the pair weight gather of `prefix`, then the fused pair stage."""
    return prefix(g, grid)[:2] + [fold_stage(g, grid)]

__all__ = ['check', 'pair_conv', 'pair_kw', 'pair_terms', 'pair_krsc_source', 'pair_krsc_contract', 'weight_stage',
           'conv_stage', 'prefix', 'pair_index', 'pair_min_source', 'pair_input', 'pair_weight',
           'pair_krsc_reference', 'logical', 'rounded_pair_krsc', 'pair_oracle', 'placement_check',
           'certificate_note', 'plan', 'FOLD_RELATION', 'FOLD_GROUPS', 'pair_fold_source', 'fold_contract',
           'fold_stage', 'fold_prefix']
