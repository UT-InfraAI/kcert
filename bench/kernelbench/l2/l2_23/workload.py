"""KernelBench L2 #23: Conv3d(3, 24, 3) -> GroupNorm(8, 24) -> mean over (C, D, H, W).

One exact `SourcePipeline` of nine registered stages over the caller's tensors:

1. `conv`: the strict FP32 direct convolution without its bias, mapped by `contraction.ordered_fp32_conv`
   with a GEMM tile (#434). `y`, `[B*24, 22*30*30]`.
2. `shift`: per GroupNorm slice `(b, group)` (3 channels x 19800 words), the FP32 mean (from +0, then / 90) of
   `z = y + conv_bias[c]` over the row `(d, h) = (11, 15)` of its 3 channels.
3. `moments`: per slice, owners `(channel, d, w)` fold `d = z - k` and `d*d` over the 30 rows `h` from +0
   (the L1 #305 shifted-data algorithm with this shift).
4. `combine`: per slice, owners `w` fold over the 66 `(channel, d)` rows.
5. `stats`: per slice, the fold over `w` (30): mean `k + m1` and `denom = sqrt(var + eps)`, D = 59400.
   L = 30 + 66 + 30.
6. `nsum1`: per row `(b, c)` and position `(h, w)`, the FP32 sum from +0 over `d` (22) of the GroupNorm output
   `(((y + conv_bias) - mean) / denom) * weight + bias`.
7. `nsum2`: per `(b, c)` and `w`, the sum over `h` (30). 8. `nsum3`: per `b` and `w`, the sum over `c` (24).
9. `mean`: per `b`, the sum over `w` (30), divided by 475200.0. `out`, `[B]`.

Every stage is exact against its own source; the relation to the exact operator is the first-order GroupNorm
bound plus the summation bound (README). The pinned eager convolution runs TF32; this pipeline's is exact FP32.
"""
from __future__ import annotations
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[4]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from bench.kernelbench.l1.conv.conv_standard.workload import Conv
from bench.kernelbench.l2.common.pipeline import Allocation, Stage, PipelineSpec, buffer_contract
from bench.kernelbench.l2.common import convs, norms, reductions

PROBLEM = 23
FILE = '23_Conv3d_GroupNorm_Mean.py'
BATCH, IC, OC = 128, 3, 24
SPATIAL, KERNEL = (24, 32, 32), (3, 3, 3)
GROUPS, EPS = 8, 1e-5
CONV_TILE = [24, 64, 24, 24, 64, 2, 1]


def geometry(batch=BATCH, spatial=SPATIAL, ic=IC, oc=OC):
    return Conv(batch * oc, oc, ic, spatial, KERNEL)


def _tiled(info, groups, owners, block, unroll=0, narrow=True):
    steps = [('index.narrow_readonly', info['fold_site'], [32], [])] if narrow else []
    if unroll:
        steps.append(('loop.unroll_hint', info['fold_site'], [unroll], []))
    steps.append(('loop.map_output_folds_tiled', info['map_site'], [groups, block, -(-owners // block)], ['static_launch']))
    return steps


def spec(batch=BATCH, spatial=SPATIAL, ic=IC, oc=OC, groups=GROUPS, conv_tile=None, block=128, unroll=8):
    g = geometry(batch, spatial, ic, oc)
    D, H, W = g.out
    plane, cpg = g.out_plane, oc // groups
    slices = g.batches * groups
    bias = (oc, groups, cpg, 0)
    conv, tile = convs.direct_stage(g, conv_tile or CONV_TILE)
    text, views, k = norms.sample_mean('gn_shift', groups=slices, digits=[(cpg, plane), (W, 1)], group_stride=cpg * plane,
                                       offset=(D // 2) * H * W + (H // 2) * W, inputs=g.outputs, bias=bias)
    shift = Stage('shift', text, buffer_contract(views, slices), ['y', 'conv_bias', 'k', ('scalar', 'slices')],
                  [('index.narrow_readonly', k['fold_site'], [32], []), ('loop.unroll_hint', k['fold_site'], [8], []),
                   ('loop.map_output_folds', k['map_site'], [slices, 32], [])])
    text, views, m = norms.moments_fold('gn_moments', groups=slices, digits=[(cpg, plane), (D, H * W), (W, 1)],
                                        group_stride=cpg * plane, count=H, pitch=W, inputs=g.outputs, mode='raw',
                                        bias=bias, shift_view=True)
    moments = Stage('moments', text, buffer_contract(views, slices), ['y', 'conv_bias', 'k', 's1', 's2', ('scalar', 'slices')],
                    _tiled(m, slices, m['owners'], block, unroll))
    text, views, c = norms.moments_fold('gn_combine', groups=slices, digits=[(W, 1)], group_stride=m['owners'],
                                        count=cpg * D, pitch=W, inputs=m['outputs'], mode='partial')
    combine = Stage('combine', text, buffer_contract(views, slices), ['s1', 's2', 'c1', 'c2', ('scalar', 'slices')],
                    _tiled(c, slices, c['owners'], 32, 16))
    elements = cpg * plane
    text, views, st = norms.stats('gn_stats', groups=slices, count=W, elements=elements, epsilon=EPS, inputs=g.outputs,
                                  partials=c['outputs'], shift_view=True)
    stats = Stage('stats', text, buffer_contract(views, slices), ['k', 'c1', 'c2', 'mean', 'denom', ('scalar', 'slices')],
                  [('index.narrow_readonly', st['fold_site'], [32], []), ('loop.unroll_hint', st['fold_site'], [16], []),
                   ('loop.map_output_folds', st['map_site'], [slices, 32], [])])
    rows1 = g.rows
    text, views, n1 = reductions.row_fold(
        'gn_sum1', rows=rows1, columns=H * W, count=D, pitch=H * W, row_stride=plane, fold='sum',
        prologue=[('addf', 'conv_bias'), ('subf', 'mean'), ('divf', 'denom'), ('mulf', 'weight'), ('addf', 'bias')],
        row_views=('conv_bias', 'weight', 'bias'), channels=oc, slice_views=('mean', 'denom'),
        slice_div=cpg, slices=slices, inputs=g.outputs)
    nsum1 = Stage('nsum1', text, buffer_contract(views, rows1),
                  ['y', 'conv_bias', 'weight', 'bias', 'mean', 'denom', 'n1', ('scalar', 'rows1')],
                  _tiled(n1, rows1, H * W, block, 0, narrow=False))
    text, views, n2 = reductions.row_fold('gn_sum2', rows=g.rows, columns=W, count=H, pitch=W, row_stride=H * W)
    nsum2 = Stage('nsum2', text, buffer_contract(views, g.rows), ['n1', 'n2', ('scalar', 'rows2')],
                  _tiled(n2, g.rows, W, 32, 0, narrow=False))
    text, views, n3 = reductions.row_fold('gn_sum3', rows=g.batches, columns=W, count=oc, pitch=W, row_stride=oc * W)
    nsum3 = Stage('nsum3', text, buffer_contract(views, g.batches), ['n2', 'n3', ('scalar', 'batches')],
                  _tiled(n3, g.batches, W, 32, 0, narrow=False))
    total = oc * plane
    text, views, mn = reductions.row_fold('gn_mean', rows=g.batches, columns=1, count=W, pitch=1, row_stride=W,
                                          divisor=total)
    mean = Stage('mean', text, buffer_contract(views, g.batches), ['n3', 'out', ('scalar', 'batches')],
                 [('loop.unroll_hint', mn['fold_site'], [16], []), ('loop.map_output_folds', mn['map_site'], [g.batches, 32], [])])
    allocations = [Allocation('x', g.inputs), Allocation('w', g.weights), Allocation('conv_bias', oc),
                   Allocation('weight', oc), Allocation('bias', oc), Allocation('y', g.outputs), Allocation('k', slices),
                   Allocation('s1', m['outputs']), Allocation('s2', m['outputs']), Allocation('c1', c['outputs']),
                   Allocation('c2', c['outputs']), Allocation('mean', slices), Allocation('denom', slices),
                   Allocation('n1', n1['outputs']), Allocation('n2', n2['outputs']), Allocation('n3', n3['outputs']),
                   Allocation('out', g.batches)]
    s = PipelineSpec(allocations, [('rows', 0), ('slices', 0), ('rows1', 0), ('rows2', 0), ('batches', 0)],
                     [conv, shift, moments, combine, stats, nsum1, nsum2, nsum3, mean])
    s.geometry, s.rows_capacity = g, g.rows
    s.launches = {'conv': tile}
    s.info = {'moments': m, 'combine': c, 'elements': elements, 'slices': slices, 'cpg': cpg, 'total': total,
              'path_additions': H + cpg * D + W, 'sum_path_additions': H + D + oc + W}
    s.full = {'rows': g.rows, 'slices': slices, 'rows1': rows1, 'rows2': g.rows, 'batches': g.batches}
    return s
