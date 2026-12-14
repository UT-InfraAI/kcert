"""KernelBench L2 #85: Conv2d(8, 64, 3) -> GroupNorm(16, 64) -> * scale -> MaxPool2d(4) -> clamp(0, 1).

One exact `SourcePipeline` of six registered stages over the caller's tensors:

1. `conv`: the strict FP32 direct convolution without its bias (`kernelbench_conv_standard.workload.source(g,
   rounded=False)`), mapped by `contraction.ordered_fp32_conv` with a GEMM tile (#434). `y`, `[B*64, 126*126]`.
2. `shift`: per GroupNorm slice `(b, group)` (4 channels x 126 x 126 contiguous words), the shift `k`: the FP32
   mean (sum from +0, then / 504) of `z = y + conv_bias[c]` over the middle row `h = 63` of its 4 channels.
3. `moments`: per slice, owners `(channel, w)` fold `d = z - k` and `d*d` over the 126 rows `h` from +0 (the
   L1 #305 shifted-data algorithm, with this shift instead of the slice's first element).
4. `combine`: per slice, owners `w` fold over the 4 channels.
5. `stats`: per slice, the fold over `w` (126); mean `k + m1` and `denom = sqrt(var + eps)`, D = 63504.
   L = 126+4+126.
6. `pool`: per row `r = b*64 + c` and pooled position (31x31), PyTorch's max over the 4x4 window (from -inf,
   NaN kept) of `((((y + conv_bias) - mean) / denom) * weight + bias) * scale`, then `clamp(0, 1)`.

Each stage is exact against its own source; the relation to the exact GroupNorm is the first-order bound of
the L1 GroupNorm study (README).
"""
from __future__ import annotations
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[4]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from bench.kernelbench.l1.conv.conv_standard.workload import Conv
from bench.kernelbench.l2.common.pipeline import Allocation, Stage, PipelineSpec, buffer_contract
from bench.kernelbench.l2.common import convs, norms, sources

PROBLEM = 85
FILE = '85_Conv2d_GroupNorm_Scale_MaxPool_Clamp.py'
BATCH, IC, OC = 128, 8, 64
SPATIAL, KERNEL = (128, 128), (3, 3)
GROUPS, POOL, EPS = 16, 4, 1e-5
CONV_TILE = [64, 64, 2, 16, 64, 2, 1]


def geometry(batch=BATCH, spatial=SPATIAL, ic=IC, oc=OC):
    return Conv(batch * oc, oc, ic, spatial, KERNEL)


def spec(batch=BATCH, spatial=SPATIAL, ic=IC, oc=OC, groups=GROUPS, conv_tile=None, moments_block=128,
         moments_unroll=8, combine_block=128, stats_block=32, pool_block=256, pool_unroll=16):
    g = geometry(batch, spatial, ic, oc)
    H, W = g.out
    plane, cpg = g.out_plane, oc // groups
    slices = g.batches * groups
    conv, tile = convs.direct_stage(g, conv_tile or CONV_TILE)
    # The shift of each slice: the mean of its middle row (h = H/2) in every channel.
    text, views, k = norms.sample_mean('gn_shift', groups=slices, digits=[(cpg, plane), (W, 1)],
                                       group_stride=cpg * plane, offset=(H // 2) * W, inputs=g.outputs,
                                       bias=(oc, groups, cpg, 0))
    shift = Stage('shift', text, buffer_contract(views, slices), ['y', 'conv_bias', 'k', ('scalar', 'slices')],
                  [('index.narrow_readonly', k['fold_site'], [32], []), ('loop.unroll_hint', k['fold_site'], [8], []),
                   ('loop.map_output_folds', k['map_site'], [slices, stats_block], [])])
    text, views, m = norms.moments_fold('gn_moments', groups=slices, digits=[(cpg, plane), (W, 1)],
                                        group_stride=cpg * plane, count=H, pitch=W, inputs=g.outputs, mode='raw',
                                        bias=(oc, groups, cpg, 0), shift_view=True)
    steps = [('index.narrow_readonly', m['fold_site'], [32], [])]
    if moments_unroll:
        steps.append(('loop.unroll_hint', m['fold_site'], [moments_unroll], []))
    steps.append(('loop.map_output_folds_tiled', m['map_site'], [slices, moments_block, -(-m['owners'] // moments_block)],
                  ['static_launch']))
    moments = Stage('moments', text, buffer_contract(views, slices),
                    ['y', 'conv_bias', 'k', 's1', 's2', ('scalar', 'slices')],
                    steps)
    text, views, c = norms.moments_fold('gn_combine', groups=slices, digits=[(W, 1)], group_stride=m['owners'],
                                        count=cpg, pitch=W, inputs=m['outputs'], mode='partial')
    combine = Stage('combine', text, buffer_contract(views, slices), ['s1', 's2', 'c1', 'c2', ('scalar', 'slices')],
                    [('index.narrow_readonly', c['fold_site'], [32], []),
                     ('loop.map_output_folds_tiled', c['map_site'], [slices, combine_block, -(-c['owners'] // combine_block)],
                      ['static_launch'])])
    elements = cpg * plane
    text, views, st = norms.stats('gn_stats', groups=slices, count=W, elements=elements, epsilon=EPS, inputs=g.outputs,
                                  partials=c['outputs'], shift_view=True)
    stats = Stage('stats', text, buffer_contract(views, slices), ['k', 'c1', 'c2', 'mean', 'denom', ('scalar', 'slices')],
                  [('index.narrow_readonly', st['fold_site'], [32], []), ('loop.unroll_hint', st['fold_site'], [16], []),
                   ('loop.map_output_folds', st['map_site'], [slices, stats_block], [])])
    text, views, p = sources.window_pool(
        'gn_scale_max_pool', rows=g.rows, channels=oc, plane=g.out, window=(POOL, POOL), fold='max',
        prologue=[('addf', 'conv_bias'), ('subf', 'mean'), ('divf', 'denom'), ('mulf', 'weight'), ('addf', 'bias'),
                  ('mulf', 'scale')],
        epilogue=[('clamp', ('low', 'high'))], constants=[('low', 0.0), ('high', 1.0)],
        row_views=('conv_bias', 'weight', 'bias', 'scale'), slice_views=('mean', 'denom'), slice_rows=cpg)
    psteps = [('loop.unroll_hint', p['fold_site'], [pool_unroll], [])] if pool_unroll else []
    psteps.append(('loop.map_output_folds_tiled', p['map_site'], [g.rows, pool_block, -(-p['positions'] // pool_block)],
                   ['static_launch']))
    pool = Stage('pool', text, buffer_contract(views, g.rows),
                 ['y', 'conv_bias', 'weight', 'bias', 'scale', 'mean', 'denom', 'out', ('scalar', 'prows')], psteps)
    allocations = [Allocation('x', g.inputs), Allocation('w', g.weights), Allocation('conv_bias', oc),
                   Allocation('weight', oc), Allocation('bias', oc), Allocation('scale', oc),
                   Allocation('y', g.outputs), Allocation('k', slices), Allocation('s1', m['outputs']),
                   Allocation('s2', m['outputs']),
                   Allocation('c1', c['outputs']), Allocation('c2', c['outputs']), Allocation('mean', slices),
                   Allocation('denom', slices), Allocation('out', p['outputs'])]
    s = PipelineSpec(allocations, [('rows', 0), ('slices', 0), ('prows', 0)], [conv, shift, moments, combine, stats, pool])
    s.geometry, s.rows_capacity = g, g.rows
    s.launches = {'conv': tile}
    s.info = {'moments': m, 'combine': c, 'pool': p, 'elements': elements, 'slices': slices, 'cpg': cpg,
              'path_additions': H + cpg + W}
    s.full = {'rows': g.rows, 'slices': slices, 'prows': g.rows}
    return s
