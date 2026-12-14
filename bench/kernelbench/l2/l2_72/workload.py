"""KernelBench L2 #72: ConvTranspose3d(3, 16, 3, stride 2, padding 1) -> BatchNorm3d(16) (training) -> AvgPool3d(2) -> AvgPool3d(2).

One exact `SourcePipeline` of seven registered stages over the caller's tensors:

1. `conv`: the strict FP32 gather form of the transposed convolution without its bias (phase launch, as #50).
   `y`, `[B*16, 63^3]`.
2. `moments`: the shifted-data moments of `z = y + conv_bias[c]` per channel (L1 #306): owner `(c, b, d, w)`
   folds `d = z - k_c` and `d*d` over the 63 rows `h` from +0, `k_c = z[0, c, 0, 0, 0]`. `s1`, `s2`.
3. `combine1`, 4. `combine2`: per channel, folds over `d` (63) and then `b` (64) of the partials.
5. `stats`: per channel, the fold over `w` (63), then mean, `denom = sqrt(var + eps)` and BatchNorm's running
   statistics (momentum 0.1, unbiased variance), with D = 64*63^3 = 16,003,008. Path length L = 63+63+64+63.
6. `pool1`: per row `r = b*16 + c` and pooled position (31^3), the FP32 sum from +0 over the 2x2x2 window of
   `(((y + conv_bias) - mean) / denom) * weight + bias`, divided by 8.0. `p1`.
7. `pool2`: the same 2x2x2 average of `p1` (31^3 -> 15^3). `out`.

Each stage is exact against its own source. The relation to the exact BatchNorm is the first-order bound of
the L1 BatchNorm study (README); agreement with PyTorch's Welford result is measured.
"""
from __future__ import annotations
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[4]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from bench.kernelbench.l1.conv.conv_transpose_common.workload import ConvTranspose
from bench.kernelbench.l2.common.pipeline import Allocation, Stage, PipelineSpec, buffer_contract
from bench.kernelbench.l2.common import convs, norms, sources

PROBLEM = 72
FILE = '72_ConvTranspose3d_BatchNorm_AvgPool_AvgPool.py'
BATCH, IC, OC = 64, 3, 16
SPATIAL, KERNEL, STRIDE, PADDING = (32, 32, 32), (3, 3, 3), (2, 2, 2), (1, 1, 1)
EPS, MOMENTUM, KEEP = 1e-5, 0.1, 0.9
CONV_LAUNCH = [8, 32, 16, 512, 0]


def geometry(batch=BATCH, spatial=SPATIAL, ic=IC, oc=OC):
    return ConvTranspose(batch * oc, oc, ic, spatial, KERNEL, STRIDE, PADDING, None, None, 1)


def f32(value):
    import struct
    return struct.unpack('<f', struct.pack('<f', value))[0]


def spec(batch=BATCH, spatial=SPATIAL, ic=IC, oc=OC, conv_launch=None, pool_block=256, pool_unroll=8,
         moments_block=256, moments_unroll=8, combine_block=64, combine_unroll=16, stats_block=32):
    g = geometry(batch, spatial, ic, oc)
    D, H, W = g.out
    plane = g.out_plane
    elements = g.batches * plane
    if not 1 < elements <= 2**24:
        raise ValueError('training BatchNorm requires an exactly representable sample count greater than one')
    conv, launch = convs.transposed_stage(g, conv_launch or CONV_LAUNCH)
    # Moments: per channel, owners (b, d, w) fold over h.
    digits = [(g.batches, oc * plane), (D, H * W), (W, 1)]
    text, views, m = norms.moments_fold('bn_moments', groups=oc, digits=digits, group_stride=plane, count=H, pitch=W,
                                        inputs=g.outputs, mode='raw', shift_stride=plane, bias=(oc, oc, 1, None))
    owners = m['owners']
    tiles = -(-owners // moments_block)
    steps = [('index.narrow_readonly', m['fold_site'], [32], [])]
    if moments_unroll:
        steps.append(('loop.unroll_hint', m['fold_site'], [moments_unroll], []))
    steps.append(('loop.map_output_folds_tiled', m['map_site'], [oc, moments_block, tiles], ['static_launch']))
    moments = Stage('moments', text, buffer_contract(views, oc), ['y', 'conv_bias', 's1', 's2', ('scalar', 'channels')], steps)
    # combine1: per channel, owners (b, w) fold over d (pitch W) of s1/s2 laid out (b, d, w).
    text, views, c1 = norms.moments_fold('bn_combine1', groups=oc, digits=[(g.batches, D * W), (W, 1)],
                                         group_stride=owners, count=D, pitch=W, inputs=oc * owners, mode='partial')
    combine1 = Stage('combine1', text, buffer_contract(views, oc), ['s1', 's2', 'c1a', 'c1b', ('scalar', 'channels')],
                     _fold_steps(c1, oc, combine_block, combine_unroll))
    # combine2: per channel, owners w fold over b (pitch W) of (b, w).
    text, views, c2 = norms.moments_fold('bn_combine2', groups=oc, digits=[(W, 1)], group_stride=c1['owners'],
                                         count=g.batches, pitch=W, inputs=c1['outputs'], mode='partial')
    combine2 = Stage('combine2', text, buffer_contract(views, oc), ['c1a', 'c1b', 'c2a', 'c2b', ('scalar', 'channels')],
                     _fold_steps(c2, oc, combine_block, combine_unroll))
    text, views, st = norms.stats('bn_stats', groups=oc, count=W, elements=elements, epsilon=EPS, inputs=g.outputs,
                                  partials=c2['outputs'], shift_stride=plane, bias=(oc, oc, 1),
                                  running=(MOMENTUM, KEEP))
    stats = Stage('stats', text, buffer_contract(views, oc),
                  ['y', 'conv_bias', 'c2a', 'c2b', 'running_mean', 'running_var', 'mean', 'denom', 'new_running_mean',
                   'new_running_var', ('scalar', 'channels')],
                  [('index.narrow_readonly', st['fold_site'], [32], []), ('loop.unroll_hint', st['fold_site'], [16], []),
                   ('loop.map_output_folds', st['map_site'], [oc, stats_block], [])])
    # pool1: normalize and average 2x2x2.
    text, views, p1 = sources.window_pool(
        'bn_pool1', rows=g.rows, channels=oc, plane=g.out, window=(2, 2, 2), fold='sum', divisor=8,
        prologue=[('addf', 'conv_bias'), ('subf', 'mean'), ('divf', 'denom'), ('mulf', 'weight'), ('addf', 'bias')],
        row_views=('conv_bias', 'mean', 'denom', 'weight', 'bias'))
    pool1 = Stage('pool1', text, buffer_contract(views, g.rows),
                  ['y', 'conv_bias', 'mean', 'denom', 'weight', 'bias', 'p1', ('scalar', 'prows')],
                  _pool_steps(p1, g.rows, pool_block, pool_unroll))
    text, views, p2 = sources.window_pool('bn_pool2', rows=g.rows, channels=oc, plane=p1['pooled'], window=(2, 2, 2),
                                          fold='sum', divisor=8)
    pool2 = Stage('pool2', text, buffer_contract(views, g.rows), ['p1', 'out', ('scalar', 'prows')],
                  _pool_steps(p2, g.rows, pool_block, pool_unroll))
    allocations = [Allocation('x', g.inputs), Allocation('w', g.weights), Allocation('conv_bias', oc),
                   Allocation('weight', oc), Allocation('bias', oc), Allocation('running_mean', oc),
                   Allocation('running_var', oc), Allocation('y', g.outputs), Allocation('s1', m['outputs']),
                   Allocation('s2', m['outputs']), Allocation('c1a', c1['outputs']), Allocation('c1b', c1['outputs']),
                   Allocation('c2a', c2['outputs']), Allocation('c2b', c2['outputs']), Allocation('mean', oc),
                   Allocation('denom', oc), Allocation('new_running_mean', oc), Allocation('new_running_var', oc),
                   Allocation('p1', p1['outputs']), Allocation('out', p2['outputs'])]
    s = PipelineSpec(allocations, [('rows', 0), ('channels', 0), ('prows', 0)],
                     [conv, moments, combine1, combine2, stats, pool1, pool2])
    s.geometry, s.rows_capacity = g, g.rows
    s.launches = {'conv': launch}
    s.info = {'moments': m, 'combine1': c1, 'combine2': c2, 'pool1': p1, 'pool2': p2, 'elements': elements,
              'path_additions': H + D + g.batches + W}
    s.full = {'rows': g.rows, 'channels': oc, 'prows': g.rows}

    def consistent(values):
        rows, channels, pooled = (values[name] for name in ('rows', 'channels', 'prows'))
        # Active channels consume every batch. The largest row read in the last
        # batch is (batches - 1) * oc + channels - 1.
        statistics_ready = channels == 0 or rows >= (g.batches - 1) * oc + channels
        # A nonempty pool prefix touches min(pooled, oc) different channels.
        return statistics_ready and pooled <= rows and min(pooled, oc) <= channels

    s.consistent = consistent
    return s


def _fold_steps(info, groups, block, unroll):
    steps = [('index.narrow_readonly', info['fold_site'], [32], [])]
    if unroll:
        steps.append(('loop.unroll_hint', info['fold_site'], [unroll], []))
    tiles = -(-info['owners'] // block)
    steps.append(('loop.map_output_folds_tiled', info['map_site'], [groups, block, tiles], ['static_launch']))
    return steps


def _pool_steps(info, rows, block, unroll):
    steps = [('loop.unroll_hint', info['fold_site'], [unroll], [])] if unroll else []
    steps.append(('loop.map_output_folds_tiled', info['map_site'], [rows, block, -(-info['positions'] // block)],
                  ['static_launch']))
    return steps
