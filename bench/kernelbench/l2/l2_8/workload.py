"""KernelBench L2 #8: Conv3d(8, 16, 3) -> / 2 -> MaxPool3d(2) -> AdaptiveAvgPool3d(1) -> + bias -> sum(dim 1).

One exact `SourcePipeline` of five registered stages over the caller's tensors:

1. `conv`: the strict FP32 direct convolution without its bias (`kernelbench_conv_standard.workload.source(g,
   rounded=False)`), mapped by `contraction.ordered_fp32_conv` with a GEMM tile (#434). `y`, `[B*16, 14*62*62]`.
2. `pool`: per row `r = b*16 + c` and pooled position (7 x 31 x 31), PyTorch's max over the 2x2x2 window (from
   -inf, NaN kept) of `(y + conv_bias[c]) / 2`. `m`, `[B*16, 6727]`.
3. `partial`: per row and pooled column `w`, the ordered FP32 sum from +0 over the 7 x 31 (depth, height)
   pooled words of that column. `p`, `[B*16, 31]`.
4. `mean`: per row, the ordered FP32 sum from +0 of its 31 partial sums, `/ 6727`, then `+ bias[c]`. `a`, `[B*16]`.
5. `sum`: per image, the ordered FP32 sum from +0 over the 16 channels of `a`. `out`, `[B]`.

Every stage is exact against its own source. The pinned eager convolution runs TF32 (cuDNN); this pipeline's
convolution is exact FP32, and its relation to the exact real chain is the proved bound of ChainPolicy.v.
"""
from __future__ import annotations
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[4]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from bench.kernelbench.l1.conv.conv_standard.workload import Conv
from bench.kernelbench.l2.common.pipeline import Allocation, Stage, PipelineSpec, buffer_contract
from bench.kernelbench.l2.common import convs, reductions, sources

PROBLEM = 8
FILE = '8_Conv3d_Divide_Max_GlobalAvgPool_BiasAdd_Sum.py'
BATCH, IC, OC = 128, 8, 16
SPATIAL, KERNEL = (16, 64, 64), (3, 3, 3)
WINDOW, DIVISOR = (2, 2, 2), 2.0
CONV_TILE = [16, 64, 16, 16, 64, 2, 1]


def geometry(batch=BATCH, spatial=SPATIAL, ic=IC, oc=OC):
    return Conv(batch * oc, oc, ic, spatial, KERNEL)


def spec(batch=BATCH, spatial=SPATIAL, ic=IC, oc=OC, conv_tile=None, pool_block=256, pool_unroll=8,
         mean_block=32, mean_unroll=8, sum_block=32):
    g = geometry(batch, spatial, ic, oc)
    conv, tile = convs.direct_stage(g, conv_tile or CONV_TILE)
    text, views, info = sources.window_pool(
        'conv_pool', rows=g.rows, channels=oc, plane=g.out, window=WINDOW, fold='max',
        prologue=[('addf', 'conv_bias'), ('divf', 'divisor')], row_views=('conv_bias',),
        constants=[('divisor', DIVISOR)])
    positions = info['positions']
    steps = [('loop.unroll_hint', info['fold_site'], [pool_unroll], [])] if pool_unroll else []
    steps.append(('loop.map_output_folds_tiled', info['map_site'], [g.rows, pool_block, -(-positions // pool_block)],
                  ['static_launch']))
    pool = Stage('pool', text, buffer_contract(views, g.rows), ['y', 'conv_bias', 'm', ('scalar', 'rows')], steps)
    PD, PH, PW = info['pooled']
    text, views, pi = reductions.row_fold('pool_partial', rows=g.rows, columns=PW, count=PD * PH, pitch=PW,
                                          row_stride=positions, fold='sum')
    psteps = [('loop.unroll_hint', pi['fold_site'], [mean_unroll], [])] if mean_unroll else []
    psteps.append(('loop.map_output_folds_tiled', pi['map_site'], [g.rows, 32, 1], ['static_launch']))
    partial = Stage('partial', text, buffer_contract(views, g.rows), ['m', 'p', ('scalar', 'rows')], psteps)
    text, views, mi = reductions.row_fold('pool_mean', rows=g.rows, columns=1, count=PW, pitch=1,
                                          row_stride=PW, fold='sum', divisor=positions,
                                          epilogue=[('addf', 'bias')], row_views=('bias',), channels=oc)
    mean = Stage('mean', text, buffer_contract(views, g.rows), ['p', 'bias', 'a', ('scalar', 'rows')],
                 [('loop.map_output_folds', mi['map_site'], [-(-g.rows // mean_block), mean_block], [])])
    text, views, si = reductions.row_fold('channel_sum', rows=g.batches, columns=1, count=oc, pitch=1,
                                          row_stride=oc, fold='sum')
    total = Stage('sum', text, buffer_contract(views, g.batches), ['a', 'out', ('scalar', 'batches')],
                  [('loop.map_output_folds', si['map_site'], [-(-g.batches // sum_block), sum_block], [])])
    allocations = [Allocation('x', g.inputs), Allocation('w', g.weights), Allocation('conv_bias', oc),
                   Allocation('bias', oc), Allocation('y', g.outputs), Allocation('m', g.rows * positions),
                   Allocation('p', g.rows * PW), Allocation('a', g.rows), Allocation('out', g.batches)]
    s = PipelineSpec(allocations, [('rows', 0), ('batches', 0)], [conv, pool, partial, mean, total])
    s.geometry, s.rows_capacity, s.positions = g, g.rows, positions
    s.pooled = info['pooled']
    s.launches = {'conv': tile}
    s.full = {'rows': g.rows, 'batches': g.batches}
    return s
