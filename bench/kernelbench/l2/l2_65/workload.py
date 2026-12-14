"""KernelBench L2 #65: Conv2d(8, 64, 3) -> AvgPool2d(4) -> sigmoid -> sum over (C, H, W).

One `SourcePipeline` of five registered stages over the caller's tensors:

1. `conv`: the strict FP32 direct convolution without its bias, `contraction.ordered_fp32_conv` with a GEMM tile.
   `y`, `[B*64, 382*382]`.
2. `pool`: per row `r = b*64 + c` and pooled position (95 x 95), the ordered FP32 sum from +0 over the 4x4 window
   of `y + conv_bias[c]`, `/ 16`, then the stable sigmoid: `e = exp(-|t|)` with the declared `fp32-exp-approx/v1`
   exponential, then `e / (1 + e)` for `t < 0` and `1 / (1 + e)` otherwise. `s`, `[B*64, 9025]`.
3. `channels`: per image and pooled position, the ordered FP32 sum from +0 over the 64 channels. `q`, `[B, 9025]`.
4. `rows`: per image and pooled column, the ordered FP32 sum from +0 over the 95 pooled rows. `h`, `[B, 95]`.
5. `total`: per image, the ordered FP32 sum from +0 over the 95 column sums. `out`, `[B]`.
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

PROBLEM = 65
FILE = '65_Conv2d_AvgPool_Sigmoid_Sum.py'
BATCH, IC, OC = 128, 8, 64
SPATIAL, KERNEL = (384, 384), (3, 3)
POOL = 4
CONV_TILE = [64, 64, 4, 32, 64, 2, 1]


def geometry(batch=BATCH, spatial=SPATIAL, ic=IC, oc=OC):
    return Conv(batch * oc, oc, ic, spatial, KERNEL)


def spec(batch=BATCH, spatial=SPATIAL, ic=IC, oc=OC, conv_tile=None, pool_block=256, pool_unroll=16,
         channel_block=256, total_block=32, total_unroll=8):
    g = geometry(batch, spatial, ic, oc)
    conv, tile = convs.direct_stage(g, conv_tile or CONV_TILE)
    text, views, info = sources.window_pool(
        'conv_pool', rows=g.rows, channels=oc, plane=g.out, window=(POOL, POOL), fold='sum', divisor=POOL * POOL,
        prologue=[('addf', 'conv_bias')], epilogue=[('sigmoid', ('zero', 'one', 'minus_one'))],
        row_views=('conv_bias',), constants=[('zero', 0.0), ('one', 1.0), ('minus_one', -1.0)])
    P = info['positions']
    steps = [('loop.unroll_hint', info['fold_site'], [pool_unroll], [])] if pool_unroll else []
    steps.append(('loop.map_output_folds_tiled', info['map_site'], [g.rows, pool_block, -(-P // pool_block)],
                  ['static_launch']))
    pool = Stage('pool', text, buffer_contract(views, g.rows), ['y', 'conv_bias', 's', ('scalar', 'rows')], steps)
    text, views, ci = reductions.row_fold('channel_sum', rows=g.batches, columns=P, count=oc, pitch=P,
                                          row_stride=oc * P, fold='sum')
    channels = Stage('channels', text, buffer_contract(views, g.batches), ['s', 'q', ('scalar', 'batches')],
                     [('loop.map_output_folds_tiled', ci['map_site'], [g.batches, channel_block, -(-P // channel_block)],
                       ['static_launch'])])
    PH, PW = info['pooled']
    text, views, ri = reductions.row_fold('row_sum', rows=g.batches, columns=PW, count=PH, pitch=PW, row_stride=P,
                                          fold='sum')
    rows_stage = Stage('rows', text, buffer_contract(views, g.batches), ['q', 'h', ('scalar', 'batches')],
                       [('loop.map_output_folds_tiled', ri['map_site'], [g.batches, 128, 1], ['static_launch'])])
    text, views, ti = reductions.row_fold('position_sum', rows=g.batches, columns=1, count=PW, pitch=1, row_stride=PW,
                                          fold='sum')
    tsteps = [('loop.unroll_hint', ti['fold_site'], [total_unroll], [])] if total_unroll else []
    tsteps.append(('loop.map_output_folds', ti['map_site'], [-(-g.batches // total_block), total_block], []))
    total = Stage('total', text, buffer_contract(views, g.batches), ['h', 'out', ('scalar', 'batches')], tsteps)
    allocations = [Allocation('x', g.inputs), Allocation('w', g.weights), Allocation('conv_bias', oc),
                   Allocation('y', g.outputs), Allocation('s', g.rows * P), Allocation('q', g.batches * P),
                   Allocation('h', g.batches * PW),
                   Allocation('out', g.batches)]
    s = PipelineSpec(allocations, [('rows', 0), ('batches', 0)], [conv, pool, channels, rows_stage, total])
    s.geometry, s.rows_capacity, s.pool = g, g.rows, info
    s.launches = {'conv': tile}
    s.full = {'rows': g.rows, 'batches': g.batches}
    return s
