"""KernelBench L2 #96: ConvTranspose3d(3, 16, 3, stride 2, padding 1) -> * 0.5 -> MaxPool3d(2) -> global average -> clamp(0, 1).

One exact `SourcePipeline` of four registered stages:

1. `conv`: the strict FP32 gather form of the transposed convolution without its bias, mapped by
   `contraction.ordered_fp32_conv` with a phase launch (as #50). Output `y`, `[B*16, 31*63*63]`.
2. `pool`: per row `r = b*16 + c` and pooled position (15x31x31), PyTorch's max over the 2x2x2 window (from
   -inf, depth/height/width order, a NaN is kept) of `(y + conv_bias[c]) * 0.5`. Output `pooled`.
3. `partial`: per row and pooled column `w`, the FP32 sum from +0 of the 465 pooled values of that column in
   increasing (depth, height) order. Output `partial`, `[B*16, 31]`.
4. `mean`: per row, the FP32 sum from +0 of its 31 partials in increasing `w`, divided by 14415.0, then
   `clamp(0, 1)`. Output `out`, `[B*16]`.

The module's scale is the Python float 0.5 (a literal); its clamp bounds are the integers 0 and 1. Every
operation is one nearest-even FP32 operation fixed by the source. PyTorch's global average (a mean) sums in
another order, so agreement with eager is measured and bounded (see the README).
"""
from __future__ import annotations
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[4]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from bench.kernelbench.l1.conv.conv_transpose_common.workload import ConvTranspose
from bench.kernelbench.l2.common.pipeline import Allocation, Stage, PipelineSpec, buffer_contract
from bench.kernelbench.l2.common import convs, sources

PROBLEM = 96
FILE = '96_ConvTranspose3d_Multiply_Max_GlobalAvgPool_Clamp.py'
BATCH, IC, OC = 128, 3, 16
SPATIAL, KERNEL, STRIDE, PADDING = (16, 32, 32), (3, 3, 3), (2, 2, 2), (1, 1, 1)
SCALE = 0.5
CONV_LAUNCH = [8, 32, 16, 512, 0]
POOL_BLOCK = 256


def geometry(batch=BATCH, spatial=SPATIAL, ic=IC, oc=OC):
    return ConvTranspose(batch * oc, oc, ic, spatial, KERNEL, STRIDE, PADDING, None, None, 1)


def spec(batch=BATCH, spatial=SPATIAL, ic=IC, oc=OC, conv_launch=None, pool_block=POOL_BLOCK, pool_unroll=8,
         partial_block=32, partial_unroll=16, mean_block=32):
    g = geometry(batch, spatial, ic, oc)
    conv, launch = convs.transposed_stage(g, conv_launch or CONV_LAUNCH)
    text, views, info = sources.window_pool(
        'conv_max_pool', rows=g.rows, channels=oc, plane=g.out, window=(2, 2, 2), fold='max',
        prologue=[('addf', 'conv_bias'), ('mulf', 'scale')], row_views=('conv_bias',), constants=[('scale', SCALE)])
    pd, ph, pw = info['pooled']
    tiles = -(-info['positions'] // pool_block)
    steps = [('loop.unroll_hint', info['fold_site'], [pool_unroll], [])] if pool_unroll else []
    steps.append(('loop.map_output_folds_tiled', info['map_site'], [g.rows, pool_block, tiles], ['static_launch']))
    pool = Stage('pool', text, buffer_contract(views, g.rows), ['y', 'conv_bias', 'pooled', ('scalar', 'rows')], steps)
    ptext, pviews, pinfo = sources.segment_fold('pool_partial', rows=g.rows, columns=pw, count=pd * ph, pitch=pw,
                                                row_stride=info['positions'])
    psteps = [('loop.unroll_hint', pinfo['fold_site'], [partial_unroll], [])] if partial_unroll else []
    psteps.append(('loop.map_output_folds', pinfo['map_site'], [g.rows, partial_block], []))
    partial = Stage('partial', ptext, buffer_contract(pviews, g.rows), ['pooled', 'partial', ('scalar', 'rows')], psteps)
    mtext, mviews, minfo = sources.segment_fold('global_mean', rows=g.rows, columns=1, count=pw, pitch=1, row_stride=pw,
                                                divisor=info['positions'], constants=[('low', 0.0), ('high', 1.0)],
                                                epilogue=[('clamp', ('low', 'high'))])
    mean = Stage('mean', mtext, buffer_contract(mviews, g.rows), ['partial', 'out', ('scalar', 'rows')],
                 [('loop.unroll_hint', minfo['fold_site'], [16], []),
                  ('loop.map_output_folds', minfo['map_site'], [g.rows, mean_block], [])])
    allocations = [Allocation('x', g.inputs), Allocation('w', g.weights), Allocation('conv_bias', oc),
                   Allocation('y', g.outputs), Allocation('pooled', info['outputs']), Allocation('partial', g.rows * pw),
                   Allocation('out', g.rows)]
    s = PipelineSpec(allocations, [('rows', 0)], [conv, pool, partial, mean])
    s.geometry, s.pool, s.rows_capacity = g, info, g.rows
    s.launches = {'conv': launch, 'pool': [g.rows, pool_block, tiles]}
    return s


def stage_oracle(y, rows, conv_bias, oc):
    """NumPy FP32 trace of the pool, partial and mean stages on y [rows, D, H, W]."""
    import numpy as np
    f = np.float32
    D, H, W = y.shape[1:]
    pd, ph, pw = D // 2, H // 2, W // 2
    pooled = np.empty((rows, pd, ph, pw), dtype=f)
    for r in range(rows):
        t = (y[r, :2 * pd, :2 * ph, :2 * pw] + f(conv_bias[r % oc])) * f(SCALE)
        acc = np.full((pd, ph, pw), -np.inf, dtype=f)
        for ld in range(2):
            for lh in range(2):
                for lw in range(2):
                    x = t[ld::2, lh::2, lw::2]
                    keep = x <= acc
                    picked = np.where(keep, acc, x)
                    retained = np.where(acc <= acc, picked, acc)
                    acc = np.where(x <= x, retained, x).astype(f)
        pooled[r] = acc
    partial = np.zeros((rows, pw), dtype=f)
    flat = pooled.reshape(rows, pd * ph, pw)
    for k in range(pd * ph):
        partial = (partial + flat[:, k, :]).astype(f)
    total = np.zeros(rows, dtype=f)
    for k in range(pw):
        total = (total + partial[:, k]).astype(f)
    mean = (total / f(pd * ph * pw)).astype(f)
    mean = np.where(mean < f(0), f(0), mean)
    mean = np.where(mean > f(1), f(1), mean).astype(f)
    return pooled, partial, mean
