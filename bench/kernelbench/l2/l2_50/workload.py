"""KernelBench L2 #50: ConvTranspose3d(3, 16, 3, stride 2, padding 1) -> * scale1 -> AvgPool3d(2) -> + bias -> * scale2.

The operator is one exact `SourcePipeline` of two registered stages over the caller's unchanged tensors:

1. `conv`: the strict FP32 gather form of the transposed convolution without its bias
   (`kernelbench_conv_transpose_common.workload.source(g, rounded=False, grouped=True)`; one group, printed
   with the grouped row prefix that the exact phase template accepts). `contraction.ordered_fp32_conv` with a
   phase launch `[MB, C, TR, NT, grid]` maps it exactly (#453). Output `y = conv(x)`, `[B*16, 31*63*63]`.
2. `pool`: per row `r = b*16 + c` and pooled position, the ordered FP32 sum from +0 over the 2x2x2 window
   (depth, height, width order) of `(y + conv_bias[c]) * scale1`, divided by 8.0, then `+ bias[c]`, then
   `* scale2`. `loop.map_output_folds_tiled` maps it.

Every operation is one nearest-even FP32 operation fixed by the source, so the pipeline is exact against
its own source. The pinned reference is FP32 (cuDNN `convolveNd_dgrad_float_engine`); agreement with it is
measured.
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

PROBLEM = 50
FILE = '50_ConvTranspose3d_Scaling_AvgPool_BiasAdd_Scaling.py'
BATCH, IC, OC = 128, 3, 16
SPATIAL, KERNEL, STRIDE, PADDING = (16, 32, 32), (3, 3, 3), (2, 2, 2), (1, 1, 1)
WINDOW = (2, 2, 2)
CONV_LAUNCH = [8, 32, 16, 512, 0]     # grid 0: one block per tile (filled in by `spec`)
POOL_BLOCK = 256


def geometry(batch=BATCH, spatial=SPATIAL, ic=IC, oc=OC):
    return ConvTranspose(batch * oc, oc, ic, spatial, KERNEL, STRIDE, PADDING, None, None, 1)


def spec(batch=BATCH, spatial=SPATIAL, ic=IC, oc=OC, conv_launch=None, pool_block=POOL_BLOCK, pool_unroll=8):
    g = geometry(batch, spatial, ic, oc)
    conv, launch = convs.transposed_stage(g, conv_launch or CONV_LAUNCH)
    text, views, info = sources.window_pool(
        'conv_pool', rows=g.rows, channels=oc, plane=g.out, window=WINDOW, fold='sum', divisor=8,
        prologue=[('addf', 'conv_bias'), ('mulf', 'scale1')], epilogue=[('addf', 'bias'), ('mulf', 'scale2')],
        row_views=('conv_bias', 'bias'), scalar_views=('scale1', 'scale2'))
    tiles = -(-info['positions'] // pool_block)
    steps = [('loop.unroll_hint', info['fold_site'], [pool_unroll], [])] if pool_unroll else []
    steps.append(('loop.map_output_folds_tiled', info['map_site'], [g.rows, pool_block, tiles], ['static_launch']))
    pool = Stage('pool', text, buffer_contract(views, g.rows),
                 ['y', 'conv_bias', 'bias', 'scale1', 'scale2', 'out', ('scalar', 'rows')], steps)
    allocations = [Allocation('x', g.inputs), Allocation('w', g.weights), Allocation('conv_bias', oc),
                   Allocation('bias', oc), Allocation('scale1', 1), Allocation('scale2', 1),
                   Allocation('y', g.outputs), Allocation('out', info['outputs'])]
    s = PipelineSpec(allocations, [('rows', 0)], [conv, pool])
    s.geometry, s.pool, s.rows_capacity = g, info, g.rows
    s.launches = {'conv': launch, 'pool': [g.rows, pool_block, tiles]}
    return s


def pool_oracle(y, rows, conv_bias, bias, scale1, scale2, oc):
    import numpy as np
    f = np.float32
    pd, ph, pw = (n // 2 for n in y.shape[1:])
    out = np.empty((rows, pd, ph, pw), dtype=f)
    for r in range(rows):
        c = r % oc
        t = (y[r, :2 * pd, :2 * ph, :2 * pw] + f(conv_bias[c])) * f(scale1)
        acc = np.zeros((pd, ph, pw), dtype=f)
        for ld in range(2):
            for lh in range(2):
                for lw in range(2):
                    acc = acc + t[ld::2, lh::2, lw::2]
        out[r] = ((acc / f(8.0)) + f(bias[c])) * f(scale2)
    return out
