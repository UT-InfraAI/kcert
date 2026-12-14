"""KernelBench L2 #6: Conv3d(3, 16, 3) -> softmax over channels -> MaxPool3d(2) -> MaxPool3d(2) (#498).

One exact `SourcePipeline` of four registered stages over the caller's tensors:

1. `conv`: the strict FP32 direct convolution without its bias (`kernelbench_conv_standard.workload.source(g,
   rounded=False)`), mapped by `contraction.ordered_fp32_conv` with a GEMM tile (#434). `y`, `[B*16, 14*30*30]`.
2. `softmax`: per batch and position, the softmax over the 16 channels (`reductions.channel_softmax`) of
   `v_c = y_c + conv_bias[c]`: the ordered max (L1 #365), the ordered FP32 sum from +0 of `exp(v - max)` with the
   declared `fp32-exp-approx/v1` exponential (#343), then `exp(v_c - max) / sum` stored at every channel. `s`.
3. `pool1`: per row `b*16 + c` and pooled position (7 x 15 x 15), PyTorch's max over the 2x2x2 window (from -inf,
   a NaN kept) of `s`. `p`.
4. `pool2`: the same pool of `p` (3 x 7 x 7, floor mode). `out`, `[B*16, 147]`.

The two pools are the Model's two `MaxPool3d(2)` modules, in its order. Every stage except the softmax is exact
against its source; the softmax is exact against its source under the declared exponential, and the chain's
relation to the exact real Model is the proved bound of `kernelbench_l2_softmax_conv/ChainPolicy.v`.

The pinned eager convolution runs TF32 (cuDNN); this pipeline's convolution is exact FP32 (as #24). The pinned
allclose against the TF32 eager output is measured.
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

PROBLEM = 6
FILE = '6_Conv3d_Softmax_MaxPool_MaxPool.py'
BATCH, IC, OC = 128, 3, 16
SPATIAL, KERNEL, POOL = (16, 32, 32), (3, 3, 3), (2, 2, 2)
CONV_TILE = [16, 64, 24, 16, 64, 2, 1]


def geometry(batch=BATCH, spatial=SPATIAL, ic=IC, oc=OC):
    return Conv(batch * oc, oc, ic, spatial, KERNEL)


def pool_stage(name, rows, channels, plane, source, target, block, unroll):
    text, views, info = sources.window_pool(f'softmax_{name}', rows=rows, channels=channels, plane=plane,
                                            window=POOL, fold='max')
    tiles = -(-info['positions'] // block)
    steps = [('loop.unroll_hint', info['fold_site'], [unroll], [])] if unroll else []
    steps.append(('loop.map_output_folds_tiled', info['map_site'], [rows, block, tiles], ['static_launch']))
    return Stage(name, text, buffer_contract(views, rows), [source, target, ('scalar', 'rows_' + name)], steps), info


def spec(batch=BATCH, spatial=SPATIAL, ic=IC, oc=OC, conv_tile=None, softmax_block=128, softmax_unroll=0,
         pool_block=128, pool_unroll=8):
    g = geometry(batch, spatial, ic, oc)
    D, H, W = g.out
    conv, tile = convs.direct_stage(g, conv_tile or CONV_TILE)
    text, views, sm = reductions.channel_softmax('channel_softmax', rows=g.batches, width=oc, columns=D * H * W,
                                                 channel_views=('conv_bias',), prologue=[('addf', 'conv_bias')])
    ssteps = []
    if softmax_unroll:
        ssteps += [('loop.unroll_hint', sm['max_site'], [softmax_unroll], []),
                   ('loop.unroll_hint', sm['sum_site'], [softmax_unroll], [])]
    ssteps.append(('loop.map_output_folds_tiled', sm['map_site'],
                   [g.batches, softmax_block, -(-(D * H * W) // softmax_block)], ['static_launch']))
    softmax = Stage('softmax', text, buffer_contract(views, g.batches), ['y', 'conv_bias', 's', ('scalar', 'batches')],
                    ssteps)
    pool1, p1 = pool_stage('pool1', g.rows, oc, g.out, 's', 'p', pool_block, pool_unroll)
    pool2, p2 = pool_stage('pool2', g.rows, oc, p1['pooled'], 'p', 'out', pool_block, pool_unroll)
    allocations = [Allocation('x', g.inputs), Allocation('w', g.weights), Allocation('conv_bias', oc),
                   Allocation('y', g.outputs), Allocation('s', g.outputs), Allocation('p', p1['outputs']),
                   Allocation('out', p2['outputs'])]
    s = PipelineSpec(allocations, [('rows', 0), ('batches', 0), ('rows_pool1', 0), ('rows_pool2', 0)],
                     [conv, softmax, pool1, pool2])
    s.geometry, s.rows_capacity, s.pools = g, g.rows, (p1, p2)
    s.launches = {'conv': tile}
    s.full = {'rows': g.rows, 'batches': g.batches, 'rows_pool1': g.rows, 'rows_pool2': g.rows}
    return s


def activities(s):
    g = s.geometry
    return [dict(s.full), {'rows': min(g.rows, g.oc+1), 'batches': 1,
                           'rows_pool1': g.oc, 'rows_pool2': g.oc}, {k: 0 for k in s.full}]
