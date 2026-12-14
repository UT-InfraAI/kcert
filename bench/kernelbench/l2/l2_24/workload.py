"""KernelBench L2 #24: Conv3d(3, 24, 3) -> min over depth -> softmax over channels.

One `SourcePipeline` of three registered stages over the caller's tensors:

1. `conv`: the strict FP32 direct convolution without its bias (`kernelbench_conv_standard.workload.source(g,
   rounded=False)`), mapped exactly by `contraction.ordered_fp32_conv` with a GEMM tile (#434).
   `y`, `[B*24, 22*30*30]`.
2. `min`: per row `r = b*24 + c` and position `(h, w)`, torch.min's ordered minimum over the 22 depth planes
   (from +inf, the first NaN kept) of `y + conv_bias[c]`. `m`, `[B*24, 900]`.
3. `softmax`: per batch and position, the softmax over the 24 channels: the ordered max, the ordered FP32
   sum from +0 of `exp(m - max)` with the declared `fp32-exp-approx/v1` exponential (#343), then
   `exp(m_c - max) / sum` stored at every channel (`loop.map_output_folds_tiled`, 24 stores per owner).

The first two stages are exact. The softmax stage is exact against its source under the declared exponential;
its relation to the exact softmax is the bound in the README.

The pinned eager convolution runs TF32 (cuDNN); this pipeline's convolution is exact FP32. The survey's probe
(#481) and the checks here measure the pinned allclose against the TF32 eager output.
"""
from __future__ import annotations
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[4]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from bench.kernelbench.l1.conv.conv_standard.workload import Conv
from bench.kernelbench.l2.common.pipeline import Allocation, Stage, PipelineSpec, buffer_contract
from bench.kernelbench.l2.common import convs, reductions

PROBLEM = 24
FILE = '24_Conv3d_Min_Softmax.py'
BATCH, IC, OC = 128, 3, 24
SPATIAL, KERNEL = (24, 32, 32), (3, 3, 3)
CONV_TILE = [24, 64, 24, 24, 64, 2, 1]


def geometry(batch=BATCH, spatial=SPATIAL, ic=IC, oc=OC):
    return Conv(batch * oc, oc, ic, spatial, KERNEL)


def spec(batch=BATCH, spatial=SPATIAL, ic=IC, oc=OC, conv_tile=None, min_block=128, min_unroll=0,
         softmax_block=128, softmax_unroll=0):
    g = geometry(batch, spatial, ic, oc)
    D, H, W = g.out
    conv, tile = convs.direct_stage(g, conv_tile or CONV_TILE)
    text, views, mi = reductions.row_fold('conv_min', rows=g.rows, columns=H * W, count=D, pitch=H * W,
                                          row_stride=g.out_plane, fold='min', prologue=[('addf', 'conv_bias')],
                                          row_views=('conv_bias',), channels=oc)
    msteps = [('loop.unroll_hint', mi['fold_site'], [min_unroll], [])] if min_unroll else []
    msteps.append(('loop.map_output_folds_tiled', mi['map_site'], [g.rows, min_block, -(-(H * W) // min_block)],
                   ['static_launch']))
    minimum = Stage('min', text, buffer_contract(views, g.rows), ['y', 'conv_bias', 'm', ('scalar', 'rows_min')], msteps)
    text, views, sm = reductions.column_softmax('channel_softmax', rows=g.batches, width=oc, columns=H * W)
    ssteps = []
    if softmax_unroll:
        ssteps += [('loop.unroll_hint', sm['max_site'], [softmax_unroll], []),
                   ('loop.unroll_hint', sm['sum_site'], [softmax_unroll], [])]
    ssteps.append(('loop.map_output_folds_tiled', sm['map_site'], [g.batches, softmax_block, -(-(H * W) // softmax_block)],
                   ['static_launch']))
    softmax = Stage('softmax', text, buffer_contract(views, g.batches), ['m', 'out', ('scalar', 'batches')], ssteps)
    allocations = [Allocation('x', g.inputs), Allocation('w', g.weights), Allocation('conv_bias', oc),
                   Allocation('y', g.outputs), Allocation('m', g.rows * H * W), Allocation('out', g.rows * H * W)]
    s = PipelineSpec(allocations, [('rows', 0), ('rows_min', 0), ('batches', 0)], [conv, minimum, softmax])
    s.geometry, s.rows_capacity = g, g.rows
    s.launches = {'conv': tile}
    s.full = {'rows': g.rows, 'rows_min': g.rows, 'batches': g.batches}
    return s
