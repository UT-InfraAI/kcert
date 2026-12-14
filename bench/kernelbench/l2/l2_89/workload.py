"""KernelBench L2 #89: ConvTranspose3d(3, 16, 3, stride 2, padding 1, output padding 1) -> MaxPool3d(2) -> softmax
over channels -> - subtract -> swish -> max over channels (#498).

One exact `SourcePipeline` of three registered stages over the caller's tensors:

1. `conv`: the strict FP32 gather form of the transposed convolution without its bias, mapped by
   `contraction.ordered_fp32_conv` with a phase launch (as #50, #96). `y`, `[B*16, 32*64*64]`.
2. `pool`: per row `r = b*16 + c` and pooled position (16 x 32 x 32), PyTorch's max over the 2x2x2 window (from
   -inf, a NaN kept) of `y + conv_bias[c]`. `pooled`.
3. `softmax`: per batch and pooled position, the softmax over the 16 channels (`reductions.channel_softmax`), then
   per channel `t = s - subtract[c]` and the swish `sigmoid(t) * t` (the stable sigmoid of #485 with the declared
   `fp32-exp-approx/v1`), then the ordered maximum over the channels (`reduce='max'`, torch.max's value; a NaN
   is kept). `out`, `[B, 16*32*32]`.

The pool, the softmax and the swish are in the Model's order. The relation of the chain to the exact real Model is
the proved bound `l2c89_original` of `kernelbench_l2_softmax_conv/ChainPolicy.v`. The pinned eager convolution
is FP32 (cuDNN's FP32 transposed kernel), as is compile's.
"""
from __future__ import annotations
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[4]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from bench.kernelbench.l1.conv.conv_transpose_common.workload import ConvTranspose
from bench.kernelbench.l2.common.pipeline import Allocation, Stage, PipelineSpec, buffer_contract
from bench.kernelbench.l2.common import convs, reductions, sources

PROBLEM = 89
FILE = '89_ConvTranspose3d_MaxPool_Softmax_Subtract_Swish_Max.py'
BATCH, IC, OC = 128, 3, 16
SPATIAL, KERNEL, STRIDE, PADDING, OUTPUT_PADDING = (16, 32, 32), (3, 3, 3), (2, 2, 2), (1, 1, 1), (1, 1, 1)
POOL = (2, 2, 2)
CONV_LAUNCH = [8, 32, 32, 512, 0]
SWISH = ('zero', 'one', 'minus_one')


def geometry(batch=BATCH, spatial=SPATIAL, ic=IC, oc=OC):
    return ConvTranspose(batch * oc, oc, ic, spatial, KERNEL, STRIDE, PADDING, OUTPUT_PADDING, None, 1)


def spec(batch=BATCH, spatial=SPATIAL, ic=IC, oc=OC, conv_launch=None, pool_block=256, pool_unroll=8,
         softmax_block=128, softmax_unroll=0):
    g = geometry(batch, spatial, ic, oc)
    conv, launch = convs.transposed_stage(g, conv_launch or CONV_LAUNCH)
    text, views, info = sources.window_pool('conv_max_pool', rows=g.rows, channels=oc, plane=g.out, window=POOL,
                                            fold='max', prologue=[('addf', 'conv_bias')], row_views=('conv_bias',))
    tiles = -(-info['positions'] // pool_block)
    steps = [('loop.unroll_hint', info['fold_site'], [pool_unroll], [])] if pool_unroll else []
    steps.append(('loop.map_output_folds_tiled', info['map_site'], [g.rows, pool_block, tiles], ['static_launch']))
    pool = Stage('pool', text, buffer_contract(views, g.rows), ['y', 'conv_bias', 'pooled', ('scalar', 'rows')], steps)
    positions = info['positions']
    text, views, sm = reductions.channel_softmax(
        'channel_softmax_swish_max', rows=g.batches, width=oc, columns=positions, channel_views=('subtract',),
        constants=[('zero', 0.0), ('one', 1.0), ('minus_one', -1.0)],
        epilogue=[('subf', 'subtract'), ('swish', SWISH)], reduce='max')
    ssteps = []
    if softmax_unroll:
        ssteps += [('loop.unroll_hint', sm[site], [softmax_unroll], []) for site in ('max_site', 'sum_site', 'out_site')]
    ssteps.append(('loop.map_output_folds_tiled', sm['map_site'],
                   [g.batches, softmax_block, -(-positions // softmax_block)], ['static_launch']))
    softmax = Stage('softmax', text, buffer_contract(views, g.batches),
                    ['pooled', 'subtract', 'out', ('scalar', 'batches')], ssteps)
    allocations = [Allocation('x', g.inputs), Allocation('w', g.weights), Allocation('conv_bias', oc),
                   Allocation('subtract', oc), Allocation('y', g.outputs), Allocation('pooled', info['outputs']),
                   Allocation('out', g.batches * positions)]
    s = PipelineSpec(allocations, [('rows', 0), ('batches', 0)], [conv, pool, softmax])
    s.geometry, s.pool, s.rows_capacity = g, info, g.rows
    s.launches = {'conv': launch, 'pool': [g.rows, pool_block, tiles]}
    s.full = {'rows': g.rows, 'batches': g.batches}
    return s


def activities(s):
    g = s.geometry
    return [dict(s.full), {'rows': min(g.rows, g.oc+1), 'batches': 1}, {k: 0 for k in s.full}]
