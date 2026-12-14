"""KernelBench L2 #82: Conv2d(8, 64, 3) -> tanh -> * 2 -> + bias -> MaxPool2d(4).

One `SourcePipeline` of two registered stages over the caller's tensors:

1. `conv`: the strict FP32 direct convolution without its bias (`kernelbench_conv_standard.workload.source(g,
   rounded=False)`), mapped by `contraction.ordered_fp32_conv` with a GEMM tile (#434). `y`, `[B*64, 254*254]`.
2. `pool`: per row `r = b*64 + c` and pooled position (63 x 63), PyTorch's max fold over the 4x4 window (from -inf,
   NaN kept) of the conv words, then `tanh(m + conv_bias[c]) * 2 + bias[c]` with the stable tanh of
   `kernelbench_l2_common/sources.py` (the declared `fp32-exp-approx/v1` exponential at `-2|x|`).
   `loop.map_output_folds_tiled` maps it.

Max first: `g(v) = tanh(v + b0) * 2 + b` is nondecreasing, so `max_l g(y_l) = g(max_l y_l)` in the reals
(`l2_max_fold_monotone`, ChainPolicy.v); the source evaluates `g` once per window. Both stages are exact against
their own sources; the relation to the exact real chain is the proved bound of ChainPolicy.v.
"""
from __future__ import annotations
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[4]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from bench.kernelbench.l1.conv.conv_standard.workload import Conv
from bench.kernelbench.l2.common.pipeline import Allocation, Stage, PipelineSpec, buffer_contract
from bench.kernelbench.l2.common import convs, sources

PROBLEM = 82
FILE = '82_Conv2d_Tanh_Scaling_BiasAdd_Max.py'
BATCH, IC, OC = 128, 8, 64
SPATIAL, KERNEL = (256, 256), (3, 3)
POOL, SCALE = 4, 2.0
CONV_TILE = [64, 64, 2, 16, 64, 2, 1]


def geometry(batch=BATCH, spatial=SPATIAL, ic=IC, oc=OC):
    return Conv(batch * oc, oc, ic, spatial, KERNEL)


def spec(batch=BATCH, spatial=SPATIAL, ic=IC, oc=OC, conv_tile=None, pool_block=256, pool_unroll=16):
    g = geometry(batch, spatial, ic, oc)
    conv, tile = convs.direct_stage(g, conv_tile or CONV_TILE)
    text, views, info = sources.window_pool(
        'conv_pool', rows=g.rows, channels=oc, plane=g.out, window=(POOL, POOL), fold='max',
        epilogue=[('addf', 'conv_bias'), ('tanh', ('zero', 'one', 'two', 'minus_two', 'minus_one')), ('mulf', 'two'),
                  ('addf', 'bias')],
        row_views=('conv_bias', 'bias'),
        constants=[('zero', 0.0), ('one', 1.0), ('two', SCALE), ('minus_two', -2.0), ('minus_one', -1.0)])
    tiles = -(-info['positions'] // pool_block)
    steps = [('loop.unroll_hint', info['fold_site'], [pool_unroll], [])] if pool_unroll else []
    steps.append(('loop.map_output_folds_tiled', info['map_site'], [g.rows, pool_block, tiles], ['static_launch']))
    pool = Stage('pool', text, buffer_contract(views, g.rows), ['y', 'conv_bias', 'bias', 'out', ('scalar', 'rows')],
                 steps)
    allocations = [Allocation('x', g.inputs), Allocation('w', g.weights), Allocation('conv_bias', oc),
                   Allocation('bias', oc), Allocation('y', g.outputs), Allocation('out', info['outputs'])]
    s = PipelineSpec(allocations, [('rows', 0)], [conv, pool])
    s.geometry, s.rows_capacity, s.pool = g, g.rows, info
    s.launches = {'conv': tile, 'pool': [g.rows, pool_block, tiles]}
    s.full = {'rows': g.rows}
    return s
