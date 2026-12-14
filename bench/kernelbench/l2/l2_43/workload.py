"""KernelBench L2 #43: Conv3d(32, 64, 3, padding 1) -> MaxPool3d(2) -> logsumexp(dim=1) -> relu.

One checked mixed `SourcePipeline` of three registered stages over the caller's tensors:

1. `conv` (TF32 budget stage, `a100-tf32-mma/v1`): the bias-free TF32 direct convolution
   (`kernelbench_conv_standard.workload.source(g)`) under `contraction.tf32_window_narrow [216]` (#544: the
   `contraction.tf32_mma` plan of #79 with 32-bit arithmetic indices; `narrow=False` requests the earlier
   `contraction.tf32_mma [216]`), `kernelbench_l2_norm_chain.workload.tf32_stage`. `y`, `[4*64, 32*128*128]`.
2. `pool`: per row `r = b*64 + c` and pooled position (16 x 64 x 64), PyTorch's max over the 2 x 2 x 2 window
   (from -inf, a NaN is kept) of `y + conv_bias[c]` (`sources.window_pool`). `pooled`.
3. `lse`: per batch and pooled position, the channel logsumexp of the 64 pooled words
   (`reductions.channel_lse`), then torch.relu. `out`, `[4, 65536]`.

The pinned eager convolution is TF32 (cuDNN). The bound against the exact Model is `l2l43_chain_error`
(kernelbench_l2_lse_conv/ChainPolicy.v).
"""
from __future__ import annotations
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[4]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from bench.kernelbench.l1.conv.conv_standard.workload import Conv
from bench.kernelbench.l2.common.pipeline import Allocation, Stage, buffer_contract
from bench.kernelbench.l2.common import reductions, sources
from bench.kernelbench.l2.l2_norm_chain.workload import MixedSpec, tf32_stage, TF32_GRID

PROBLEM = 43
FILE = '43_Conv3d_Max_LogSumExp_ReLU.py'
BATCH, IC, OC = 4, 32, 64
SPATIAL, KERNEL, PADDING = (32, 128, 128), (3, 3, 3), (1, 1, 1)


def geometry(batch=BATCH, spatial=SPATIAL, ic=IC, oc=OC):
    return Conv(batch * oc, oc, ic, spatial, KERNEL, None, PADDING)


def spec(batch=BATCH, spatial=SPATIAL, ic=IC, oc=OC, grid=TF32_GRID, pool_block=256, pool_unroll=8, lse_block=256,
         lse_unroll=0, narrow=True, fused=True, fused_block=128, fused_unroll=64, premised=False):
    g = geometry(batch, spatial, ic, oc)
    conv = tf32_stage(g, grid=grid, narrow=narrow)
    if premised:
        if not narrow:
            raise ValueError('the premised #43 schedule requires the narrow window request')
        from bench.kernelbench.l1.conv.conv_standard.workload import premised_contract
        conv.contract = premised_contract(g)
    if fused:
        s = fused_spec(g, conv, fused_block, min(fused_unroll, oc))
        s.premised = premised
        return s
    text, views, info = sources.window_pool('conv_max_pool', rows=g.rows, channels=oc, plane=g.out, window=(2, 2, 2),
                                            fold='max', prologue=[('addf', 'conv_bias')], row_views=('conv_bias',))
    tiles = -(-info['positions'] // pool_block)
    steps = [('loop.unroll_hint', info['fold_site'], [pool_unroll], [])] if pool_unroll else []
    steps.append(('loop.map_output_folds_tiled', info['map_site'], [g.rows, pool_block, tiles], ['static_launch']))
    pool = Stage('pool', text, buffer_contract(views, g.rows), ['y', 'conv_bias', 'pooled', ('scalar', 'rows')], steps)
    positions = info['positions']
    text, views, lse_info = reductions.channel_lse('channel_lse_relu', rows=g.batches, channels=oc, plane=positions,
                                                   epilogue=[('relu', 'zero')], constants=[('zero', 0.0)])
    lsteps = []
    if lse_unroll:
        lsteps += [('loop.unroll_hint', lse_info['max_site'], [lse_unroll], []),
                   ('loop.unroll_hint', lse_info['sum_site'], [lse_unroll], [])]
    ltiles = -(-positions // lse_block)
    lsteps.append(('loop.map_output_folds_tiled', lse_info['map_site'], [g.batches, lse_block, ltiles], ['static_launch']))
    lse = Stage('lse', text, buffer_contract(views, g.batches), ['pooled', 'out', ('scalar', 'batches')], lsteps)
    allocations = [Allocation('x', g.inputs), Allocation('w', g.weights), Allocation('conv_bias', oc),
                   Allocation('y', g.outputs), Allocation('pooled', info['outputs']), Allocation('out', lse_info['outputs'])]
    s = MixedSpec(allocations, [('rows', 0), ('batches', 0)], [conv, pool, lse])
    s.geometry, s.rows_capacity = g, g.rows
    s.info = {'pool': info, 'lse': lse_info, 'positions': positions}
    s.full = {'rows': g.rows, 'batches': g.batches}
    s.premised = premised
    return s


def fused_spec(g, conv, block, unroll):
    """The pool folded into the logsumexp (#544, `kernelbench_l2_lse_conv.stages.pool_lse`): conv, then one exact
    stage `poolse` that reads `y` once per position and channel window."""
    from bench.kernelbench.l2.l2_lse_conv.stages import pool_lse
    text, views, info = pool_lse('conv_max_pool_lse_relu', rows=g.batches, channels=g.oc, plane=g.out,
                                 epilogue=[('relu', 'zero')], constants=[('zero', 0.0)])
    steps = []
    if unroll:
        steps += [('loop.unroll_hint', info['max_site'], [unroll], []),
                  ('loop.unroll_hint', info['sum_site'], [unroll], [])]
    tiles = -(-info['positions'] // block)
    steps.append(('loop.map_output_folds_tiled', info['map_site'], [g.batches, block, tiles], ['static_launch']))
    poolse = Stage('poolse', text, buffer_contract(views, g.batches), ['y', 'conv_bias', 'out', ('scalar', 'batches')],
                   steps)
    allocations = [Allocation('x', g.inputs), Allocation('w', g.weights), Allocation('conv_bias', g.oc),
                   Allocation('y', g.outputs), Allocation('out', info['outputs'])]
    s = MixedSpec(allocations, [('rows', 0), ('batches', 0)], [conv, poolse])
    s.geometry, s.rows_capacity = g, g.rows
    s.info = {'poolse': info, 'positions': info['positions']}
    s.full = {'rows': g.rows, 'batches': g.batches}
    return s
