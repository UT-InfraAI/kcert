"""KernelBench L2 #92: Conv2d(8, 64, 3) -> GroupNorm(16, 64) -> tanh -> hardswish -> + conv output ->
logsumexp(dim=1).

One exact `SourcePipeline` of seven registered stages over the caller's tensors. The first five are #85's
(kernelbench_l2_85/workload.py, the same convolution and GroupNorm): the strict FP32 direct convolution without its
bias (`contraction.ordered_fp32_conv`), the sampled shift `k` of every GroupNorm slice (the mean of its middle
row), the shifted moments, their combine, and the statistics (`mean = k + m1`, `denom = sqrt(var + eps)`).
The last two:

6. `residual`: every element `r = h + z`, with `z = y + conv_bias[c]`, `a = ((z - mean) / denom) * weight[c] +
   bias[c]`, `t` the stable tanh of `a` (#485), `h = (t * min(max(t + 3, 0), 6)) / 6` (PyTorch's hardswish)
   (`kernelbench_l2_lse_conv.stages.flat_map`, `loop.parallelize` and `loop.vectorize [4]`). `r`, `[B*64, 126*126]`.
7. `lse`: per batch and position (126 x 126), the channel logsumexp of the 64 `r` words (`reductions.channel_lse`).
   `out`, `[B, 126*126]`. The default `lse_unroll=64` places `loop.unroll_hint 64` on its max and sum folds (#532):
   the downstream optimizer then unrolls both 64-trip folds and reads each position's 64 words once (the source,
   and so every word, is unchanged).

`spec(split=False)` folds stage 6 into the logsumexp's prologue (recomputed in its max and sum passes): the same
words, slower (each element's tanh and divisions are evaluated twice; with the unroll hint they are evaluated
once, but the 92-register combined stage still takes 1.6 ms).

The pinned eager convolution is FP32 (cuDNN, 8 input channels). The bound against the exact Model is
`l2l92_chain_error` (kernelbench_l2_lse_conv/ChainPolicy.v).
"""
from __future__ import annotations
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[4]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from bench.kernelbench.l1.conv.conv_standard.workload import Conv
from bench.kernelbench.l2.common.pipeline import Allocation, Stage, PipelineSpec, buffer_contract
from bench.kernelbench.l2.common import convs, norms, reductions
from bench.kernelbench.l2.l2_lse_conv import stages

PROBLEM = 92
FILE = '92_Conv2d_GroupNorm_Tanh_HardSwish_ResidualAdd_LogSumExp.py'
BATCH, IC, OC = 128, 8, 64
SPATIAL, KERNEL = (128, 128), (3, 3)
GROUPS, EPS = 16, 1e-5
CONV_TILE = [64, 64, 2, 16, 64, 2, 1]
CONSTANTS = [('zero', 0.0), ('one', 1.0), ('two', 2.0), ('minus_two', -2.0), ('minus_one', -1.0), ('three', 3.0),
             ('six', 6.0)]
PROLOGUE = [('addf', 'c:conv_bias'), ('save', 'z'), ('subf', 'g:mean'), ('divf', 'g:denom'), ('mulf', 'c:weight'),
            ('addf', 'c:bias'), ('tanh', ('zero', 'one', 'two', 'minus_two', 'minus_one')),
            ('hardswish', ('zero', 'three', 'six')), ('addf', 'z')]


def geometry(batch=BATCH, spatial=SPATIAL, ic=IC, oc=OC):
    return Conv(batch * oc, oc, ic, spatial, KERNEL)


def spec(batch=BATCH, spatial=SPATIAL, ic=IC, oc=OC, groups=GROUPS, conv_tile=None, moments_block=128,
         moments_unroll=8, combine_block=128, stats_block=32, lse_block=128, lse_unroll=64, split=True, map_block=256,
         vectorize=True, tf32=False, tf32_grid=216):
    g = geometry(batch, spatial, ic, oc)
    H, W = g.out
    plane, cpg = g.out_plane, oc // groups
    slices = g.batches * groups
    if tf32:
        from bench.kernelbench.l2.l2_norm_chain.workload import tf32_stage
        conv, tile = tf32_stage(g, grid=tf32_grid), [tf32_grid]
    else:
        conv, tile = convs.direct_stage(g, conv_tile or CONV_TILE)
    text, views, k = norms.sample_mean('gn_shift', groups=slices, digits=[(cpg, plane), (W, 1)],
                                       group_stride=cpg * plane, offset=(H // 2) * W, inputs=g.outputs,
                                       bias=(oc, groups, cpg, 0))
    shift = Stage('shift', text, buffer_contract(views, slices), ['y', 'conv_bias', 'k', ('scalar', 'slices')],
                  [('index.narrow_readonly', k['fold_site'], [32], []), ('loop.unroll_hint', k['fold_site'], [8], []),
                   ('loop.map_output_folds', k['map_site'], [slices, stats_block], [])])
    text, views, m = norms.moments_fold('gn_moments', groups=slices, digits=[(cpg, plane), (W, 1)],
                                        group_stride=cpg * plane, count=H, pitch=W, inputs=g.outputs, mode='raw',
                                        bias=(oc, groups, cpg, 0), shift_view=True)
    steps = [('index.narrow_readonly', m['fold_site'], [32], [])]
    if moments_unroll:
        steps.append(('loop.unroll_hint', m['fold_site'], [moments_unroll], []))
    steps.append(('loop.map_output_folds_tiled', m['map_site'], [slices, moments_block, -(-m['owners'] // moments_block)],
                  ['static_launch']))
    moments = Stage('moments', text, buffer_contract(views, slices), ['y', 'conv_bias', 'k', 's1', 's2', ('scalar', 'slices')],
                    steps)
    text, views, c = norms.moments_fold('gn_combine', groups=slices, digits=[(W, 1)], group_stride=m['owners'],
                                        count=cpg, pitch=W, inputs=m['outputs'], mode='partial')
    combine = Stage('combine', text, buffer_contract(views, slices), ['s1', 's2', 'c1', 'c2', ('scalar', 'slices')],
                    [('index.narrow_readonly', c['fold_site'], [32], []),
                     ('loop.map_output_folds_tiled', c['map_site'], [slices, combine_block, -(-c['owners'] // combine_block)],
                      ['static_launch'])])
    elements = cpg * plane
    text, views, st = norms.stats('gn_stats', groups=slices, count=W, elements=elements, epsilon=EPS, inputs=g.outputs,
                                  partials=c['outputs'], shift_view=True)
    stats = Stage('stats', text, buffer_contract(views, slices), ['k', 'c1', 'c2', 'mean', 'denom', ('scalar', 'slices')],
                  [('index.narrow_readonly', st['fold_site'], [32], []), ('loop.unroll_hint', st['fold_site'], [16], []),
                   ('loop.map_output_folds', st['map_site'], [slices, stats_block], [])])
    extra = []
    if split:
        text, views, fm = stages.flat_map('gn_tanh_hardswish_residual', words=g.outputs, plane=plane, channels=oc,
                                          ops=PROLOGUE, constants=CONSTANTS, group_words=elements)
        steps = [('loop.parallelize', [fm['site']], [-(-g.outputs // (map_block * (4 if vectorize else 1))), map_block], [])]
        if vectorize:
            steps.append(('loop.vectorize', [fm['site'] + 7], [4], []))
        extra = [Stage('residual', text, buffer_contract(views, g.outputs),
                       ['y', 'conv_bias', 'weight', 'bias', 'mean', 'denom', 'r', ('scalar', 'count')], steps)]
        text, views, info = reductions.channel_lse('channel_lse', rows=g.batches, channels=oc, plane=plane)
    else:
        text, views, info = reductions.channel_lse('gn_tanh_hardswish_lse', rows=g.batches, channels=oc, plane=plane,
                                                   prologue=PROLOGUE, constants=CONSTANTS, group_div=cpg)
    lsteps = []
    if lse_unroll:
        lsteps += [('loop.unroll_hint', info['max_site'], [lse_unroll], []),
                   ('loop.unroll_hint', info['sum_site'], [lse_unroll], [])]
    tiles = -(-plane // lse_block)
    lsteps.append(('loop.map_output_folds_tiled', info['map_site'], [g.batches, lse_block, tiles], ['static_launch']))
    lse = Stage('lse', text, buffer_contract(views, g.batches),
                (['r', 'out'] if split else ['y', 'conv_bias', 'weight', 'bias', 'mean', 'denom', 'out'])
                + [('scalar', 'batches')], lsteps)
    allocations = [Allocation('x', g.inputs), Allocation('w', g.weights), Allocation('conv_bias', oc),
                   Allocation('weight', oc), Allocation('bias', oc),
                   Allocation('y', g.outputs), Allocation('k', slices), Allocation('s1', m['outputs']),
                   Allocation('s2', m['outputs']), Allocation('c1', c['outputs']), Allocation('c2', c['outputs']),
                   Allocation('mean', slices), Allocation('denom', slices)] + \
        ([Allocation('r', g.outputs)] if split else []) + [Allocation('out', info['outputs'])]
    scalars = [('rows', 0), ('slices', 0)] + ([('count', 0)] if split else []) + [('batches', 0)]
    s = PipelineSpec(allocations, scalars, [conv, shift, moments, combine, stats] + extra + [lse])
    s.geometry, s.rows_capacity = g, g.rows
    s.launches = {'conv': tile, 'lse': [g.batches, lse_block, tiles]}
    s.info = {'moments': m, 'combine': c, 'elements': elements, 'slices': slices, 'cpg': cpg,
              'path_additions': H + cpg + W, 'lse': info}
    s.full = {'rows': g.rows, 'slices': slices, 'batches': g.batches}
    if split:
        s.full['count'] = g.outputs
    s.split = split
    s.tf32 = tf32
    return s


def activities(spec):
    """Full, one complete image through every stage, and zero activity.

    The partial caller also computes one extra convolution row when capacity permits;
    normalization and residual consumers only read the complete first image.
    """
    g = spec.geometry
    partial = {'rows': min(g.rows, g.oc + 1), 'slices': g.oc // spec.info['cpg'], 'batches': 1}
    if spec.split:
        partial['count'] = g.oc * g.out_plane
    return [dict(spec.full), partial, {name: 0 for name in spec.full}]
