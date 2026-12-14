"""KernelBench L2 #79 and #15 (#486): a TF32 convolution stage followed by a normalization, as one checked mixed
`SourcePipeline` of registered passes.

#79 `Conv3d(3, 16, 3)` on `[128, 3, 16, 32, 32]` -> `* multiplier` -> `InstanceNorm3d(16)` -> `clamp(-1, 1)` ->
`* multiplier` -> `max(dim=1)`:

1. `conv` (a100-tf32-mma/v1, v2 value premises): the bias-free TF32 direct convolution
   (`kernelbench_conv_standard.workload.source(g)`), `contraction.tf32_mma [216]`. `y`, `[128*16, 14*30*30]`.
2. `shift`: per instance `g = (b, c)`, `k[g] = (y[g, 0] + conv_bias[c]) * multiplier[c]`.
3. `moments`: per instance, owners `(h, w)` (900) fold, over the 14 depths from +0, `d = (y + conv_bias[c]) *
   multiplier[c] - k` and `d*d`.
4. `combine`: per instance, owners `w` (30) fold the 30 `h` partials.
5. `stats`: per instance, the fold over the 30 `w`; `m1 = u1/12600`, `var = max(u2/12600 - m1^2, +0)`,
   `mean = k + m1`, `denom = sqrt(var + eps)` (`norms.stats`). Path additions L = 14 + 30 + 30.
6. `out`: per batch and position (12600), the max over the 16 channels (from -inf, NaN kept) of
   `clamp(((y + conv_bias[c]) * multiplier[c] - mean) / denom, -1, 1) * multiplier[c]`.

#15 is in `phase.py`.
"""
from __future__ import annotations
from pathlib import Path
import copy
import sys

ROOT = Path(__file__).resolve().parents[4]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from bench.kernelbench.l1.conv.conv_standard import workload as standard
from bench.kernelbench.l1.conv.conv_standard.workload import Conv
from bench.kernelbench.l2.common.pipeline import (Allocation, Stage, PipelineSpec, buffer_contract, DEVICE,
                                                           EXECUTABLE)
from bench.kernelbench.l2.common import norms
from bench.kernelbench.l2.l2_norm_chain import stages

TF32_POLICY = standard.POLICY
TF32_PASS = standard.PASS
TF32_GRID = 216
EPS = 1e-5


class MixedSpec(PipelineSpec):
    """A PipelineSpec whose stages may be TF32 budget stages: `stage.policy` (default 'exact'), `stage.witness`
    (the stage's own witness, default the shared caller's) and `stage.producers` (the producer declaration of a
    budget stage's arguments)."""

    def compilers(*args, **kwargs):
        raise RuntimeError('compilers is retired; use kcert.Session')

    def pipeline(*args, **kwargs):
        raise RuntimeError('pipeline is retired; use kcert.Session')


NARROW_PASS = 'contraction.tf32_window_narrow'   # #544: the 32-bit index kernel of the same plan


def tf32_stage(g, *, x='x', w='w', y='y', rows='rows', weight_producer='caller', grid=TF32_GRID, name='conv',
               narrow=False, split_slots=0):
    """The bias-free TF32 direct convolution of `g` as a budget stage (#443).

    The default v1 contract keeps the operand guard and exact fallback. Callers
    choosing a premised plan supply and validate an explicit v2 contract.
    """
    if g.bias:
        raise ValueError('mixed pipelines admit only bias-free TF32 convolution stages')
    if split_slots not in (0, 128, 256) or (split_slots and narrow):
        raise ValueError('split convolution requires 128 or 256 slots and its own request')
    pass_name = 'contraction.split_tf32_conv' if split_slots else NARROW_PASS if narrow else TF32_PASS
    stage = Stage(name, standard.source(g), standard.premised_contract(g, split=True) if split_slots else standard.contract(g), [x, w, y, ('scalar', rows)],
                  [(pass_name, [], [grid, split_slots] if split_slots else [grid], [])],
                  marker=b'%ktg_rows32' if narrow else b'nvvm.mma.sync')
    stage.policy = TF32_POLICY
    stage.producers = ['caller', weight_producer, None, None]
    return stage


# ---------------------------------------------------------------------------------------------------------- #79
P79 = dict(number=79, file='79_Conv3d_Multiply_InstanceNorm_Clamp_Multiply_Max.py', batch=128, ic=3, oc=16,
           spatial=(16, 32, 32), kernel=(3, 3, 3), clamp=(-1.0, 1.0))


def geometry79(batch=P79['batch'], spatial=P79['spatial'], ic=P79['ic'], oc=P79['oc']):
    return Conv(batch * oc, oc, ic, spatial, P79['kernel'])


def spec79(batch=P79['batch'], spatial=P79['spatial'], ic=P79['ic'], oc=P79['oc'], grid=TF32_GRID, moments_block=128,
           moments_unroll=7, combine_block=32, stats_block=32, out_block=256, out_unroll=16):
    g = geometry79(batch, spatial, ic, oc)
    D, H, W = g.out
    plane, groups = g.out_plane, g.rows
    prologue = [('addf', 'conv_bias'), ('mulf', 'multiplier')]
    conv = tf32_stage(g, grid=grid)
    text, views, k = stages.first_shift('in_shift', groups=groups, group_stride=plane, inputs=g.outputs, channels=oc,
                                        prologue=prologue)
    shift = Stage('shift', text, buffer_contract(views, groups), ['y', 'conv_bias', 'multiplier', 'k', ('scalar', 'groups')],
                  [('loop.map_output_folds', k['map_site'], [groups, stats_block], [])])
    text, views, m = stages.prologue_moments('in_moments', groups=groups, owners=H * W, group_stride=plane, count=D,
                                             pitch=H * W, inputs=g.outputs, channels=oc, prologue=prologue)
    msteps = [('index.narrow_readonly', m['fold_site'], [32], [])]
    if moments_unroll:
        msteps.append(('loop.unroll_hint', m['fold_site'], [moments_unroll], []))
    msteps.append(('loop.map_output_folds_tiled', m['map_site'], [groups, moments_block, -(-m['owners'] // moments_block)],
                   ['static_launch']))
    moments = Stage('moments', text, buffer_contract(views, groups),
                    ['y', 'conv_bias', 'multiplier', 'k', 's1', 's2', ('scalar', 'groups')], msteps)
    text, views, c = norms.moments_fold('in_combine', groups=groups, digits=[(W, 1)], group_stride=m['owners'],
                                        count=H, pitch=W, inputs=m['outputs'], mode='partial')
    combine = Stage('combine', text, buffer_contract(views, groups), ['s1', 's2', 'c1', 'c2', ('scalar', 'groups')],
                    [('index.narrow_readonly', c['fold_site'], [32], []),
                     ('loop.map_output_folds_tiled', c['map_site'], [groups, combine_block, -(-c['owners'] // combine_block)],
                      ['static_launch'])])
    text, views, st = norms.stats('in_stats', groups=groups, count=W, elements=plane, epsilon=EPS, inputs=g.outputs,
                                  partials=c['outputs'], shift_view=True)
    stats = Stage('stats', text, buffer_contract(views, groups), ['k', 'c1', 'c2', 'mean', 'denom', ('scalar', 'groups')],
                  [('index.narrow_readonly', st['fold_site'], [32], []), ('loop.unroll_hint', st['fold_site'], [10], []),
                   ('loop.map_output_folds', st['map_site'], [groups, stats_block], [])])
    low, high = P79['clamp']
    text, views, o = stages.channel_fold(
        'in_clamp_max', rows=g.batches, channels=oc, plane=plane,
        prologue=[('addf', 'c:conv_bias'), ('mulf', 'c:multiplier'), ('subf', 'g:mean'), ('divf', 'g:denom'),
                  ('clamp', ('low', 'high')), ('mulf', 'c:multiplier')],
        constants=[('low', low), ('high', high)])
    osteps = [('loop.unroll_hint', o['fold_site'], [out_unroll], [])] if out_unroll else []
    osteps.append(('loop.map_output_folds_tiled', o['map_site'], [g.batches, out_block, -(-plane // out_block)],
                   ['static_launch']))
    out = Stage('out', text, buffer_contract(views, g.batches),
                ['y', 'conv_bias', 'multiplier', 'mean', 'denom', 'out', ('scalar', 'orows')], osteps)
    allocations = [Allocation('x', g.inputs), Allocation('w', g.weights), Allocation('conv_bias', oc),
                   Allocation('multiplier', oc), Allocation('y', g.outputs), Allocation('k', groups),
                   Allocation('s1', m['outputs']), Allocation('s2', m['outputs']), Allocation('c1', c['outputs']),
                   Allocation('c2', c['outputs']), Allocation('mean', groups), Allocation('denom', groups),
                   Allocation('out', o['outputs'])]
    s = MixedSpec(allocations, [('rows', 0), ('groups', 0), ('orows', 0)], [conv, shift, moments, combine, stats, out])
    s.geometry, s.rows_capacity = g, g.rows
    s.info = {'moments': m, 'combine': c, 'out': o, 'plane': plane, 'groups': groups, 'path_additions': D + H + W}
    s.full = {'rows': g.rows, 'groups': groups, 'orows': g.batches}
    return s


def spec(problem=79, **kwargs):
    if problem == 79:
        return spec79(**kwargs)
    from bench.kernelbench.l2.l2_norm_chain import phase
    return phase.spec15(**kwargs)
