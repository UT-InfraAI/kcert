"""L2 #19 and #11 on h100@v0 with their stride-one transposed convolution on the im2col TF32 wgmma conv (GH200 beam).

#19's ConvTranspose2d(64 -> 64, k 3, stride 1, padding 0) is the direct convolution `g.equivalent_conv()` (padding 2,
256 -> 258) over the flipped, channel-swapped weight, which the registered `prelayout` mapping already writes (the
rounded pre-layout, into `packed_w`) and then reads with the NCHW mma.sync stage. Here the direct convolution runs on
the wgmma conv prefix (kernelbench_l2_common/wgmma_conv.py) instead, as L2 #10 does (kernelbench_l2_10/wgmma.py);
every later stage is workload.spec(19)'s, unchanged (the fused GELU/GroupNorm stages read `y` and `conv_bias`).

L2 #11 (ConvTranspose2d(64 -> 128, k 5, stride 1, padding 1) on [512, 64, 32, 32], then training BatchNorm, tanh,
MaxPool2d(2), GroupNorm(8)) takes the same route, `spec(problem=11)`: its direct convolution has IC 64, OC 128, 5x5,
padding 3, 32 -> 34 (an im2col shape), and the registered `rowrun` mapping is replaced by the `prelayout` mapping
(workload.spec(11, mapping='prelayout')), whose weight stage feeds the prefix exactly as #19's does. The BatchNorm
(`bn_moments`, `bn_combine`, `bn_stats`), `pool`, and GroupNorm stages are workload.spec(11)'s, unchanged: they
read `y` (NCHW rows of OUT_PLANE words), `conv_bias` and the training state (`rm`, `rv`, `new_rm`, `new_rv`). The
stages of #19:

  0  prelayout  exact: w -> packed_w, tf32-rna/v1 of the flipped OIHW weight of the direct conv (workload.spec's
                weight stage, renamed `prelayout` so that the composed proof recognizes the prefix);
  1  transpose  exact: the rounded NHWC transpose of x into `nhwc` (wgmma_conv.prefix);
  2  weight     exact: the rounded KRSC words of `packed_w` into `krsc` (wgmma_conv.prefix's weight stage, reading
                `packed_w` instead of the model weight);
  3  conv       budget: contraction.tf32_wgmma [grid] ["conv"] (["conv-premised"] / ["conv-pingpong"] with the flags)
                over nhwc and krsc into `y`, NCHW rows of OUT_PLANE words as the mma.sync stage writes them
                (tf32-wgmma-conv-output-budget/v1);
  4-9 gn_shift, gn_moments, gn_combine, gn_stats, out   exact: unchanged (#11: 4-12 bn_moments, bn_combine,
                bn_stats, pool, gn_moments, gn_combine, gn_stats, out).

The guard-free kernel's input-range precondition is proved from the caller premises on x and w by the prefix walk of
numerics/output/WgmmaPhasePremiseRange.v (#1092), which recognizes the prelayout, transpose, weight prefix by stage
names and sources (wgmma_conv.proved_prefix). Without the flags the guarded kernel checks its own operands.

The package certificate (l219_gelu_group_norm, l211_batch_pool_group_norm) is stated at the mma.sync envelope; a wgmma run evaluates none
(wgmma_conv.certificate_note) and the pinned eager comparison decides.
"""
from __future__ import annotations

from bench.kernelbench.l2.l2_11_19 import workload as W19
from bench.kernelbench.l2.common import wgmma_conv as WC
from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec, Stage

GRID = 132
PROBLEM = 19
PROBLEMS = (11, 19)
LATER = {19: (['gn_shift', 'gn_moments', 'gn_combine', 'gn_stats', 'out'],
              ['gelu', 'gn_moments', 'gn_combine', 'gn_stats', 'out']),
         11: (['bn_moments', 'bn_combine', 'bn_stats', 'pool', 'gn_moments', 'gn_combine', 'gn_stats', 'out'],)}


def spec(batch=None, ic=None, oc=None, spatial=None, kernel=None, padding=None, *, grid=GRID, norm_groups=8,
         moment_block=128, moment_unroll=7, out_block=256, vector=4, fused=None, problem=PROBLEM):
    if problem not in PROBLEMS:
        raise ValueError(f'the wgmma route serves problems {PROBLEMS}')
    base = W19.spec(problem, batch, ic, oc, spatial, kernel, padding, mapping='prelayout', grid=grid,
                    norm_groups=norm_groups, moment_block=moment_block, moment_unroll=moment_unroll,
                    out_block=out_block, vector=vector, word_fixture=False, fused=fused)
    names = [s.name for s in base.stages]
    if names[:2] != ['weight', 'conv'] or names[2:] not in LATER[problem]:
        raise AssertionError(f'unexpected #{problem} stages {names}')
    g, direct = base.geometry, base.direct
    transpose, weight, conv = WC.prefix(direct, grid)
    if weight.bindings[0] != 'w':
        raise AssertionError('the prefix weight stage reads the model weight first')
    first = base.stages[0]
    if first.bindings != ['w', 'packed_w']:
        raise AssertionError('the pre-layout stage binds w, packed_w')
    prelayout = Stage('prelayout', first.source, first.contract, first.bindings, first.steps, marker=first.marker,
                      policy=first.policy, producers=first.producers)
    weight = Stage(weight.name, weight.source, weight.contract, ['packed_w'] + list(weight.bindings[1:]),
                   weight.steps)
    conv = Stage(conv.name, conv.source, conv.contract, conv.bindings, conv.steps, marker=conv.marker,
                 policy=conv.policy, producers=[{'stage': 1}, {'stage': 2}, None, None])
    stages = [prelayout, transpose, weight, conv] + base.stages[2:]
    allocations = list(base.allocations)
    at = base.index['packed_w'] + 1
    allocations.insert(at, Allocation('nhwc', g.inputs))
    allocations.insert(at + 1, Allocation('krsc', g.weights))
    s = PipelineSpec(allocations, base.scalars + [('pixels', 0)], stages)
    for name, value in vars(base).items():
        if name not in vars(s):
            setattr(s, name, value)
    s.mapping, s.wgmma, s.grid, s.base_consistent = 'wgmma', grid, grid, base.consistent
    s.full = dict(base.full, pixels=active(s, g.rows)['pixels'])
    s.consistent = lambda v: v['pixels'] == pixels(s, v['rows']) and base.consistent(
        {k: x for k, x in v.items() if k != 'pixels'})
    return s


def pixels(s, rows):
    """The transpose's pixel rows of the images the conv rows (batch * OC) touch."""
    g = s.geometry
    return -(-rows // g.oc) * g.spatial[0] * g.spatial[1]


def active(s, rows):
    return dict(rows=rows, pixels=pixels(s, rows))


def activities(s):
    """#19's activities with the transpose's pixel rows (consistent with the rows the conv stage runs)."""
    return [dict(v, pixels=pixels(s, v['rows'])) for v in W19.activities(s)]


def active_words(s, name, values):
    g = s.geometry
    if name == 'nhwc':
        return values['pixels'] * g.ic
    if name == 'krsc':
        return g.weights
    return W19.active_words(s, name, values)
