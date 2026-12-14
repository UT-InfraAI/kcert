"""L2 #10 on h100@v0 with its stride-one transposed convolution on the im2col TF32 wgmma conv (GH200 beam, batch 2).

#10's ConvTranspose2d(64 -> 64, k 3, stride 1, padding 1) is the direct convolution `g.equivalent_conv()` (padding 1)
over the flipped, channel-swapped weight, which the registered pipeline already writes (`prelayout`, the rounded
pre-layout of #454) and then reads with the NCHW mma.sync stage. Here the direct convolution runs on the wgmma conv
prefix (kernelbench_l2_common/wgmma_conv.py) instead; every later stage is workload.spec's, unchanged:

  0  prelayout  exact: w -> prelaid, tf32-rna/v1 of the flipped OIHW weight of the direct conv (unchanged);
  1  transpose  exact: the rounded NHWC transpose of x into `nhwc` (wgmma_conv.prefix);
  2  weight     exact: the rounded KRSC words of `prelaid` into `krsc` (wgmma_conv.prefix's weight stage, reading
                `prelaid` instead of the model weight);
  3  conv       budget: contraction.tf32_wgmma [grid] ["conv"] (["conv-premised"] / ["conv-pingpong"] with the flags)
                over nhwc and krsc into `y`, NCHW rows of OUT_PLANE words as the mma.sync stage writes them
                (tf32-wgmma-conv-output-budget/v1);
  4-6 pool, partial, output   exact: unchanged (the #977 output launch option included).

The guard-free kernel's input-range precondition is proved from the caller premises on x and w (#1092): the prefix
walk of numerics/output/WgmmaPhasePremiseRange.v takes the pre-layout (a rounded phase gather of the premised weight)
as an in-range view, the input transpose of the premised x, and the weight stage as a rounded transpose of that
in-range view (tf32-rna/v1 fixes TF32 words), so the conv reads only in-range words. The description reports
`prefix_check` (wpr_prefix_checkedb) and the runner records the caller premises with `proved=True`
(wgmma_conv.check_model_words, host side, before the run). Without the flags the guarded kernel checks its own operands.

The package certificate (l210_*) is stated at the mma.sync envelope; a wgmma run evaluates no certificate
(wgmma_conv.certificate_note) and the eager comparison decides (h100@v0 proved bound 72 over the tolerance).
"""
from __future__ import annotations

from bench.kernelbench.l2.l2_10 import workload as W10
from bench.kernelbench.l2.common import wgmma_conv as WC
from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec, Stage

GRID = 132


def spec(batch=128, side=256, ic=64, oc=64, *, grid=GRID, pool_block=256, reduce_block=128, output_launch=None):
    base = W10.spec(batch, side, ic, oc, pool_block=pool_block, reduce_block=reduce_block, output_launch=output_launch)
    names = [s.name for s in base.stages]
    if names != ['prelayout', 'conv', 'pool', 'partial', 'output']:
        raise AssertionError(f'unexpected #10 stages {names}')
    g, direct = base.geometry, base.direct
    transpose, weight, conv = WC.prefix(direct, grid)
    if weight.bindings[0] != 'w':
        raise AssertionError('the prefix weight stage reads the model weight first')
    weight = Stage(weight.name, weight.source, weight.contract, ['prelaid'] + list(weight.bindings[1:]), weight.steps)
    conv = Stage(conv.name, conv.source, conv.contract, conv.bindings, conv.steps, marker=conv.marker,
                 policy=conv.policy, producers=[{'stage': 1}, {'stage': 2}, None, None])
    stages = [base.stages[0], transpose, weight, conv] + base.stages[2:]
    allocations = list(base.allocations)
    allocations.insert(4, Allocation('nhwc', g.inputs))
    allocations.insert(5, Allocation('krsc', g.weights))
    s = PipelineSpec(allocations, [('rows', 0), ('pixels', 0)], stages)
    s.geometry, s.direct, s.rows_capacity = g, direct, g.rows
    s.wgmma, s.grid = grid, grid
    s.full = active(s, g.rows)
    s.consistent = lambda v: v == active(s, v['rows'])
    return s


def active(s, rows):
    """The conv rows (batch * OC) and the transpose's pixel rows of the images they touch."""
    g = s.geometry
    images = -(-rows // g.oc)
    return dict(rows=rows, pixels=images * g.spatial[0] * g.spatial[1])


def activities(s):
    g = s.geometry
    return [active(s, rows) for rows in (g.rows, min(g.rows, g.oc + 1), 0)]
