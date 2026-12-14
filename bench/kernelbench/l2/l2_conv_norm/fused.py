"""L2 #52 (Conv2d, tanh(softplus(x)) * x, BatchNorm2d) with the activation fused into the row-run TF32 convolution
(contraction.tf32_row_conv_epilogue).

workload.spec(52) runs the transpose, the KRSC gather, the bias-free row-run conv into `y`, the activation pass into
`activated` (`v = y + conv_bias[c]`, PyTorch's thresholded softplus, the stable tanh, `* v`), then the training-mode
BatchNorm: moments, combine, stats (with the running statistics) and the affine output pass. Here the conv and the
activation are one stage that stores `activated` directly (kernelbench_l2_conv_epilogue.fused.activation_source with
('softplus_tanh_product', 20.0), the activation pass's instructions in its order); every later stage is unchanged.

The BatchNorm affine does not fuse into the conv: in training mode it normalizes by the batch statistics of the whole
activated tensor, which exist only after every conv tile has run (class C of the audit). The relation is the row-run
epilogue relation `tf32-row-conv-epilogue-output-budget/v1`, with the declared software words exp and log1p.

`wgmma=GRID` (h100@v0): the prefix is the wgmma one (workload.spec(52, wgmma=GRID): the rounded transpose and the
weight stage of kernelbench_l2_common/wgmma_conv.prefix) and the fused stage is the same source requested as
contraction.tf32_wgmma [GRID] ["conv"] (["conv-premised"] with KCERT_WGMMA_CONV_PREMISED=1) with the plain v1 contract
and the conv bias view (kernelbench_l2_activation_conv/fused_wgmma.fused_contract): the fused selector
(emit/WgmmaConvEpiloguePrinter.v) prints the im2col kernel with the activation at its accumulator store, under
`tf32-wgmma-conv-epilogue-output-budget/v1` (Tf32PipelineStage.wce_mixed_stage_sound).
"""
from __future__ import annotations

from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec, Stage
from bench.kernelbench.l2.l2_conv_epilogue import fused as F
from bench.kernelbench.l2.l2_conv_norm import workload as W

PROBLEM = 52
GRID = 216
CHAIN = (('softplus_tanh_product', W.SOFTPLUS_THRESHOLD),)
# words='hardware': tanh(softplus v) * v as the rational mish with fp32-exp-hw/v1 and fp32-div-hw/v1, v above the
# threshold 20 (l47_mish_local for |v| <= 20, under fp32_hardware_documented)
CHAINS = {'software': CHAIN, 'hardware': (('mish_hw',),)}


def fused_stage(g, grid=GRID, words='software'):
    return Stage('conv', F.activation_source(g, CHAINS[words]), F.fused_contract(g, views=[g.oc]),
                 ['nhwc', 'krsc', 'conv_bias', 'activated', ('scalar', 'rows')],
                 [(F.PASS, [], [grid], [])], marker=F.MARKER, policy=F.conv.POLICY,
                 producers=[{'stage': 0}, {'stage': 1}, 'caller', None, None])


def wgmma_fused_stage(g, grid, words='software'):
    """The fused stage on the im2col wgmma conv (h100@v0): the same source, the plain v1 contract with the bias view."""
    from bench.kernelbench.l2.l2_activation_conv import fused_wgmma as AW
    from bench.kernelbench.l2.l2_conv_epilogue import fused_wgmma as FW
    return Stage('conv', F.activation_source(g, CHAINS[words]), AW.fused_contract(g),
                 ['nhwc', 'krsc', 'conv_bias', 'activated', ('scalar', 'rows')],
                 [(AW.PASS, [], [grid], FW.fused_strings())], marker=AW.MARKER, policy=F.conv.POLICY,
                 producers=[{'stage': 0}, {'stage': 1}, 'caller', None, None])


def spec(problem=PROBLEM, batch=None, grid=GRID, words='software', wgmma=0, **kwargs):
    """workload.spec(52) with its conv and activation stages replaced by the fused stage and the CONV workspace `y`
    dropped; the remaining keyword arguments are workload.spec's. `wgmma` (h100@v0): the wgmma prefix and the fused
    im2col wgmma conv at that persistent grid."""
    if problem != PROBLEM:
        raise ValueError(problem)
    if wgmma:
        kwargs['wgmma'] = wgmma
    s = W.spec(problem, batch, grid=grid, **kwargs)
    names = [stage.name for stage in s.stages]
    if names[2:4] != ['conv', 'activation']:
        raise AssertionError(f'unexpected #52 stages {names}')
    g = s.geometry
    middle = wgmma_fused_stage(g, wgmma, words) if wgmma else fused_stage(g, grid, words)
    stages = s.stages[:2] + [middle] + s.stages[4:]
    allocations = [a for a in s.allocations if a.name != 'y']
    # the activation pass's count scalar goes with the pass: the fused stage writes rows * OUT_PLANE words
    scalars = [entry for entry in s.scalars if entry[0] != 'activated_count']
    fused = PipelineSpec(allocations, scalars, stages)
    for name in ('geometry', 'flat_geometry', 'problem', 'wgmma', 'rows_capacity', 'group_scalar', 'owners',
                 'path_additions'):
        setattr(fused, name, getattr(s, name))
    fused.full = {k: v for k, v in s.full.items() if k != 'activated_count'}
    plain = s.consistent
    fused.consistent = lambda values: plain(dict(values, activated_count=values['rows'] * g.out_plane))
    fused.grid, fused.chain, fused.words = grid, CHAINS[words], words
    return fused


def activities(s):
    return [{k: v for k, v in values.items() if k != 'activated_count'} for values in W.activities(s)]
