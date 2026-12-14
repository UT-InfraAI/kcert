"""L2 #4 (Conv2d, Mish, Mish) with the activation fused into the row-run TF32 convolution
(contraction.tf32_row_conv_epilogue), as a shared-framework spec.

workload.py runs four stages: the NHWC transpose, the KRSC gather, the bias-free row-run TF32 convolution into the
CONV workspace `y`, then the activation pass (`v = y + conv_bias[c]`, mish, mish) into `out`. Here the last two are
one stage: the convolution source with the activation pass's instructions, in the same order and with the same
declared software words, between its fold and its single store (kernelbench_l2_conv_epilogue.fused.activation_source):

    sum = for t < TERMS iter_args(acc = +0.0) { ... }      (the bias-free NHWC convolution of nhwc.flattened)
    v = sum + conv_bias[channel]
    m1 = v * tanh(log1p(exp(v)))                           (exp: fp32-exp-approx/v1, log1p: fp32-log1p-approx/v1,
    m2 = m1 * tanh(log1p(exp(m1)))                          tanh the stable form of #485 with the same exp)
    out[out_base + position] = m2

Relation: `tf32-row-conv-epilogue-output-budget/v1` (Tf32PipelineStage.tre_mixed_stage_sound), unchanged in shape: the
declared software words are deterministic FP32 graphs the IR evaluates exactly, so the stage writes the epilogue word
`ep_word` of words within tg_output_budget of the TF32 source chain, and that word is the unfused activation stage's
word of the same conv word. ChainPolicy.v's `l2ac4_original` (via `l2a29_original`, the mish Lipschitz constant 8/5
and each word's declared contract, `declared_software_scalar_contract`) therefore bounds the fused output too; the
per-operation contracts of the epilogue's words are `ScalarEpilogueSoftware.ep_run_software_contract`. No premise
beyond the plain row-run stage's.

The native kernel is the row-run kernel of the plain stage whose stores print the epilogue, each software word as the
same expansion the activation stage prints (emit/Tf32RowConvEpiloguePrinter.v, tre_software_text_normalized), so the
CONV workspace and the activation pass disappear.

Shared caller: allocations x, w, conv_bias, nhwc, krsc, out; scalars rows and pixels.
"""
from __future__ import annotations

from bench.kernelbench.l2.l2_activation_conv import workload as W
from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec, Stage
from bench.kernelbench.l2.l2_conv_epilogue import fused as F

CHAIN = (('mish',), ('mish',))
# words='hardware': the rational mish with the declared hardware words fp32-exp-hw/v1 and fp32-div-hw/v1 (#47's
# form; HardwarePolicy.l2ac4hw_chain under the hypothesis fp32_hardware_documented)
CHAINS = {'software': CHAIN, 'hardware': (('mish_hw',), ('mish_hw',)), 'tanh': (('mish_tanh',), ('mish_tanh',))}
GRID = 455
PROBLEM = 4


def fused_stage(g, grid=GRID, words='software'):
    return Stage('conv', F.activation_source(g, CHAINS[words]), F.fused_contract(g, views=[g.oc]),
                 ['nhwc', 'krsc', 'conv_bias', 'out', ('scalar', 'rows')],
                 [(F.PASS, [], [grid], [])], marker=F.MARKER, policy=F.conv.POLICY,
                 producers=[{'stage': 0}, {'stage': 1}, 'caller', None, None])


def spec(problem=PROBLEM, batch=None, grid=GRID, geometry=None, words='software'):
    """`geometry` (a bias-free 2D Conv of the row-run class) replaces the problem's for small checks; `words` chooses
    the software chain, the rational hardware exp/div chain, or the source with Hopper tanh in each Mish."""
    if problem != PROBLEM:
        raise ValueError(problem)
    g = geometry or W.geometry(problem, batch)
    allocations = [Allocation('x', g.inputs), Allocation('w', g.weights), Allocation('conv_bias', g.oc),
                   Allocation('nhwc', g.inputs), Allocation('krsc', g.weights), Allocation('out', g.outputs)]
    s = PipelineSpec(allocations, [('rows', 0), ('pixels', 0)], F.prefix(g) + [fused_stage(g, grid, words)])
    s.problem, s.geometry, s.rows_capacity, s.grid, s.chain, s.words = problem, g, g.rows, grid, CHAINS[words], words
    s.full = {'rows': g.rows, 'pixels': g.batches * g.plane}
    s.consistent = lambda v: v['pixels'] % g.plane == 0 and v['pixels'] // g.plane >= -(-v['rows'] // g.oc)
    return s


def activities(s):
    """The full caller, one image plus one row, and zero active rows."""
    return F.activities(s)
