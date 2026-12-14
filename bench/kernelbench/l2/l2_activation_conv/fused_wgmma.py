"""L2 #4 (Conv2d, Mish, Mish) on h100@v0 with the activation fused into the im2col TF32 wgmma convolution, as a
shared-framework spec.

Three stages:
- `transpose` and `weight`: the rounded NHWC transpose and the weight stage of the wgmma conv prefix
  (kernelbench_l2_common/wgmma_conv.prefix), unchanged; with the guard-free kernel (KCERT_WGMMA_CONV_PREMISED=1) the
  weight stage is the rounded transpose of the weight (wgmma_conv.weight_transpose_stage), so that the composed theorem
  proves the kernel's input-range precondition from the caller's premises (numerics/output/WgmmaConvPremiseRange.v);
- `conv`: fused.py's source (kernelbench_l2_conv_epilogue.fused.activation_source: the bias-free NHWC convolution with
  `v = sum + conv_bias[channel]` and the two mish between its fold and its single store, in the declared software or
  hardware words) requested as contraction.tf32_wgmma [grid] ["conv"] (or ["conv-premised"]), with the plain v1
  contract plus the conv bias view.

This is the #1/#31 route of kernelbench_l2_conv_epilogue/fused_wgmma.py with #4's activation chain: the conv source
has an epilogue recipe, so the plain wgmma conv selector refuses it and the fused selector
(emit/WgmmaConvEpiloguePrinter.v) prints the im2col kernel with the epilogue at its accumulator store. Its relation is
`tf32-wgmma-conv-epilogue-output-budget/v1` (Tf32PipelineStage.wce_mixed_stage_sound): the epilogue, with the IR's
strict FP32 semantics, of words each within tg_output_budget_at wgmma_tf32_documented_parameters of the TF32 source
chain. The CONV workspace `y` and the activation pass disappear.

Shared caller: allocations x, w, conv_bias, nhwc, krsc, out; scalars rows and pixels.
"""
from __future__ import annotations

from bench.kernelbench.l1.conv.conv_standard import nhwc, workload as conv
from bench.kernelbench.l2.l2_activation_conv import fused as A, workload as P
from bench.kernelbench.l2.common import wgmma_conv as W
from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec, Stage
from bench.kernelbench.l2.l2_conv_epilogue import fused as F, fused_wgmma as FW

PASS = W.PASS                  # contraction.tf32_wgmma
RELATION = FW.RELATION         # tf32-wgmma-conv-epilogue-output-budget/v1
MARKER = W.MARKER
GRID = FW.GRID                 # one 288-thread block per SM of the 132-SM GH200
PROBLEM = A.PROBLEM


def fused_contract(g):
    """The plain v1 conv contract (no value premise) with the conv bias view: input 0, weight 1, conv_bias 2,
    output 3, rows 4."""
    flat = nhwc.flattened(g)

    def readable(argument, elements):
        return {'argument': argument, 'alignment': 4, 'readable': True, 'writable': False,
                'initialized': [{'start': ['view_offset', argument], 'length': ['constant', elements * 4]}]}
    return {'schema': 'kcert.source-contract/v1',
            'scalars': [{'argument': 4, 'lower': 0, 'upper': flat.rows}],
            'buffers': [readable(0, flat.inputs), readable(1, flat.weights), readable(2, g.oc),
                        {'argument': 3, 'alignment': 4, 'readable': False, 'writable': True, 'initialized': []}],
            'separations': [[0, 3], [1, 3], [2, 3]]}


def fused_stage(g, grid=GRID, words='hardware'):
    return Stage('conv', F.activation_source(g, A.CHAINS[words]), fused_contract(g),
                 ['nhwc', 'krsc', 'conv_bias', 'out', ('scalar', 'rows')],
                 [(PASS, [], [grid], FW.fused_strings())], marker=MARKER, policy=conv.POLICY,
                 producers=[{'stage': 0}, {'stage': 1}, 'caller', None, None])


def spec(problem=PROBLEM, batch=None, grid=GRID, geometry=None, words='hardware'):
    """`geometry` (a bias-free 2D Conv of the im2col class) replaces the problem's for small checks; `words` chooses
    the declared software words (exp-approx, log1p-approx) or the declared hardware words (exp-hw, div-hw)."""
    if problem != PROBLEM:
        raise ValueError(problem)
    g = geometry or P.geometry(problem, batch)
    if not W.im2col_shape(g):
        raise ValueError('the fused wgmma route serves the im2col conv class')
    allocations = [Allocation('x', g.inputs), Allocation('w', g.weights), Allocation('conv_bias', g.oc),
                   Allocation('nhwc', g.inputs), Allocation('krsc', g.weights), Allocation('out', g.outputs)]
    prefix = W.prefix(g, grid, weight_transpose=W.premised_requested())[:2]
    s = PipelineSpec(allocations, [('rows', 0), ('pixels', 0)], prefix + [fused_stage(g, grid, words)])
    s.problem, s.geometry, s.rows_capacity, s.grid = problem, g, g.rows, grid
    s.chain, s.words, s.wgmma = A.CHAINS[words], words, grid
    s.full = {'rows': g.rows, 'pixels': g.batches * g.plane}
    s.consistent = lambda v: v['pixels'] % g.plane == 0 and v['pixels'] // g.plane >= -(-v['rows'] // g.oc)
    return s


def activities(s):
    """The full caller, one image plus one row, and zero active rows."""
    return F.activities(s)
