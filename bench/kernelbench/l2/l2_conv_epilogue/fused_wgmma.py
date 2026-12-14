"""L2 #1 and #31 on h100@v0 with the epilogue fused into the im2col TF32 wgmma convolution, as a shared-framework spec.

Three stages:
- `transpose` and `weight`: the rounded NHWC transpose and the rounded KRSC gather of the wgmma conv prefix
  (kernelbench_l2_common/wgmma_conv.prefix), unchanged; with the guard-free kernel the weight stage is the rounded
  transpose of the weight (wgmma_conv.weight_transpose_stage), so that the composed theorem proves the kernel's
  input-range precondition from the caller's premises (numerics/output/WgmmaConvPremiseRange.v);
- `conv`: fused.py's source (the bias-free NHWC convolution with the problem's epilogue between its fold and its
  single store, reading the caller's b0 and b1) requested as contraction.tf32_wgmma [grid] ["conv"], with the plain
  v1 contract plus the two parameter views (the wgmma kernel checks its own guard; no value premise).

On h100@v0 the conv source has an epilogue recipe, so the plain wgmma conv selector refuses it and the fused selector
(emit/WgmmaConvEpiloguePrinter.v) prints the im2col kernel with the epilogue at its accumulator store, the voted
registers and the fallback's recomputed words alike. Its relation is `tf32-wgmma-conv-epilogue-output-budget/v1`
(Tf32PipelineStage.wce_mixed_stage_sound): the epilogue, with the IR's strict FP32 semantics, of logged words each
within tg_output_budget_at wgmma_tf32_documented_parameters of the TF32 source chain. That is the composition of the
unfused wgmma pipeline's relations (wgmma.py), so the CONV workspace `y` and the epilogue pass disappear.

Shared caller: allocations x, w, b0, b1, nhwc, krsc, out; scalars rows and pixels.
"""
from __future__ import annotations

from bench.kernelbench.l1.conv.conv_standard import nhwc, workload as conv
from bench.kernelbench.l2.common import wgmma_conv as W
from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec, Stage
from bench.kernelbench.l2.l2_conv_epilogue import fused as F, workload as P

PASS = W.PASS                  # contraction.tf32_wgmma
STRINGS = ['conv']
RELATION = 'tf32-wgmma-conv-epilogue-output-budget/v1'
MARKER = b'nvvm.wgmma.mma_async'
IM2COL_MARKER = b'tma_load_mode<im2col>'
HOOK_MARKER = b'ech_oc = arith.constant'
GRID = 132                     # one 288-thread block per SM of the 132-SM GH200 (the im2col form is one block per SM)


def fused_contract(g):
    """The plain v1 conv contract (no value premise) with the two parameter views: input 0, weight 1, b0 2, b1 3,
    output 4, rows 5."""
    flat = nhwc.flattened(g)

    def readable(argument, elements):
        return {'argument': argument, 'alignment': 4, 'readable': True, 'writable': False,
                'initialized': [{'start': ['view_offset', argument], 'length': ['constant', elements * 4]}]}
    return {'schema': 'kcert.source-contract/v1',
            'scalars': [{'argument': 5, 'lower': 0, 'upper': flat.rows}],
            'buffers': [readable(0, flat.inputs), readable(1, flat.weights), readable(2, g.oc), readable(3, g.oc),
                        {'argument': 4, 'alignment': 4, 'readable': False, 'writable': True, 'initialized': []}],
            'separations': [[0, 4], [1, 4], [2, 4], [3, 4]]}


def fused_strings():
    """["conv-premised"] (the guard-free fused im2col kernel, wgmma_conv.PREMISED_ENV) or ["conv"]."""
    return [W.premised_variant()] if W.premised_requested() else list(STRINGS)


def fused_stage(g, ops, grid=GRID):
    return Stage('conv', F.fused_source(g, ops), fused_contract(g), ['nhwc', 'krsc', 'b0', 'b1', 'out', ('scalar', 'rows')],
                 [(PASS, [], [grid], fused_strings())], marker=MARKER, policy=conv.POLICY,
                 producers=[{'stage': 0}, {'stage': 1}, 'caller', 'caller', None, None])


def spec(problem=1, batch=None, grid=GRID, geometry=None):
    """`geometry` (a bias-free 2D Conv of the im2col class) replaces the problem's for small checks."""
    if problem not in P.VARIANTS:
        raise ValueError(problem)
    g = geometry or P.geometry(batch or P.BATCH)
    ops = P.VARIANTS[problem]['ops']
    allocations = [Allocation('x', g.inputs), Allocation('w', g.weights), Allocation('b0', g.oc),
                   Allocation('b1', g.oc), Allocation('nhwc', g.inputs), Allocation('krsc', g.weights),
                   Allocation('out', g.outputs)]
    s = PipelineSpec(allocations, [('rows', 0), ('pixels', 0)], W.prefix(g, weight_transpose=W.premised_requested())[:2] + [fused_stage(g, ops, grid)])
    s.problem, s.geometry, s.rows_capacity, s.grid, s.ops = problem, g, g.rows, grid, ops
    s.full = {'rows': g.rows, 'pixels': g.batches * g.plane}
    s.consistent = lambda v: v['pixels'] % g.plane == 0 and v['pixels'] // g.plane >= -(-v['rows'] // g.oc)
    return s


def activities(s):
    """The full caller, one image plus one row, and zero active rows."""
    return F.activities(s)
