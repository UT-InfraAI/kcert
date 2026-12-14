"""L2 #1 and #31 on h100@v0 with the wgmma conv prefix (kernelbench_l2_common/wgmma_conv.py), as a shared-framework
spec.

The pipeline of workload.py with its first three stages swapped: the fused rounded NHWC transpose, the rounded KRSC
gather and the direct wgmma TF32 convolution (tf32-wgmma-conv-output-budget/v1) into the same CONV workspace `y`,
then workload.py's unchanged exact per-channel epilogue (epilogue_source with the problem's ops, its contract and its
registered schedule: loop.parallelize [GRID, 256], loop.vectorize 4). The epilogue reads the same NCHW CONV words as
before, so it is bitwise the same function of them.

Shared caller: allocations x, w, b0, b1, nhwc, krsc, y, out; scalars rows, pixels and count (the epilogue's word
count). The caller check requires count = rows * OUT_PLANE and enough transposed pixels for the active rows, as
workload.build's EpiloguePipeline did.
"""
from __future__ import annotations

from bench.kernelbench.l2.l2_conv_epilogue import workload as P
from bench.kernelbench.l2.common import wgmma_conv as W
from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec, Stage


def spec(problem=1, batch=None, grid=W.GRID, vectorize=True):
    if problem not in P.VARIANTS:
        raise ValueError(problem)
    g = P.geometry(batch or P.BATCH)
    ops = P.VARIANTS[problem]['ops']
    site = P.epilogue_site(ops)
    steps = [('loop.parallelize', [site], [P.epilogue_grid(g), P.EPILOGUE_BLOCK], [])]
    if vectorize:
        steps.append(('loop.vectorize', [site + 7], [4], []))
    epilogue = Stage('epilogue', P.epilogue_source(g, ops), P.epilogue_contract(g),
                     ['y', 'b0', 'b1', 'out', ('scalar', 'count')], steps)
    allocations = [Allocation('x', g.inputs), Allocation('w', g.weights), Allocation('b0', g.oc),
                   Allocation('b1', g.oc), Allocation('nhwc', g.inputs), Allocation('krsc', g.weights),
                   Allocation('y', g.outputs), Allocation('out', g.outputs)]
    s = PipelineSpec(allocations, [('rows', 0), ('pixels', 0), ('count', 0)], W.prefix(g, grid) + [epilogue])
    s.problem, s.geometry, s.rows_capacity, s.wgmma, s.ops = problem, g, g.rows, grid, ops
    s.full = {'rows': g.rows, 'pixels': g.batches * g.plane, 'count': g.outputs}
    s.consistent = lambda v: (v['count'] == v['rows'] * g.out_plane and v['pixels'] % g.plane == 0 and
                              v['pixels'] // g.plane >= -(-v['rows'] // g.oc))
    return s


def activities(s):
    """The full caller, one image plus one row, and zero active rows."""
    g = s.geometry
    rows = min(g.rows, g.oc + 1)
    partial = {'rows': rows, 'pixels': min(g.batches, 2) * g.plane, 'count': rows * g.out_plane}
    return [dict(s.full), partial, {'rows': 0, 'pixels': 0, 'count': 0}]
