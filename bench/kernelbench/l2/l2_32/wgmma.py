"""L2 #32 on h100@v0 with the wgmma conv prefix (kernelbench_l2_common/wgmma_conv.py), as a shared-framework spec.

The pipeline of workload.py with its first three stages swapped: the fused rounded NHWC transpose, the rounded KRSC
gather and the direct wgmma TF32 convolution (tf32-wgmma-conv-output-budget/v1) into the same CONV workspace `y`,
then workload.py's unchanged exact channel-minimum stage (min_source, its contract and its registered schedule).
The minimum stage reads the same NCHW CONV words as before, so it is bitwise the same function of them.

Shared caller: allocations x, w, b0, nhwc, krsc, y, out; scalars rows (the conv's NCHW rows), pixels (the
transpose's pixel rows) and images (the minimum's rows). The caller check requires rows = OC * images and enough
transposed pixels for the active images, as workload.build's EpiloguePipeline did.
"""
from __future__ import annotations

from bench.kernelbench.l2.l2_32 import workload as P
from bench.kernelbench.l2.common import wgmma_conv as W
from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec, Stage


def spec(batch=None, grid=W.GRID, block=P.MIN_BLOCK, geometry=None):
    g = geometry or P.geometry(batch or P.BATCH)
    minimum = Stage('min', P.min_source(g), P.min_contract(g), ['y', 'b0', 'out', ('scalar', 'images')],
                    [('loop.map_output_folds_tiled', [P.MIN_PREFIX], [g.batches, block, P.min_tiles(g, block)],
                      ['static_launch'])])
    allocations = [Allocation('x', g.inputs), Allocation('w', g.weights), Allocation('b0', g.oc),
                   Allocation('nhwc', g.inputs), Allocation('krsc', g.weights), Allocation('y', g.outputs),
                   Allocation('out', g.batches * g.out_plane)]
    s = PipelineSpec(allocations, [('rows', 0), ('pixels', 0), ('images', 0)], W.prefix(g, grid) + [minimum])
    s.problem, s.geometry, s.rows_capacity, s.wgmma = P.PROBLEM, g, g.rows, grid
    s.full = {'rows': g.rows, 'pixels': g.batches * g.plane, 'images': g.batches}
    s.consistent = lambda v: (v['rows'] == v['images'] * g.oc and v['pixels'] % g.plane == 0 and
                              v['pixels'] // g.plane >= v['images'])
    return s


def activities(s):
    """The full caller, one image (with two images transposed), and zero active rows."""
    g = s.geometry
    one = {'rows': g.oc, 'pixels': min(g.batches, 2) * g.plane, 'images': 1}
    return [dict(s.full), one, {'rows': 0, 'pixels': 0, 'images': 0}]
