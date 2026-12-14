"""L2 #32 on h100@v0 with the channel minimum folded into the guard-free im2col wgmma conv (#988, #1009), as a
shared-framework spec.

Three stages over one shared caller:
- `transpose` and `weight`: the rounded NHWC transpose and the rounded weight transpose of the guard-free wgmma conv
  prefix (kernelbench_l2_common/wgmma_conv.prefix with weight_transpose=True), unchanged;
- `fold`: one TF32-policy stage replacing wgmma.py's `conv` and `min`. Its source (`fold_source`) is the bias-free
  NHWC convolution of nhwc.flattened(g) with a channel fold around its term fold: per image b and plane position p,
  out[b*OP + p] = the +inf-seeded ordered minimum over k of (conv(b, k, p) + b0[k]) * 2, with workload.min_source's
  select (keep the accumulator when it is NaN or <= the lane). It is requested as contraction.tf32_wgmma [grid]
  ["conv-premised"] (["conv-pingpong"] with KCERT_WGMMA_CONV_PINGPONG=1) with the v1 contract plus the b0 view and
  producers [{'stage': 0}, {'stage': 1}, 'caller', None, None].

The core selects the fold plan (emit/WgmmaConvFoldPlan.v wcm_native_plan_of) and prints the guard-free im2col kernel
with the fold at its accumulator store (emit/WgmmaConvFoldPrinter.v). The stage relation is
`tf32-wgmma-conv-fold-output-budget/v1` (Tf32PipelineStage.wcm_mixed_stage_sound; the refinement
WgmmaConvFoldRefinement.source_api_tf32_wgmma_conv_fold_refinement_views_at; the package bound
WgmmaFoldPolicy.wfold32_wgmma_bound). The CONV workspace `y` and the minimum stage disappear.

Shared caller: allocations x, w, b0, nhwc, krsc, out; scalars pixels and images.
"""
from __future__ import annotations

from bench.kernelbench.l1.conv.conv_standard import nhwc, workload as C
from bench.kernelbench.l2.l2_32 import workload as P
from bench.kernelbench.l2.common import wgmma_conv as W
from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec, Stage, buffer_contract

PASS = W.PASS                  # contraction.tf32_wgmma
RELATION = 'tf32-wgmma-conv-fold-output-budget/v1'
MARKER = W.MARKER
GRID = 132                     # one 320-thread block per SM of the 132-SM GH200 (the gf-g132 default's grid)


def strings():
    """The fold plan selects only the guard-free kernel: ["conv-pingpong"] with KCERT_WGMMA_CONV_PINGPONG=1, else
    ["conv-premised"]."""
    return [W.premised_variant()]


def fold_source(g, scale='2.0') -> bytes:
    """The fused source (test/compiler/fixtures/wgmma_conv_channel_min.mlir at the pinned shape): the conv source of
    nhwc.flattened(g) with its row loop over images, its term fold inside a channel fold, the bias, the scale and the
    ordered select, and one store per (image, position). `scale` is the scale literal: 2.0 for #32 (WcmMinTwo), 1.0
    for #36's phase convs (WcmMinOne, kernelbench_l2_phase_gelu/phase_fold.py); the recipe admits only these two."""
    flat = nhwc.flattened(g)
    text = C.source(flat).decode()
    outputs = g.batches * g.out_plane
    head, rest = text.split('      scf.for %r = %zero to %rows step %one {\n', 1)
    old_signature = f'%output: memref<{flat.outputs}xf32>, %rows: index'
    if old_signature not in head:
        raise ValueError('unexpected convolution source signature')
    head = head.replace(old_signature, f'%b0: memref<{g.oc}xf32>, %output: memref<{outputs}xf32>, %rows: index')
    if scale not in ('2.0', '1.0'):
        raise ValueError('the fold recipe admits the scales 2.0 and 1.0')
    head += (f'      %scale = arith.constant {scale} : f32\n'
             '      %initial = arith.constant 0x7F800000 : f32\n'
             '      scf.for %batch = %zero to %rows step %one {\n')
    lines = rest.split('\n')
    expected = ['        %batch = arith.divui %r, %out_channels : index',
                '        %channel = arith.remui %r, %out_channels : index']
    if lines[:2] != expected:
        raise ValueError('unexpected convolution row loop')
    lines = lines[2:]
    body, out = [], []
    i = 0
    while not lines[i].startswith('          %sum = scf.for'):
        line = lines[i]
        if line == '        %weight_base = arith.muli %channel, %terms : index':
            pass
        elif line == '        %out_base = arith.muli %r, %out_length : index':
            out.append('        %out_base = arith.muli %batch, %out_length : index')
        else:
            out.append(line)
        i += 1
    out.append('          %folded = scf.for %channel = %zero to %out_channels step %one iter_args(%best = %initial) -> (f32) {')
    out.append('            %weight_base = arith.muli %channel, %terms : index')
    while not lines[i].startswith('          }'):
        body.append('  ' + lines[i])
        i += 1
    out += body
    out += ['            }',
            f'            %bias = memref.load %b0[%channel] : memref<{g.oc}xf32>',
            '            %biased = arith.addf %sum, %bias : f32',
            '            %scaled = arith.mulf %biased, %scale : f32',
            '            %acc_ordered = arith.cmpf ole, %best, %best : f32',
            '            %keep_acc = arith.cmpf ole, %best, %scaled : f32',
            '            %picked = arith.select %keep_acc, %best, %scaled : f32',
            '            %next_min = arith.select %acc_ordered, %picked, %best : f32',
            '            scf.yield %next_min : f32',
            '          }']
    i += 1
    tail = '\n'.join(lines[i:])
    old_store = f'          memref.store %sum, %output[%out_index] : memref<{flat.outputs}xf32>'
    if old_store not in tail:
        raise ValueError('unexpected convolution store')
    tail = tail.replace(old_store, f'          memref.store %folded, %output[%out_index] : memref<{outputs}xf32>')
    return (head + '\n'.join(out) + '\n' + tail).encode()


def fold_contract(g):
    """The plain v1 contract with the bias view: input 0, weight 1, b0 2, output 3 (images * OP words), images 4."""
    flat = nhwc.flattened(g)
    return buffer_contract([(flat.inputs, False), (flat.weights, False), (g.oc, False),
                            (g.batches * g.out_plane, True)], g.batches)


def fold_stage(g, grid=GRID):
    return Stage('fold', fold_source(g), fold_contract(g), ['nhwc', 'krsc', 'b0', 'out', ('scalar', 'images')],
                 [(PASS, [], [grid], strings())], marker=MARKER, policy=C.POLICY,
                 producers=[{'stage': 0}, {'stage': 1}, 'caller', None, None])


def spec(batch=None, grid=GRID, block=None, geometry=None):
    """`block` is accepted for the experiment's keyword arguments (wgmma.spec's minimum block) and unused: there is
    no minimum stage. `geometry` (a bias-free 2D Conv of the im2col class, OC = 64 or 128) replaces the problem's for small
    checks."""
    g = geometry or P.geometry(batch or P.BATCH)
    if not W.im2col_shape(g):
        raise ValueError('the fold route serves the im2col conv class')
    allocations = [Allocation('x', g.inputs), Allocation('w', g.weights), Allocation('b0', g.oc),
                   Allocation('nhwc', g.inputs), Allocation('krsc', g.weights),
                   Allocation('out', g.batches * g.out_plane)]
    prefix = W.prefix(g, grid, weight_transpose=True)[:2]
    s = PipelineSpec(allocations, [('pixels', 0), ('images', 0)], prefix + [fold_stage(g, grid)])
    s.problem, s.geometry, s.rows_capacity, s.wgmma = P.PROBLEM, g, g.batches, grid
    s.full = {'pixels': g.batches * g.plane, 'images': g.batches}
    s.consistent = lambda v: v['pixels'] % g.plane == 0 and v['pixels'] // g.plane >= v['images']
    return s


def activities(s):
    """The full caller, one image (with two images transposed), and zero active images."""
    g = s.geometry
    return [dict(s.full), {'pixels': min(g.batches, 2) * g.plane, 'images': 1}, {'pixels': 0, 'images': 0}]
