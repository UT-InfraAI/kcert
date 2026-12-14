"""L2 #36 (and #93) on h100@v0 by the wgmma phase route (kernelbench_l2_common/wgmma_phase.py), as a shared-framework
spec.

Stages:
  0  transpose  exact: the fused rounded NHWC transpose of x into `nhwc`;
  1  weight     exact: the rounded phase KRSC views w0..w3 (wgmma_phase.weight_stages: #36 has three gathers,
                weight0, weight12 and weight3, so the stage numbers below shift by two; #93 one);
  2-5 phase0..3 budget: contraction.tf32_wgmma [grid] ["conv"] over nhwc and w_j into y_j, the symmetric-padding
                phase geometries (#36: 1x1, 1x2, 2x1 and 2x2 taps over 128x128, 128x129, 129x128 and 129x129 outputs;
                #93: 2x2 taps over 65x65 each), relation tf32-wgmma-conv-output-budget/v1;
  #36: 6 minimum, 7 sum, 8 out: aligned.channel_minimum re-indexed to read y_j at (q_h + off_h, q_w + off_w) (the
       only source change: one constant offset per phase), then workload.sum_stage and workload.finish unchanged.
  #93: 6 interleave: aligned.tiled_interleave (the current default's: tiled, conditional load of the selected phase,
       unroll 4) over the four 65x65 phase planes (#93's phases have offset 0).
#36 with `phase_fold=True` (#1094, off by default; phase_fold.py): 0 transpose, 1-3 the three weight gathers,
  4-7 fold0..3: the phase convs with the channel minimum folded into their store (phase_fold.fold_stage, the guard-free
       kernel, relation tf32-wgmma-conv-fold-output-budget/v1) into m_j, one word per phase position;
  8 sum: phase_fold.phase_sum, the ordered height sum read through the per-phase output map (today's `sum`, word for
       word); 9 out: workload.finish unchanged. No y_j and no `minimum`.
Every A100 stage this replaces (the padded gathers, the packs and the four `mma.sync` row runs) is gone; there is no
pad stage: the conv stage's TMA boxes zero-fill the symmetric padding.

Shared caller: allocations x, w, b0, (bias,) nhwc, w0..w3, y0..y3, (minimum, sum,) out; scalars rows (the phases'
NCHW rows), pixels (the transpose's pixel rows), images and count (#36's tail), count (#93's interleave).
"""
from __future__ import annotations

from bench.kernelbench.l2.common import wgmma_phase as P
from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec
from bench.kernelbench.l2.l2_conv_norm.workload import tiles
from bench.kernelbench.l2.l2_phase_gelu import aligned, phase_fold as F, workload as W

GRID = P.GRID


def spec(problem=36, batch=None, spatial=None, ic=W.IC, oc=W.OC, *, grid=GRID, min_block=128, min_unroll=8,
         sum_block=64, sum_unroll=8, block=128, vector=4, tail_block=256, tail_unroll=4, conditional_load=True,
         word_fixture=False, hardware_erf=False, phase_fold=False):
    """`word_fixture` (compact modeled checks, wgmma_small.py): the prefix stages are their plain sources.
    `phase_fold` (#36 only): the channel minimum folded into the guard-free phase convs (phase_fold.py)."""
    if hardware_erf and problem != 36:
        raise ValueError('the hardware erf route is scoped to problem 36')
    if phase_fold and (problem != 36 or word_fixture):
        raise ValueError('the phase fold serves problem 36 and has no word fixture')
    g = W.geometry(problem, batch, spatial, ic, oc)
    phases = P.phase_convs(g)
    stages = P.prefix(g, grid, word_fixture=word_fixture)
    allocations = [Allocation('x', g.inputs), Allocation('w', g.weights), Allocation('b0', g.oc)]
    if problem == 36:
        allocations.append(Allocation('bias', 1))
    allocations.append(Allocation('nhwc', g.inputs))
    allocations += [Allocation(f'w{j}', d.weights) for j, d in enumerate(phases)]
    offsets = [P.phase_index(g, j)[2] for j in range(4)]
    if phase_fold:
        weight = {j: 1 + k for k, group in enumerate(P.groups(g)) for j in group}
        stages = stages[:1 + len(P.groups(g))]
        stages += [F.fold_stage(d, j, grid, 0, weight[j]) for j, d in enumerate(phases)]
        stages += [F.phase_sum(g, phases, [P.phase_index(g, j) for j in range(4)], sum_block, sum_unroll),
                   W.finish(problem, g, block, vector, hardware_erf=hardware_erf)]
        allocations += [Allocation(f'm{j}', g.batches * d.out_plane) for j, d in enumerate(phases)]
        allocations += [Allocation('sum', g.batches * g.out[-1]), Allocation('out', g.batches * g.out[-1])]
        scalars = ['pixels', 'images', 'count']      # no stage reads `rows`: the folds run over images
    elif problem == 36:
        allocations += [Allocation(f'y{j}', d.outputs) for j, d in enumerate(phases)]
        stages += [aligned.channel_minimum(g, phases, min_block, min_unroll, False, offsets=offsets),
                   W.sum_stage(g, sum_block, sum_unroll), W.finish(problem, g, block, vector, hardware_erf=hardware_erf)]
        allocations += [Allocation('minimum', g.batches * g.out_plane), Allocation('sum', g.batches * g.out[-1]),
                        Allocation('out', g.batches * g.out[-1])]
        scalars = ['rows', 'pixels', 'images', 'count']
    else:
        allocations += [Allocation(f'y{j}', d.outputs) for j, d in enumerate(phases)]
        if any(offsets) or len({d.out for d in phases}) != 1:
            raise ValueError('the #93 tail reads every phase at offset 0 of one plane shape')
        groups = min(g.rows, 65535 // tiles(g.out_plane, tail_block))
        stages.append(aligned.tiled_interleave(g, phases[0], tail_block, groups, tail_unroll, conditional_load))
        allocations.append(Allocation('out', g.outputs))
        scalars = ['rows', 'pixels', 'count']
    s = PipelineSpec(allocations, [(name, 0) for name in scalars], stages)
    s.problem, s.geometry, s.phases, s.rows_capacity, s.wgmma = problem, g, phases, g.rows, grid
    s.hardware_erf, s.phase_fold = hardware_erf, phase_fold
    s.full = active(s, g.rows, g.batches)

    def consistent(values):
        rows = values['rows'] if 'rows' in values else values['pixels'] // g.plane * g.oc
        return values == active(s, rows, values.get('images'), values['count'])
    s.consistent = consistent
    return s


def active(s, rows, images=None, count=None):
    """The scalars of a caller with `rows` active phase rows: the transpose covers the images those rows touch;
    #36's tail reduces `images` complete images (count = images * OW unless given), #93's writes complete planes.
    The phase fold has no `rows` scalar (its folds run over `images`)."""
    g = s.geometry
    values = dict(rows=rows, pixels=tiles(rows, g.oc) * g.plane)
    if s.problem == 36:
        images = rows // g.oc if images is None else images
        values.update(images=images, count=images * g.out[-1] if count is None else count)
        if not (images * g.oc <= rows and values['count'] <= images * g.out[-1]):
            values['invalid'] = True
        if getattr(s, 'phase_fold', False):
            del values['rows']
    else:
        values['count'] = rows * g.out_plane if count is None else count
        if values['count'] != rows * g.out_plane:
            values['invalid'] = True
    return values


def activities(s):
    """The full caller, one image plus one row (one image reduced, one output short), and zero rows."""
    g = s.geometry
    rows = min(g.oc + 1, g.rows)
    if s.problem == 36:
        return [dict(s.full), active(s, rows, 1, g.out[-1] - 1), active(s, 0, 0, 0)]
    return [dict(s.full), active(s, rows), active(s, 0)]


def active_words(s, name, values):
    g = s.geometry
    if name == 'nhwc':
        return values['pixels'] * g.ic
    if name in ('w0', 'w1', 'w2', 'w3'):
        return s.phases[int(name[-1])].weights
    if name in ('y0', 'y1', 'y2', 'y3'):
        return values['rows'] * s.phases[int(name[-1])].out_plane
    if name in ('m0', 'm1', 'm2', 'm3'):
        return values['images'] * s.phases[int(name[-1])].out_plane
    if name == 'minimum':
        return values['images'] * g.out_plane
    if name == 'sum':
        return values['images'] * g.out[-1]
    return values['count']
