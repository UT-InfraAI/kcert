"""L2 #3 and #34 on h100@v0 by the 3D phase route onto the volumetric im2col wgmma conv (kernelbench_l2_common/
wgmma_volume.py; flag KDSL_WGMMA_CONV3D, default off; study/compiler_requests/tf32-wgmma-conv3d-l2).

#34 is ConvTranspose3d(32 -> 64, k 4, stride 2, padding 1) on [32, 32, 16, 32, 32]: out [32, 64, 32, 64, 64], then
LayerNorm over the last axis (64 = OC), GELU and * 1. Per axis both phases have 2 taps (a = 0: taps 3, 1, offset 0;
a = 1: taps 2, 0, offset 1), so every 3D phase has 2 x 2 x 2 taps, K = 256, padding 1, corners -1 and 0, offsets
0..1: each is in the volumetric form's class (IC 32, OC 64). One weight count, so one gather.

Stages (13): transpose (rounded NDHWC of x), weight (the eight phases' rounded flipped KRSC), phase0..7 (the
guard-free volumetric conv), then workload.spec(34, fuse_bias=False)'s tail with its first stage re-indexed:
  bias            exact: z[i] = y[i] + bias[c], the logical word y[i] read from phase (d mod 2, h mod 2, w mod 2)
                  (wgmma_volume.gather);
  stats           exact: workload.spec's width-wise shifted moments of z, unchanged;
  normalize_gelu  exact: workload.spec's normalization, affine, GELU and * 1, unchanged.

With fused_tail = G (#964; default 0, off), the stages are 11: transpose, weight, phase0..7, then
  ln_gelu         one gathered warp-row LayerNorm stage (fused_tail.volume_stage, `loop.warp_row_layernorm` [G, warps],
                  #932 / #934's gathered order): every element is the logical word of one of the eight phase planes,
                  read at one address (fused_tail.VolumeElement), plus the channel bias; two-pass lane-fold statistics,
                  normalization, affine, GELU and * 1; `out` written once (the `reordered` class of #934).
"""
from __future__ import annotations

from bench.kernelbench.l2.common import wgmma_volume as WV
from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec
from bench.kernelbench.l2.l2_conv_norm.workload import flat_stage, tiles
from bench.kernelbench.l2.gemm import stages as G
from bench.kernelbench.l2.l2_layernorm_transposed import workload as W

MAPPING = WV.MAPPING
GRID = WV.GRID


def bias_stage(g, block, vector, add_sum=False):
    parameters = [('bias', g.oc)]
    if add_sum:
        parameters.append(('sum_weight', 1))
    buffers = [*WV.phase_views(g), *parameters, ('z', g.outputs)]
    views = G.Views(buffers, ['count'])
    e = G.Emitter()
    body = []
    value = WV.gather(e, views, g, '%i', body)
    chain = [('given', value), ('add_channel', 'bias', g.oc, g.out_plane)]
    if add_sum:
        chain.append(('add_first', 'sum_weight'))
    result = G.emit_chain(e, views, chain, '%i', g.out[-1], body)
    body.append(views.store('z', '%i', result))
    return flat_stage('bias', views, e, body, [name for name, _ in buffers], 'count', g.outputs, block, vector)


def spec(problem=34, batch=32, ic=32, oc=64, spatial=(16, 32, 32), *, grid=GRID, block=256, vector=4,
         stats_block=256, unroll=4, word_fixture=False, fused_tail=0, warps=4, phase_order=0, stats_rows=128,
         line_rows=4):
    """fused_tail (G, a power of two dividing the width; #964, default 0 = off): `bias`, `stats` and
    `normalize_gelu` are replaced by one gathered warp-row LayerNorm stage `ln_gelu` (fused_tail.volume_stage,
    `loop.warp_row_layernorm` [G, warps]) that reads the eight phase planes once and writes `out` once; `z`, `mean`
    and `denom` are not allocated, and the scalar `count` is replaced by `ln_rows`. Its statistics are the form's
    lane folds and trees (two-pass: the mean, then the centered squares), the `reordered` class of #934.

    phase_order (#989; lanes per width phase, a divisor of 32; default 0 = off): `bias`, `stats` and
    `normalize_gelu` are replaced by the phase-order tail of phase_order_tail.py, the moments in the fold order of
    PhaseOrderPolicy.v (pt34_certified_layernorm): `stats` (`loop.map_output_folds_lanes` [G, 1, stats_rows, 1],
    one quad of four parity rows per thread) and `normalize_gelu` (line order, `loop.map_output_folds_lanes`
    [G, 1, line_rows, 64]); `z`, `mean` and `denom` are not allocated, the quad views t1_q, t2_q, mean_q, root_q are,
    and the scalar `count` is replaced by `quads` and `lines`."""
    if problem not in (3, 34):
        raise ValueError('the 3D phase route of this package serves #3 and #34')
    if problem == 3 and (phase_order or fused_tail):
        raise ValueError('the existing cooperative GELU tail serves #34')
    if phase_order and fused_tail:
        raise ValueError('phase_order and fused_tail are two tails')
    base = W.spec(problem, batch, ic, oc, spatial, grid=216, staged=True, block=block, vector=vector,
                  stats_block=stats_block, unroll=unroll, word_fixture=True, fuse_bias=False,
                  fuse_pool=problem == 3)
    g = base.geometry
    names = [st.name for st in base.stages]
    if names != ['conv', 'bias', 'stats', 'normalized_pool' if problem == 3 else 'normalize_gelu']:
        raise AssertionError(f'the #{problem} tail has changed: {names}')
    if word_fixture:
        tail = base.stages[2:]
    else:
        tail = W.spec(problem, batch, ic, oc, spatial, grid=216, staged=True, block=block, vector=vector,
                      stats_block=stats_block, unroll=unroll, fuse_bias=False, fuse_pool=problem == 3).stages[2:]
    phases = WV.phase_convs(g)
    stages = WV.phase_prefix(g, grid, word_fixture=word_fixture)
    extra = []
    if phase_order:
        from bench.kernelbench.l2.l2_layernorm_transposed import phase_order_tail as T
        tail_stages, extra, tail_scalars = T.stages(g, phase_order, stats_rows, line_rows)
        stages += tail_stages
        dropped, scalars = ('y', 'z', 'mean', 'denom'), [('rows', 0), ('pixels', 0)] + tail_scalars
    elif fused_tail:
        from bench.kernelbench.l2.l2_layernorm_transposed import fused_tail as F
        stages.append(F.volume_stage(g, fused_tail, warps))
        dropped, scalars = ('y', 'z', 'mean', 'denom'), [('rows', 0), ('pixels', 0), ('ln_rows', 0)]
    else:
        stages += [bias_stage(g, block, 0 if word_fixture else vector, add_sum=problem == 3)] + list(tail)
        dropped, scalars = ('y',), [('rows', 0), ('count', 0), ('pixels', 0)]
        if problem == 3:
            scalars.append(('pooled_count', 0))
    allocations = [a for a in base.allocations if a.name not in dropped] + WV.phase_allocations(g)
    if extra:
        out = next(i for i, a in enumerate(allocations) if a.name == 'out')
        allocations = allocations[:out] + allocations[out + 1:] + extra + [allocations[out]]
    s = PipelineSpec(allocations, scalars, stages)
    s.fused_tail = fused_tail
    s.phase_order = phase_order
    s.geometry, s.rows_capacity, s.problem, s.phases, s.mapping = g, g.rows, problem, phases, MAPPING
    s.output_plane, s.elements, s.groups, s.path_additions = base.output_plane, base.elements, base.groups, \
        base.path_additions
    s.full = active(s, g.rows)
    if phase_order:
        # pt34: steps additions in a slot fold, then the 2 * lanes slots of the total
        s.path_additions = s.elements // 2 // phase_order + 2 * phase_order
        s.consistent = lambda values: values == active(s, values['rows'])
    elif fused_tail:
        # the lane folds of G lanes over W / G steps, then the log2 G levels of the tree
        s.path_additions = s.elements // fused_tail + fused_tail.bit_length() - 1
        per_rows = g.out_plane // g.out[-1]

        def consistent(values):
            rows, rest = divmod(values['ln_rows'], per_rows)
            expected = active(s, rows)
            return not rest and values == {name: expected[name] for name in values}
        s.consistent = consistent
    else:
        s.consistent = lambda values: values == active(s, values['rows'])
    return s


def active(s, rows):
    g = s.geometry
    values = dict(rows=rows, count=rows * g.out_plane, pixels=tiles(rows, g.oc) * g.plane)
    if s.problem == 3:
        values['pooled_count'] = rows * s.output_plane
    if getattr(s, 'fused_tail', 0):
        values['ln_rows'] = rows * (g.out_plane // g.out[-1])
    if getattr(s, 'phase_order', 0):
        del values['count']
        values.update(quads=rows * (g.out[0] // 2) * (g.out[1] // 2), lines=rows * g.out[0] * g.out[1])
    return values


def activities(s):
    return [active(s, rows) for rows in (s.geometry.rows, min(s.geometry.oc + 1, s.geometry.rows), 0)]


def active_words(s, name, values):
    g = s.geometry
    if name == 'ndhwc':
        return values['pixels'] * g.ic
    if name.startswith('w') and name[1:].isdigit():
        return s.phases[int(name[1:])].weights
    if name.startswith('y') and name[1:].isdigit():
        return values['rows'] * s.phases[int(name[1:])].out_plane
    return values['rows'] * s.allocations[s.index[name]].elements // g.rows
