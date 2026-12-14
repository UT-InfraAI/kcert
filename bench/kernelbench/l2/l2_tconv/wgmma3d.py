"""L2 #20 (and #26, #989) on h100@v0 by the 3D phase route onto the volumetric im2col wgmma conv (kernelbench_l2_common/
wgmma_volume.py; flag KDSL_WGMMA_CONV3D, default off; study/compiler_requests/tf32-wgmma-conv3d-l2).

#20 is ConvTranspose3d(32 -> 64, k 3, stride 2, padding 1, output padding 1) on [16, 32, 16, 32, 32]: out
[16, 64, 32, 64, 64]. Per axis the two phases have 1 tap (a = 0: tap 1, offset 0) and 2 taps (a = 1: taps 2 and 0,
offset 1), so the eight 3D phases have 1, 2, 4 or 8 taps (K = 32 to 256 terms), padding 0 or 1, corners in [-1, 0]
and offsets in [0, 1]: each is a unit-stride direct conv in the volumetric form's class (IC 32 = one chunk per tap,
OC 64).

Stages (allocation names are the shared caller's):
  0      transpose   exact: the rounded NDHWC transpose of x into `ndhwc`;
  1-4    weight0, weight124, weight356, weight7   exact: the rounded flipped phase KRSC gathers, one per weight
         count (1, 2, 4 and 8 taps);
  5-12   phase0..phase7   budget: contraction.tf32_wgmma [grid] ["conv-premised"], the volumetric guard-free conv
         of each phase over `ndhwc` into y_j (NCDHW rows of the computed extent, n + T - 1 per axis);
  13     epilogue    exact: out[i] = the #20 chain (stages.EPILOGUES[20]: o = y + b0[c]; ((o + bias[c]) + o) * o + o)
         of the logical output word at i, read from phase (d mod 2, h mod 2, w mod 2) at (d/2 + off_d, h/2 + off_h,
         w/2 + off_w) (wgmma_volume.gather).
"""
from __future__ import annotations

from bench.kernelbench.l2.common import wgmma_volume as WV
from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec
from bench.kernelbench.l2.l2_conv_norm.workload import flat_stage, tiles
from bench.kernelbench.l2.gemm import stages as G
from bench.kernelbench.l2.l2_tconv import stages as S, workload

MAPPING = WV.MAPPING
GRID = WV.GRID
PROBLEMS = (20, 26, 100)


def emit_ops(e_spec, e, views, word, index, body, *, channel_lines, prefix=''):
    """stages.EPILOGUES' operations on the logical word `word` at flat logical index `index` (stages.
    elementwise_source's operations: the clamps are torch.clamp's selections); returns the stored value. `prefix`
    renames the results (the line source's loop is %o)."""
    body += channel_lines
    operands = {'y': word}
    for name in e_spec['row_views']:
        body.append(views.load(name, '%channel', f'%{name}_value'))
        operands[name] = f'%{name}_value'
    for name in e_spec['element_views']:
        body.append(views.load(name, index, f'%{name}_value'))
        operands[name] = f'%{name}_value'
    for name, value in e_spec['constants']:
        operands[name] = e.f32(value)
    last = None
    for result, kind, args in e_spec['ops']:
        a = [operands[x] for x in args]
        last = f'%{prefix}{result}'
        if kind in ('addf', 'mulf', 'divf'):
            body.append(f'{last} = arith.{kind} {a[0]}, {a[1]} : f32')
        elif kind == 'clamp_low':
            body += [f'{last}_below = arith.cmpf ogt, {a[1]}, {a[0]} : f32',
                     f'{last} = arith.select {last}_below, {a[1]}, {a[0]} : f32']
        elif kind == 'clamp_high':
            body += [f'{last}_above = arith.cmpf ogt, {a[0]}, {a[1]} : f32',
                     f'{last} = arith.select {last}_above, {a[1]}, {a[0]} : f32']
        else:
            raise ValueError(kind)
        operands[result] = last
    return last


def epilogue(problem, g, block, vector):
    e_spec = S.EPILOGUES[problem]
    if problem == 20 and (e_spec['element_views'] or e_spec['constants']):
        raise ValueError('the phase epilogue serves channel-vector chains')
    buffers = [*WV.phase_views(g), *((name, g.oc) for name in e_spec['row_views']),
               *((name, g.outputs) for name in e_spec['element_views']), ('out', g.outputs)]
    views = G.Views(buffers, ['count'])
    e = G.Emitter()
    body = []
    value = WV.gather(e, views, g, '%i', body)
    channel = [f'%row = arith.divui %i, {e.index(g.out_plane)} : index',
               f'%channel = arith.remui %row, {e.index(g.oc)} : index']
    last = emit_ops(e_spec, e, views, value, '%i', body, channel_lines=channel,
                    prefix='' if problem == 20 else 'e_')
    body.append(views.store('out', '%i', last))
    return flat_stage('epilogue', views, e, body, [name for name, _ in buffers], 'count', g.outputs, block, vector)


def line_epilogue(problem, g, line_rows):
    """The epilogue in line order (#989; kernelbench_l2_common/phase_order.line_source,
    `loop.map_output_folds_lanes` [G, 1, line_rows, OW]): out[i] = the chain of the logical word at i, the logical
    NCDHW index (pt26_scatter's destination; WgmmaPolicy.v), with the row's channel vector and the element views at
    i. Bindings: y0..y7, the row and element views, out, ('scalar', 'lines')."""
    from bench.kernelbench.l2.common import phase_order as PO
    from bench.kernelbench.l2.common.pipeline import Stage, buffer_contract
    e_spec = S.EPILOGUES[problem]

    def value(e, views, word, index, body):
        return emit_ops(e_spec, e, views, word, index, body,
                        channel_lines=[f'%channel = arith.remui %row, {e.index(g.oc)} : index'], prefix='e_')
    extra = [*((name, g.oc) for name in e_spec['row_views']),
             *((name, g.outputs) for name in e_spec['element_views'])]
    source, site, views = PO.line_source('epilogue', g, value, extra, 'out')
    lines = g.rows * g.out[0] * g.out[1]
    if lines % line_rows:
        raise ValueError('line_rows must divide the logical lines')
    return Stage('epilogue', source, buffer_contract([(w, name == 'out') for name, w in views.buffers], lines),
                 [name for name, _ in views.buffers] + [('scalar', 'lines')],
                 [('loop.map_output_folds_lanes', [site], [min(65535, lines // line_rows), 1, line_rows, g.out[2]],
                   [])])


def spec(problem=20, batches=None, ic=None, oc=None, spatial=None, *, grid=GRID, block=256, vector=4,
         word_fixture=False, line_rows=0):
    """#26 (#989): the same prefix, then its epilogue (conv + b0[c] + add[i], HardSwish) of the logical word, the
    gathered flat stage or, with line_rows (> 0), in line order (`line_epilogue`)."""
    if problem not in PROBLEMS:
        raise ValueError('the 3D phase route of this package serves #20 and #26')
    g = workload.geometry(problem, batches, ic, oc, spatial)
    phases = WV.phase_convs(g)
    stages = WV.phase_prefix(g, grid, word_fixture=word_fixture)
    if line_rows:
        stages.append(line_epilogue(problem, g, line_rows))
    else:
        stages.append(epilogue(problem, g, block, 0 if word_fixture else vector))
    names = S.EPILOGUES[problem]['row_views']
    allocations = [Allocation('x', g.inputs), Allocation('w', g.weights), *(Allocation(n, g.oc) for n in names)]
    allocations += [Allocation(n, g.outputs) for n in S.EPILOGUES[problem]['element_views']]
    allocations += WV.phase_allocations(g) + [Allocation('out', g.outputs)]
    s = PipelineSpec(allocations, [('rows', 0), ('pixels', 0), ('lines' if line_rows else 'count', 0)], stages)
    s.problem, s.geometry, s.phases, s.rows_capacity, s.mapping = problem, g, phases, g.rows, MAPPING
    s.line_rows = line_rows
    s.full = active(s, g.rows)

    def consistent(values):
        if line_rows:
            return values == active(s, values['rows'])
        return values == active(s, values['rows'], values['count'])
    s.consistent = consistent
    return s


def active(s, rows, count=None):
    g = s.geometry
    if getattr(s, 'line_rows', 0):
        return dict(rows=rows, pixels=tiles(rows, g.oc) * g.plane, lines=rows * g.out[0] * g.out[1])
    values = dict(rows=rows, pixels=tiles(rows, g.oc) * g.plane, count=rows * g.out_plane if count is None else count)
    if values['count'] > rows * g.out_plane:
        values['invalid'] = True
    return values


def activities(s):
    """The full caller, one image plus one row with one output short (whole rows in line order), and zero rows."""
    g = s.geometry
    rows = min(g.oc + 1, g.rows)
    if getattr(s, 'line_rows', 0):
        return [dict(s.full), active(s, rows), active(s, 0)]
    return [dict(s.full), active(s, rows, rows * g.out_plane - 1), active(s, 0, 0)]


def active_words(s, name, values):
    g = s.geometry
    if name == 'ndhwc':
        return values['pixels'] * g.ic
    if name.startswith('w') and name[1:].isdigit():
        return s.phases[int(name[1:])].weights
    if name.startswith('y') and name[1:].isdigit():
        return values['rows'] * s.phases[int(name[1:])].out_plane
    if 'lines' in values:
        return values['lines'] * g.out[2]
    return values['count']
