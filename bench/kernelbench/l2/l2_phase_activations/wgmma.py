"""L2 #2, #16 and #5 on h100@v0 by the wgmma phase route (kernelbench_l2_common/wgmma_phase.py), as a shared-framework
spec.

Stages: the rounded NHWC transpose of x; the phase KRSC gathers (#2 and #16: three, for the 1-, 2- and 4-tap phases;
#5: one, every phase has 2x2 taps); the four phase convs (contraction.tf32_wgmma, tf32-wgmma-conv-output-budget/v1,
symmetric padding zero-filled by the TMA boxes: there is no pad stage); then `out`, one exact flat stage that reads
output (h, w) of row r from phase (h mod 2, w mod 2) at its word ((h/2 + off_h)*width + w/2 + off_w) of row r (all
four phase words are loaded and the parity selects one, as the A100 #36 minimum does) and applies the package's
chain: #2 the bias, the learned bias and the two clamps (workload.clamp2_tail); #16 the bias, Mish, +0.5, hardtanh
and *2; #5 the bias, the learned subtraction and tanh (workload.epilogue's chains, unchanged).

Tap reuse (#907): the OC = 64 phases with two filter columns (#2 and #16: phases 1 and 3; #5: all four) select the
tap-reuse form of the conv stage, whose kernels rest on the h100@v0 shifted-descriptor premise
(h100_wgmma_sw128_shift_conformance, adopted 2026-11-16, pending device validation). The phase route extends to it
deliberately here (`prefix(..., allow_tap_reuse=True)`); with wc_tap_reuse_adopted = false the same specs print the
one-ring form.

Shared caller: allocations x, w, b0, (bias | subtract,) nhwc, w0..w3, y0..y3, out; scalars rows (the phases' NCHW
rows), pixels (the transpose's pixel rows) and count (the outputs, at most rows * OUT_PLANE).
"""
from __future__ import annotations

from bench.kernelbench.l2.common import wgmma_phase as P
from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec
from bench.kernelbench.l2.l2_conv_norm.workload import flat_stage, tiles
from bench.kernelbench.l2.gemm import stages as G
from bench.kernelbench.l2.l2_phase_activations import workload as W

GRID = P.GRID


def phase_words(g, phases, e, views, *, channels_last=False, phase_channels_last=False):
    width = g.out[-1]
    if channels_last:
        body = [
            f'%image_pixel = arith.divui %i, {e.index(g.oc)} : index',
            f'%channel = arith.remui %i, {e.index(g.oc)} : index',
            f'%image = arith.divui %image_pixel, {e.index(g.out_plane)} : index',
            f'%position = arith.remui %image_pixel, {e.index(g.out_plane)} : index',
            f'%channel_base = arith.muli %image, {e.index(g.oc)} : index',
            '%row = arith.addi %channel_base, %channel : index',
        ]
    else:
        body = [f'%row = arith.divui %i, {e.index(g.out_plane)} : index',
                f'%position = arith.remui %i, {e.index(g.out_plane)} : index']
        if phase_channels_last:
            body.append(f'%image = arith.divui %row, {e.index(g.oc)} : index')
    body += [
        f'%h = arith.divui %position, {e.index(width)} : index',
        f'%w = arith.remui %position, {e.index(width)} : index',
        f'%hr = arith.remui %h, {e.index(2)} : index',
        f'%wr = arith.remui %w, {e.index(2)} : index',
        f'%hq = arith.divui %h, {e.index(2)} : index',
        f'%wq = arith.divui %w, {e.index(2)} : index',
        f'%c = arith.remui %row, {e.index(g.oc)} : index',
    ]
    for j, d in enumerate(phases):
        plane, pw, offset = P.phase_index(g, j)
        major = '%image' if phase_channels_last else '%row'
        body += [f'%base{j} = arith.muli {major}, {e.index(plane)} : index',
                 f'%hoff{j} = arith.muli %hq, {e.index(pw)} : index',
                 f'%local{j} = arith.addi %hoff{j}, %wq : index',
                 f'%row{j} = arith.addi %base{j}, %local{j} : index']
        ah, aw = P.axes(g)[j]
        if phase_channels_last:
            body += [f'%shifted{j} = arith.addi %row{j}, {e.index(offset)} : index',
                     f'%pixel{j} = arith.remui %shifted{j}, {e.index(g.batches * plane)} : index',
                     f'%scaled{j} = arith.muli %pixel{j}, {e.index(g.oc)} : index',
                     f'%address{j} = arith.addi %scaled{j}, %c : index']
        elif (g.out[0] - 1) // 2 + ah.offset >= ah.computed or (g.out[-1] - 1) // 2 + aw.offset >= aw.computed:
            # A parity this phase never serves would read past its plane (#5: odd extents); admission bounds the
            # read statically, so the index is taken modulo the view (the same word for every output read).
            body += [f'%shifted{j} = arith.addi %row{j}, {e.index(offset)} : index',
                     f'%address{j} = arith.remui %shifted{j}, {e.index(d.outputs)} : index']
        elif offset:
            body += [f'%address{j} = arith.addi %row{j}, {e.index(offset)} : index']
        else:
            body += [f'%address{j} = arith.addi %row{j}, %zero : index']
        body.append(views.load(f'y{j}', f'%address{j}', f'%word{j}'))
    body += ['%even_h = arith.cmpi eq, %hr, %zero : index',
             '%even_w = arith.cmpi eq, %wr, %zero : index',
             '%even = arith.select %even_w, %word0, %word1 : f32',
             '%odd = arith.select %even_w, %word2, %word3 : f32',
             '%conv = arith.select %even_h, %even, %odd : f32']
    return body


def epilogue(problem, g, phases, block, vector):
    names = W.INPUTS[problem][2:]
    buffers = [*((f'y{j}', d.outputs) for j, d in enumerate(phases)), *((name, g.oc) for name in names),
               ('out', g.outputs)]
    views = G.Views(buffers, ['count'])
    e = G.Emitter()
    body = phase_words(g, phases, e, views)
    if problem == 5:
        body += [views.load('b0', '%c', '%bias'), views.load('subtract', '%c', '%offset'),
                 '%biased = arith.addf %conv, %bias : f32', '%shifted = arith.subf %biased, %offset : f32']
        result = G.emit_tanh(e, '%shifted', body)
    elif problem == 2:
        body += [views.load('b0', '%c', '%bias0'), views.load('bias', '%c', '%bias1')]
        result = W.clamp2_tail(e, '%conv', '%bias0', '%bias1', body)
    else:
        body += [views.load('b0', '%c', '%bias'), '%biased = arith.addf %conv, %bias : f32']
        chain = [('given', '%biased'), ('mish',), ('add', W.ADD), ('hardtanh', *W.LIMITS), ('mul', W.SCALE)]
        result = G.emit_chain(e, views, chain, '%i', g.out_plane, body)
    body.append(views.store('out', '%i', result))
    return flat_stage('out', views, e, body, [name for name, _ in buffers], 'count', g.outputs, block, vector)


def spec(problem=16, batch=None, spatial=None, ic=W.CHANNELS, oc=W.CHANNELS, *, grid=GRID, block=128, vector=4,
         word_fixture=False):
    if problem not in (2, 5, 16):
        raise ValueError('the phase route of this package serves #2, #5 and #16')
    g = W.spec(problem, batch=batch, spatial=spatial, ic=ic, oc=oc, word_fixture=True).geometry
    if word_fixture:
        vector = 0
    phases = P.phase_convs(g)
    stages = P.prefix(g, grid, allow_tap_reuse=True, word_fixture=word_fixture)
    stages.append(epilogue(problem, g, phases, block, vector))
    allocations = [Allocation('x', g.inputs), Allocation('w', g.weights),
                   *(Allocation(name, g.oc) for name in W.INPUTS[problem][2:]), Allocation('nhwc', g.inputs)]
    allocations += [Allocation(f'w{j}', d.weights) for j, d in enumerate(phases)]
    allocations += [Allocation(f'y{j}', d.outputs) for j, d in enumerate(phases)]
    allocations.append(Allocation('out', g.outputs))
    s = PipelineSpec(allocations, [('rows', 0), ('pixels', 0), ('count', 0)], stages)
    s.problem, s.geometry, s.phases, s.rows_capacity, s.wgmma = problem, g, phases, g.rows, grid
    s.full = active(s, g.rows)

    def consistent(values):
        return values == active(s, values['rows'], values['count'])
    s.consistent = consistent
    return s


def active(s, rows, count=None):
    g = s.geometry
    values = dict(rows=rows, pixels=tiles(rows, g.oc) * g.plane, count=rows * g.out_plane if count is None else count)
    if values['count'] > rows * g.out_plane:
        values['invalid'] = True
    return values


def activities(s):
    """The full caller, one image plus one row with one output short, and zero rows."""
    g = s.geometry
    rows = min(g.oc + 1, g.rows)
    return [dict(s.full), active(s, rows, rows * g.out_plane - 1), active(s, 0, 0)]


def active_words(s, name, values):
    g = s.geometry
    if name == 'nhwc':
        return values['pixels'] * g.ic
    if name in ('w0', 'w1', 'w2', 'w3'):
        return s.phases[int(name[-1])].weights
    if name in ('y0', 'y1', 'y2', 'y3'):
        return values['rows'] * s.phases[int(name[-1])].out_plane
    return values['count']
