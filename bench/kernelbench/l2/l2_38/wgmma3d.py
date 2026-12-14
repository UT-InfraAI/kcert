"""L2 #38 on h100@v0 by the 3D phase route onto the volumetric im2col wgmma conv (kernelbench_l2_common/
wgmma_volume.py; flag KDSL_WGMMA_CONV3D, default off; study/compiler_requests/tf32-wgmma-conv3d-l2).

#38 average-pools [32, 32, 32, 64, 64] to [32, 32, 16, 32, 32], then ConvTranspose3d(32 -> 64, k 3, stride 2,
padding 1, output padding 1) to [32, 64, 32, 64, 64], clamps to [0, 1], takes the softmax over the 131,072 positions
of each (batch, channel) row and scales by channel. The convolution is #20's: the same eight phases (2 to 8 taps
here, K = 64 to 256), each in the volumetric form's class. Only the constant-shift tail (#542, the registered command's
--constant-shift: the shift is the proved bound 1, so there is no maximum fold) is served.

Stages (16, the mixed-pipeline limit):
  0      pool          exact: workload.spec's input_average_pool, unchanged (x -> pooled);
  1      transpose     exact: the rounded NDHWC transpose of pooled into `ndhwc`;
  2-4    weight0124, weight356, weight7   exact: the rounded flipped phase KRSC gathers, in the extended form
                       (wgmma_volume.extend: the 1x1x1 phase 0 takes a zero width tap, so it shares the 2-tap phases'
                       gather; four gathers would make seventeen stages);
  5-12   phase0..7     budget: contraction.tf32_wgmma [grid] ["conv-premised"] of each phase into y_j;
  13     rowsum_partial  exact: workload.spec's strided partial sums (J partials per row, element k*J + j of the
                       row), its chain exp(clamp(y + conv_bias, 0, 1) - 1) applied to the logical word y[i] read
                       from phase (d mod 2, h mod 2, w mod 2) (wgmma_volume.gather);
  14     rowsum_final  exact: workload.spec's ordered final fold, unchanged;
  15     normalize     exact: workload.spec's normalization (/ rowsum, * scale) of the same gathered chain.
The words of every tail stage are those of workload.spec's stages over the logical output, so its trace
(kernelbench_l2_softmax_tf32/trace.py traces) applies to the logical output assembled from the phase words.
"""
from __future__ import annotations

from math import prod

from bench.kernelbench.l2.l2_38 import workload as W38
from bench.kernelbench.l2.common import sources
from bench.kernelbench.l2.common import wgmma_volume as WV
from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec, Stage, buffer_contract
from bench.kernelbench.l2.l2_conv_norm.workload import flat_stage, tiles
from bench.kernelbench.l2.gemm import problems as P
from bench.kernelbench.l2.gemm import stages as G

MAPPING = WV.MAPPING
GRID = WV.GRID
CLAMP = (0.0, 1.0)
SHIFT = 1.0


class GatherFold(G.Fold):
    """A G.Fold (one chain reader, `pair` false) whose chain's first load is the logical transposed output word at
    the element, gathered from the eight phase planes (wgmma_volume.gather); the rest of the chain is unchanged."""

    def source(self):
        e = G.Emitter()
        g, rest = self.geometry, self.reader[1]
        reads = WV.phase_views(g) + [(v, G.view_words(v, self.rows, self.n, rest)) for v in G.chain_views(rest)]
        views = G.Views(reads + [(o, self.out_words) for o in self.outputs], ['outer'])
        P_, Q, S, J, K = (e.index(x) for x in (self.P, self.Q, self.S, self.J, self.K))
        row = [f'%base = arith.muli %o, {P_} : index', f'%out_base = arith.muli %o, {J} : index']
        column = [f'%jq = arith.muli %j, {Q} : index', '%first = arith.addi %base, %jq : index']
        body = [f'%kq = arith.muli %k, {S} : index', '%element = arith.addi %first, %kq : index']
        word = WV.gather(e, views, g, '%element', body)
        value = G.emit_chain(e, views, [('given', word)] + list(rest), '%element', self.n, body)
        body.append(f'%next = arith.addf %acc, {value} : f32')
        after = ['%out_index = arith.addi %out_base, %j : index']
        values = G.emit_epilogue(self.epilogue, e, views, '%total', after)
        after += [views.store(view, '%out_index', v) for view, v in zip(self.outputs, values)]
        fold = (f'%total = scf.for %k = %zero to {K} step %one iter_args(%acc = {e.f32(0.0)}) -> (f32) {{\n'
                + G.indent(body, 2) + '  scf.yield %next : f32\n}')
        inner = column + fold.split('\n') + after
        text = ('      scf.for %o = %zero to %outer step %one {\n' + G.indent(row, 8)
                + f'        scf.for %j = %zero to {J} step %one {{\n' + G.indent(inner, 10)
                + '        }\n      }\n')
        root = e.root()
        return G.function(self.name, views, root, text), len(root), views


def normalize_stage(g, chain, block, vector):
    width = g.out_plane
    buffers = [*WV.phase_views(g), ('conv_bias', g.oc), ('rowsum', g.rows), ('scale', g.oc), ('out', g.outputs)]
    views = G.Views(buffers, ['count'])
    e = G.Emitter()
    body = []
    value = WV.gather(e, views, g, '%i', body)
    result = G.emit_chain(e, views, [('given', value)] + chain, '%i', width, body)
    body.append(views.store('out', '%i', result))
    return flat_stage('normalize', views, e, body, [name for name, _ in buffers], 'count', g.outputs, block, vector)


def phase_order_tail(g, z, shift, chain, *, lanes, unroll, line_rows, finish_block, vector, T):
    """The phase-order tail (#989; `spec(phase_order=lanes)`), in the fold order of PhaseOrderPolicy.v
    (pt38_certified_softmax; analyses/numerics/PhaseTailFold.v):
      rowsum_partial  exact: kernelbench_l2_common/phase_order.partial_source, `loop.map_output_folds` [rows, lanes]:
                      for lane j and plane p, rowsum_p<p>[row*lanes + j] = the fold from +0 over k < steps of
                      exp(clamp(y_p + conv_bias, 0, 1) - 1) at local live rank k*lanes + j of plane p, read at its
                      cropped physical address (the extended phase 0 included);
      rowsum_final    exact: phase_order.final_source, `loop.map_output_folds` [rows / T, T]: the fold from +0 over
                      the slots p*lanes + j in increasing order (one fold per partial view, chained);
      normalize       exact: the same chain / rowsum * scale at every logical output: in line order
                      (phase_order.line_source, `loop.map_output_folds_lanes` [G, 1, line_rows, OW]) when line_rows,
                      else the gathered flat stage of the registered route (`normalize_stage`).
    `unroll` (0 = none) puts the advisory `loop.unroll_hint` count on each plane's fold of rowsum_partial.
    Returns (stages, allocations, scalars)."""
    from bench.kernelbench.l2.common import phase_order as PO
    from bench.kernelbench.l2.common.pipeline import buffer_contract
    rows, width = g.rows, g.out_plane
    L, S = PO.schedule(g, lanes)
    partial_chain = z + shift

    def term(e, views, word, row_element, lines):
        return G.emit_chain(e, views, [('given', word)] + partial_chain, row_element, width, lines)

    source, site, views = PO.partial_source('rowsum_partial', g, L, term, [('conv_bias', g.oc)], 'rowsum_p')
    outputs = {f'rowsum_p{p}' for p in range(8)}
    steps = []
    if unroll:
        # the outer loop at `site`, its lane loop after the row setup (the row element, the eight plane bases and
        # the output base), and the eight plane folds, the first eight instructions of the lane body
        setup = 2 + len(WV.PHASES)
        steps += [('loop.unroll_hint', [site, setup, p], [unroll], []) for p in range(len(WV.PHASES))]
    steps.append(('loop.map_output_folds', [site], [rows, L], []))
    partial = Stage('rowsum_partial', source,
                    buffer_contract([(w, n in outputs) for n, w in views.buffers], rows),
                    [n for n, _ in views.buffers] + [('scalar', 'rowsum_partial_outer')], steps)
    source, site, views = PO.final_source('rowsum_final', 8, L, T, rows, 'rowsum_p', 'rowsum')
    final = Stage('rowsum_final', source, buffer_contract([(w, n == 'rowsum') for n, w in views.buffers], rows // T),
                  [n for n, _ in views.buffers] + [('scalar', 'rowsum_final_outer')],
                  [('loop.map_output_folds', [site], [rows // T, T], [])])
    allocations = [Allocation(f'rowsum_p{p}', rows * L) for p in range(8)] + [Allocation('rowsum', rows)]
    if line_rows:
        def value(e, views, word, index, lines):
            return G.emit_chain(e, views, [('given', word)] + chain, index, width, lines)
        source, site, views = PO.line_source('normalize', g, value,
                                             [('conv_bias', g.oc), ('rowsum', rows), ('scale', g.oc)], 'out')
        lines_full = rows * g.out[0] * g.out[1]
        if lines_full % line_rows:
            raise ValueError('line_rows must divide the logical lines')
        normalize = Stage('normalize', source,
                          buffer_contract([(w, n == 'out') for n, w in views.buffers], lines_full),
                          [n for n, _ in views.buffers] + [('scalar', 'lines')],
                          [('loop.map_output_folds_lanes', [site],
                            [min(65535, lines_full // line_rows), 1, line_rows, g.out[2]], [])])
        scalar = 'lines'
    else:
        normalize = normalize_stage(g, chain, finish_block, vector)
        scalar = 'count'
    return [partial, final, normalize], allocations, scalar


def spec(batch=W38.BATCH, ic=W38.IC, oc=W38.OC, spatial=W38.SPATIAL, *, grid=GRID, pool_block=256, packet=256,
         finish_block=512, finish_vectorize=True, word_fixture=False, phase_order=0, phase_unroll=0, line_rows=0):
    """phase_order (#989; lanes per phase, default 0 = off): the phase-order tail (`phase_order_tail`); `packet` is
    then (8 lanes, steps), the slots and steps of pt38_certified_softmax. phase_unroll and line_rows only apply with
    it."""
    if not phase_order and (phase_unroll or line_rows):
        raise ValueError('phase_unroll and line_rows need phase_order')
    g = WV.extend(W38.geometry(batch, ic, oc, spatial))
    rows, width = g.rows, g.out_plane
    if phase_order:
        from bench.kernelbench.l2.common import phase_order as PO
        packet = 8 * PO.schedule(g, phase_order)[0]
    J = min(packet, max(1, width // 4))
    if width % J:
        raise ValueError('packets must divide the spatial row')
    K, T = width // J, min(32, oc)
    if rows % T or oc % T:
        raise ValueError('final row tiles must divide each complete batch')
    phases = WV.phase_convs(g)
    text, views, info = sources.window_pool('input_average_pool', rows=batch * ic, channels=ic,
                                          plane=tuple(spatial), window=(2, 2, 2), fold='sum', divisor=8.0)
    pool = Stage('pool', text, buffer_contract(views, batch * ic), ['x', 'pooled', ('scalar', 'rows_pool')],
                 [('loop.map_output_folds_tiled', info['map_site'],
                   [batch * ic, pool_block, -(-g.plane // pool_block)], ['static_launch'])])
    prefix = WV.phase_prefix(g, grid, source='pooled', source_stage=0, word_fixture=word_fixture)
    # workload.spec's constant-shift chain after its load
    z = [('add_channel', 'conv_bias', oc, width), ('hardtanh', *CLAMP)]
    shift = [('exp_minus', SHIFT)]
    partial = GatherFold('rowsum_partial', outer=rows, J=J, K=K, P=width, Q=1, S=J, reader=('chain', z + shift, width),
                         combine='sum', epilogue=('plain',), rows=rows, n=width, outputs=('rowsum_p',),
                         out_words=rows * J)
    partial.geometry, partial.outer_full = g, rows
    final = P.make_fold('rowsum_final', rows // T, J=T, K=J, P=T * J, Q=J, S=1,
                        reader=('views', [('rowsum_p', rows * J)]), combine='sum', epilogue=('plain',),
                        rows=rows, n=width, outputs=('rowsum',), out_words=rows)
    alloc = [Allocation('x', batch * ic * prod(spatial)), Allocation('w', g.weights), Allocation('conv_bias', oc),
             Allocation('scale', oc), Allocation('pooled', g.inputs)] + WV.phase_allocations(g)
    alloc += [Allocation('rowsum_p', rows * J), Allocation('rowsum', rows), Allocation('out', g.outputs)]
    sizes = {a.name: a.elements * 4 for a in alloc}
    tail = []
    for old in (P.fold_stage(partial, block=J), P.fold_stage(final, block=T)):
        bindings = [name for name, _, _ in old.buffers] + [('scalar', name) for name, _, _ in old.scalars]
        tail.append(Stage(old.name, old.source, old.contract(sizes), bindings, old.plan))
    chain = z + shift + [('div_row', 'rowsum', width), ('mul_channel', 'scale', oc, width)]
    vector = 0 if word_fixture else (4 if finish_vectorize else 0)
    last = 'count'
    if phase_order:
        tail, workspace, last = phase_order_tail(g, z, shift, chain, lanes=phase_order, unroll=phase_unroll,
                                                 line_rows=line_rows, finish_block=finish_block, vector=vector, T=T)
        alloc = alloc[:-3] + workspace + alloc[-1:]
    else:
        tail.append(normalize_stage(g, chain, finish_block, vector))
    if word_fixture:
        # the phase-order tail keeps its exact schedule in word fixtures (as #34's fused tail), so the small modeled
        # checks run the scheduled stages
        for stage in ([] if phase_order else tail) + [pool]:
            stage.steps = []
    s = PipelineSpec(alloc, [('rows_pool', 0), ('rows', 0), ('pixels', 0), ('rowsum_partial_outer', 0),
                             ('rowsum_final_outer', 0), (last, 0)], [pool] + prefix + tail)
    s.geometry, s.rows_capacity, s.spatial, s.packet, s.final_tile = g, rows, tuple(spatial), (J, K), T
    s.phases, s.mapping, s.constant_shift, s.folds = phases, MAPPING, True, ('rowsum',)
    s.phase_order, s.line_rows = phase_order, line_rows
    s.full = active(s, rows, batch)

    def consistent(v):
        complete = v['rowsum_partial_outer']
        tail_count = complete * (g.out[0] * g.out[1] if last == 'lines' else width)
        return (complete % T == 0 and v['rowsum_final_outer'] == complete // T and v[last] == tail_count
                and complete <= v['rows'] and v['pixels'] == tiles(v['rows'], oc) * g.plane and
                v['rows_pool'] >= tiles(v['rows'], oc) * ic)
    s.consistent = consistent
    return s


def active(s, rows, images, complete=None):
    g, T = s.geometry, s.final_tile
    complete = rows if complete is None else complete
    values = {'rows_pool': images * g.ic, 'rows': rows, 'pixels': tiles(rows, g.oc) * g.plane,
              'rowsum_partial_outer': complete, 'rowsum_final_outer': complete // T}
    if getattr(s, 'line_rows', 0):
        values['lines'] = complete * g.out[0] * g.out[1]
    else:
        values['count'] = complete * g.out_plane
    return values


def activities(s):
    g = s.geometry
    partial = active(s, min(g.rows, g.oc + 1), min(2, g.batches), g.oc)
    return [dict(s.full), partial, {k: 0 for k in s.full}]


def active_words(s, name, values):
    g = s.geometry
    if name == 'pooled':
        return values['rows_pool'] * g.plane
    if name == 'ndhwc':
        return values['pixels'] * g.ic
    if name.startswith('w') and name[1:].isdigit():
        return s.phases[int(name[1:])].weights
    if name.startswith('y') and name[1:].isdigit():
        return values['rows'] * s.phases[int(name[1:])].out_plane
    if name == 'rowsum_p':
        return values['rowsum_partial_outer'] * s.packet[0]
    if name.startswith('rowsum_p') and name[8:].isdigit():      # the phase-order partial views (lanes each)
        return values['rowsum_partial_outer'] * s.packet[0] // 8
    if name == 'rowsum':
        return values['rowsum_partial_outer']
    return values['rowsum_partial_outer'] * g.out_plane
