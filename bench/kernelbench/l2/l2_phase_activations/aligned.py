"""Registered aligned NHWC phase-pair pipeline for L2 #16 and #2 (the same transposed geometry)."""
from bench.kernelbench.l1.conv.conv_standard import nhwc, workload as standard
from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec, Stage, buffer_contract
from bench.kernelbench.l2.l2_conv_norm.workload import flat_stage, tiles
from bench.kernelbench.l2.gemm import stages as G
from bench.kernelbench.l2.l2_phase_activations import workload as W


def pad(g, elements, block, vector):
    h, w = g.spatial
    plane = (h + 1) * (w + 1)
    buffers = [('nhwc', g.inputs), ('x0', elements), ('x1', elements)]
    views = G.Views(buffers, ['count'])
    e = G.Emitter()
    body = [
        f'%pixel = arith.divui %i, {e.index(g.ic)} : index',
        f'%channel = arith.remui %i, {e.index(g.ic)} : index',
        f'%batch = arith.divui %pixel, {e.index(plane)} : index',
        f'%pos = arith.remui %pixel, {e.index(plane)} : index',
        f'%h = arith.divui %pos, {e.index(w + 1)} : index',
        f'%w = arith.remui %pos, {e.index(w + 1)} : index',
        f'%wh = arith.remui %h, {e.index(h)} : index',
        f'%ww = arith.remui %w, {e.index(w)} : index',
        f'%b_base = arith.muli %batch, {e.index(h * w)} : index',
        f'%h_off = arith.muli %wh, {e.index(w)} : index',
        '%row = arith.addi %b_base, %h_off : index',
        '%local = arith.addi %row, %ww : index',
        f'%base = arith.muli %local, {e.index(g.ic)} : index',
        '%addr = arith.addi %base, %channel : index',
        views.load('nhwc', '%addr', '%original'),
        f'%inside_h = arith.cmpi ult, %h, {e.index(h)} : index',
        f'%inside_w = arith.cmpi ult, %w, {e.index(w)} : index',
        '%inside = arith.andi %inside_h, %inside_w : i1',
        f'%word = arith.select %inside, %original, {e.f32(0.0)} : f32',
        views.store('x0', '%i', '%word'),
        views.store('x1', '%i', '%word'),
    ]
    stage = flat_stage('pad', views, e, body, ['nhwc', 'x0', 'x1'], 'padded_count', elements, block, vector)
    stage.contract = buffer_contract([(g.inputs, False), (elements, True), (elements, True)], elements)
    return stage


def pack_weight(g, d, hp, block):
    dest = f'w{hp}'
    views = G.Views([('w', g.weights), (dest, d.weights)], ['count'])
    e = G.Emitter()
    body = [
        f'%ic = arith.remui %i, {e.index(g.ic)} : index',
        f'%tap_row = arith.divui %i, {e.index(g.ic)} : index',
        f'%kw = arith.remui %tap_row, {e.index(2)} : index',
        f'%h_row = arith.divui %tap_row, {e.index(2)} : index',
        f'%kh = arith.remui %h_row, {e.index(d.kernel[0])} : index',
        f'%channel = arith.divui %h_row, {e.index(d.kernel[0])} : index',
        f'%oc = arith.remui %channel, {e.index(g.oc)} : index',
        f'%wp = arith.divui %channel, {e.index(g.oc)} : index',
        '%tw0 = arith.addi %wp, %kw : index',
        '%tw1 = arith.addi %tw0, %one : index',
        f'%tw = arith.remui %tw1, {e.index(3)} : index',
        f'%th0 = arith.addi %kh, {e.index(1 + hp)} : index',
        f'%th = arith.remui %th0, {e.index(3)} : index',
        f'%ic_base = arith.muli %ic, {e.index(g.oc)} : index',
        '%ic_oc = arith.addi %ic_base, %oc : index',
        f'%h_base = arith.muli %ic_oc, {e.index(3)} : index',
        '%h = arith.addi %h_base, %th : index',
        f'%w_base = arith.muli %h, {e.index(3)} : index',
        '%addr = arith.addi %w_base, %tw : index',
        f'%safe = arith.remui %addr, {e.index(g.weights)} : index',
        views.load('w', '%safe', '%original'),
        '%inside = arith.cmpi ule, %kw, %wp : index',
        f'%word = arith.select %inside, %original, {e.f32(0.0)} : f32',
        views.store(dest, '%i', '%word'),
    ]
    return flat_stage(f'pack{hp}', views, e, body, ['w', dest], f'weight{hp}_count', d.weights, block, 0)


def paired_conv(d, hp, grid, weight_producer, word_fixture, *, input_name=None, input_producer=1):
    flat = nhwc.flattened(d)
    bindings = [input_name or f'x{hp}', f'w{hp}', f'y{hp}', ('scalar', 'packed_rows')]
    if word_fixture:
        return Stage(f'pair{hp}', standard.source(flat), standard.contract(flat), bindings, [])
    return Stage(f'pair{hp}', standard.source(flat), standard.premised_contract(flat), bindings,
                 [(standard.PASS, [], [grid], [])], marker=b'%ktr_', policy=standard.POLICY,
                 producers=[{'stage': input_producer}, {'stage': weight_producer}, None, None])


def epilogue(g, pair, block, vector, problem=16):
    channel = [(name, g.oc) for name in W.INPUTS[problem][2:]]
    buffers = [('y0', pair[0].outputs), ('y1', pair[1].outputs), *channel, ('out', g.outputs)]
    views = G.Views(buffers, ['count'])
    e = G.Emitter()
    width = g.out[-1]
    body = [
        f'%row = arith.divui %i, {e.index(g.out_plane)} : index',
        f'%position = arith.remui %i, {e.index(g.out_plane)} : index',
        f'%h = arith.divui %position, {e.index(width)} : index',
        f'%w = arith.remui %position, {e.index(width)} : index',
        f'%hp = arith.remui %h, {e.index(2)} : index',
        f'%wp = arith.remui %w, {e.index(2)} : index',
        f'%qh = arith.divui %h, {e.index(2)} : index',
        f'%qw = arith.divui %w, {e.index(2)} : index',
        f'%b = arith.divui %row, {e.index(g.oc)} : index',
        f'%c = arith.remui %row, {e.index(g.oc)} : index',
        f'%r0 = arith.muli %b, {e.index(2 * g.oc)} : index',
        f'%r1 = arith.muli %wp, {e.index(g.oc)} : index',
        '%r2 = arith.addi %r0, %r1 : index',
        '%packed_row = arith.addi %r2, %c : index',
        f'%h_off = arith.muli %qh, {e.index(width // 2)} : index',
        '%within = arith.addi %h_off, %qw : index',
        '%first = arith.cmpi eq, %hp, %zero : index',
        f'%base0 = arith.muli %packed_row, {e.index(pair[0].out_plane)} : index',
        '%address0 = arith.addi %base0, %within : index',
        views.load('y0', '%address0', '%word0'),
        f'%base1 = arith.muli %packed_row, {e.index(pair[1].out_plane)} : index',
        '%address1 = arith.addi %base1, %within : index',
        views.load('y1', '%address1', '%word1'),
        '%conv = arith.select %first, %word0, %word1 : f32',
    ]
    if problem == 2:
        body.extend([views.load('b0', '%c', '%bias0'), views.load('bias', '%c', '%bias1')])
        result = W.clamp2_tail(e, '%conv', '%bias0', '%bias1', body)
    else:
        body.extend([views.load('b0', '%c', '%bias'), '%biased = arith.addf %conv, %bias : f32'])
        chain = [('given', '%biased'), ('mish',), ('add', W.ADD), ('hardtanh', *W.LIMITS), ('mul', W.SCALE)]
        result = G.emit_chain(e, views, chain, '%i', g.out_plane, body)
    body.append(views.store('out', '%i', result))
    return flat_stage('out', views, e, body, [name for name, _ in buffers], 'count', g.outputs, block, vector)


def spec(problem=16, batch=None, spatial=None, ic=W.CHANNELS, oc=W.CHANNELS, *, grid=None, block=128, vector=4,
         dual=True, word_fixture=False):
    if problem not in (2, 16) or not dual:
        raise ValueError('the aligned #2/#16 pipeline pads both input views')
    if word_fixture:
        vector = 0
    g = W.spec(problem, batch=batch, spatial=spatial, ic=ic, oc=oc).geometry
    dims = tuple(n + 1 for n in g.spatial)
    pair = [standard.Conv(g.batches * 2 * oc, 2 * oc, ic, dims, (kh, 2)) for kh in (1, 2)]
    d = pair[0]
    selected_grid = 215 if grid is None else grid
    layout = standard.Conv(g.rows, g.oc, g.ic, g.spatial, (1, 1))
    transpose_steps = [] if word_fixture else [(nhwc.TRANSPOSE_PASS, [], [128, nhwc.transpose_grid(layout)], [])]
    stages = [
        Stage('transpose', nhwc.transpose_source(layout), nhwc.transpose_contract(layout),
              ['x', 'nhwc', ('scalar', 'pixels')], transpose_steps),
        pad(g, d.inputs, block, 0 if word_fixture else 4),
        pack_weight(g, pair[0], 0, block),
        paired_conv(pair[0], 0, selected_grid, 2, word_fixture),
        pack_weight(g, pair[1], 1, block),
        paired_conv(pair[1], 1, selected_grid, 4, word_fixture),
        epilogue(g, pair, block, vector, problem),
    ]
    allocations = [Allocation('x', g.inputs), Allocation('w', g.weights),
                   *(Allocation(name, g.oc) for name in W.INPUTS[problem][2:]), Allocation('nhwc', g.inputs), Allocation('x0', d.inputs), Allocation('x1', d.inputs)]
    for hp, p in enumerate(pair):
        allocations.extend([Allocation(f'w{hp}', p.weights), Allocation(f'y{hp}', p.outputs)])
    allocations.append(Allocation('out', g.outputs))
    scalars = ('count', 'pixels', 'padded_count', 'packed_rows', 'weight0_count', 'weight1_count')
    s = PipelineSpec(allocations, [(name, 0) for name in scalars], stages)
    s.problem, s.geometry, s.pairs, s.rows_capacity = problem, g, pair, g.rows
    s.full = active(s, g.rows, g.outputs)
    def consistent(values):
        images, remainder = divmod(values['packed_rows'], d.oc)
        rows = images * g.oc
        return (remainder == 0 and values['count'] <= rows * g.out_plane and
                values == active(s, rows, values['count']))

    s.consistent = consistent
    return s


def active(s, rows, count):
    images = tiles(rows, s.geometry.oc)
    d = s.pairs[0]
    pixels = images * s.geometry.plane
    return dict(count=count, pixels=pixels, padded_count=images * d.plane * d.ic, packed_rows=images * d.oc,
                weight0_count=s.pairs[0].weights if rows else 0, weight1_count=s.pairs[1].weights if rows else 0)


def activities(s):
    g = s.geometry
    rows = min(g.oc + 1, g.rows)
    return [dict(s.full), active(s, rows, rows * g.out_plane - 1), active(s, 0, 0)]


def active_words(s, name, values):
    if name == 'out':
        return values['count']
    if name == 'nhwc':
        return values['pixels'] * s.geometry.ic
    if name in ('x0', 'x1'):
        return values['padded_count']
    hp = int(name[-1])
    if name.startswith('w'):
        return values[f'weight{hp}_count']
    return values['packed_rows'] * s.pairs[hp].out_plane
