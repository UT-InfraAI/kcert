"""Checked direct phases and channel softmax for KernelBench Level 2 #91."""
import re

from bench.kernelbench.l1.conv.conv_standard import nhwc, workload as C
from bench.kernelbench.l2.l2_91 import workload as W
from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec, Stage, buffer_contract
from bench.kernelbench.l2.common.reductions import EXP
from bench.kernelbench.l2.l2_conv_norm.workload import flat_stage, tiles
from bench.kernelbench.l2.gemm import stages as G
from bench.kernelbench.l2.l2_phase_gelu import aligned as A
from bench.kernelbench.l2.l2_softmax_tf32 import stages as S

PHASES = ((0, 0), (0, 1), (1, 0), (1, 1))


def phase_shape(g):
    return tuple((n + 1) // 2 for n in g.out)


def direct_gather(g, d, block, vector):
    """One NCHW-to-NHWC gather with a zero border starting at (1, 1)."""
    stage = A.gather(g, d, [0], block, vector)
    text = stage.source.decode()
    for axis, extent in zip(('h', 'w'), g.spatial):
        needle = f'%safe_{axis} = arith.remui %{axis},'
        line = next(v for v in text.splitlines() if needle in v)
        constant = f'%shared_{axis}_offset = arith.constant {extent - 1} : index'
        shifted = f'%shared_{axis} = arith.addi %{axis}, %shared_{axis}_offset : index'
        text = text.replace(line, '        ' + constant + '\n        ' + shifted + '\n' +
                            line.replace(f'%{axis},', f'%shared_{axis},'))
        needle = f'%inside_{axis} = arith.cmpi ult, %{axis},'
        line = next(v for v in text.splitlines() if needle in v)
        replaced = line.replace(f'%inside_{axis}', f'%shared_hi_{axis}')
        upper = f'%shared_{axis}_upper = arith.constant {extent + 1} : index'
        replaced = replaced[:replaced.index(f'%{axis},') + len(axis) + 2] + f' %shared_{axis}_upper : index'
        lower = f'%shared_lo_{axis} = arith.cmpi uge, %{axis}, %one : index'
        inside = f'%inside_{axis} = arith.andi %shared_lo_{axis}, %shared_hi_{axis} : i1'
        text = text.replace(line, '        ' + upper + '\n' + replaced + '\n        ' + lower + '\n        ' + inside)
    stage.source = text.encode()
    stage.name = 'gather'
    return stage


def pack_weights(g, d, block):
    names = [f'w{j}' for j in range(4)]
    views = G.Views([('w', g.weights)] + [(n, d.weights) for n in names], ['count'])
    e = G.Emitter()
    k = e.index
    body = [
        f'%ic = arith.remui %i, {k(g.ic)} : index',
        f'%t = arith.divui %i, {k(g.ic)} : index',
        f'%kw = arith.remui %t, {k(2)} : index',
        f'%hr = arith.divui %t, {k(2)} : index',
        f'%kh = arith.remui %hr, {k(2)} : index',
        f'%oc = arith.divui %hr, {k(2)} : index',
        f'%kb_h = arith.muli %kh, {k(2)} : index',
        f'%kb_w = arith.muli %kw, {k(2)} : index',
        f'%cb = arith.muli %ic, {k(g.oc)} : index',
        '%co = arith.addi %cb, %oc : index',
        f'%base = arith.muli %co, {k(16)} : index',
    ]
    for j, (rh, rw) in enumerate(PHASES):
        # Addition and modulo keep all admitted index intermediates nonnegative.
        body += [
            f'%th0{j} = arith.addi %kb_h, {k(3-rh)} : index',
            f'%th{j} = arith.remui %th0{j}, {k(4)} : index',
            f'%tw0{j} = arith.addi %kb_w, {k(3-rw)} : index',
            f'%tw{j} = arith.remui %tw0{j}, {k(4)} : index',
            f'%hb{j} = arith.muli %th{j}, {k(4)} : index',
            f'%row{j} = arith.addi %base, %hb{j} : index',
            f'%addr{j} = arith.addi %row{j}, %tw{j} : index',
            views.load('w', f'%addr{j}', f'%word{j}'),
            views.store(f'w{j}', '%i', f'%word{j}'),
        ]
    stage = flat_stage('pack_weights', views, e, body, ['w', *names], 'weights', d.weights, block, 0)
    stage.contract = buffer_contract([(g.weights, False)]+[(d.weights, True)]*4, d.weights)
    return stage


def statistics(g, d, j, block, unroll):
    rh, rw = PHASES[j]
    height, width = phase_shape(g)
    plane = height * width
    text, views, site = S.channel_statistics(g.batches, g.oc, plane)
    text = text.decode()
    name = f'statistics{j}'
    text = text.replace('@channel_statistics(', f'@{name}(')
    text = text.replace(f'memref<{g.rows * plane}xf32>', f'memref<{d.outputs}xf32>')
    text = text.replace(f'memref<{g.batches * plane}xf32>', f'memref<{g.batches * plane * 4}xf32>')
    text = text.replace('        %stat_base = arith.muli %r, %plane : index',
                        f'        %stats_pitch = arith.constant {4 * plane} : index\n'
                        f'        %stats_offset = arith.constant {j * plane} : index\n'
                        '        %stat_batch = arith.muli %r, %stats_pitch : index\n'
                        '        %stat_base = arith.addi %stat_batch, %stats_offset : index')
    header = f'''          %phase_width = arith.constant {width} : index
          %phase_pitch = arith.constant {d.out[-1]} : index
          %phase_plane = arith.constant {d.out_plane} : index
          %phase_shift = arith.constant {rh * d.out[-1] + rw} : index
          %phase_h = arith.divui %column, %phase_width : index
          %phase_w = arith.remui %column, %phase_width : index
          %phase_hbase = arith.muli %phase_h, %phase_pitch : index
          %phase_position0 = arith.addi %phase_hbase, %phase_w : index
          %phase_position = arith.addi %phase_position0, %phase_shift : index
          %first_channel = arith.muli %r, %channels : index
'''
    marker = '          %maximum = scf.for'
    text = text.replace(marker, header + marker)
    text = text.replace('            %offset = arith.muli %k, %plane : index\n'
                        '            %index = arith.addi %column_base, %offset : index',
                        '            %channel = arith.addi %first_channel, %k : index\n'
                        '            %channel_base = arith.muli %channel, %phase_plane : index\n'
                        '            %index = arith.addi %channel_base, %phase_position : index')
    start = text.index('          %maximum = scf.for')
    end = text.index('          %sum = scf.for', start)
    text = text[:start] + '          %maximum = arith.constant 1.0 : f32\n' + text[end:]
    text = text.replace(EXP, ' {kcert.arithmetic = "fp32-exp-hw/v1"}')
    text = text.replace('          memref.store %sum, %sums',
                        '          %reciprocal_one = arith.constant 1.0 : f32\n'
                        '          %reciprocal = arith.divf %reciprocal_one, %sum '
                        '{kcert.arithmetic = "fp32-div-hw/v1"} : f32\n'
                        '          memref.store %reciprocal, %sums')
    text = re.sub(r'%maxima: memref<\d+xf32>, ', '', text, count=1)
    text = re.sub(r'^ +memref.store %maximum, %maxima.*\n', '', text, flags=re.MULTILINE)
    views = [(d.outputs, False), (g.oc, False), (g.batches * plane * 4, True)]
    bindings = [f'y{j}', 'conv_bias', 'sums', ('scalar', 'batches')]
    steps = [('loop.unroll_hint', [site[0], 5, 13], [unroll], [])] if unroll else []
    steps += [('loop.map_output_folds_tiled', site, [g.batches, block, tiles(plane, block)], ['static_launch'])]
    return Stage(name, text.encode(), buffer_contract(views, g.batches),
                 bindings, steps)


def sigmoid_coefficients(g):
    """Precompute the sigmoid value and the coefficients in powers of softmax."""
    names = ['sigmoid_base', 'sigmoid_linear', 'sigmoid_quadratic']
    buffers = [(n, g.oc) for n in ['bias', *names]]
    views = G.Views(buffers, ['count'])
    e = G.Emitter()
    one, two, negative_two = (e.f32(x) for x in (1., 2., -2.))
    body = [
        views.load('bias', '%i', '%bias_word'),
        f'%negative = arith.mulf %bias_word, {negative_two} : f32',
        '%exponential = math.exp %negative {kcert.arithmetic = "fp32-exp-hw/v1"} : f32',
        f'%denom = arith.addf {one}, %exponential : f32',
        f'%base = arith.divf {one}, %denom {{kcert.arithmetic = "fp32-div-hw/v1"}} : f32',
        f'%complement = arith.subf {one}, %base : f32',
        f'%twice = arith.mulf %base, {two} : f32',
        '%linear = arith.mulf %twice, %complement : f32',
        f'%curvature = arith.subf {one}, %twice : f32',
        '%quadratic = arith.mulf %linear, %curvature : f32',
        *(views.store(name, '%i', '%' + name.removeprefix('sigmoid_')) for name in names),
    ]
    stage = flat_stage('sigmoid_coefficients', views, e, body, [name for name, _ in buffers],
                       'count', g.oc, 128, 0)
    stage.bindings[-1] = ('index', g.oc)
    stage.contract = buffer_contract([(g.oc, False)] + [(g.oc, True)] * len(names), g.oc)
    return stage


def finish(g, d, block):
    buffers = [(f'y{j}', d.outputs) for j in range(4)]
    buffers.append(('conv_bias', g.oc))
    channels = ('sigmoid_base', 'sigmoid_linear', 'sigmoid_quadratic')
    buffers.extend((name, g.oc) for name in channels)
    h, w = phase_shape(g)
    plane = h * w
    buffers.extend([('sums', g.batches * 4 * plane), ('out', g.outputs)])
    views = G.Views(buffers, ['rows', 'count'])
    e = G.Emitter()
    k = e.index
    body = [
        f'%row = arith.divui %i, {k(g.out_plane)} : index',
        f'%position = arith.remui %i, {k(g.out_plane)} : index',
        f'%batch = arith.divui %row, {k(g.oc)} : index',
        f'%channel = arith.remui %row, {k(g.oc)} : index',
        f'%h = arith.divui %position, {k(g.out[-1])} : index',
        f'%w = arith.remui %position, {k(g.out[-1])} : index',
        f'%qh = arith.divui %h, {k(2)} : index',
        f'%qw = arith.divui %w, {k(2)} : index',
        f'%rh = arith.remui %h, {k(2)} : index',
        f'%rw = arith.remui %w, {k(2)} : index',
        f'%even_h = arith.cmpi eq, %rh, {k(0)} : index',
        f'%even_w = arith.cmpi eq, %rw, {k(0)} : index',
        f'%h0 = arith.addi %rh, {k(1)} : index',
        f'%w0 = arith.addi %rw, {k(1)} : index',
        f'%pick_h0 = arith.remui %h0, {k(2)} : index',
        f'%pick_w0 = arith.remui %w0, {k(2)} : index',
        f'%channel_base = arith.muli %row, {k(d.out_plane)} : index',
        f'%height_base = arith.muli %qh, {k(d.out[-1])} : index',
        '%phase_row = arith.addi %channel_base, %height_base : index',
        '%phase_index = arith.addi %phase_row, %qw : index',
    ]
    body.extend([
        f'%value = scf.for %once = %zero to %one step %one iter_args(%old = {e.f32(0.)}) -> (f32) {{',
        '  %chosen_height = scf.if %even_h -> (f32) {',
    ])
    for rh in range(2):
        if rh:
            body.append('  } else {')
        body.append(f'    %chosen_width{rh} = scf.if %even_w -> (f32) {{')
        for rw in range(2):
            j = 2 * rh + rw
            if rw:
                body.append('    } else {')
            body.extend([
                f'      %phase_offset{j} = arith.addi %phase_index, {k(rh * d.out[-1] + rw)} : index',
                '      ' + views.load(f'y{j}', f'%phase_offset{j}', f'%phase_word{j}'),
                f'      scf.yield %phase_word{j} : f32',
            ])
        body.extend(['    }', f'    scf.yield %chosen_width{rh} : f32'])
    body.extend(['  }', '  scf.yield %chosen_height : f32', '}'])
    body.extend([
        f'%stats_batch = arith.muli %batch, {k(4)} : index',
        f'%stats_hphase = arith.muli %rh, {k(2)} : index',
        '%stats_phase = arith.addi %stats_hphase, %rw : index',
        '%stats_plane = arith.addi %stats_batch, %stats_phase : index',
        f'%stats_base = arith.muli %stats_plane, {k(plane)} : index',
        f'%stats_row = arith.muli %qh, {k(w)} : index',
        '%stats_position = arith.addi %stats_row, %qw : index',
        '%stats_index = arith.addi %stats_base, %stats_position : index',
        f'%maximum = arith.addf {e.f32(1.)}, {e.f32(0.)} : f32',
        views.load('sums', '%stats_index', '%total'),
    ])
    body.extend([
        views.load('conv_bias', '%channel', '%cb'),
        '%biased = arith.addf %value, %cb : f32',
        '%shifted = arith.subf %biased, %maximum : f32',
        '%exp = math.exp %shifted  {kcert.arithmetic = "fp32-exp-hw/v1"} : f32',
        '%softmax = arith.mulf %exp, %total : f32',
        *(views.load(n, '%channel', '%' + n + '_word') for n in channels),
        '%sigmoid_slope = math.fma %sigmoid_quadratic_word, %softmax, %sigmoid_linear_word : f32',
        '%sigmoid = math.fma %sigmoid_slope, %softmax, %sigmoid_base_word : f32',
        views.store('out', '%i', '%sigmoid'),
    ])
    stride = k(g.out_plane)
    group_tiles = tiles(g.out_plane, block)
    groups = min(g.rows, 65535 // group_tiles)
    root = e.root()
    loop = f"""      scf.for %row = %zero to %rows step %one {{
        %output_row = arith.muli %row, {stride} : index
        scf.for %position = %zero to {stride} step %one {{
          %i = arith.addi %output_row, %position : index
{G.indent(body[2:], 10)}        }}
      }}
"""
    contract = buffer_contract([(n, name == 'out') for name, n in buffers], g.rows)
    contract['scalars'].append({'argument': len(buffers) + 1, 'lower': 0, 'upper': g.outputs})
    return Stage('finish', G.function('finish', views, root, loop), contract,
                 [*(name for name, _ in buffers), ('scalar', 'rows'), ('scalar', 'count')],
                 [('loop.map_output_folds_tiled', [len(root)], [groups, block, group_tiles],
                   ['static_launch'])])


def spec(batch=W.BATCH, spatial=W.SPATIAL, ic=W.IC, oc=W.OC, *, grid=108, block=128,
         stats_block=128, finish_block=128, stats_unroll=8, vector=4, word_fixture=False):
    g = W.geometry(batch, ic, oc, spatial)
    h, w = phase_shape(g)
    # Both parity offsets fit in the spare row and the even-width output view.
    d = C.Conv(g.rows, oc, ic, (h + 2, 2 * tiles(w + 1, 2) + 1), (2, 2))
    flat = nhwc.flattened(d)
    gather = direct_gather(g, d, block, 0 if word_fixture else vector)
    gather.name = 'gather_inputs'
    gather.bindings[-1] = ('scalar', 'pixels')
    stages = [gather, pack_weights(g, d, block)]
    alloc = [Allocation('x', g.inputs), Allocation('w', g.weights), Allocation('conv_bias', oc),
             Allocation('bias', oc), Allocation('x0', d.inputs)]
    alloc.extend(Allocation(f'w{j}', d.weights) for j in range(4))
    alloc.extend(Allocation(f'y{j}', d.outputs) for j in range(4))
    alloc.extend([Allocation('out', g.outputs), Allocation('sums', 4*g.batches*h*w)])
    alloc.extend(Allocation(f'sigmoid_{name}', oc) for name in ('base', 'linear', 'quadratic'))
    for j in range(4):
        args = ['x0', f'w{j}', f'y{j}', ('scalar', 'rows')]
        if word_fixture:
            stages.append(Stage(f'run{j}', C.source(flat), C.contract(flat), args))
        else:
            stages.append(Stage(f'run{j}', C.source(flat), C.premised_contract(flat), args,
                                [('contraction.tf32_row_packed', [], [grid], [])], marker=b'%ktr_g0',
                                policy=C.POLICY, producers=[{'stage': 0}, {'stage': 1}, None, None]))
    stages.extend(statistics(g, d, j, stats_block, stats_unroll) for j in range(4))
    stages.extend([sigmoid_coefficients(g), finish(g, d, finish_block)])
    scalars = [(n, 0) for n in ('pixels', 'weights', 'rows', 'count', 'batches')]
    s = PipelineSpec(alloc, scalars, stages)
    s.problem, s.geometry, s.direct, s.rows_capacity = 91, g, d, g.rows
    s.full = active(s, g.batches)
    s.consistent = lambda values: values == active(s, values['batches'])
    return s


def active(s, batches):
    g, d = s.geometry, s.direct
    return dict(pixels=batches*d.plane*g.ic, weights=d.weights if batches else 0,
                rows=batches*g.oc, count=batches*g.oc*g.out_plane, batches=batches)


def activities(s):
    return [dict(s.full), active(s, min(1, s.geometry.batches)), active(s, 0)]


def active_words(s, name, values):
    g, d = s.geometry, s.direct
    if name == 'x0':
        return values['pixels']
    if name.startswith('w'):
        return values['weights']
    if name.startswith('y'):
        return values['rows'] * d.out_plane
    if name == 'out':
        return values['count']
    if name.startswith('sigmoid_'):
        return g.oc
    h, w = phase_shape(g)
    return values['batches'] * 4 * h * w


def concurrent_buffers_disjoint(spec, caller):
    """Concurrent writes need separation across stages as well as within each stage."""
    writes = ('sums', *(f'y{j}' for j in range(4)))
    reads = ('x0', 'conv_bias', *(f'w{j}' for j in range(4)))
    allocations = {a['identity']: a for a in caller['allocations']}
    ranges = {}
    for name in (*writes, *reads):
        argument = caller['arguments'][spec.index[name]]
        allocation = allocations[argument['allocation']]
        start = allocation['base'] + 4 * argument.get('offset', 0)
        ranges[name] = start, start + spec.size(name)
    for name in writes:
        lo, hi = ranges[name]
        for other, (other_lo, other_hi) in ranges.items():
            if other != name and lo < other_hi and other_lo < hi:
                return False
    return True


def pipeline_runner(torch, resident):
    """Order a phase and its inverse-sum fold in one stream.

    Each phase writes its own contraction and statistics slice. The parent
    joins all four streams before the finish consumes any of the results.
    """
    if not concurrent_buffers_disjoint(resident.spec, resident.caller(resident.values)):
        raise ValueError('the concurrent phase buffers overlap')
    streams = [torch.cuda.Stream() for _ in PHASES]

    def run():
        parent = torch.cuda.current_stream()
        resident.launch_stage(0)
        resident.launch_stage(1)
        for j, stream in enumerate(streams):
            stream.wait_stream(parent)
            with torch.cuda.stream(stream):
                resident.launch_stage(j + 2)
                resident.launch_stage(j + 6)
        for stream in streams:
            parent.wait_stream(stream)
        resident.launch_stage(10)
        resident.launch_stage(11)

    return run
