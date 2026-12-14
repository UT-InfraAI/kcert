"""Four registered direct NHWC contractions with exact layout and tails."""
from bench.kernelbench.l1.conv.conv_standard import nhwc, workload as standard
from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec, Stage, buffer_contract
from bench.kernelbench.l2.l2_conv_norm.workload import flat_stage, tiles
from bench.kernelbench.l2.gemm import stages as G
from bench.kernelbench.l2.l2_phase_gelu import workload as W


def pad(g, d, indices, block, vector, origin):
    h, w = g.spatial
    dw = d.spatial[-1]
    outputs = [f'x{j}' for j in indices]
    views = G.Views([('nhwc', g.inputs), *((name, d.inputs) for name in outputs)], ['count'])
    e = G.Emitter()
    body = [
        f'%pixel = arith.divui %i, {e.index(g.ic)} : index',
        f'%ic = arith.remui %i, {e.index(g.ic)} : index',
        f'%batch = arith.divui %pixel, {e.index(d.plane)} : index',
        f'%pos = arith.remui %pixel, {e.index(d.plane)} : index',
        f'%h = arith.divui %pos, {e.index(dw)} : index',
        f'%w = arith.remui %pos, {e.index(dw)} : index',
        f'%src_h = arith.addi %h, {e.index((h - origin) % h)} : index',
        f'%src_w = arith.addi %w, {e.index((w - origin) % w)} : index',
        f'%safe_h = arith.remui %src_h, {e.index(h)} : index',
        f'%safe_w = arith.remui %src_w, {e.index(w)} : index',
        f'%b_base = arith.muli %batch, {e.index(g.plane)} : index',
        f'%h_base = arith.muli %safe_h, {e.index(w)} : index',
        '%row = arith.addi %b_base, %h_base : index',
        '%pos_src = arith.addi %row, %safe_w : index',
        f'%base = arith.muli %pos_src, {e.index(g.ic)} : index',
        '%addr = arith.addi %base, %ic : index',
        views.load('nhwc', '%addr', '%original'),
        f'%lower_h = arith.cmpi uge, %h, {e.index(origin)} : index',
        f'%lower_w = arith.cmpi uge, %w, {e.index(origin)} : index',
        f'%upper_h = arith.cmpi ult, %h, {e.index(h + origin)} : index',
        f'%upper_w = arith.cmpi ult, %w, {e.index(w + origin)} : index',
        '%valid_h = arith.andi %lower_h, %upper_h : i1',
        '%valid_w = arith.andi %lower_w, %upper_w : i1',
        '%inside = arith.andi %valid_h, %valid_w : i1',
        f'%word = arith.select %inside, %original, {e.f32(0.0)} : f32',
        *(views.store(dest, '%i', '%word') for dest in outputs),
    ]
    key = 'pad' if len(indices) > 1 else f'pad{indices[0]}'
    stage = flat_stage(key, views, e, body, ['nhwc', *outputs], f'{key}_count', d.inputs, block, vector)
    stage.contract = buffer_contract([(g.inputs, False), *((d.inputs, True) for _ in outputs)], d.inputs)
    return stage


def gather(g, d, indices, block, vector):
    """#36: one stage gathers the NCHW input into equal bottom/right padded NHWC views, one per phase."""
    h, w = g.spatial
    dw = d.spatial[-1]
    outputs = [f'x{j}' for j in indices]
    views = G.Views([('x', g.inputs), *((name, d.inputs) for name in outputs)], ['count'])
    e = G.Emitter()
    body = [
        f'%pixel = arith.divui %i, {e.index(g.ic)} : index',
        f'%ic = arith.remui %i, {e.index(g.ic)} : index',
        f'%batch = arith.divui %pixel, {e.index(d.plane)} : index',
        f'%pos = arith.remui %pixel, {e.index(d.plane)} : index',
        f'%h = arith.divui %pos, {e.index(dw)} : index',
        f'%w = arith.remui %pos, {e.index(dw)} : index',
        f'%safe_h = arith.remui %h, {e.index(h)} : index',
        f'%safe_w = arith.remui %w, {e.index(w)} : index',
        f'%image = arith.muli %batch, {e.index(g.ic * g.plane)} : index',
        f'%channel = arith.muli %ic, {e.index(g.plane)} : index',
        '%plane = arith.addi %image, %channel : index',
        f'%row = arith.muli %safe_h, {e.index(w)} : index',
        '%row_base = arith.addi %plane, %row : index',
        '%addr = arith.addi %row_base, %safe_w : index',
        views.load('x', '%addr', '%original'),
        f'%inside_h = arith.cmpi ult, %h, {e.index(h)} : index',
        f'%inside_w = arith.cmpi ult, %w, {e.index(w)} : index',
        '%inside = arith.andi %inside_h, %inside_w : i1',
        f'%word = arith.select %inside, %original, {e.f32(0.0)} : f32',
        *(views.store(dest, '%i', '%word') for dest in outputs),
    ]
    name = 'gather' + ''.join(map(str, indices))
    stage = flat_stage(name, views, e, body, ['x', *outputs], name + '_count', d.inputs, block, vector)
    stage.contract = buffer_contract([(g.inputs, False), *((d.inputs, True) for _ in outputs)], d.inputs)
    return stage


def gather_padded(g, d, block, vector, origin=1):
    """#93 direct input: one stage gathers the NCHW input into the shared NHWC view with `origin` leading +0
    rows and columns and +0 trailing padding. The word at view position (h, w) is input (h - origin, w - origin)
    when that is inside the image, and +0 otherwise. The arithmetic is index-only."""
    h, w = g.spatial
    dw = d.spatial[-1]
    views = G.Views([('x', g.inputs), ('x0', d.inputs)], ['count'])
    e = G.Emitter()
    body = [
        f'%pixel = arith.divui %i, {e.index(g.ic)} : index',
        f'%ic = arith.remui %i, {e.index(g.ic)} : index',
        f'%batch = arith.divui %pixel, {e.index(d.plane)} : index',
        f'%pos = arith.remui %pixel, {e.index(d.plane)} : index',
        f'%h = arith.divui %pos, {e.index(dw)} : index',
        f'%w = arith.remui %pos, {e.index(dw)} : index',
        f'%src_h = arith.addi %h, {e.index((h - origin) % h)} : index',
        f'%src_w = arith.addi %w, {e.index((w - origin) % w)} : index',
        f'%safe_h = arith.remui %src_h, {e.index(h)} : index',
        f'%safe_w = arith.remui %src_w, {e.index(w)} : index',
        f'%image = arith.muli %batch, {e.index(g.ic * g.plane)} : index',
        f'%channel = arith.muli %ic, {e.index(g.plane)} : index',
        '%plane = arith.addi %image, %channel : index',
        f'%row = arith.muli %safe_h, {e.index(w)} : index',
        '%row_base = arith.addi %plane, %row : index',
        '%addr = arith.addi %row_base, %safe_w : index',
        views.load('x', '%addr', '%original'),
        f'%lower_h = arith.cmpi uge, %h, {e.index(origin)} : index',
        f'%lower_w = arith.cmpi uge, %w, {e.index(origin)} : index',
        f'%upper_h = arith.cmpi ult, %h, {e.index(h + origin)} : index',
        f'%upper_w = arith.cmpi ult, %w, {e.index(w + origin)} : index',
        '%valid_h = arith.andi %lower_h, %upper_h : i1',
        '%valid_w = arith.andi %lower_w, %upper_w : i1',
        '%inside = arith.andi %valid_h, %valid_w : i1',
        f'%word = arith.select %inside, %original, {e.f32(0.0)} : f32',
        views.store('x0', '%i', '%word'),
    ]
    stage = flat_stage('gather', views, e, body, ['x', 'x0'], 'pad_count', d.inputs, block, vector)
    stage.contract = buffer_contract([(g.inputs, False), (d.inputs, True)], d.inputs)
    return stage


def tiled_interleave(g, d, block, groups, unroll, conditional_load):
    """Publish one full output plane per row, with one thread owning each position."""
    w, pw = g.out[-1], d.out[-1]
    buffers = [(f'y{j}', d.outputs) for j in range(4)] + [('b0', g.oc), ('out', g.outputs)]
    # The caller's count must match the complete planes written by the tail.
    views = G.Views(buffers, ['rows', 'count'])
    e = G.Emitter()
    setup = [f'%phase_plane = arith.muli %r, {e.index(d.out_plane)} : index',
             f'%oc = arith.remui %r, {e.index(g.oc)} : index',
             f'%out_base = arith.muli %r, {e.index(g.out_plane)} : index']
    columns = g.out_plane
    shape = [f'%h = arith.divui %column, {e.index(w)} : index',
             f'%w = arith.remui %column, {e.index(w)} : index',
             f'%hq = arith.divui %h, {e.index(2)} : index',
             f'%wq = arith.divui %w, {e.index(2)} : index',
             f'%hr = arith.remui %h, {e.index(2)} : index',
             f'%wr = arith.remui %w, {e.index(2)} : index',
             f'%h_base = arith.muli %hq, {e.index(pw)} : index',
             '%phase_row = arith.addi %phase_plane, %h_base : index',
             '%addr = arith.addi %phase_row, %wq : index',
             f'%even_h = arith.cmpi eq, %hr, {e.index(0)} : index',
             f'%even_w = arith.cmpi eq, %wr, {e.index(0)} : index']
    body = list(shape)
    if conditional_load:
        body.extend([
            f'%word = scf.for %read = %zero to %one step %one iter_args(%initial = {e.f32(0.)}) -> (f32) {{',
            '  %by_height = scf.if %even_h -> (f32) {',
        ])
        for hphase in range(2):
            if hphase:
                body.append('  } else {')
            body.append(f'    %by_width{hphase} = scf.if %even_w -> (f32) {{')
            for wphase in range(2):
                j = 2 * hphase + wphase
                if wphase:
                    body.append('    } else {')
                body.extend([
                    '      ' + views.load(f'y{j}', '%addr', f'%phase{j}'),
                    f'      scf.yield %phase{j} : f32',
                ])
            body.extend(['    }', f'    scf.yield %by_width{hphase} : f32'])
        body.extend(['  }', '  scf.yield %by_height : f32', '}'])
    else:
        body.extend(views.load(f'y{j}', '%addr', f'%phase{j}') for j in range(4))
        body.extend(['%even = arith.select %even_w, %phase0, %phase1 : f32',
                     '%odd = arith.select %even_w, %phase2, %phase3 : f32'])
    body.append(views.load('b0', '%oc', '%bias'))
    if not conditional_load:
        body.append('%word = arith.select %even_h, %even, %odd : f32')
    biased = e.fresh('biased')
    body.append(f'{biased} = arith.addf %word, %bias : f32')
    tail = [('add', W.ADD), ('minimum', 0.0), ('gelu',), ('mul', W.MULTIPLY)]
    result = G.emit_chain(e, views, [('given', biased), *tail], '%column', columns, body)
    body.extend(['%out_idx0 = arith.addi %out_base, %column : index', views.store('out', '%out_idx0', result)])
    column_bound = e.index(columns)
    root = e.root()
    loop = f"""      scf.for %r = %zero to %rows step %one {{
{G.indent(setup, 8)}        scf.for %column = %zero to {column_bound} step %one {{
{G.indent(body, 10)}        }}
      }}
"""
    source = G.function('interleave', views, root, loop)
    steps = []
    if unroll:
        if conditional_load:
            # The registered unroll pass excludes loops with a conditional read.
            hint = f'      }} {{loop_annotation = #llvm.loop_annotation<unroll = <count = {unroll} : i32>>}}'
            source = source.replace(b'      }\n      gpu.return', hint.encode() + b'\n      gpu.return', 1)
        else:
            steps.append(('loop.unroll_hint', [len(root)], [unroll], []))
    steps.append(('loop.map_output_folds_tiled', [len(root)], [groups, block, tiles(columns, block)], ['static_launch']))
    contract = buffer_contract([(words, name == 'out') for name, words in buffers], g.rows)
    contract['scalars'].append({'argument': len(buffers) + 1, 'lower': 0, 'upper': g.outputs})
    return Stage('interleave', source, contract, [*(name for name, _ in buffers), ('scalar', 'rows'),
                                                  ('scalar', 'count')], steps)


def weights(g, phases, block, indices=range(4)):
    kh, kw = g.kernel
    offset = kh - 2
    capacity = max(d.weights for d in phases)
    outputs = [f'w{j}' for j in indices]
    views = G.Views([('w', g.weights), *((name, capacity) for name in outputs)], ['count'])
    e = G.Emitter()
    body = [f'%ic = arith.remui %i, {e.index(g.ic)} : index',
            f'%t = arith.divui %i, {e.index(g.ic)} : index']
    for j, dest, d in zip(indices, outputs, phases):
        rh, rw = W.PHASES[j]
        body.extend([
            f'%kw{j} = arith.remui %t, {e.index(d.kernel[1])} : index',
            f'%h_row{j} = arith.divui %t, {e.index(d.kernel[1])} : index',
            f'%kh{j} = arith.remui %h_row{j}, {e.index(d.kernel[0])} : index',
            f'%oc{j} = arith.divui %h_row{j}, {e.index(d.kernel[0])} : index',
            f'%th_delta{j} = arith.muli %kh{j}, {e.index(offset)} : index',
            f'%tw_delta{j} = arith.muli %kw{j}, {e.index(offset)} : index',
            f'%th_sum{j} = arith.addi %th_delta{j}, {e.index(offset + rh)} : index',
            f'%tw_sum{j} = arith.addi %tw_delta{j}, {e.index(offset + rw)} : index',
            f'%th{j} = arith.remui %th_sum{j}, {e.index(kh)} : index',
            f'%tw{j} = arith.remui %tw_sum{j}, {e.index(kw)} : index',
            f'%ic_base{j} = arith.muli %ic, {e.index(g.oc)} : index',
            f'%ic_oc{j} = arith.addi %ic_base{j}, %oc{j} : index',
            f'%h_base{j} = arith.muli %ic_oc{j}, {e.index(kh)} : index',
            f'%h{j} = arith.addi %h_base{j}, %th{j} : index',
            f'%w_base{j} = arith.muli %h{j}, {e.index(kw)} : index',
            f'%addr{j} = arith.addi %w_base{j}, %tw{j} : index',
            f'%safe{j} = arith.remui %addr{j}, {e.index(g.weights)} : index',
            views.load('w', f'%safe{j}', f'%original{j}'),
            f'%inside{j} = arith.cmpi ult, %i, {e.index(d.weights)} : index',
            f'%word{j} = arith.select %inside{j}, %original{j}, {e.f32(0.0)} : f32',
            views.store(dest, '%i', f'%word{j}'),
        ])
    name = 'pack' if len(outputs) > 1 else f'pack{indices[0]}'
    count = 'weights_count' if len(outputs) > 1 else f'w{indices[0]}_count'
    stage = flat_stage(name, views, e, body, ['w', *outputs], count, capacity, block, 0)
    stage.contract = buffer_contract([(g.weights, False), *((capacity, True) for _ in outputs)], capacity)
    return stage


def channel_minimum(g, phases, block, unroll, narrow, offsets=None):
    """Phase j output (2q+r) reads y_j at its own phase plane and row width. `offsets` (the wgmma phase route,
    kernelbench_l2_common/wgmma_phase.py): phase j reads its word `offsets[j]` positions past (q_h*width + q_w)."""
    buffers = [(f'y{j}', d.outputs) for j, d in enumerate(phases)] + [('b0', g.oc), ('minimum', g.batches * g.out_plane)]
    views = G.Views(buffers, ['images'])
    e = G.Emitter()
    w = g.out[-1]
    full, channels = e.index(g.out_plane), e.index(g.oc)
    planes = list(dict.fromkeys(d.out_plane for d in phases))
    widths = list(dict.fromkeys(d.out[-1] for d in phases))
    shape = [
        f'%h = arith.divui %column, {e.index(w)} : index',
        f'%w = arith.remui %column, {e.index(w)} : index',
        f'%hq = arith.divui %h, {e.index(2)} : index',
        f'%wq = arith.divui %w, {e.index(2)} : index',
        f'%hr = arith.remui %h, {e.index(2)} : index',
        f'%wr = arith.remui %w, {e.index(2)} : index',
    ]
    for n, width in enumerate(widths):
        shape += [f'%hbase{n} = arith.muli %hq, {e.index(width)} : index',
                  f'%local{n} = arith.addi %hbase{n}, %wq : index']
    shape += ['%even_h = arith.cmpi eq, %hr, %zero : index',
              '%even_w = arith.cmpi eq, %wr, %zero : index']
    initial, one = e.f32(float('inf')), e.f32(1.0)
    body = []
    for n, plane in enumerate(planes):
        body += [f'%offset{n} = arith.muli %k, {e.index(plane)} : index',
                 f'%row{n} = arith.addi %base{n}, %offset{n} : index']
    for j, d in enumerate(phases):
        n, m = planes.index(d.out_plane), widths.index(d.out[-1])
        if offsets and offsets[j]:
            body += [f'%near{j} = arith.addi %row{n}, %local{m} : index',
                     f'%addr{j} = arith.addi %near{j}, {e.index(offsets[j])} : index']
        else:
            body.append(f'%addr{j} = arith.addi %row{n}, %local{m} : index')
        body.append(views.load(f'y{j}', f'%addr{j}', f'%v{j}'))
    body += [
        '%even = arith.select %even_w, %v0, %v1 : f32',
        '%odd = arith.select %even_w, %v2, %v3 : f32',
        '%word = arith.select %even_h, %even, %odd : f32',
        views.load('b0', '%k', '%bias'),
        '%biased = arith.addf %word, %bias : f32',
        '%acc_ordered = arith.cmpf ole, %acc, %acc : f32',
        f'%scaled = arith.mulf %biased, {one} : f32',
        '%keep_acc = arith.cmpf ole, %acc, %scaled : f32',
        '%picked = arith.select %keep_acc, %acc, %scaled : f32',
        '%next = arith.select %acc_ordered, %picked, %acc : f32',
        'scf.yield %next : f32',
    ]
    bases = [f'%base{n} = arith.muli %r, {e.index(g.oc * plane)} : index' for n, plane in enumerate(planes)]
    store = views.store('minimum', '%out_idx', '%folded')
    root = e.root()
    loop = f"""      scf.for %r = %zero to %images step %one {{
{G.indent(bases, 8)}        %out_base = arith.muli %r, {full} : index
        scf.for %column = %zero to {full} step %one {{
{G.indent(shape, 10)}          %folded = scf.for %k = %zero to {channels} step %one iter_args(%acc = {initial}) -> (f32) {{
{G.indent(body, 12)}          }}
          %out_idx = arith.addi %out_base, %column : index
          {store}
        }}
      }}
"""
    site = len(root)
    fold = [site, len(bases) + 1, len(shape)]
    steps = [('index.narrow_readonly', fold, [32], [])] if narrow else []
    if unroll:
        steps.append(('loop.unroll_hint', fold, [unroll], []))
    steps.append(('loop.map_output_folds_tiled', [site], [g.batches, block, tiles(g.out_plane, block)],
                  ['static_launch']))
    contract = buffer_contract([(words, name == 'minimum') for name, words in buffers], g.batches)
    return Stage('minimum', G.function('minimum', views, root, loop), contract,
                 [*(name for name, _ in buffers), ('scalar', 'images')], steps)


def interleave(g, d, block, vector):
    w = g.out[-1]
    buffers = [(f'y{j}', d.outputs) for j in range(4)] + [('b0', g.oc), ('out', g.outputs)]
    views = G.Views(buffers, ['count'])
    e = G.Emitter()
    body = [
        f'%row = arith.divui %i, {e.index(g.out_plane)} : index',
        f'%pos = arith.remui %i, {e.index(g.out_plane)} : index',
        f'%h = arith.divui %pos, {e.index(w)} : index',
        f'%w = arith.remui %pos, {e.index(w)} : index',
        f'%hq = arith.divui %h, {e.index(2)} : index',
        f'%wq = arith.divui %w, {e.index(2)} : index',
        f'%hr = arith.remui %h, {e.index(2)} : index',
        f'%wr = arith.remui %w, {e.index(2)} : index',
        f'%base = arith.muli %row, {e.index(d.out_plane)} : index',
        f'%h_base = arith.muli %hq, {e.index(d.out[-1])} : index',
        '%phase_row = arith.addi %base, %h_base : index',
        '%addr = arith.addi %phase_row, %wq : index',
        f'%even_h = arith.cmpi eq, %hr, {e.index(0)} : index',
        f'%even_w = arith.cmpi eq, %wr, {e.index(0)} : index',
        *(views.load(f'y{j}', '%addr', f'%v{j}') for j in range(4)),
        '%even = arith.select %even_w, %v0, %v1 : f32',
        '%odd = arith.select %even_w, %v2, %v3 : f32',
        '%word = arith.select %even_h, %even, %odd : f32',
    ]
    chain = [('given', '%word'), ('add_channel', 'b0', g.oc, g.out_plane), ('add', W.ADD),
             ('minimum', 0.0), ('gelu',), ('mul', W.MULTIPLY)]
    result = G.emit_chain(e, views, chain, '%i', g.out_plane, body)
    body.append(views.store('out', '%i', result))
    return flat_stage('interleave', views, e, body, [name for name, _ in buffers], 'count', g.outputs,
                      block, vector)


def phase_shapes(problem, g, trimmed=False, phase_align=1):
    """#36 gives each phase one extra input row, and the odd-width phases one extra column too (#530). Phases 0
    and 2 then share the (H+1)xW view shape and phases 1 and 3 the (H+1)x(W+1) shape, so one stage per shape
    writes both views at the loop index. Every output row keeps width W; phases 0 and 1 publish one extra
    output row, which the minimum never reads."""
    shapes = W.direct_shapes(problem, g)
    if problem == 93 and trimmed:
        # #93 packed row runs: one leading and one trailing +0 row and column give exactly the live
        # (H+1)x(W+1) phase outputs, without the alignment columns of the rectangle kernel.
        height, width = g.spatial
        padded_width = tiles(width + 1, phase_align) * phase_align
        return [((height + 2, padded_width + 1), kernel) for _, kernel in shapes]
    if problem != 36:
        return shapes
    h, w = g.spatial
    return [((h + 1, w + rw), kernel) for (_, rw), (_, kernel) in zip(W.PHASES, shapes)]


GATHERS = ((0, 2), (1, 3))       # #36 phase views of equal shape share one gather
PACKS = ((0,), (1, 2), (3,))     # #36 weight views of equal size share one pack


def gather_count(group):
    return 'gather' + ''.join(map(str, group)) + '_count'


def pack_count(group):
    return 'weights_count' if len(group) > 1 else f'w{group[0]}_count'


def spec(problem=36, batch=None, spatial=None, ic=W.IC, oc=W.OC, *, grid=215, block=128, vector=4,
         min_block=128, min_unroll=8, sum_block=64, sum_unroll=8, word_fixture=False, min_narrow=False,
         transpose_tile=128, shared_inputs=False, direct=False, packed=False, tail='flat', tail_block=256,
         tail_unroll=0, trimmed=False, phase_align=1, conditional_load=False):
    """`direct`, `packed` and `tail` select the #93 follow-up: one exact gather of the NCHW input into a single
    shared padded NHWC view (all four phases read identical views), the registered packed row-run request for
    each phase, and the interleave tail as `'flat'` (the original flat loop), `'tiled'` (one output plane per row)
    or `'pairs'` (one phase row per row, two output rows per owner)."""
    if shared_inputs and problem != 36:
        raise ValueError('shared input selection is currently confirmed only for #36')
    if (direct or packed or tail != 'flat') and problem != 93:
        raise ValueError('the direct, packed and tiled-tail selections apply to #93')
    if phase_align not in (1, 2, 4) or (phase_align != 1 and not trimmed):
        raise ValueError('phase alignment requires trimmed phase views')
    if trimmed and not (direct and packed):
        raise ValueError('trimmed phase views need the direct packed selection')
    if conditional_load and tail != 'tiled':
        raise ValueError('conditional loads require the tiled tail')
    if tail not in ('flat', 'tiled'):
        raise ValueError(f'unknown tail {tail}')
    g = W.geometry(problem, batch, spatial, ic, oc)
    reduced = problem == 36
    if word_fixture:
        vector = 0
    phases = [standard.Conv(g.rows, oc, ic, shape, kernel) for shape, kernel in phase_shapes(problem, g, trimmed, phase_align)]
    allocations = [Allocation('x', g.inputs), Allocation('w', g.weights), Allocation('b0', g.oc)]
    if reduced:
        allocations.append(Allocation('bias', 1))
        stages, input_producer, weight_producer = [], {}, {}
        for group in GATHERS:
            input_producer.update((j, len(stages)) for j in group)
            stage = gather(g, phases[group[0]], group[:1] if shared_inputs else group, block, vector)
            stage.name = 'gather' + ''.join(map(str, group))
            stage.bindings[-1] = ('scalar', gather_count(group))
            stages.append(stage)
        input_views = [group[0] for group in GATHERS] if shared_inputs else range(4)
        allocations.extend(Allocation(f'x{j}', phases[j].inputs) for j in input_views)
        for group in PACKS:
            weight_producer.update((j, len(stages)) for j in group)
            stages.append(weights(g, [phases[j] for j in group], block, indices=group))
    elif direct:
        stages = [gather_padded(g, phases[0], block, vector)]
        allocations.append(Allocation('x0', phases[0].inputs))
        input_producer, weight_producer = dict.fromkeys(range(4), 0), dict.fromkeys(range(4), 1)
        stages.append(weights(g, phases, block))
    else:
        layout = standard.Conv(g.rows, g.oc, g.ic, g.spatial, (1, 1))
        trans_steps = []
        if not word_fixture:
            if transpose_tile:
                trans_steps.append((nhwc.TRANSPOSE_PASS, [], [transpose_tile, min(65535, tiles(
                    nhwc.transpose_rows(layout), transpose_tile))], []))
            else:
                trans_steps.append(('loop.map_output_folds_tiled', [7], [nhwc.transpose_rows(layout), 32, tiles(ic, 32)],
                                    ['static_launch']))
        stages = [Stage('transpose', nhwc.transpose_source(layout), nhwc.transpose_contract(layout),
                        ['x', 'nhwc', ('scalar', 'pixels')], trans_steps)]
        allocations.append(Allocation('nhwc', g.inputs))
        view = phases[0]
        stages.append(pad(g, view, range(4), block, vector, origin=1))
        allocations.extend(Allocation(f'x{j}', view.inputs) for j in range(4))
        input_producer, weight_producer = dict.fromkeys(range(4), 1), dict.fromkeys(range(4), len(stages))
        stages.append(weights(g, phases, block))
    inputs = [f'x{j % 2 if shared_inputs else 0 if direct else j}' for j in range(4)]
    for j, d in enumerate(phases):
        x, w, y = inputs[j], f'w{j}', f'y{j}'
        flat = nhwc.flattened(d)
        bindings = [x, w, y, ('scalar', 'rows')]
        if word_fixture:
            stages.append(Stage(f'phase{j}', standard.source(flat), standard.contract(flat), bindings))
        else:
            request, marker = (('contraction.tf32_row_packed', b'%ktr_g0') if packed else (standard.PASS, b'%ktr_'))
            stages.append(Stage(f'phase{j}', standard.source(flat), standard.premised_contract(flat), bindings,
                                [(request, [], [grid], [])], marker=marker, policy=standard.POLICY,
                                producers=[{'stage': input_producer[j]}, {'stage': weight_producer[j]}, None, None]))
        allocations += [Allocation(w, d.weights), Allocation(y, d.outputs)]
    scalars = ['rows', 'count']
    if reduced:
        stages += [channel_minimum(g, phases, min_block, min_unroll, min_narrow),
                   W.sum_stage(g, sum_block, sum_unroll), W.finish(problem, g, block, vector)]
        allocations += [Allocation('minimum', g.batches * g.out_plane), Allocation('sum', g.batches * g.out[-1])]
        scalars.extend(['images', *map(gather_count, GATHERS), *map(pack_count, PACKS)])
    else:
        if tail == 'flat':
            stages.append(interleave(g, phases[0], block, vector))
        else:
            groups = min(g.rows, 65535 // tiles(g.out_plane, tail_block))
            stages.append(tiled_interleave(g, phases[0], tail_block, groups, tail_unroll, conditional_load))
        scalars.extend((['pad_count'] if direct else ['pixels', 'pad_count']) + ['weights_count'])
    allocations.append(Allocation('out', g.batches * g.out[-1] if reduced else g.outputs))
    s = PipelineSpec(allocations, [(name, 0) for name in scalars], stages)
    s.problem, s.geometry, s.phases, s.rows_capacity = problem, g, phases, g.rows
    s.phase_inputs = inputs
    s.direct, s.tail = direct, tail
    s.full = active(s, g.rows, g.batches * g.out[-1] if reduced else g.outputs, g.batches if reduced else None)

    def consistent(values):
        rows, count = (values[key] for key in ('rows', 'count'))
        images = values.get('images')
        if reduced:
            valid = images * g.oc <= rows and count <= images * g.out[-1]
        else:
            # A tiled tail writes complete output planes, so its callers publish whole planes.
            valid = count <= rows * g.out_plane if tail == 'flat' else count == rows * g.out_plane
        return valid and values == active(s, rows, count, images)
    s.consistent = consistent
    return s


def active(s, rows, count, images=None):
    g = s.geometry
    padded = tiles(rows, g.oc)
    values = dict(rows=rows, count=count)
    if s.problem == 36:
        values['images'] = images
        for group in GATHERS:
            values[gather_count(group)] = padded * s.phases[group[0]].plane * g.ic
        for group in PACKS:
            values[pack_count(group)] = s.phases[group[0]].weights if rows else 0
    else:
        values.update(pad_count=padded * s.phases[0].plane * g.ic, weights_count=s.phases[0].weights if rows else 0)
        if not getattr(s, 'direct', False):
            values['pixels'] = padded * g.plane
    return values


def activities(s):
    g = s.geometry
    rows = min(g.oc + 1, g.rows)
    if s.problem == 36:
        return [s.full, active(s, rows, g.out[-1] - 1, 1), active(s, 0, 0, 0)]
    partial = rows * g.out_plane - (1 if getattr(s, 'tail', 'flat') == 'flat' else 0)
    return [s.full, active(s, rows, partial), active(s, 0, 0)]


def active_words(s, name, values):
    if name == 'nhwc':
        return values['pixels'] * s.geometry.ic
    if name in ('out', 'sum', 'minimum'):
        return W.active_words(s, name, values)
    j = int(name[-1])
    d = s.phases[j]
    if name.startswith('y'):
        return values['rows'] * d.out_plane
    if s.problem != 36:
        return values['pad_count' if name.startswith('x') else 'weights_count']
    if name.startswith('x'):
        return values[gather_count(next(group for group in GATHERS if j in group))]
    return values[pack_count(next(group for group in PACKS if j in group))]
