"""Registered row-run phase pipeline for L2 #100 (#541).

#100 is ConvTranspose3d 64 -> 128, kernel 3, stride 2, padding 1, on a [16, 64, 24, 48, 48] input, then
`clamp(conv + b0, min=-1) / 2`. With stride 2 and padding 1, output coordinate `o = 2q + p` of each spatial
dimension reads input `q + k` at kernel tap `(k + 1 + p) mod 3` for window index `k < 1 + p`: the even phase
(`p = 0`) has one tap and `L` outputs, the odd phase (`p = 1`) two taps and `L - 1` outputs. Every phase
`(pd, ph, pw)` is therefore a valid unit-stride convolution with no padding and no dead terms.

The stages, all existing registered mappings:
- `transpose`: the exact NCDHW -> NDHWC gather (`contraction.ordered_fp32_conv`, two-integer transpose launch);
- `pack_x`: the 128-channel image of each odd output depth `q`, the input planes `q` and `q + 1` side by side
  (`x1[((n*23 + q)*2304 + pixel)*128 + j*64 + c] = ndhwc[((n*24 + q + j)*2304 + pixel)*64 + c]`); the even
  depths read the transposed workspace itself, one 64-channel image per input plane;
- `pack_w<K>`: the KRSC weight of every phase with `K` terms (one stage per distinct size, so the pipeline
  keeps to sixteen stages), `w[oc, kh, kw, j*64 + c] = weight[c, oc, (j+1+pd)%3, (kh+1+ph)%3, (kw+1+pw)%3]`;
- `run<pd><ph><pw>`: the checked 2D NHWC row-run TF32 convolution (`contraction.tf32_mma`, `tr_classb`) of
  the phase: 128 output channels, `64 (1 + pd)` input channels, a `(1 + ph) x (1 + pw)` window over 48 x 48;
- `out`: the exact gather of the eight phase workspaces with the #100 word chain, in output-fold form
  (`loop.map_output_folds_tiled` with OD strided slots per owner, see `gather_source`). Every load except the
  selected one reads word 0 of its workspace, so only one load per output touches a distinct line.

Stage order follows the producer rule of mixed pipelines (`pipeline_producer_checkb`): a row run's input must
be last bound by an exact stage, so the runs go in four slots of one even-depth and one odd-depth run, and each
later slot follows a weight stage that also binds both inputs read-only (unused). Fifteen stages in all.
"""
from bench.kernelbench.l1.conv.conv_standard import nhwc, workload as standard
from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec, Stage
from bench.kernelbench.l2.l2_conv_norm.workload import flat_stage, tiles
from bench.kernelbench.l2.gemm import stages as G
from bench.kernelbench.l2.common.sources import Text, f32
from bench.kernelbench.l2.l2_tconv import workload as W

PHASES = [(pd, ph, pw) for pd in (0, 1) for ph in (0, 1) for pw in (0, 1)]
LOW, DIVISOR = -1.0, 2.0
DEFAULT_GRID = 216


def name(phase):
    return ''.join(map(str, phase))


def check_geometry(g, row_runs=True):
    if (g.dims != 3 or g.kernel != (3, 3, 3) or g.stride != (2, 2, 2) or g.padding != (1, 1, 1)
            or g.output_padding != (0, 0, 0) or g.dilation != (1, 1, 1)):
        raise ValueError('the #100 row-run phases need kernel 3, stride 2, padding 1, output padding 0')
    if row_runs and (g.oc != 128 or g.ic % 16):
        raise ValueError('row runs need 128 output channels and 16-aligned input channels')
    if any(n < 2 for n in g.spatial) or g.out != tuple(2 * n - 1 for n in g.spatial):
        raise ValueError('unexpected transposed extent')


class Phases:
    """The direct geometry of every phase and of the layout stages."""

    def __init__(self, g, row_runs=True):
        check_geometry(g, row_runs)
        self.g = g
        depth, h, w = g.spatial
        self.depths = (depth, depth - 1)            # output depths of the even and odd phase
        self.direct = {}
        for phase in PHASES:
            pd, ph, pw = phase
            self.direct[phase] = standard.Conv(g.batches * self.depths[pd] * g.oc, g.oc, (1 + pd) * g.ic, (h, w),
                                               (1 + ph, 1 + pw))
        self.layout = standard.Conv(g.batches * g.oc, g.oc, g.ic, g.spatial, (1, 1, 1))
        self.pixels = h * w
        self.packed = g.batches * self.depths[1] * self.pixels * 2 * g.ic
        self.view_words = {'ndhwc': g.inputs, 'x1': self.packed}
        self.weight_sizes = sorted({self.direct[phase].weights for phase in PHASES})

    def input_view(self, pd):
        return 'ndhwc' if pd == 0 else 'x1'


def pack_input(p, block, vector):
    g = p.g
    depth = g.spatial[0]
    buffers = [('ndhwc', g.inputs), ('x1', p.packed)]
    views = G.Views(buffers, ['count'])
    e = G.Emitter()
    k = e.index
    body = [
        f'%slot = arith.remui %i, {k(2 * g.ic)} : index',
        f'%pixel_row = arith.divui %i, {k(2 * g.ic)} : index',
        f'%pixel = arith.remui %pixel_row, {k(p.pixels)} : index',
        f'%image = arith.divui %pixel_row, {k(p.pixels)} : index',
        f'%batch = arith.divui %image, {k(p.depths[1])} : index',
        f'%q = arith.remui %image, {k(p.depths[1])} : index',
        f'%tap = arith.divui %slot, {k(g.ic)} : index',
        f'%channel = arith.remui %slot, {k(g.ic)} : index',
        '%plane_unchecked = arith.addi %q, %tap : index',
        f'%plane = arith.remui %plane_unchecked, {k(depth)} : index',
        f'%batch_depth = arith.muli %batch, {k(depth)} : index',
        '%source_image = arith.addi %batch_depth, %plane : index',
        f'%source_base = arith.muli %source_image, {k(p.pixels)} : index',
        '%source_pixel = arith.addi %source_base, %pixel : index',
        f'%word_base = arith.muli %source_pixel, {k(g.ic)} : index',
        '%address = arith.addi %word_base, %channel : index',
        views.load('ndhwc', '%address', '%word'),
        views.store('x1', '%i', '%word'),
    ]
    return flat_stage('pack_x', views, e, body, ['ndhwc', 'x1'], 'packed_count', p.packed, block, vector)


def weight_word(p, phase, index, tag, views, k):
    """Lines loading the Model weight of KRSC word `index` of the phase view into `%word<tag>`."""
    g = p.g
    pd, ph, pw = phase
    d = p.direct[phase]
    kh, kw = d.kernel
    return [
        f'%ic{tag} = arith.remui {index}, {k(d.ic)} : index',
        f'%tap_row{tag} = arith.divui {index}, {k(d.ic)} : index',
        f'%kw{tag} = arith.remui %tap_row{tag}, {k(kw)} : index',
        f'%h_row{tag} = arith.divui %tap_row{tag}, {k(kw)} : index',
        f'%kh{tag} = arith.remui %h_row{tag}, {k(kh)} : index',
        f'%oc{tag} = arith.divui %h_row{tag}, {k(kh)} : index',
        f'%j{tag} = arith.divui %ic{tag}, {k(g.ic)} : index',
        f'%c{tag} = arith.remui %ic{tag}, {k(g.ic)} : index',
        f'%td0{tag} = arith.addi %j{tag}, {k(1 + pd)} : index',
        f'%td{tag} = arith.remui %td0{tag}, {k(3)} : index',
        f'%th0{tag} = arith.addi %kh{tag}, {k(1 + ph)} : index',
        f'%th{tag} = arith.remui %th0{tag}, {k(3)} : index',
        f'%tw0{tag} = arith.addi %kw{tag}, {k(1 + pw)} : index',
        f'%tw{tag} = arith.remui %tw0{tag}, {k(3)} : index',
        f'%c_base{tag} = arith.muli %c{tag}, {k(g.oc)} : index',
        f'%c_oc{tag} = arith.addi %c_base{tag}, %oc{tag} : index',
        f'%d_base{tag} = arith.muli %c_oc{tag}, {k(3)} : index',
        f'%d_row{tag} = arith.addi %d_base{tag}, %td{tag} : index',
        f'%h_base{tag} = arith.muli %d_row{tag}, {k(3)} : index',
        f'%h_index{tag} = arith.addi %h_base{tag}, %th{tag} : index',
        f'%w_base{tag} = arith.muli %h_index{tag}, {k(3)} : index',
        f'%address{tag} = arith.addi %w_base{tag}, %tw{tag} : index',
        f'%safe{tag} = arith.remui %address{tag}, {k(g.weights)} : index',
        views.load('w', f'%safe{tag}', f'%word{tag}'),
    ]


def pack_weights(p, size, phases, block, bound=()):
    """One flat stage writing the KRSC weight view of every phase with `size` words (a parallel loop stores at
    its own index, so one stage writes views of one size). `bound` lists the layout workspaces the stage also
    binds read-only and does not use: the stage is then the last exact stage binding them before the next two
    row runs that read them (the producer rule `pipeline_producer_checkb` of framework/SourceMixedPipeline.v)."""
    from bench.kernelbench.l2.common.pipeline import buffer_contract
    g = p.g
    reads = [('w', g.weights)] + [(view, p.view_words[view]) for view in bound]
    outputs = [(f'w{name(phase)}', size) for phase in phases]
    views = G.Views(reads + outputs, ['count'])
    e = G.Emitter()
    k = e.index
    body = []
    for phase in phases:
        tag = name(phase)
        body.extend(weight_word(p, phase, '%i', tag, views, k))
        body.append(views.store(f'w{tag}', '%i', f'%word{tag}'))
    count = f'weight{size}_count'
    names = [n for n, _ in reads + outputs]
    stage = flat_stage(f'pack_w{size}', views, e, body, names, count, size, block, 0)
    stage.contract = buffer_contract([(n, False) for _, n in reads] + [(n, True) for _, n in outputs], size)
    return stage


def run(p, phase, grid, input_stage, weight_stage, word_fixture):
    d = p.direct[phase]
    flat = nhwc.flattened(d)
    tag = name(phase)
    bindings = [p.input_view(phase[0]), f'w{tag}', f'y{tag}', ('scalar', f'rows{phase[0]}')]
    if word_fixture:
        return Stage(f'run{tag}', standard.source(flat), standard.contract(flat), bindings, [])
    return Stage(f'run{tag}', standard.source(flat), standard.premised_contract(flat), bindings,
                 [(standard.PASS, [], [grid], [])], marker=b'%ktr_', policy=standard.POLICY,
                 producers=[{'stage': input_stage}, {'stage': weight_stage}, None, None])


ODD_SCALE, ODD_SHIFT = 127, 256


def odd_quotient(n):
    """Check (o * 127) / 256 = (o - 1) / 2 at every odd o < n and (o * 127) / 256 < (n - 1) / 2 for every o < n
    (the odd phase has (n - 1) / 2 positions); it holds for n <= 127."""
    for o in range(n):
        q = o * ODD_SCALE // ODD_SHIFT
        if q >= (n - 1) // 2 or (o % 2 and q != (o - 1) // 2):
            raise ValueError(f'odd-phase quotient fails at {o} of {n}')


def gather_source(p, burst):
    """The gather in output-fold form with depth slots (#541): owner `(row, column)` with `row = b*OC + c` and
    `column = h*OW + w` folds the one convolution-bias term `b0[c]`, then stores the OD outputs
    `out[row*OD*OH*OW + d*OH*OW + column]` (`loop.map_output_folds_tiled` strided slots, `S = OD`,
    `P = OH*OW`). The height and width phases are owner values and the depth phase of slot `d` is the constant
    `d mod 2`, so each output reads the four phase workspaces of its depth phase; every one but the selected
    reads word 0 (its address times the 0/1 phase indicator). Returns (text, views, map site)."""
    g = p.g
    od, oh, ow = g.out
    plane = oh * ow
    names = [f'y{name(phase)}' for phase in PHASES]
    sizes = {f'y{name(phase)}': p.direct[phase].outputs for phase in PHASES}
    for n in g.out:
        odd_quotient(n)
    root = Text(6)
    c = {}

    def k(value):
        if value not in c:
            c[value] = root.op(f'c{value}', f'arith.constant {value} : index')
        return c[value]

    for value in (0, 1, 2, ODD_SCALE, ODD_SHIFT, g.oc, ow, plane, od * plane):
        k(value)
    low = root.op('low', f'arith.constant {f32(LOW)} : f32')
    two = root.op('divisor', f'arith.constant {f32(DIVISOR)} : f32')
    initial = root.op('initial', 'arith.constant 0.0 : f32')
    for phase in PHASES:
        k(p.direct[phase].out_plane)
        k(p.depths[phase[0]] * g.oc)
        k(p.direct[phase].out[1])
    for d in range(od):
        k(d * plane)
        for phase in PHASES:
            k((d // 2) * g.oc * p.direct[phase].out_plane)
    site = len(root.lines)
    row = Text(8)
    row.op('b', f'arith.divui %row, {k(g.oc)} : index')
    row.op('c', f'arith.remui %row, {k(g.oc)} : index')
    row.op('base', f'arith.muli %row, {k(od * plane)} : index')
    for pd in (0, 1):
        row.op(f'image_row{pd}', f'arith.muli %b, {k(p.depths[pd] * g.oc)} : index')
        row.op(f'packed_row{pd}', f'arith.addi %image_row{pd}, %c : index')
    col = Text(10)
    fold = Text(12)
    fold.op('bias_word', f'memref.load %b0[%c] : memref<{g.oc}xf32>')
    col.op('h', f'arith.divui %column, {k(ow)} : index')
    col.op('w', f'arith.remui %column, {k(ow)} : index')
    for axis in 'hw':
        col.op(f'p{axis}', f'arith.remui %{axis}, {k(2)} : index')
        col.op(f'q{axis}0', f'arith.divui %{axis}, {k(2)} : index')
        col.op(f'scaled_{axis}', f'arith.muli %{axis}, {k(ODD_SCALE)} : index')
        col.op(f'q{axis}1', f'arith.divui %scaled_{axis}, {k(ODD_SHIFT)} : index')
        col.op(f'flip_{axis}', f'arith.addi %p{axis}, {k(1)} : index')
        col.op(f'ind_{axis}0', f'arith.remui %flip_{axis}, {k(2)} : index')
        col.op(f'ind_{axis}1', f'arith.remui %p{axis}, {k(2)} : index')
        col.op(f'even_{axis}', f'arith.cmpi eq, %p{axis}, {k(0)} : index')
    for phase in PHASES:
        pd, ph, pw = phase
        tag = name(phase)
        d_ = p.direct[phase]
        col.op(f'match{tag}', f'arith.muli %ind_h{ph}, %ind_w{pw} : index')
        col.op(f'start_row{tag}', f'arith.muli %packed_row{pd}, {k(d_.out_plane)} : index')
        col.op(f'h_off{tag}', f'arith.muli %qh{ph}, {k(d_.out[1])} : index')
        col.op(f'start_hw{tag}', f'arith.addi %start_row{tag}, %h_off{tag} : index')
        col.op(f'start{tag}', f'arith.addi %start_hw{tag}, %qw{pw} : index')
        col.op(f'masked{tag}', f'arith.muli %start{tag}, %match{tag} : index')
    for first in range(0, od, burst):
        slots = range(first, min(od, first + burst))
        for d in slots:
            pd, qd = d % 2, d // 2
            for ph in (0, 1):
                for pw in (0, 1):
                    tag = name((pd, ph, pw))
                    offset = qd * g.oc * p.direct[(pd, ph, pw)].out_plane
                    col.op(f'off{d}_{tag}', f'arith.muli %match{tag}, {k(offset)} : index')
                    col.op(f'at{d}_{tag}', f'arith.addi %masked{tag}, %off{d}_{tag} : index')
                    col.op(f'word{d}_{tag}', f'memref.load %y{tag}[%at{d}_{tag}] : memref<{sizes["y" + tag]}xf32>')
            for ph in (0, 1):
                col.op(f'v{d}_{ph}', f'arith.select %even_w, %word{d}_{pd}{ph}0, %word{d}_{pd}{ph}1 : f32')
            col.op(f'conv{d}', f'arith.select %even_h, %v{d}_0, %v{d}_1 : f32')
            col.op(f'biased{d}', f'arith.addf %conv{d}, %bias : f32')
            col.op(f'below{d}', f'arith.cmpf ogt, {low}, %biased{d} : f32')
            col.op(f'clamped{d}', f'arith.select %below{d}, {low}, %biased{d} : f32')
            col.op(f'result{d}', f'arith.divf %clamped{d}, {two} : f32')
        for d in slots:
            col.op(f'slot_base{d}', f'arith.addi %base, {k(d * plane)} : index')
            col.op(f'index{d}', f'arith.addi %slot_base{d}, %column : index')
            col.raw(f'memref.store %result{d}, %out[%index{d}] : memref<{g.outputs}xf32>')
    args = [f'%{n}: memref<{sizes[n]}xf32>' for n in names] + [f'%b0: memref<{g.oc}xf32>',
                                                                  f'%out: memref<{g.outputs}xf32>', '%rows: index']
    text = f"""module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @out({", ".join(args)}) kernel {{
{root.text()}      scf.for %row = {k(0)} to %rows step {k(1)} {{
{row.text()}        scf.for %column = {k(0)} to {k(plane)} step {k(1)} {{
          %bias = scf.for %t = {k(0)} to {k(1)} step {k(1)} iter_args(%acc = {initial}) -> (f32) {{
{fold.text()}            scf.yield %bias_word : f32
          }}
{col.text()}        }}
      }}
      gpu.return
    }}
  }}
}}
"""
    views = [(sizes[n], False) for n in names] + [(g.oc, False), (g.outputs, True)]
    return text.encode(), views, [site]


def epilogue(p, block, groups, burst):
    """The gather stage; `burst` slots load before they store (a load is never moved above an earlier store)."""
    from bench.kernelbench.l2.common.pipeline import buffer_contract
    g = p.g
    text, views, site = gather_source(p, burst)
    tiles = -(-(g.out[1] * g.out[2]) // block)
    steps = [('loop.map_output_folds_tiled', site, [groups, block, tiles], ['static_launch'])] if groups else []
    return Stage('out', text, buffer_contract(views, g.rows),
                 [f'y{name(phase)}' for phase in PHASES] + ['b0', 'out', ('scalar', 'out_rows')], steps)


SCALARS = ('out_rows', 'pixels', 'packed_count', 'rows0', 'rows1')


def spec(problem=100, batch=None, spatial=None, ic=None, oc=None, *, grid=None, block=128, vector=4,
         gather_block=256, gather_groups=1820, gather_burst=8, word_fixture=False):
    if problem != 100:
        raise ValueError('the row-run phase pipeline is for #100')
    g = W.geometry(problem, batch, ic, oc, spatial)
    p = Phases(g, row_runs=not word_fixture)
    if word_fixture:
        vector, gather_groups = 0, 0
    selected = DEFAULT_GRID if grid is None else grid
    transpose_steps = [] if word_fixture else [
        (nhwc.TRANSPOSE_PASS, [], [nhwc.TRANSPOSE_TILE, nhwc.transpose_grid(p.layout)], [])]
    stages = [Stage('transpose', nhwc.transpose_source(p.layout), nhwc.transpose_contract(p.layout),
                    ['x', 'ndhwc', ('scalar', 'pixels')], transpose_steps)]
    # Producer rule: each row run's input must be last bound by an exact stage. The runs go in four slots of
    # one even-depth and one odd-depth run; the depth pack precedes the first slot, and each later slot follows
    # a weight stage that also binds both inputs. Each slot's weights are written by an earlier stage.
    weight_stage = {}

    def weights(size, bound=()):
        phases = [phase for phase in PHASES if p.direct[phase].weights == size]
        for phase in phases:
            weight_stage[phase] = len(stages)
        stages.append(pack_weights(p, size, phases, block, bound))

    def slot(producer, *phases):
        for phase in phases:
            stages.append(run(p, phase, selected, producer, weight_stage[phase], word_fixture))

    unit = p.direct[(0, 0, 0)].weights
    weights(2 * unit)                                   # (0,0,1), (0,1,0), (1,0,0)
    stages.append(pack_input(p, block, vector))
    slot(len(stages) - 1, (0, 0, 1), (1, 0, 0))
    weights(4 * unit, ('ndhwc', 'x1'))                  # (0,1,1), (1,0,1), (1,1,0)
    slot(len(stages) - 1, (0, 1, 0), (1, 0, 1))
    weights(unit, ('ndhwc', 'x1'))                      # (0,0,0)
    slot(len(stages) - 1, (0, 0, 0), (1, 1, 0))
    weights(8 * unit, ('ndhwc', 'x1'))                  # (1,1,1)
    slot(len(stages) - 1, (0, 1, 1), (1, 1, 1))
    stages.append(epilogue(p, gather_block, gather_groups, gather_burst))
    allocations = [Allocation('x', g.inputs), Allocation('w', g.weights), Allocation('b0', g.oc),
                   Allocation('ndhwc', g.inputs), Allocation('x1', p.packed)]
    for phase in PHASES:
        allocations.append(Allocation(f'w{name(phase)}', p.direct[phase].weights))
    for phase in PHASES:
        allocations.append(Allocation(f'y{name(phase)}', p.direct[phase].outputs))
    allocations.append(Allocation('out', g.outputs))
    scalars = list(SCALARS) + [f'weight{size}_count' for size in p.weight_sizes]
    s = PipelineSpec(allocations, [(n, 0) for n in scalars], stages)
    s.problem, s.geometry, s.phases, s.rows_capacity = problem, g, p, g.rows
    s.full = active(s, g.batches, g.rows)

    def consistent(values):
        images, remainder = divmod(values['rows0'], p.depths[0] * g.oc)
        return (remainder == 0 and values['out_rows'] <= images * g.oc and
                values == active(s, images, values['out_rows']))

    s.consistent = consistent
    return s


def active(s, images, out_rows):
    """Scalars of `images` active images; `out_rows` gathered (batch, channel) output rows."""
    p = s.phases
    g = p.g
    values = dict(out_rows=out_rows, pixels=images * g.plane, packed_count=images * p.depths[1] * p.pixels * 2 * g.ic,
                  rows0=images * p.depths[0] * g.oc, rows1=images * p.depths[1] * g.oc)
    for size in p.weight_sizes:
        values[f'weight{size}_count'] = size if images else 0
    return values


def activities(s):
    g = s.geometry
    rows = min(g.oc + 1, g.rows)
    images = tiles(rows, g.oc)
    return [dict(s.full), active(s, images, rows), active(s, 0, 0)]


def active_words(s, name_, values):
    p = s.phases
    if name_ == 'out':
        return values['out_rows'] * p.g.out_plane
    if name_ == 'ndhwc':
        return values['pixels'] * p.g.ic
    if name_ == 'x1':
        return values['packed_count']
    phase = tuple(int(ch) for ch in name_[1:])
    if name_.startswith('w'):
        return values[f'weight{p.direct[phase].weights}_count']
    return values[f'rows{phase[0]}'] * p.direct[phase].out_plane
