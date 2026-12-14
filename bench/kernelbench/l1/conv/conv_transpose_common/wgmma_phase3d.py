"""L1 #73 (ConvTranspose3d 32 -> 32, k 3, stride 2, padding 1) on h100@v0 by the 3D phase route onto the volumetric
im2col wgmma conv, with the two width phases stacked as output channels (issue #1053, request 2).

#73's module has one group (its `4` binds the unused output_padding parameter; workload.VARIANTS[73]), so it is the
stride-2 transposed convolution of L2 #20 with OC = 32 and no output padding. The 3D phase route of #20
(kernelbench_l2_common/wgmma_volume.py) splits it into eight unit-stride direct convolutions over the original input,
one per output parity (ad, ah, aw). Each is in the volumetric form's class except for its output channels: the
printed plans take OC in {64, 128} (WgmmaConvPlan; wgmma_volume.fits), and #73 has 32. So the two width phases of
each (ad, ah) are one convolution with 2*OC = 64 output channels:

- the width axis of both is the 2-tap form: the 1-tap width phase takes a zero tap in front (wgmma_volume.extend's
  extended form, there for phase 0 only, here for every 1-tap width phase), which adds one exact zero product and one
  spare output per row and keeps its live words and offset; then both width phases have kernel 2, padding 1 and the
  same computed extent;
- the stacked KRSC weight is the two phases' KRSC weights one after the other ([2*OC, TD, TH, 2, IC]: output channel
  aw*OC + oc is channel oc of phase (ad, ah, aw)), so the stacked conv's output row b*2*OC + aw*OC + oc is phase
  (ad, ah, aw)'s row b*OC + oc. Output channels do not interact in a convolution: each stacked channel's chain is
  that phase's chain, the same words in the same order.

Stages (allocations: x, w, ndhwc, s0..s3, y0..y3, out; scalars conv_rows, pixels, count):
  0      transpose        exact: the rounded NDHWC transpose of x (wgmma_volume.transpose_stage);
  1..    weight<q...>     exact: the rounded stacked KRSC gathers, one per weight count (`stacked_krsc_source`);
  then   conv0..conv3     budget: contraction.tf32_wgmma [grid] ["conv-premised"], the volumetric guard-free conv of
                          the stacked pair q = 2*ad + ah over `ndhwc` into y_q (NCDHW rows of the computed extent);
  last   out              exact: out[i] = the logical NCDHW word at i, read from y_q at row b*2*OC + aw*OC + oc and
                          (d/2 + off_d, h/2 + off_h, w/2 + off_w(aw)) (`gather_stage`).

Every conv stage is the volumetric stage of L2 #20 / #38 / #34 (emit/WgmmaConvPrinter.v wc3_volumeb, machine
spec/machine/WgmmaConvVolume.v, relation tf32-wgmma-conv-output-budget/v1 under the guard-free input-range
precondition). Nothing in the trusted base changes. The stacked gather is recognized by analyses/transpose/
RoundedGather.v (every word it writes is tf32-rna/v1 of a weight word or +0; #1092), so the prefix walk
WgmmaPhasePremiseRange.wpr_prefix_checkedb proves the conv stages' input-range precondition from the caller premises on
the model input and weight, which the runner checks host side (wgmma_conv.check_model_words, proved=True).
"""
from __future__ import annotations

from math import prod

from bench.kernelbench.l1.conv.conv_standard import workload as C
from bench.kernelbench.l1.conv.conv_transpose_common.workload import ConvTranspose, VARIANTS
from bench.kernelbench.l2.common import wgmma_phase as P2
from bench.kernelbench.l2.common import wgmma_volume as WV
from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec, Stage
from bench.kernelbench.l2.l2_conv_norm.workload import flat_stage, tiles
from bench.kernelbench.l2.gemm import stages as G

PROBLEMS = (73,)
GRID = 132                      # one 320-thread block per SM of the GH200 (wgmma_volume.GRID is the H100 PCIe's 114)
PAIRS = ((0, 0), (0, 1), (1, 0), (1, 1))   # stacked pair q = 2*ad + ah
BLOCK = 256
MAPPING = 'wgmma3d-stacked'


def geometry(problem=73, batches=None, ic=None, oc=None, spatial=None):
    """The pinned geometry of `problem` (workload.ConvTranspose), with development overrides."""
    if problem not in PROBLEMS:
        raise ValueError('the stacked 3D phase route serves L1 #73')
    v = VARIANTS[problem]
    b, ic, oc = batches or v['batch'], ic or v['ic'], oc or v['oc']
    return ConvTranspose(b * oc, oc, ic, tuple(spatial or v['spatial']), v['kernel'], v['stride'], v['padding'],
                         v['output_padding'], v['dilation'], v['groups'])


def depth_height(g, q):
    """(Axis d, Axis h) of pair q (wgmma_phase.axis; not extended)."""
    if len(g.spatial) != 3 or g.stride != (2, 2, 2) or g.groups != 1 or g.dilation != (1, 1, 1):
        raise ValueError('the 3D phase route serves 3D stride-2 one-group undilated transposed convolutions')
    ad, ah = PAIRS[q]
    return tuple(P2.axis(g.spatial[i], g.kernel[i], g.padding[i], g.output_padding[i], a) for i, a in ((0, ad), (1, ah)))


def width(g):
    """[Axis w of aw = 0, Axis w of aw = 1], both in the T-tap form, T the larger tap count: a phase with fewer taps
    takes zero taps in front (tap(j) past the kernel for j < T - taps), its padding and computed extent grow by as
    many, its offset and live words are unchanged (the extended form of wgmma_volume.extend)."""
    axes = [P2.axis(g.spatial[2], g.kernel[2], g.padding[2], g.output_padding[2], aw) for aw in (0, 1)]
    taps = max(a.taps for a in axes)
    result = [P2.Axis(taps, a.residue, a.offset, a.computed + taps - a.taps, a.live) for a in axes]
    if result[0].computed != result[1].computed:
        raise ValueError('the width phases do not stack')
    return result


def zero_tap(g, a, j):
    """Whether width tap j of the (stacked) Axis a is a zero tap: its original tap is past the kernel."""
    return a.tap(j) >= g.kernel[2]


def stacked_conv(g, q):
    """The direct convolution of pair q: 2*OC output channels (aw*OC + oc), kernel (TD, TH, TW), padding T - 1."""
    d, h = depth_height(g, q)
    w = width(g)[0]
    return C.Conv(2 * g.rows, 2 * g.oc, g.ic, g.spatial, (d.taps, h.taps, w.taps),
                  padding=(d.taps - 1, h.taps - 1, w.taps - 1))


def stacked_convs(g):
    return [stacked_conv(g, q) for q in range(len(PAIRS))]


def groups(g):
    """The pairs grouped by weight count, in order of first appearance (one gather per group)."""
    result = {}
    for q, d in enumerate(stacked_convs(g)):
        result.setdefault(d.weights, []).append(q)
    return list(result.values())


# ---------------------------------------------------------------------------------------------------------------
# Stages

def stacked_krsc_source(g, group):
    """One exact loop over the group's weight count writing the rounded stacked KRSC weights of its pairs:
    s_q[(((oc'*TD + jd)*TH + jh)*TW + jw)*IC + ic] = tf32-rna/v1(w[(((ic*OC + oc)*KD + tap_d(jd))*KH + tap_h(jh))*KW
    + tap_w(aw, jw)]) with aw = oc' div OC, oc = oc' mod OC, tap(j) = r + 2*rev(j), rev(j) = ((j+1)*(T-1)) mod T (index
    subtraction has no bounded admission rule) and the width residue r = (aw + p_w) mod 2; +0 where tap_w is past the
    kernel (a zero tap), whose read address is taken modulo the weight view (that word is not used)."""
    convs = stacked_convs(g)
    n = convs[group[0]].weights
    kd, kh, kw = g.kernel
    views = G.Views([('w', g.weights), *((f's{q}', n) for q in group)], [])
    e = G.Emitter()
    k = e.index
    tw = width(g)[0].taps
    body = [f'%ic = arith.remui %i, {k(g.ic)} : index',
            f'%t = arith.divui %i, {k(g.ic)} : index']
    for q in group:
        d_axis, h_axis = depth_height(g, q)
        td, th, _ = convs[q].kernel
        body += [
            f'%jw{q} = arith.remui %t, {k(tw)} : index',
            f'%dh{q} = arith.divui %t, {k(tw)} : index',
            f'%jh{q} = arith.remui %dh{q}, {k(th)} : index',
            f'%dd{q} = arith.divui %dh{q}, {k(th)} : index',
            f'%jd{q} = arith.remui %dd{q}, {k(td)} : index',
            f'%ocs{q} = arith.divui %dd{q}, {k(td)} : index',
            f'%aw{q} = arith.divui %ocs{q}, {k(g.oc)} : index',
            f'%oc{q} = arith.remui %ocs{q}, {k(g.oc)} : index',
            # the width residue of phase aw: (aw + p_w) mod 2
            f'%awp{q} = arith.addi %aw{q}, {k(g.padding[2])} : index',
            f'%rw{q} = arith.remui %awp{q}, {k(2)} : index',
        ]
        for axis, t, residue in (('d', td, k(d_axis.residue)), ('h', th, k(h_axis.residue)), ('w', tw, f'%rw{q}')):
            body += [
                f'%j{axis}_next{q} = arith.addi %j{axis}{q}, %one : index',
                f'%j{axis}_prod{q} = arith.muli %j{axis}_next{q}, {k(t - 1)} : index',
                f'%j{axis}_rev{q} = arith.remui %j{axis}_prod{q}, {k(t)} : index',
                f'%t{axis}_two{q} = arith.muli %j{axis}_rev{q}, {k(2)} : index',
                f'%t{axis}{q} = arith.addi %t{axis}_two{q}, {residue} : index',
            ]
        body += [
            f'%icb{q} = arith.muli %ic, {k(g.oc)} : index',
            f'%row{q} = arith.addi %icb{q}, %oc{q} : index',
            f'%dbase{q} = arith.muli %row{q}, {k(kd)} : index',
            f'%d{q} = arith.addi %dbase{q}, %td{q} : index',
            f'%hbase{q} = arith.muli %d{q}, {k(kh)} : index',
            f'%h{q} = arith.addi %hbase{q}, %th{q} : index',
            f'%wbase{q} = arith.muli %h{q}, {k(kw)} : index',
            f'%addr{q} = arith.addi %wbase{q}, %tw{q} : index',
            f'%wrapped{q} = arith.remui %addr{q}, {k(g.weights)} : index',
            views.load('w', f'%wrapped{q}', f'%raw{q}'),
            f'%rb{q} = arith.bitcast %raw{q} : f32 to i32',
            f'%rm{q} = arith.andi %rb{q}, %magnitude : i32',
            f'%rn{q} = arith.cmpi ugt, %rm{q}, %infinity : i32',
            f'%ra{q} = arith.addi %rb{q}, %half : i32',
            f'%rk{q} = arith.andi %ra{q}, %keep : i32',
            f'%rs{q} = arith.select %rn{q}, %canonical, %rk{q} : i32',
            f'%rr{q} = arith.bitcast %rs{q} : i32 to f32',
            # a zero tap: tap_w past the kernel
            f'%zt{q} = arith.cmpi uge, %tw{q}, {k(kw)} : index',
            f'%rz{q} = arith.select %zt{q}, {e.f32(0.0)}, %rr{q} : f32',
            views.store(f's{q}', '%i', f'%rz{q}'),
        ]
    k(n)
    root = e.root() + [f'{name} = arith.constant {value} : i32' for name, value in WV.RNA_I32]
    loop = f'      scf.for %i = %zero to {k(n)} step %one {{\n' + G.indent(body, 8) + '      }\n'
    return G.function('stacked_krsc', views, root, loop), len(root)


def krsc_contract(g, group):
    k = len(group) + 1
    buffers = [{'argument': 0, 'alignment': 16, 'readable': True, 'writable': False,
                'initialized': [{'start': ['view_offset', 0], 'length': ['constant', 4 * g.weights]}]}]
    buffers += [{'argument': i, 'alignment': 16, 'readable': False, 'writable': True, 'initialized': []}
                for i in range(1, k)]
    return {'schema': 'kcert.source-contract/v1', 'scalars': [], 'buffers': buffers,
            'separations': [[i, j] for i in range(k) for j in range(i + 1, k)]}


def weight_stages(g, block=BLOCK):
    gs = groups(g)
    stages = []
    for group in gs:
        source, site = stacked_krsc_source(g, group)
        n = stacked_conv(g, group[0]).weights
        stages.append(Stage('weight' + ''.join(map(str, group)), source, krsc_contract(g, group),
                            ['w', *(f's{q}' for q in group)],
                            [('loop.parallelize', [site], [min(65535, -(-n // block)), block], [])]))
    return stages


def transpose_stage(g):
    """The rounded NDHWC transpose of x into `ndhwc` (wgmma_volume.transpose_stage) with the transpose tile of
    kernelbench_conv_standard/wgmma_conv.transpose_tile: 128 pixels at #73's shape (wgmma_volume's tile), a smaller
    printable one on the small CPU shapes whose plane 128 does not divide."""
    from bench.kernelbench.l1.conv.conv_standard import nhwc, wgmma_conv as SW
    layout = C.Conv(g.batches, 1, g.ic, g.spatial, (1, 1, 1))
    tile = SW.transpose_tile(layout)
    stage = WV.transpose_stage(g.batches, g.ic, g.spatial)
    stage.steps = [(nhwc.TRANSPOSE_PASS, [], [tile, min(65535, -(-nhwc.transpose_rows(layout) // tile))], [])]
    return stage


def plane_index(g, q):
    """(plane, (row pitch, depth pitch), static offset of (off_d, off_h)) of y_q's NCDHW rows."""
    d, h = depth_height(g, q)
    cw = width(g)[0].computed
    return d.computed * h.computed * cw, (cw, h.computed * cw), (d.offset * h.computed + h.offset) * cw


def gather_lines(e, views, g, index, lines, prefix='gq'):
    """Lines that load the logical NCDHW output word at flat `index` of [rows, OD, OH, OW] from the stacked planes
    y0..y3: y[b, oc, 2u + a] = y_q[b*2*OC + aw*OC + oc, u + off] per axis (q = 2*ad + ah; the width offset
    off_w(aw) = (aw + p_w) div 2 is computed). All four words are loaded and the depth and height parities select one.
    Returns the value name."""
    od, oh, ow = g.out
    k = e.index
    p = prefix
    lines += [
        f'%{p}_row = arith.divui {index}, {k(g.out_plane)} : index',
        f'%{p}_position = arith.remui {index}, {k(g.out_plane)} : index',
        f'%{p}_b = arith.divui %{p}_row, {k(g.oc)} : index',
        f'%{p}_oc = arith.remui %{p}_row, {k(g.oc)} : index',
        f'%{p}_d = arith.divui %{p}_position, {k(oh * ow)} : index',
        f'%{p}_hw = arith.remui %{p}_position, {k(oh * ow)} : index',
        f'%{p}_h = arith.divui %{p}_hw, {k(ow)} : index',
        f'%{p}_w = arith.remui %{p}_hw, {k(ow)} : index',
    ]
    for axis in 'dhw':
        lines += [f'%{p}_{axis}r = arith.remui %{p}_{axis}, {k(2)} : index',
                  f'%{p}_{axis}q = arith.divui %{p}_{axis}, {k(2)} : index']
    lines += [
        # the stacked row b*2*OC + aw*OC + oc and the width column u + off_w(aw)
        f'%{p}_b2 = arith.muli %{p}_b, {k(2)} : index',
        f'%{p}_bw = arith.addi %{p}_b2, %{p}_wr : index',
        f'%{p}_rowb = arith.muli %{p}_bw, {k(g.oc)} : index',
        f'%{p}_srow = arith.addi %{p}_rowb, %{p}_oc : index',
        f'%{p}_wp = arith.addi %{p}_wr, {k(g.padding[2])} : index',
        f'%{p}_woff = arith.divui %{p}_wp, {k(2)} : index',
        f'%{p}_col = arith.addi %{p}_wq, %{p}_woff : index',
    ]
    w = width(g)
    words = []
    for q, d in enumerate(stacked_convs(g)):
        plane, (hp, dp), offset = plane_index(g, q)
        d_axis, h_axis = depth_height(g, q)
        lines += [f'%{p}_base{q} = arith.muli %{p}_srow, {k(plane)} : index',
                  f'%{p}_doff{q} = arith.muli %{p}_dq, {k(dp)} : index',
                  f'%{p}_hoff{q} = arith.muli %{p}_hq, {k(hp)} : index',
                  f'%{p}_dh{q} = arith.addi %{p}_doff{q}, %{p}_hoff{q} : index',
                  f'%{p}_local{q} = arith.addi %{p}_dh{q}, %{p}_col : index',
                  f'%{p}_at{q} = arith.addi %{p}_base{q}, %{p}_local{q} : index']
        reach = ((od - 1) // 2 + d_axis.offset >= d_axis.computed or (oh - 1) // 2 + h_axis.offset >= h_axis.computed
                 or any((ow - 1) // 2 + a.offset >= a.computed for a in w))
        if reach:
            # a parity this pair never serves would read past its plane; admission bounds the read statically, so
            # the index is taken modulo the view (the same word for every output it reads)
            lines += [f'%{p}_shifted{q} = arith.addi %{p}_at{q}, {k(offset)} : index',
                      f'%{p}_address{q} = arith.remui %{p}_shifted{q}, {k(d.outputs)} : index']
        else:
            lines.append(f'%{p}_address{q} = arith.addi %{p}_at{q}, {k(offset)} : index')
        lines.append(views.load(f'y{q}', f'%{p}_address{q}', f'%{p}_word{q}'))
        words.append(f'%{p}_word{q}')
    lines += [f'%{p}_even_d = arith.cmpi eq, %{p}_dr, %zero : index',
              f'%{p}_even_h = arith.cmpi eq, %{p}_hr, %zero : index',
              f'%{p}_sh0 = arith.select %{p}_even_h, {words[0]}, {words[1]} : f32',
              f'%{p}_sh1 = arith.select %{p}_even_h, {words[2]}, {words[3]} : f32',
              f'%{p}_value = arith.select %{p}_even_d, %{p}_sh0, %{p}_sh1 : f32']
    return f'%{p}_value'


def plane_views(g):
    return [(f'y{q}', d.outputs) for q, d in enumerate(stacked_convs(g))]


def gather_stage(g, block=BLOCK, vector=4):
    views = G.Views([*plane_views(g), ('out', g.outputs)], ['count'])
    e = G.Emitter()
    body = []
    value = gather_lines(e, views, g, '%i', body)
    body.append(views.store('out', '%i', value))
    return flat_stage('out', views, e, body, [name for name, _ in views.buffers], 'count', g.outputs, block, vector)


def spec(problem=73, batches=None, ic=None, oc=None, spatial=None, *, grid=GRID, block=BLOCK, vector=4,
         word_fixture=False):
    """The pipeline of `problem`. `word_fixture`: every stage its plain exact source with no schedule (the CPU
    checks of the stacked decomposition)."""
    g = geometry(problem, batches, ic, oc, spatial)
    convs = stacked_convs(g)
    transpose = transpose_stage(g)
    weights = weight_stages(g, block)
    producer = {q: 1 + n for n, group in enumerate(groups(g)) for q in group}
    stages = [transpose] + weights
    for q, d in enumerate(convs):
        bindings = ['ndhwc', f's{q}', f'y{q}', ('scalar', 'conv_rows')]
        if word_fixture:
            from bench.kernelbench.l2.l2_61_77 import wgmma3d as V
            flat = V.flattened3d(d)
            stages.append(Stage(f'conv{q}', C.source(flat), C.contract(flat), bindings))
        else:
            stages.append(WV.conv_stage(d, f'conv{q}', grid, bindings, [{'stage': 0}, {'stage': producer[q]}, None, None]))
    stages.append(gather_stage(g, block, 0 if word_fixture else vector))
    if word_fixture:
        for stage in stages:
            stage.steps = []
    allocations = ([Allocation('x', g.inputs), Allocation('w', g.weights), Allocation('ndhwc', g.inputs)] +
                   [Allocation(f's{q}', d.weights) for q, d in enumerate(convs)] +
                   [Allocation(f'y{q}', d.outputs) for q, d in enumerate(convs)] + [Allocation('out', g.outputs)])
    s = PipelineSpec(allocations, [('conv_rows', 0), ('pixels', 0), ('count', 0)], stages)
    s.problem, s.geometry, s.convs, s.rows_capacity, s.mapping = problem, g, convs, g.rows, MAPPING
    s.full = active(s, g.rows)

    def consistent(values):
        count = values['count']
        rows = -(-count // g.out_plane)
        return values == active(s, rows, count)
    s.consistent = consistent
    return s


def conv_rows(g, rows):
    """The stacked rows the first `rows` logical rows need: logical row b*OC + oc reads stacked rows
    b*2*OC + oc and b*2*OC + OC + oc."""
    if rows == 0:
        return 0
    b, oc = divmod(rows - 1, g.oc)
    return b * 2 * g.oc + g.oc + oc + 1


def active(s, rows, count=None):
    g = s.geometry
    count = rows * g.out_plane if count is None else count
    values = dict(conv_rows=conv_rows(g, rows), pixels=tiles(rows, g.oc) * g.plane, count=count)
    if count > rows * g.out_plane or count <= (rows - 1) * g.out_plane:
        values['invalid'] = True
    return values


def activities(s):
    """The full caller, one image plus one row with one output short, and zero rows."""
    g = s.geometry
    rows = min(g.oc + 1, g.rows)
    return [dict(s.full), active(s, rows, rows * g.out_plane - 1), active(s, 0, 0)]


def active_words(s, name, values):
    g = s.geometry
    if name == 'ndhwc':
        return values['pixels'] * g.ic
    if name.startswith('s') and name[1:].isdigit():
        return s.convs[int(name[1:])].weights
    if name.startswith('y') and name[1:].isdigit():
        return values['conv_rows'] * s.convs[int(name[1:])].out_plane
    return values['count']


# ---------------------------------------------------------------------------------------------------------------
# Independent layouts and device oracles (torch)

def logical(g, planes, target):
    """Place the stacked planes (each [B, 2*OC, *computed]) at the transposed output (target [B, OC, OD, OH, OW]):
    y[b, oc, 2u + a] = y_q[b, aw*OC + oc, u + off] on every axis."""
    w = width(g)
    for q, (ad, ah) in enumerate(PAIRS):
        d, h = depth_height(g, q)
        for aw in (0, 1):
            a = w[aw]
            target[:, :, ad::2, ah::2, aw::2] = planes[q][:, aw * g.oc:(aw + 1) * g.oc,
                                                         d.offset:d.offset + d.live, h.offset:h.offset + h.live,
                                                         a.offset:a.offset + a.live]
    return target


def rounded_stacked_weights(torch, g, weight):
    """tf32-rna/v1 of each pair's stacked KRSC weight ([2*OC, TD, TH, TW, IC] flattened; weight [IC, OC, KD, KH, KW]):
    the two width phases' tap lists, a tap past the kernel reading a zero pad."""
    from bench.kernelbench.l1.conv.conv_standard.experiment_tf32 import rna_tensor
    padded = torch.nn.functional.pad(weight, (0, 2, 0, 2, 0, 2))
    result = []
    for q in range(len(PAIRS)):
        d, h = depth_height(g, q)
        halves = []
        for a in width(g):
            taps = [[a_.tap(i) for i in range(a_.taps)] for a_ in (d, h, a)]
            krsc = padded[:, :, taps[0]][:, :, :, taps[1]][:, :, :, :, taps[2]].permute(1, 2, 3, 4, 0)
            halves.append(krsc)
        result.append(rna_tensor(torch, torch.cat(halves, dim=0).contiguous()).reshape(-1))
    return result


def stacked_weight_words(torch, g, weight, q):
    """An independent integer mirror of stacked_krsc_source's index arithmetic: the words the gather writes to s_q
    (weight: the flat [IC, OC, KD, KH, KW] words)."""
    from bench.kernelbench.l1.conv.conv_standard.experiment_tf32 import rna_tensor
    d = stacked_conv(g, q)
    td, th, tw = d.kernel
    kd, kh, kw = g.kernel
    d_axis, h_axis = depth_height(g, q)
    i = torch.arange(d.weights, device=weight.device, dtype=torch.int64)
    ic, t = i % g.ic, i // g.ic
    jw, rest = t % tw, t // tw
    jh, rest = rest % th, rest // th
    jd, ocs = rest % td, rest // td
    aw, oc = ocs // g.oc, ocs % g.oc
    tap_d = ((jd + 1) * (td - 1)) % td * 2 + d_axis.residue
    tap_h = ((jh + 1) * (th - 1)) % th * 2 + h_axis.residue
    tap_w = ((jw + 1) * (tw - 1)) % tw * 2 + (aw + g.padding[2]) % 2
    address = ((((ic * g.oc + oc) * kd + tap_d) * kh + tap_h) * kw + tap_w) % g.weights
    words = rna_tensor(torch, weight.reshape(-1)[address].contiguous())
    return torch.where(tap_w >= kw, torch.zeros_like(words), words)


def stacked_oracles(torch, problem, data, x):
    """The oracles of a package Problem (problem.spec, problem.count) on the resident words after a run; x is the
    unrounded NCDHW input. ndhwc and s_q bitwise (two spellings of s_q agree); y_q within the wgmma native envelope
    and the same across activities; out bitwise the placement of the published y_q words, and that placement against
    conv_transpose3d of the rounded operands. Returns (oracles, placed logical output)."""
    import json
    import time
    from bench.kernelbench.l2.common import experiment as E
    s = problem.spec
    g = s.geometry
    weight = data['w'].view(g.ic, g.oc, *g.kernel)
    krsc = rounded_stacked_weights(torch, g, weight)
    published = [data[f'y{q}'].view(g.batches, 2 * g.oc, *d.out).clone() for q, d in enumerate(s.convs)]
    reports = []
    for q, d in enumerate(s.convs):
        tick = time.monotonic()
        reports.append(WV.conv_envelope_check(torch, d, x, krsc[q], published[q], f'conv{q}'))
        print(json.dumps(dict(stage=f'conv{q}', seconds=time.monotonic() - tick,
                              max_error_over_native_envelope=reports[q]['max_error_over_native_envelope'])), flush=True)
    placed = logical(g, published, torch.empty((g.batches, g.oc, *g.out), device=x.device, dtype=torch.float32))
    placement = placement_check(torch, g, x, weight, placed)

    def plane_check(q):
        def check(actual, want, values):
            report = E.compare_bitwise(torch, actual, want)
            if report['differing_words']:
                raise AssertionError(f'conv{q} words differ across checked activities')
            report['native_envelope'] = reports[q]
            return report
        return check

    def out_check(actual, want, values):
        report = E.compare_bitwise(torch, actual, want)
        if report['differing_words']:
            raise AssertionError(f'out: {report["differing_words"]} words differ from the placed stacked words')
        report['placement'] = placement
        return report

    result = {'ndhwc': (WV.rounded_ndhwc(torch, x), problem.count('ndhwc'), 'bitwise')}
    for q in range(len(PAIRS)):
        mirror = stacked_weight_words(torch, g, data['w'], q)
        if not torch.equal(mirror.view(torch.int32), krsc[q].view(torch.int32)):
            raise AssertionError(f'pair {q}: the stacked KRSC mirrors disagree')
        result[f's{q}'] = (mirror, problem.count(f's{q}'), 'bitwise')
        result[f'y{q}'] = (published[q].reshape(-1), problem.count(f'y{q}'), plane_check(q))
    result['out'] = (placed.reshape(-1), problem.count('out'), out_check)
    return result, placed


def placement_check(torch, g, x, weight, logical_y, batches=2):
    """The assembled output against conv_transpose3d of the rounded operands in FP64, on the first `batches` images,
    within the largest stacked conv's native envelope. A misplaced word (a wrong offset, pair, channel half or tap)
    is off by a whole product sum."""
    from bench.kernelbench.l1.conv.conv_standard.experiment_tf32 import rna_tensor
    from bench.kernelbench.l2.common import wgmma_conv as W
    factor, noise = W.native_envelope(max(d.terms for d in stacked_convs(g)))
    w = rna_tensor(torch, weight.contiguous()).double()
    kwargs = dict(stride=g.stride, padding=g.padding, output_padding=g.output_padding)
    worst = 0.0
    for b in range(min(batches, logical_y.shape[0])):
        rounded = rna_tensor(torch, x[b:b + 1].contiguous()).double()
        ideal = torch.nn.functional.conv_transpose3d(rounded, w, **kwargs)
        mass = torch.nn.functional.conv_transpose3d(rounded.abs(), w.abs(), **kwargs)
        bound = (factor * mass + noise + 1e-12 * mass) * (1 + 2.0 ** -30)
        difference = (logical_y[b:b + 1].double() - ideal).abs()
        if not bool((difference <= bound).all()):
            raise AssertionError('stacked words misplaced: the assembled output is outside the transposed envelope')
        worst = max(worst, float((difference / bound).max()))
    return {'images': min(batches, logical_y.shape[0]), 'max_error_over_envelope': worst,
            'relation': 'assembled stacked phase words against conv_transpose3d of the rounded operands'}


def summary(g):
    """Per stacked pair: kernel, padding, terms, computed and live extents, width taps and the volumetric-form check."""
    rows = []
    for q, d in enumerate(stacked_convs(g)):
        d_axis, h_axis = depth_height(g, q)
        rows.append({'pair': q, 'parity': list(PAIRS[q]), 'kernel': list(d.kernel), 'padding': list(d.padding),
                     'out_channels': d.oc, 'terms': d.terms, 'computed': list(d.out),
                     'live': [d_axis.live, h_axis.live, [a.live for a in width(g)]],
                     'width_taps': [[a.tap(i) for i in range(a.taps)] for a in width(g)],
                     'fits': not WV.fits(d), 'reasons': WV.fits(d)})
    return rows


def flops(d):
    return 2 * d.rows * prod(d.out) * d.terms
