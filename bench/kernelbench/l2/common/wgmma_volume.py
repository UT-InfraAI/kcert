"""The volumetric im2col wgmma conv for the Level 2 3D convolutions other than #77 (#47, #20, #38; #34 checked)
on h100@v0 (study/compiler_requests/tf32-wgmma-conv3d-l2). Flag KCERT_WGMMA_CONV3D (#77's), default off.

Every conv stage here is #77's: the volumetric NHWC form of the standard convolution source
(kernelbench_l2_61_77/wgmma3d.flattened3d), requested as contraction.tf32_wgmma [grid] ["conv-premised"] (the
guard-free im2col kernel, 320 threads), which the printer prints in its volumetric form (emit/WgmmaConvPrinter.v
wc3_volumeb: rank-5 TMA im2col loads, spec/target/TmaIm2col5.v; machine spec/machine/WgmmaConvVolume.v). Its relation
is tf32-wgmma-conv-output-budget/v1 under the guard-free input-range precondition
(Tf32PipelineStage.source_api_tf32_wgmma_conv_volume_refinement_views_at), whose caller side the runner checks host
side (wgmma_conv.check_model_words). Nothing in the trusted base changes: no machine, premise, IR attribute,
pass or tensor-map entry is added.

Two routes onto it:
- the direct route (#47): a unit-stride 3D convolution is the stage itself: the rounded NDHWC transpose
  (`transpose_stage`), the rounded KRSC gather (`direct_weight_stage`, kernelbench_conv_standard/wgmma_conv
  .krsc_source, whose tap order (kd*KH + kh)*KW + kw is the template's), and the conv stage (`conv_stage`);
- the phase route (#20, #38, #34): a stride-2 3D transposed convolution splits per axis into two output phases
  (kernelbench_l2_common/wgmma_phase.py: `axis`), so into 2^3 = 8 phases (ad, ah, aw), phase j = 4 ad + 2 ah + aw.
  Phase j is the stride-1 direct convolution, over the original input, of kernel (TD, TH, TW) with symmetric padding
  (TD - 1, TH - 1, TW - 1), which the rank-5 im2col boxes zero-fill, and the flipped tap subset of the weight:
      z_j[u] = sum over (jd, jh, jw) of x[u + j - (T - 1)] * w[tap_d(jd), tap_h(jh), tap_w(jw)],
      y[2u + a] = z_j[u + off]   (per axis; tap(j) = r + 2 (T - 1 - j), r = (a + p) mod 2, off = (a + p) div 2).
  This is the 2D phase route (#36, #91: analyses/numerics/WgmmaPhaseConv.v) with one more axis; the per-axis
  correspondence (wpc_axis_sum, wpc_hit_tap) is the same on every axis. Every phase is unit stride, so every phase
  is in the volumetric form's class: it uses the same machine.

`fits` mirrors the printer's gate (WgmmaConv3dIm2col.wc3_formb, WgmmaConvPrinter.wc3_volumeb, the template's term
limit) on a direct geometry. `gather` emits the exact re-indexing of a later stage that reads the logical NCDHW output
of a phase route from the eight phase planes (all eight words loaded, the parities select one, as the 2D epilogues).
"""
from __future__ import annotations

from math import prod

from bench.kernelbench.l1.conv.conv_standard import nhwc, workload as C
from bench.kernelbench.l2.l2_61_77 import wgmma3d as V
from bench.kernelbench.l2.common import wgmma_conv as W
from bench.kernelbench.l2.common import wgmma_phase as P2
from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec, Stage
from bench.kernelbench.l2.gemm import stages as G

ENV = V.ENV                    # KCERT_WGMMA_CONV3D
MAPPING = V.MAPPING            # 'wgmma3d'
GRID = V.GRID                  # 114: one 320-thread block per SM of the H100 PCIe
STRINGS = list(V.STRINGS)      # ["conv-premised"]
TERM_LIMIT = 4608              # Tf32ConvContraction.tg_term_limit
CHUNK = 32                     # 32-word chunks (WgmmaConvPlan.wc_chunk)
PHASES = tuple((ad, ah, aw) for ad in (0, 1) for ah in (0, 1) for aw in (0, 1))   # phase j = 4 ad + 2 ah + aw
RNA_I32 = P2.RNA_I32
BLOCK = 256


def requested() -> bool:
    """Whether KCERT_WGMMA_CONV3D=1 selects the volumetric routes (default off)."""
    return V.requested()


# ---------------------------------------------------------------------------------------------------------------
# The class of the volumetric form

def fits(d):
    """Why a direct 3D convolution d (C.Conv, unflattened, one group, no bias) is or is not printed in the volumetric
    form: [] when it is. Mirrors WgmmaConv3dIm2col.wc3_formb (with WgmmaConvPlan.wc_im2colb, wc_tap_reuse_adopted =
    false), WgmmaConvPrinter.wc3_volumeb / wc_oc_printedb and Tf32ConvContraction.tg_term_limit."""
    reasons = []
    if d.dims != 3:
        reasons.append('not 3D')
        return reasons
    if d.spatial[0] == 1:
        reasons.append('one input depth plane (the 2D form)')
    if d.bias:
        reasons.append('a bias (the volumetric form prints no bias)')
    if d.stride != (1, 1, 1):
        reasons.append(f'stride {d.stride} (the form reads unit-stride windows)')
    if d.dilation[2] != 1:
        reasons.append('width dilation')
    if d.ic % CHUNK:
        reasons.append(f'IC {d.ic} not a multiple of {CHUNK}')
    if d.oc not in (64, 128):
        reasons.append(f'OC {d.oc} not in the plan cases (64, 128)')
    elif (d.oc * CHUNK) % 1024:
        reasons.append('OC x chunk not a multiple of 1024 words')
    kd, kh, kw = d.kernel
    pd, ph, pw = d.padding
    offsets = ((kd - 1) * d.dilation[0], (kh - 1) * d.dilation[1], kw - 1)
    if any(o > 15 for o in offsets):
        reasons.append(f'im2col offsets {offsets} outside [0, 15]')
    corners = [-p for p in (pw, ph, pd)] + [p - o for p, o in zip((pw, ph, pd), offsets[::-1])]
    if any(not -16 <= c <= 15 for c in corners):
        reasons.append(f'corners {corners} outside [-16, 15]')
    if d.terms > TERM_LIMIT:
        reasons.append(f'K = {d.terms} above tg_term_limit {TERM_LIMIT} (split into channel slices)')
    return reasons


def corners(d):
    """The rank-5 map's (lower, upper) pixel-box corners in (W, H, D) and the largest im2col offsets."""
    offsets = ((d.kernel[2] - 1), (d.kernel[1] - 1) * d.dilation[1], (d.kernel[0] - 1) * d.dilation[0])
    pads = (d.padding[2], d.padding[1], d.padding[0])
    return [-p for p in pads], [p - o for p, o in zip(pads, offsets)], list(offsets)


# ---------------------------------------------------------------------------------------------------------------
# Stages

def transpose_stage(batches, ic, spatial, source='x', target='ndhwc', name='transpose'):
    """The rounded NDHWC transpose: ndhwc[(b*P + p)*IC + c] = tf32-rna/v1(source[(b*IC + c)*P + p])
    (nhwc.transpose_source of the 3D layout, rounded), scalar `pixels` = B*P."""
    layout = C.Conv(batches, 1, ic, spatial, (1, 1, 1))
    return Stage(name, nhwc.transpose_source(layout, rounded=True), nhwc.transpose_contract(layout),
                 [source, target, ('scalar', 'pixels')],
                 [(nhwc.TRANSPOSE_PASS, [], [W.TRANSPOSE_TILE,
                                            min(65535, -(-nhwc.transpose_rows(layout) // W.TRANSPOSE_TILE))], [])])


def direct_weight_stage(d):
    """Rounded KRSC transpose with OC batches, IC channels and KD*KH*KW pixels."""
    return W.weight_transpose_stage(d)


def conv_stage(d, name, grid, bindings, producers):
    """The volumetric conv stage of the direct convolution d: the guard-free kernel over the volumetric NHWC form."""
    reasons = fits(d)
    if reasons:
        raise ValueError(f'{name}: outside the volumetric form: {"; ".join(reasons)}')
    flat = V.flattened3d(d)
    return Stage(name, C.source(flat), C.contract(flat), list(bindings), [(W.PASS, [], [grid], list(STRINGS))],
                 marker=W.MARKER, policy=C.POLICY, producers=list(producers))


# ---------------------------------------------------------------------------------------------------------------
# The 3D phase route

def extended(g):
    """Whether the phases of g are in the extended form (`extend`): a phase of one tap on every axis takes a second,
    zero, width tap, so that its weight count is that of the 2-tap phases and one gather serves both."""
    return getattr(g, 'phase_extend', False)


def extend(g):
    """Select the extended form for g (a ConvTranspose; returns it). The 1x1x1 phase (#20 and #38: phase 0) becomes
    1x1x2 with padding (0, 0, 1): z[v] = x[v - 1]*0 + x[v]*w[tap], the same products plus one zero term, so the same
    live words y[2u] = z[u] (offset 0) and one spare output. Its flipped tap 0 is the original tap r + 2, past the
    kernel: the gather writes +0 there (`phase_krsc_source`). One fewer weight gather: #38's pipeline is at sixteen
    stages, the mixed-pipeline limit."""
    g.phase_extend = True
    return g


def axes(g):
    """[(Axis d, Axis h, Axis w)] of the eight phases of a 3D stride-2 transposed geometry (ConvTranspose); in the
    extended form a 1x1x1 phase has a 2-tap width axis whose tap 0 is a zero tap (`zero_tap`)."""
    if len(g.spatial) != 3 or g.stride != (2, 2, 2) or g.groups != 1 or g.dilation != (1, 1, 1):
        raise ValueError('the 3D phase route serves 3D stride-2 one-group undilated transposed convolutions')
    result = []
    for a in PHASES:
        t = [P2.axis(g.spatial[i], g.kernel[i], g.padding[i], g.output_padding[i], a[i]) for i in range(3)]
        if extended(g) and all(x.taps == 1 for x in t):
            w = t[2]
            t[2] = P2.Axis(2, w.residue, w.offset, w.computed + 1, w.live)
        result.append(tuple(t))
    return result


def zero_tap(g, axis, a, j):
    """Whether phase tap j of the Axis a on spatial axis `axis` is a zero tap of the extended form (its original
    tap is past the kernel)."""
    return a.tap(j) >= g.kernel[axis]


def phase_conv(g, j):
    """The direct convolution phase j computes: kernel (TD, TH, TW), padding (TD - 1, TH - 1, TW - 1)."""
    t = axes(g)[j]
    return C.Conv(g.rows, g.oc, g.ic, g.spatial, tuple(a.taps for a in t), padding=tuple(a.taps - 1 for a in t))


def phase_convs(g):
    return [phase_conv(g, j) for j in range(len(PHASES))]


def groups(g):
    """The phases grouped by weight count in order of first appearance (one gather per group: a caller argument
    has one memref type, its extent included, across the stages that bind it)."""
    result = {}
    for j, d in enumerate(phase_convs(g)):
        result.setdefault(d.weights, []).append(j)
    return list(result.values())


def phase_krsc_source(g, group):
    """One exact loop over the group's weight count writing the rounded KRSC views of its phases:
    w_j[((oc*TD + jd)*TH + jh)*TW + jw)*IC + ic] = tf32-rna/v1(w[(((ic*OC + oc)*KD + tap_d(jd))*KH + tap_h(jh))*KW
    + tap_w(jw)]), the reversal spelled ((j+1)*(T-1)) mod T (index subtraction has no bounded admission rule).
    In the extended form a zero width tap (original tap past the kernel) writes +0; its read address, which may pass
    the weight view, is taken modulo the view (that word is not used)."""
    phases = phase_convs(g)
    n = phases[group[0]].weights
    kd, kh, kw = g.kernel
    views = G.Views([('w', g.weights), *((f'w{j}', n) for j in group)], [])
    e = G.Emitter()
    k = e.index
    body = [f'%ic = arith.remui %i, {k(g.ic)} : index',
            f'%t = arith.divui %i, {k(g.ic)} : index',
            f'%ic_base = arith.muli %ic, {k(g.oc)} : index']
    for j in group:
        ad, ah, aw = axes(g)[j]
        td, th, tw = phases[j].kernel
        body += [
            f'%jw{j} = arith.remui %t, {k(tw)} : index',
            f'%dh{j} = arith.divui %t, {k(tw)} : index',
            f'%jh{j} = arith.remui %dh{j}, {k(th)} : index',
            f'%dd{j} = arith.divui %dh{j}, {k(th)} : index',
            f'%jd{j} = arith.remui %dd{j}, {k(td)} : index',
            f'%oc{j} = arith.divui %dd{j}, {k(td)} : index',
        ]
        for axis, a, t in (('d', ad, td), ('h', ah, th), ('w', aw, tw)):
            body += [
                f'%j{axis}_next{j} = arith.addi %j{axis}{j}, %one : index',
                f'%j{axis}_prod{j} = arith.muli %j{axis}_next{j}, {k(t - 1)} : index',
                f'%j{axis}_rev{j} = arith.remui %j{axis}_prod{j}, {k(t)} : index',
                f'%t{axis}_two{j} = arith.muli %j{axis}_rev{j}, {k(2)} : index',
                f'%t{axis}{j} = arith.addi %t{axis}_two{j}, {k(a.residue)} : index',
            ]
        body += [
            f'%row{j} = arith.addi %ic_base, %oc{j} : index',
            f'%dbase{j} = arith.muli %row{j}, {k(kd)} : index',
            f'%d{j} = arith.addi %dbase{j}, %td{j} : index',
            f'%hbase{j} = arith.muli %d{j}, {k(kh)} : index',
            f'%h{j} = arith.addi %hbase{j}, %th{j} : index',
            f'%wbase{j} = arith.muli %h{j}, {k(kw)} : index',
            f'%addr{j} = arith.addi %wbase{j}, %tw{j} : index',
        ]
        zero = zero_tap(g, 2, aw, 0)
        if zero:
            body += [f'%wrapped{j} = arith.remui %addr{j}, {k(g.weights)} : index',
                     views.load('w', f'%wrapped{j}', f'%raw{j}')]
        else:
            body.append(views.load('w', f'%addr{j}', f'%raw{j}'))
        body += [
            f'%rb{j} = arith.bitcast %raw{j} : f32 to i32',
            f'%rm{j} = arith.andi %rb{j}, %magnitude : i32',
            f'%rn{j} = arith.cmpi ugt, %rm{j}, %infinity : i32',
            f'%ra{j} = arith.addi %rb{j}, %half : i32',
            f'%rk{j} = arith.andi %ra{j}, %keep : i32',
            f'%rs{j} = arith.select %rn{j}, %canonical, %rk{j} : i32',
            f'%rr{j} = arith.bitcast %rs{j} : i32 to f32',
        ]
        if zero:
            # the zero width tap: tap_w(jw) = r + 2 (T - 1 - jw) past the kernel, that is jw = 0
            body += [f'%zt{j} = arith.cmpi eq, %jw{j}, %zero : index',
                     f'%rz{j} = arith.select %zt{j}, {e.f32(0.0)}, %rr{j} : f32',
                     views.store(f'w{j}', '%i', f'%rz{j}')]
        else:
            body.append(views.store(f'w{j}', '%i', f'%rr{j}'))
    k(n)
    root = e.root() + [f'{name} = arith.constant {value} : i32' for name, value in RNA_I32]
    loop = f'      scf.for %i = %zero to {k(n)} step %one {{\n' + G.indent(body, 8) + '      }\n'
    return G.function('phase_krsc', views, root, loop), len(root)


def phase_weight_stages(g, block=BLOCK):
    """One exact gather per weight-count group: 'weight' when there is one group, else 'weight<phases>'."""
    gs = groups(g)
    stages = []
    for group in gs:
        source, site = phase_krsc_source(g, group)
        n = phase_conv(g, group[0]).weights
        name = 'weight' if len(gs) == 1 else 'weight' + ''.join(map(str, group))
        stages.append(Stage(name, source, P2.phase_krsc_contract(g, group), ['w', *(f'w{j}' for j in group)],
                            [('loop.parallelize', [site], [min(65535, -(-n // block)), block], [])]))
    return stages


def phase_prefix(g, grid=GRID, source='x', source_stage=None, word_fixture=False):
    """transpose (of `source` into `ndhwc`), the weight gathers, phase0..phase7 (allocations ndhwc, w0..w7, y0..y7;
    scalars pixels, rows). `source_stage`: the index of the exact stage that writes `source` (None: the caller's), so
    the stage indices here start after it (only budget stages declare producers). `word_fixture`: every stage its
    plain exact source with no schedule."""
    first = 0 if source_stage is None else source_stage + 1
    phases = phase_convs(g)
    transpose = transpose_stage(g.batches, g.ic, g.spatial, source=source)
    weights = phase_weight_stages(g)
    producer = {j: first + 1 + k for k, group in enumerate(groups(g)) for j in group}
    stages = [transpose] + weights
    for j, d in enumerate(phases):
        if word_fixture:
            flat = V.flattened3d(d)
            stages.append(Stage(f'phase{j}', C.source(flat), C.contract(flat),
                                ['ndhwc', f'w{j}', f'y{j}', ('scalar', 'rows')]))
        else:
            stages.append(conv_stage(d, f'phase{j}', grid, ['ndhwc', f'w{j}', f'y{j}', ('scalar', 'rows')],
                                     [{'stage': first}, {'stage': producer[j]}, None, None]))
    if word_fixture:
        for stage in stages:
            stage.steps = []
    return stages


def phase_allocations(g):
    phases = phase_convs(g)
    return ([Allocation('ndhwc', g.inputs)] + [Allocation(f'w{j}', d.weights) for j, d in enumerate(phases)] +
            [Allocation(f'y{j}', d.outputs) for j, d in enumerate(phases)])


def phase_pipeline(g, grid=GRID):
    """Build a standalone checked producer for the eight packed NCDHW phases.

    The caller supplies the original input and weights. Row activity covers
    channel rows, and pixels covers all input volumes touched by those rows.
    Consumers use the phase layout given by phase_index.
    """
    stages = phase_prefix(g, grid)
    allocations = [Allocation('x', g.inputs), Allocation('w', g.weights)] + phase_allocations(g)
    capacity, channels, plane = g.rows, g.oc, g.plane
    pipeline = PipelineSpec(allocations, [('rows', capacity), ('pixels', g.batches * plane)], stages)

    def consistent(values):
        rows = values['rows']
        return 0 <= rows <= capacity and values['pixels'] == -(-rows // channels) * plane

    pipeline.consistent = consistent
    return pipeline


def phase_index(g, j):
    """(plane, (row pitch, depth pitch), offset of the first live output) of y_j's NCDHW rows."""
    ad, ah, aw = axes(g)[j]
    ch, cw = ah.computed, aw.computed
    return ad.computed * ch * cw, (cw, ch * cw), (ad.offset * ch + ah.offset) * cw + aw.offset


def gather(e, views, g, index, lines, prefix='gq'):
    """Lines that load the logical transposed output word at flat NCDHW `index` (of [rows, OD, OH, OW]) from the
    eight phase planes y0..y7: y[2u + a] = y_j[u + off] per axis; all eight words are loaded and the parities select
    one. Returns the value name."""
    od, oh, ow = g.out
    k = e.index
    p = prefix
    lines += [
        f'%{p}_row = arith.divui {index}, {k(g.out_plane)} : index',
        f'%{p}_position = arith.remui {index}, {k(g.out_plane)} : index',
        f'%{p}_d = arith.divui %{p}_position, {k(oh * ow)} : index',
        f'%{p}_hw = arith.remui %{p}_position, {k(oh * ow)} : index',
        f'%{p}_h = arith.divui %{p}_hw, {k(ow)} : index',
        f'%{p}_w = arith.remui %{p}_hw, {k(ow)} : index',
    ]
    for axis in 'dhw':
        lines += [f'%{p}_{axis}r = arith.remui %{p}_{axis}, {k(2)} : index',
                  f'%{p}_{axis}q = arith.divui %{p}_{axis}, {k(2)} : index']
    words = []
    for j, d in enumerate(phase_convs(g)):
        plane, (hp, dp), offset = phase_index(g, j)
        ad, ah, aw = axes(g)[j]
        name = f'y{j}'
        lines += [f'%{p}_base{j} = arith.muli %{p}_row, {k(plane)} : index',
                  f'%{p}_doff{j} = arith.muli %{p}_dq, {k(dp)} : index',
                  f'%{p}_hoff{j} = arith.muli %{p}_hq, {k(hp)} : index',
                  f'%{p}_dh{j} = arith.addi %{p}_doff{j}, %{p}_hoff{j} : index',
                  f'%{p}_local{j} = arith.addi %{p}_dh{j}, %{p}_wq : index',
                  f'%{p}_at{j} = arith.addi %{p}_base{j}, %{p}_local{j} : index']
        reach = any((n - 1) // 2 + a.offset >= a.computed for n, a in zip(g.out, (ad, ah, aw)))
        if reach:
            # a parity this phase never serves would read past its plane; admission bounds the read statically, so
            # the index is taken modulo the view (the same word for every output it reads)
            lines += [f'%{p}_shifted{j} = arith.addi %{p}_at{j}, {k(offset)} : index',
                      f'%{p}_address{j} = arith.remui %{p}_shifted{j}, {k(d.outputs)} : index']
        else:
            lines.append(f'%{p}_address{j} = arith.addi %{p}_at{j}, {k(offset)} : index')
        lines.append(views.load(name, f'%{p}_address{j}', f'%{p}_word{j}'))
        words.append(f'%{p}_word{j}')
    lines += [f'%{p}_even_d = arith.cmpi eq, %{p}_dr, %zero : index',
              f'%{p}_even_h = arith.cmpi eq, %{p}_hr, %zero : index',
              f'%{p}_even_w = arith.cmpi eq, %{p}_wr, %zero : index']
    # j = 4 ad + 2 ah + aw: select on w, then h, then d
    level = []
    for pair in range(4):
        lines.append(f'%{p}_sw{pair} = arith.select %{p}_even_w, {words[2 * pair]}, {words[2 * pair + 1]} : f32')
        level.append(f'%{p}_sw{pair}')
    for pair in range(2):
        lines.append(f'%{p}_sh{pair} = arith.select %{p}_even_h, {level[2 * pair]}, {level[2 * pair + 1]} : f32')
    lines.append(f'%{p}_value = arith.select %{p}_even_d, %{p}_sh0, %{p}_sh1 : f32')
    return f'%{p}_value'


def phase_position(e, g, prefix='ps'):
    """Lines, once per spatial position `%column` of [rows, OD*OH*OW] with row base `%r` * `%width` channels, that
    give each phase's local address of the position and the three parities (`select_phase` reads with them)."""
    od, oh, ow = g.out
    k = e.index
    p = prefix
    lines = [f'%{p}_first = arith.muli %r, %width : index',
             f'%{p}_d = arith.divui %column, {k(oh * ow)} : index',
             f'%{p}_hw = arith.remui %column, {k(oh * ow)} : index',
             f'%{p}_h = arith.divui %{p}_hw, {k(ow)} : index',
             f'%{p}_w = arith.remui %{p}_hw, {k(ow)} : index']
    for axis in 'dhw':
        lines += [f'%{p}_{axis}r = arith.remui %{p}_{axis}, {k(2)} : index',
                  f'%{p}_{axis}q = arith.divui %{p}_{axis}, {k(2)} : index',
                  f'%{p}_even_{axis} = arith.cmpi eq, %{p}_{axis}r, %zero : index']
    for j in range(len(PHASES)):
        _, (hp, dp), offset = phase_index(g, j)
        lines += [f'%{p}_doff{j} = arith.muli %{p}_dq, {k(dp)} : index',
                  f'%{p}_hoff{j} = arith.muli %{p}_hq, {k(hp)} : index',
                  f'%{p}_dh{j} = arith.addi %{p}_doff{j}, %{p}_hoff{j} : index',
                  f'%{p}_local{j} = arith.addi %{p}_dh{j}, %{p}_wq : index',
                  f'%{p}_position{j} = arith.addi %{p}_local{j}, {k(offset)} : index']
    return lines


def select_phase(e, views, g, channel, lines, *, prefix, nested, position='ps'):
    """Lines that load the logical word of channel row `%{position}_first + channel` at the position of
    `phase_position` from the one phase plane its parities select (scf.if on d, then h, then w; j = 4 ad + 2 ah + aw),
    the address y_j[row*plane_j + local_j] of `gather`. Every branch loads one word, so a warp reads one or two phase
    rows at consecutive addresses instead of all eight planes. Outside a loop body (`nested` false) the selection is
    wrapped in a one-iteration loop. Returns the value name."""
    k = e.index
    q, p = f'{prefix}{position}', position
    phases = phase_convs(g)
    body = [f'%{q}_row = arith.addi %{p}_first, {channel} : index']

    def leaf(j, depth):
        plane, _, offset = phase_index(g, j)
        ad, ah, aw = axes(g)[j]
        pad = '  ' * depth
        reach = any((n - 1) // 2 + a.offset >= a.computed for n, a in zip(g.out, (ad, ah, aw)))
        out = [f'{pad}%{q}_base{j} = arith.muli %{q}_row, {k(plane)} : index',
               f'{pad}%{q}_at{j} = arith.addi %{q}_base{j}, %{p}_position{j} : index']
        address = f'%{q}_at{j}'
        if reach:
            # as `gather`: admission bounds the read statically, so the index is taken modulo the view
            out.append(f'{pad}%{q}_address{j} = arith.remui %{q}_at{j}, {k(phases[j].outputs)} : index')
            address = f'%{q}_address{j}'
        out += [pad + views.load(f'y{j}', address, f'%{q}_word{j}'), f'{pad}scf.yield %{q}_word{j} : f32']
        return out

    def tree(level, j, depth):
        if level == 3:
            return leaf(j, depth)
        axis, bit = 'dhw'[level], 4 >> level
        name = f'%{q}_{axis}{j}'
        pad = '  ' * depth
        inner = [f'{pad}{name} = scf.if %{p}_even_{axis} -> (f32) {{']
        inner += tree(level + 1, j, depth + 1)
        inner.append(f'{pad}}} else {{')
        inner += tree(level + 1, j + bit, depth + 1)
        inner.append(f'{pad}}}')
        if level:
            inner.append(f'{pad}scf.yield {name} : f32')
        return inner

    body += tree(0, 0, 0)
    chosen = f'%{q}_d0'
    if nested:
        lines += body
        return chosen
    lines.append(f'%{q}_value = scf.for %{q}_once = %zero to %one step %one '
                 f'iter_args(%{q}_unused = %zero_float) -> (f32) {{')
    lines += ['  ' + line for line in body] + [f'  scf.yield {chosen} : f32', '}']
    return f'%{q}_value'


def phase_views(g):
    """The (name, words) of the eight phase planes, for a later stage's G.Views."""
    return [(f'y{j}', d.outputs) for j, d in enumerate(phase_convs(g))]


# ---------------------------------------------------------------------------------------------------------------
# Independent layouts and device oracles (torch)

def logical(g, phase_words, target):
    """Place the phase outputs (each [B, OC, *computed]) at the transposed output (target [B, OC, OD, OH, OW]):
    y[2u + a] = z_j[u + off] on every axis."""
    for t, (ad, ah, aw), z in zip(axes(g), PHASES, phase_words):
        dest = target[:, :, ad::2, ah::2, aw::2]
        dest[...] = z[:, :, t[0].offset:t[0].offset + t[0].live, t[1].offset:t[1].offset + t[1].live,
                      t[2].offset:t[2].offset + t[2].live]
    return target


def rounded_phase_weights(torch, g, weight):
    """tf32-rna/v1 of each phase's KRSC weight ([OC, TD, TH, TW, IC] flattened; weight [IC, OC, KD, KH, KW])."""
    from bench.kernelbench.l1.conv.conv_standard.experiment_tf32 import rna_tensor
    result = []
    # one zero tap past the kernel on each axis: the extended form's zero width tap reads it
    padded = torch.nn.functional.pad(weight, (0, 1, 0, 1, 0, 1))
    for t in axes(g):
        taps = [[min(a.tap(i), k) for i in range(a.taps)] for a, k in zip(t, g.kernel)]
        krsc = padded[:, :, taps[0]][:, :, :, taps[1]][:, :, :, :, taps[2]].permute(1, 2, 3, 4, 0).contiguous()
        result.append(rna_tensor(torch, krsc).reshape(-1))
    return result


def phase_weight_words(torch, g, weight, j):
    """An independent integer mirror of phase_krsc_source's index arithmetic: the words the gather writes to w_j
    (weight: the flat [IC, OC, KD, KH, KW] words), rounded; a zero width tap (the extended form) reads its address
    modulo the weight view and writes +0."""
    from bench.kernelbench.l1.conv.conv_standard.experiment_tf32 import rna_tensor
    d = phase_conv(g, j)
    td, th, tw = d.kernel
    kd, kh, kw = g.kernel
    i = torch.arange(d.weights, device=weight.device, dtype=torch.int64)
    ic, t = i % g.ic, i // g.ic
    jw, rest = t % tw, t // tw
    jh, rest = rest % th, rest // th
    jd, oc = rest % td, rest // td
    taps = []
    for jj, tt, a in ((jd, td, axes(g)[j][0]), (jh, th, axes(g)[j][1]), (jw, tw, axes(g)[j][2])):
        taps.append(((jj + 1) * (tt - 1)) % tt * 2 + a.residue)
    address = (((ic * g.oc + oc) * kd + taps[0]) * kh + taps[1]) * kw + taps[2]
    zero = zero_tap(g, 2, axes(g)[j][2], 0)
    if zero:
        address = address % g.weights
    words = rna_tensor(torch, weight.reshape(-1)[address].contiguous())
    if zero:
        words = torch.where(jw == 0, torch.zeros_like(words), words)
    return words


def rounded_ndhwc(torch, x):
    """The words the rounded transpose writes: tf32-rna/v1 of x [B, IC, D, H, W] in NDHWC order, flattened."""
    from bench.kernelbench.l1.conv.conv_standard.experiment_tf32 import rna_tensor
    return rna_tensor(torch, x.permute(0, 2, 3, 4, 1).contiguous()).reshape(-1)


def conv_envelope_check(torch, d, x, krsc_words, z, label):
    """Every word of a direct conv stage's output z ([B, OC, *out]) within the wgmma native envelope of the exact sum
    of its rounded products (wgmma_conv.native_envelope at the stage's term count), one batch at a time.
    `krsc_words`: the stage's rounded KRSC words ([OC, KD, KH, KW, IC] flattened); x: the unrounded NCDHW input."""
    from bench.kernelbench.l1.conv.conv_standard.experiment_tf32 import rna_tensor
    factor, noise = W.native_envelope(d.terms)
    krsc = krsc_words.reshape(d.oc, *d.kernel, d.ic).permute(0, 4, 1, 2, 3).double()
    worst = 0.0
    for b in range(z.shape[0]):
        rounded = rna_tensor(torch, x[b:b + 1].contiguous()).double()
        ideal = torch.nn.functional.conv3d(rounded, krsc, padding=d.padding)
        mass = torch.nn.functional.conv3d(rounded.abs(), krsc.abs(), padding=d.padding)
        bound = (factor * mass + noise + 1e-12 * mass) * (1 + 2.0 ** -30)
        difference = (z[b:b + 1].double() - ideal).abs()
        if not bool((difference <= bound).all()):
            raise AssertionError(f'{label}: native wgmma convolution outside the rounded-product envelope')
        worst = max(worst, float((difference / bound).max()))
    return {'relation': f'wgmma native TF32 chain envelope around exact rounded products ({W.ALLOWANCES} allowances '
                        'per k8 instruction)', 'stage_relation': W.RELATION, 'stage': label, 'terms': d.terms,
            'kernel': list(d.kernel), 'padding': list(d.padding), 'output': list(d.out), 'words': z.numel(),
            'max_error_over_native_envelope': worst, 'factor': factor, 'noise': noise}


def placement_check(torch, g, x, weight, logical_y, batches=2):
    """The placement of the phase words: the logical output assembled from them against conv_transpose3d of the
    rounded operands in FP64, on the first `batches` images, within the largest phase envelope. A misplaced word (a
    wrong offset, phase or tap) is off by a whole product sum."""
    from bench.kernelbench.l1.conv.conv_standard.experiment_tf32 import rna_tensor
    factor, noise = W.native_envelope(max(d.terms for d in phase_convs(g)))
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
            raise AssertionError('phase words misplaced: the assembled output is outside the transposed envelope')
        worst = max(worst, float((difference / bound).max()))
    return {'images': min(batches, logical_y.shape[0]), 'max_error_over_envelope': worst,
            'relation': 'assembled phase words against conv_transpose3d of the rounded operands'}


def phase_oracles(torch, problem, data, x):
    """The oracles of the phase-route prefix of a package Problem (problem.spec with .geometry and .phases,
    problem.count), on the resident words `data` after a run; x is the conv input (NCDHW, unrounded). ndhwc and w_j
    bitwise; y_j within the wgmma native envelope and the same across activities; the placement of the phase words.
    Returns (oracles, placed logical output [B, OC, OD, OH, OW])."""
    import json
    import time
    from bench.kernelbench.l2.common import experiment as E
    s = problem.spec
    g = s.geometry
    weight = data['w'].view(g.ic, g.oc, *g.kernel)
    krsc = rounded_phase_weights(torch, g, weight)
    published = [data[f'y{j}'].view(g.batches, g.oc, *d.out).clone() for j, d in enumerate(s.phases)]
    reports = []
    for j, d in enumerate(s.phases):
        tick = time.monotonic()
        reports.append(conv_envelope_check(torch, d, x, krsc[j], published[j], f'phase{j}'))
        print(json.dumps(dict(stage=f'phase{j}', seconds=time.monotonic() - tick,
                              max_error_over_native_envelope=reports[j]['max_error_over_native_envelope'])), flush=True)
    placed = logical(g, published, torch.empty((g.batches, g.oc, *g.out), device=x.device, dtype=torch.float32))
    placement = placement_check(torch, g, x, weight, placed)

    def phase_check(j):
        def check(actual, want, values):
            report = E.compare_bitwise(torch, actual, want)
            if report['differing_words']:
                raise AssertionError(f'phase {j} words differ across checked activities')
            report['native_envelope'] = reports[j]
            if j == len(PHASES) - 1:
                report['placement'] = placement
            return report
        return check

    result = {'ndhwc': (rounded_ndhwc(torch, x), problem.count('ndhwc'), 'bitwise')}
    for j, d in enumerate(s.phases):
        # two independent spellings of the phase KRSC words (tap lists, index mirror) agree
        mirror = phase_weight_words(torch, g, data['w'], j)
        if not torch.equal(mirror.view(torch.int32), krsc[j].view(torch.int32)):
            raise AssertionError(f'phase {j}: the KRSC mirrors disagree')
        result[f'w{j}'] = (mirror, problem.count(f'w{j}'), 'bitwise')
        result[f'y{j}'] = (published[j].reshape(-1), problem.count(f'y{j}'), phase_check(j))
    return result, placed


def check_conv_input(torch, name, words):
    """The host-side check of the guard-free precondition on the words of an exact stage that feeds the transpose
    (#38's pooled input; the model words are checked by the runner): finite, zero or normal, |v| < 2^55, so that
    their tf32-rna/v1 rounding is in WgmmaConvPremised.wcf_words_in_range. Unverified (Python)."""
    return W.check_model_words(torch, {name: words})


def phase_factors(torch, spec, device):
    """wp3_error uses the physical K of each published phase, including the zero tap."""
    terms = [phase.terms for phase in spec.phases]
    if len(terms) != len(PHASES) or not all(0 < n <= TERM_LIMIT for n in terms):
        raise ValueError('invalid volume phase term counts')
    factors = [W.exact_factor(n) for n in terms]
    report = dict(contraction_theorem='wp3_phase_word_bound', phase_terms=terms, tf32_factors=factors)
    if len(set(terms)) == 1:
        return factors[0], report
    field = torch.empty(spec.geometry.out, dtype=torch.float64, device=device)
    for parity, factor in zip(PHASES, factors):
        field[tuple(slice(a, None, 2) for a in parity)] = factor
    return field, report


def summary(g):
    """The phase table of a transposed geometry: per phase its kernel, padding, terms, computed and live extents and
    the volumetric-form check."""
    rows = []
    for j, (t, d) in enumerate(zip(axes(g), phase_convs(g))):
        low, high, offsets = corners(d)
        rows.append({'phase': j, 'parity': list(PHASES[j]), 'kernel': list(d.kernel), 'padding': list(d.padding),
                     'terms': d.terms, 'computed': list(d.out), 'live': [a.live for a in t],
                     'offset': [a.offset for a in t], 'taps': [[a.tap(i) for i in range(a.taps)] for a in t],
                     'lower_corner': low, 'upper_corner': high, 'offsets': offsets, 'fits': not fits(d),
                     'reasons': fits(d)})
    return rows


def computed_words(g):
    return sum(d.outputs for d in phase_convs(g))


def live_words(g):
    return g.outputs


def flops(d):
    return 2 * d.rows * prod(d.out) * d.terms
