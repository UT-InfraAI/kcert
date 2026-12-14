"""The phase route: a stride-2 2D transposed convolution as four direct wgmma TF32 convolutions on h100@v0
(study/compiler_requests/h100-l2-wgmma-conv, "The phase route").

Per axis of extent n, kernel k, padding p and output padding q, the transposed convolution
y[o] = sum over (i, t) with 2i - p + t = o of x[i] w[t] splits into the 2 output phases o = 2u + a. Phase a reads
the taps t = r + 2m with r = (a + p) mod 2 (`Axis.taps` = T of them) and is the stride-1 direct convolution, over the
original input, of kernel T with symmetric padding T - 1 (which the conv stage's TMA boxes zero-fill):

    z[v] = sum over j < T of x[v + j - (T-1)] * w'[j],   w'[j] = w[tap(j)],   tap(j) = r + 2(T-1-j),

and y[2u + a] = z[u + off] with off = (a + p) div 2 (`Axis.offset`). The stage computes n + T - 1 outputs, a superset
of the phase's live ones (`Axis.live`); a two-tap phase of #36, #2 and #16 has one spare output, which no later stage
reads. The proof of the correspondence (every term of y[2u+a] is one inside term of z[u+off] and conversely, with the
same products) is analyses/numerics/WgmmaPhaseConv.v (`wpc_axis_terms`, `wpc_exact_phase`).

Stages (allocation names are the callers'):
- `transpose` (exact): the fused rounded NHWC transpose of x into `nhwc` (wgmma_conv.prefix's first stage);
- `weight` (exact): `phase_krsc_source`, one loop per group of phases of equal weight count (`groups`: a caller
  argument has one memref type, extent included, across the stages that bind it) writing their rounded KRSC weights
  w_j[((oc*TH + jh)*TW + jw)*IC + ic] = tf32-rna/v1(w[((ic*OC + oc)*KH + tap_h(jh))*KW + tap_w(jw)]),
  the flipped tap subset of the #899 gather (the reversal spelled ((j+1)*(T-1)) mod T: index subtraction has no
  bounded admission rule). #36, #2 and #16 have three groups (1, 2 and 4 taps), #5, #91 and #93 one;
- `phase0`..`phase3` (budget): the NHWC form of the standard convolution source of each phase geometry
  (`phase_conv`), requested as contraction.tf32_wgmma [grid] ["conv"], relation tf32-wgmma-conv-output-budget/v1
  (Tf32PipelineStage.wc_mixed_stage_sound), producers the transpose and its group's gather; into y_j, NCHW rows of
  (H + TH - 1) x (W + TW - 1) words;
- the package's tail, re-indexed to read y_j at (u + off_h, v + off_w).

The stage itself is unchanged: no Rocq change to the plan, the printer or the stage theorems. On the tap-reuse switch
(analyses/wgmma/WgmmaConvPlan.v wc_tapreuseb, #907): it selects shapes with OC in {32, 64} and 2 to 7 filter
columns, so the OC = 128 phases (#36, #91, #93) never take it; the OC = 64 phases of 2 filter columns (#2, #16, #5)
would. `tap_reuse` reports which phases a plan selects, and `prefix` refuses them unless `allow_tap_reuse`, so no
phase pipeline rests on the shifted-descriptor premise unless asked.
"""
from __future__ import annotations

from dataclasses import dataclass

from bench.kernelbench.l1.conv.conv_standard import nhwc, workload as C
from bench.kernelbench.l2.common import wgmma_conv as W
from bench.kernelbench.l2.common.pipeline import Stage
from bench.kernelbench.l2.gemm import stages as G

PHASES = ((0, 0), (0, 1), (1, 0), (1, 1))     # phase j = 2*a_h + a_w, as the A100 phase packages
GRID = W.GRID
BLOCK = 256
RNA_I32 = (('%magnitude', 2147483647), ('%infinity', 2139095040), ('%half', 4096), ('%keep', -8192),
           ('%canonical', 2143289344))


@dataclass(frozen=True)
class Axis:
    taps: int          # T: the taps t < k with t = r (mod 2)
    residue: int       # r = (a + p) mod 2
    offset: int        # off = (a + p) div 2: y[2u + a] = z[u + off]
    computed: int      # n + T - 1: the outputs of the symmetric-padding form
    live: int          # the phase's outputs 2u + a < OUT

    def tap(self, j):
        """The original tap of phase tap j (the flipped order: j = 0 reads the largest)."""
        return self.residue + 2 * (self.taps - 1 - j)


def axis(n, k, p, q, a, stride=2):
    if stride != 2 or not 0 <= a < 2:
        raise ValueError('the phase route serves stride 2')
    out = (n - 1) * stride - 2 * p + k + q
    r = (a + p) % 2
    taps = (k - r + 1) // 2
    offset = (a + p) // 2
    live = len(range(a, out, stride))
    if taps < 1 or offset + live > n + taps - 1:
        raise ValueError('phase outside the symmetric-padding form')
    return Axis(taps, r, offset, n + taps - 1, live)


def axes(g):
    """[(Axis h, Axis w)] of the four phases of the transposed geometry g (kernelbench_conv_transpose_common
    ConvTranspose, 2D, stride 2, one group, unit dilation)."""
    if len(g.spatial) != 2 or g.stride != (2, 2) or g.groups != 1 or g.dilation != (1, 1):
        raise ValueError('the phase route serves 2D stride-2 one-group undilated transposed convolutions')
    return [(axis(g.spatial[0], g.kernel[0], g.padding[0], g.output_padding[0], ah),
             axis(g.spatial[1], g.kernel[1], g.padding[1], g.output_padding[1], aw)) for ah, aw in PHASES]


def phase_conv(g, j):
    """The direct convolution phase j computes (C.Conv; its NHWC form is nhwc.flattened)."""
    ah, aw = axes(g)[j]
    return C.Conv(g.rows, g.oc, g.ic, g.spatial, (ah.taps, aw.taps), padding=(ah.taps - 1, aw.taps - 1))


def phase_convs(g):
    return [phase_conv(g, j) for j in range(4)]


def groups(g):
    """The phases grouped by weight count, in order of first appearance: one gather stage writes each group (a
    caller argument has one memref type, its extent included, across the stages that bind it)."""
    result = {}
    for j, d in enumerate(phase_convs(g)):
        result.setdefault(d.weights, []).append(j)
    return list(result.values())


def phase_krsc_source(g, group):
    """One exact loop over the group's weight count writing the rounded phase KRSC views of its phases."""
    phases = phase_convs(g)
    n = phases[group[0]].weights
    kh, kw = g.kernel
    views = G.Views([('w', g.weights), *((f'w{j}', n) for j in group)], [])
    e = G.Emitter()
    body = [f'%ic = arith.remui %i, {e.index(g.ic)} : index',
            f'%t = arith.divui %i, {e.index(g.ic)} : index',
            f'%ic_base = arith.muli %ic, {e.index(g.oc)} : index']
    for j in group:
        ah, aw = axes(g)[j]
        th, tw = phases[j].kernel
        body += [
            f'%jw{j} = arith.remui %t, {e.index(tw)} : index',
            f'%hrow{j} = arith.divui %t, {e.index(tw)} : index',
            f'%jh{j} = arith.remui %hrow{j}, {e.index(th)} : index',
            f'%oc{j} = arith.divui %hrow{j}, {e.index(th)} : index',
            # tap(j) = r + 2*(((j+1)*(T-1)) mod T)
            f'%jh_next{j} = arith.addi %jh{j}, %one : index',
            f'%jh_prod{j} = arith.muli %jh_next{j}, {e.index(th - 1)} : index',
            f'%jh_rev{j} = arith.remui %jh_prod{j}, {e.index(th)} : index',
            f'%th_two{j} = arith.muli %jh_rev{j}, {e.index(2)} : index',
            f'%th{j} = arith.addi %th_two{j}, {e.index(ah.residue)} : index',
            f'%jw_next{j} = arith.addi %jw{j}, %one : index',
            f'%jw_prod{j} = arith.muli %jw_next{j}, {e.index(tw - 1)} : index',
            f'%jw_rev{j} = arith.remui %jw_prod{j}, {e.index(tw)} : index',
            f'%tw_two{j} = arith.muli %jw_rev{j}, {e.index(2)} : index',
            f'%tw{j} = arith.addi %tw_two{j}, {e.index(aw.residue)} : index',
            f'%row{j} = arith.addi %ic_base, %oc{j} : index',
            f'%hbase{j} = arith.muli %row{j}, {e.index(kh)} : index',
            f'%h{j} = arith.addi %hbase{j}, %th{j} : index',
            f'%wbase{j} = arith.muli %h{j}, {e.index(kw)} : index',
            f'%addr{j} = arith.addi %wbase{j}, %tw{j} : index',
            views.load('w', f'%addr{j}', f'%raw{j}'),
            f'%rb{j} = arith.bitcast %raw{j} : f32 to i32',
            f'%rm{j} = arith.andi %rb{j}, %magnitude : i32',
            f'%rn{j} = arith.cmpi ugt, %rm{j}, %infinity : i32',
            f'%ra{j} = arith.addi %rb{j}, %half : i32',
            f'%rk{j} = arith.andi %ra{j}, %keep : i32',
            f'%rs{j} = arith.select %rn{j}, %canonical, %rk{j} : i32',
            f'%rr{j} = arith.bitcast %rs{j} : i32 to f32',
            views.store(f'w{j}', '%i', f'%rr{j}'),
        ]
    e.index(n)
    root = e.root() + [f'{name} = arith.constant {value} : i32' for name, value in RNA_I32]
    loop = f'      scf.for %i = %zero to {e.index(n)} step %one {{\n' + G.indent(body, 8) + '      }\n'
    return G.function('phase_krsc', views, root, loop), len(root)


def phase_krsc_contract(g, group):
    k = len(group) + 1
    buffers = [{'argument': 0, 'alignment': 16, 'readable': True, 'writable': False,
                'initialized': [{'start': ['view_offset', 0], 'length': ['constant', 4 * g.weights]}]}]
    buffers += [{'argument': i, 'alignment': 16, 'readable': False, 'writable': True, 'initialized': []}
                for i in range(1, k)]
    return {'schema': 'kcert.source-contract/v1', 'scalars': [], 'buffers': buffers,
            'separations': [[i, j] for i in range(k) for j in range(i + 1, k)]}


def weight_stages(g, block=BLOCK):
    """One exact gather per weight-count group: 'weight' when there is one group, else 'weight<phases>'."""
    gs = groups(g)
    stages = []
    for group in gs:
        source, site = phase_krsc_source(g, group)
        n = phase_conv(g, group[0]).weights
        name = 'weight' if len(gs) == 1 else 'weight' + ''.join(map(str, group))
        stages.append(Stage(name, source, phase_krsc_contract(g, group), ['w', *(f'w{j}' for j in group)],
                            [('loop.parallelize', [site], [min(65535, -(-n // block)), block], [])]))
    return stages


def transpose_stage(g, transpose_tile=W.TRANSPOSE_TILE):
    layout = C.Conv(g.rows, g.oc, g.ic, g.spatial, (1, 1))
    return Stage('transpose', nhwc.transpose_source(layout, rounded=True), nhwc.transpose_contract(layout),
                 ['x', 'nhwc', ('scalar', 'pixels')],
                 [(nhwc.TRANSPOSE_PASS, [], [transpose_tile,
                                            min(65535, -(-nhwc.transpose_rows(layout) // transpose_tile))], [])])


def conv_stage(d, j, grid=GRID, input_stage=0, weight_stage_index=1):
    flat = nhwc.flattened(d)
    return Stage(f'phase{j}', C.source(flat), C.contract(flat), ['nhwc', f'w{j}', f'y{j}', ('scalar', 'rows')],
                 [(W.PASS, [], [grid], W.conv_strings(d))], marker=W.MARKER, policy=C.POLICY,
                 producers=[{'stage': input_stage}, {'stage': weight_stage_index}, None, None])


def tap_reuse(d):
    """Whether the stage's plan selects the tap-reuse form for this phase (WgmmaConvPlan.wc_tapreuseb with
    wc_tap_reuse_adopted = true): 32-word chunks, OC in {32, 64}, 2 to 7 filter columns, at most 1 (OC = 32) or
    2 (OC = 64) channel chunks per tap."""
    ch = 32 if d.ic % 32 == 0 else 16
    return (ch == 32 and d.oc in (32, 64) and 2 <= d.kernel[1] <= 7 and
            d.ic // ch <= (1 if d.oc == 32 else 2))


def prefix(g, grid=GRID, allow_tap_reuse=False, word_fixture=False):
    """transpose, the weight gathers, phase0..phase3 (allocations x, w, nhwc, w0..w3, y0..y3; scalars pixels, rows).
    `allow_tap_reuse`: accept phases whose plan selects the tap-reuse form (OC = 64 with two filter columns: #2, #16,
    #5), whose kernels rest on the shifted-descriptor premise of #907; those plans run one block per SM, so their
    persistent grid is half of `grid` (114 for 228, as #907's #65). `word_fixture`: every stage is its plain
    exact source with no schedule (the compact modeled checks of the sources)."""
    if g.ic % 16 and not word_fixture:
        raise ValueError('the wgmma conv stage needs IC a multiple of 16')
    phases = phase_convs(g)
    reused = [j for j, d in enumerate(phases) if tap_reuse(d)]
    if reused and not (allow_tap_reuse or word_fixture):
        raise ValueError(f'phases {reused} would select the tap-reuse form (the shifted-descriptor premise)')
    weights = weight_stages(g)
    producer = {j: 1 + k for k, group in enumerate(groups(g)) for j in group}
    stages = [transpose_stage(g)] + weights + [conv_stage(d, j, grid // 2 if tap_reuse(d) else grid, 0, producer[j])
                                               for j, d in enumerate(phases)]
    if word_fixture:
        for stage in stages:
            if stage.name.startswith('phase'):
                stage.marker, stage.policy, stage.producers = None, 'exact', None
            stage.steps = []
    return stages


# ---------------------------------------------------------------------------------------------------------------
# Independent layouts (NumPy or torch arrays)

def phase_weights(g, weight):
    """The words of w_j before rounding: weight [IC, OC, KH, KW] -> [OC, TH, TW, IC] per phase (an independent
    mirror of phase_krsc_source's index arithmetic)."""
    result = []
    for ah, aw in axes(g):
        taps = [[weight[:, :, ah.tap(jh), aw.tap(jw)].T for jw in range(aw.taps)] for jh in range(ah.taps)]
        result.append(taps)
    return result


def phase_krsc_reference(np, g, weight):
    """The four w_j views ([OC, TH, TW, IC] flattened) as float32 arrays, before rounding."""
    views = []
    for taps in phase_weights(g, weight.reshape(g.ic, g.oc, *g.kernel)):
        views.append(np.ascontiguousarray(np.stack([np.stack(row, axis=1) for row in taps], axis=1)).reshape(-1))
    return views


def logical(g, phase_words, target):
    """Place the phase outputs (each [B, OC, H + TH - 1, W + TW - 1]) at the transposed output (target
    [B, OC, OH, OW]): y[2u + a_h, 2v + a_w] = z_j[u + off_h, v + off_w]."""
    for (ah, aw), (pa, pb), z in zip(axes(g), PHASES, phase_words):
        dest = target[:, :, pa::2, pb::2]
        dest[...] = z[:, :, ah.offset:ah.offset + ah.live, aw.offset:aw.offset + aw.live]
    return target


def phase_index(g, j):
    """(plane, width, offset of the first live output) of y_j's NCHW rows."""
    ah, aw = axes(g)[j]
    return ah.computed * aw.computed, aw.computed, ah.offset * aw.computed + aw.offset


# ---------------------------------------------------------------------------------------------------------------
# Device oracles (torch)

def rounded_phase_weights(torch, g, weight):
    """The words the gathers write: tf32-rna/v1 of each phase's KRSC weight, flattened (weight [IC, OC, KH, KW])."""
    from bench.kernelbench.l1.conv.conv_standard.prerounded import rna_tensor
    result = []
    for ah, aw in axes(g):
        th = [ah.tap(j) for j in range(ah.taps)]
        tw = [aw.tap(j) for j in range(aw.taps)]
        krsc = weight[:, :, th][:, :, :, tw].permute(1, 2, 3, 0).contiguous()      # [OC, TH, TW, IC]
        result.append(rna_tensor(torch, krsc).reshape(-1))
    return result


def phase_oracle(torch, g, j, x, krsc_words, z):
    """Every word of phase j's output z ([B, OC, H + TH - 1, W + TW - 1]) within the wgmma native envelope of the
    exact sum of its rounded products (wgmma_conv.native_envelope at the phase's term count), one batch at a time.
    `krsc_words`: phase j's rounded KRSC words (rounded_phase_weights)."""
    from bench.kernelbench.l1.conv.conv_standard.prerounded import rna_tensor
    d = phase_conv(g, j)
    factor, noise = W.native_envelope(d.terms)
    krsc = krsc_words.reshape(d.oc, *d.kernel, d.ic).permute(0, 3, 1, 2).double()
    worst = 0.0
    for b in range(z.shape[0]):
        rounded = rna_tensor(torch, x[b:b + 1].contiguous()).double()
        ideal = torch.nn.functional.conv2d(rounded, krsc, padding=d.padding)
        mass = torch.nn.functional.conv2d(rounded.abs(), krsc.abs(), padding=d.padding)
        bound = (factor * mass + noise + 1e-12 * mass) * (1 + 2.0 ** -30)
        difference = (z[b:b + 1].double() - ideal).abs()
        if not bool((difference <= bound).all()):
            raise AssertionError(f'phase {j}: native wgmma convolution outside the rounded-product envelope')
        worst = max(worst, float((difference / bound).max()))
    return {'relation': f'wgmma native TF32 chain envelope around exact rounded products ({W.ALLOWANCES} allowances '
                        'per k8 instruction)', 'stage_relation': W.RELATION, 'phase': j, 'terms': d.terms,
            'kernel': list(d.kernel), 'padding': list(d.padding), 'output': list(d.out), 'words': z.numel(),
            'max_error_over_native_envelope': worst, 'factor': factor, 'noise': noise}


def placement_check(torch, g, x, weight, logical_y, batches=2):
    """The placement of the phase words: the logical output assembled from them (`logical`) against the transposed
    convolution of the rounded operands (conv_transpose2d in FP64), on the first `batches` images, within the
    largest phase envelope. A misplaced word (a wrong offset, phase or tap) is off by a whole product sum."""
    from bench.kernelbench.l1.conv.conv_standard.prerounded import rna_tensor
    factor, noise = W.native_envelope(max(d.terms for d in phase_convs(g)))
    w = rna_tensor(torch, weight.contiguous()).double()
    kwargs = dict(stride=g.stride, padding=g.padding, output_padding=g.output_padding)
    worst = 0.0
    for b in range(min(batches, logical_y.shape[0])):
        rounded = rna_tensor(torch, x[b:b + 1].contiguous()).double()
        ideal = torch.nn.functional.conv_transpose2d(rounded, w, **kwargs)
        mass = torch.nn.functional.conv_transpose2d(rounded.abs(), w.abs(), **kwargs)
        bound = (factor * mass + noise + 1e-12 * mass) * (1 + 2.0 ** -30)
        difference = (logical_y[b:b + 1].double() - ideal).abs()
        if not bool((difference <= bound).all()):
            raise AssertionError('phase words misplaced: the assembled output is outside the transposed envelope')
        worst = max(worst, float((difference / bound).max()))
    return {'images': min(batches, logical_y.shape[0]), 'max_error_over_envelope': worst,
            'relation': 'assembled phase words against conv_transpose2d of the rounded operands'}


def certificate_note(number, terms):
    """What a phase-route run records in place of the package certificate."""
    note = W.certificate_note(number, max(terms))
    note.update(phase_terms=list(terms), reason=(
        'the package theorem composes the A100 mma.sync phase stages (tg_published_exact at 10 allowances per k8 '
        'instruction); the wgmma phase stages have 20. The phase correspondence and the per-word bound at the wgmma '
        'envelope are proved (analyses/numerics/WgmmaPhaseConv.v), the package tail theorem over them is not, so the '
        'run is uncertified and acceptance compares with eager.'))
    return note


def prefix_oracles(torch, problem, data, x):
    """The oracles of the phase-route prefix of a package Problem (problem.spec with .phases, problem.count), on the
    resident words `data` after a run: nhwc and w_j bitwise, y_j within the wgmma native envelope and the same across
    activities, and the placement of the phase words. Returns (oracles, placed logical output [B, OC, OH, OW])."""
    import json
    import time
    from bench.kernelbench.l2.common import experiment as E
    s = problem.spec
    g = s.geometry
    weight = data['w'].view(g.ic, g.oc, *g.kernel)
    nhwc_words, _ = W.rounded_layouts(torch, x, torch.zeros((1, 1, 1, 1), device=x.device))
    krsc = rounded_phase_weights(torch, g, weight)
    published = [data[f'y{j}'].view(g.batches, g.oc, *d.out).clone() for j, d in enumerate(s.phases)]
    reports = []
    for j in range(4):
        tick = time.monotonic()
        reports.append(phase_oracle(torch, g, j, x, krsc[j], published[j]))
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
            if j == 3:
                report['placement'] = placement
            return report
        return check

    result = {'nhwc': (nhwc_words, problem.count('nhwc'), 'bitwise')}
    for j in range(4):
        result[f'w{j}'] = (krsc[j], problem.count(f'w{j}'), 'bitwise')
        result[f'y{j}'] = (published[j].reshape(-1), problem.count(f'y{j}'), phase_check(j))
    return result, placed
