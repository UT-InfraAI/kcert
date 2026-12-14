"""The direct Hopper wgmma TF32 convolution prefix for Level 2 pipelines on h100@v0.

A Level 2 package whose pipeline starts with the #470 NHWC prefix (the exact NCHW -> NHWC transpose, the exact KRSC
weight gather and the `mma.sync` TF32 convolution into a CONV workspace, then separate exact epilogue stages) can
swap that prefix for the L1 #55 wgmma pipeline (study/compiler_requests/h100-wgmma-conv), stage for stage:

- `transpose` (exact): the fused rounded NHWC transpose, NHWC[(b*P + p)*IC + c] = tf32-rna/v1(x[(b*IC + c)*P + p])
  (nhwc.transpose_source(g, rounded=True), core/TransposeRefinement.v source_api_transpose_refinement);
- `weight` (exact): the rounded KRSC gather, KRSC[oc*K + tap*IC + ic] = tf32-rna/v1(w[(oc*IC + ic)*TAPS + tap])
  (kernelbench_conv_standard/wgmma_conv.krsc_source); with the guard-free conv kernel, the same words written by
  the rounded transpose source over (batch = OC, channels = IC, plane = TAPS) (weight_transpose_stage), whose
  semantics is proved (TransposeSource.tt_source_kernel_bytes);
- `conv` (budget): the same bias-free NHWC convolution source over those two workspaces, requested as
  contraction.tf32_wgmma [grid] ["conv"] (emit/WgmmaConvPrinter.v), with the plain v1 contract (the wgmma stage
  checks its own guard and needs no value premise). Its relation is tf32-wgmma-conv-output-budget/v1
  (Tf32PipelineStage.wc_mixed_stage_sound): every published CONV word is within
  tg_output_budget_at wgmma_tf32_documented_parameters of tg_source_chain over the NHWC and KRSC words.

The stage names, the allocations they bind and the CONV layout (NCHW rows of OUT_PLANE words) are those of the
mma.sync prefix, so every later exact stage of the package is unchanged and reads the same words it read before.
The composition is the mixed-pipeline check with the wc stage (mixed_pipeline_stage_profile): the description reports
source_mixed_pipeline_bound_check_sound_documented, the form for pipelines whose only budget stages are wgmma ones
(source_mixed_pipeline_bound_check_sound_h100 is the form with h100 mma.sync stages too). The exact stages after the
conv are bitwise functions of the CONV words, whatever relation bounds those words.

What changes downstream is the TF32 term of a package's end-to-end certificate. The package theorems
(`tg_published_exact`, analyses/numerics/Tf32ConvExact.v) are stated at the A100 envelope: 10 allowances per k8
`mma.sync` instruction (11 on h100@v0, derive_bounds.py). The wgmma stage's envelope is 20 allowances per k8
`wgmma` instruction (WgmmaTf32Numerics.v). `exact_factor` evaluates the same formula at 20 allowances; it is a
numerical evaluation, not a theorem, so a wgmma run evaluates no package certificate. Every package served here has
an h100@v0 proved bound above the evaluator tolerance (proved_bounds.json: #1 80, #4 209, #17 465, #31 160, #32 76,
#52 7847), so its eager comparison runs on either envelope and the acceptance gate does not change.
"""
from __future__ import annotations

import math
import os

from bench.kernelbench.l1.conv.conv_standard import nhwc, workload as C
from bench.kernelbench.l1.conv.conv_standard import wgmma_conv as W
from bench.kernelbench.l2.common.pipeline import Stage

PASS = W.PASS                  # contraction.tf32_wgmma
STRINGS = ['conv']
# The guard-warp variant of the im2col form (window 10): contraction.tf32_wgmma [grid] ["conv-gw"] maps the stage
# with 384 threads, which the im2col form prints with three guard warps (emit/WgmmaConvPrinter.v wc_gw_*). It is
# requested only for a stage whose plan selects the im2col form; every other stage keeps ["conv"].
GUARD_WARPS_ENV = 'KCERT_WGMMA_CONV_GUARD_WARPS'
# The guard-free variant of the im2col form (tf32-input-precondition, spec/machine/WgmmaConvUnguarded.v):
# contraction.tf32_wgmma [grid] ["conv-premised"] prints the im2col kernel without the per-word operand guard, the
# votes and the source fallback. Its stage relation (Tf32PipelineStage.wc_mixed_stage_sound, wce_mixed_stage_sound)
# holds when every word the stage reads is a TF32 word, zero or normal, below 2^56 (wc_stage_precondition). With
# the guard-free kernel the prefix's weight stage is the rounded transpose of the weight (weight_transpose_stage,
# the same source as the input's), and the composed theorem
# (numerics/output/WgmmaConvPremiseRange.v source_mixed_pipeline_premised_conv_sound_documented / _h100) proves that
# precondition from the caller's premises on the model input and weight: a value premise of power 55 (finite,
# |v| < 2^55) and a no-subnormal premise (spec/problem/ValuePremise.v normal_premise), with the extracted prefix
# check wcr_prefix_checkedb. Those premises are statements about the caller's data; the runner checks them on the
# host before it runs (check_model_words). Nothing is checked inside the kernel. Off by default.
PREMISED_ENV = 'KCERT_WGMMA_CONV_PREMISED'
PREMISED_STRING = 'conv-premised'
PINGPONG_ENV = 'KCERT_WGMMA_CONV_PINGPONG'
PINGPONG_STRING = 'conv-pingpong'
# The ping-pong request of a phase store printed with the hoisted fold store (#1381, emit/WgmmaPhaseStorePrinter.v
# wci_hoisted_tanh_scatter, analyses/wgmma/WgmmaFoldHoist.v): opt-in, phase stores only.
HOISTED_STRING = 'conv-pingpong-hoisted'
MODEL_LIMIT = 2.0 ** 55        # WgmmaConvPremised.wcf_model_limit (0x5B000000)
NORMAL_MIN = 2.0 ** -126


def _flag(name):
    flag = os.environ.get(name, '0')
    if flag not in ('0', '1'):
        raise ValueError(f'{name} must be 0 or 1, not {flag!r}')
    return flag == '1'


def premised_requested() -> bool:
    """Whether KCERT_WGMMA_CONV_PREMISED=1 (the guard-free im2col kernel)."""
    return _flag(PREMISED_ENV) or _flag(PINGPONG_ENV)


def premised_variant() -> str:
    return PINGPONG_STRING if _flag(PINGPONG_ENV) else PREMISED_STRING


def im2col_shape(g) -> bool:
    """Whether a 2D conv g (unflattened: g.ic channels, g.kernel = (KH, KW), g.padding = (PH, PW)) selects the
    im2col form (WgmmaConvPlan.wc_im2colb with wc_im2col_adopted = true and the tap-reuse form off): 32-word
    chunks, OC in {64, 128} and the premise's ranges (KW - 1 <= 15, (KH - 1)*DH <= 15, PW <= 15, PH <= 15)."""
    kh, kw = g.kernel[0], g.kernel[1]
    return (g.ic % 32 == 0 and g.oc in (64, 128) and kw - 1 <= 15 and (kh - 1) * g.dilation[0] <= 15 and
            g.padding[1] <= 15 and g.padding[0] <= 15)


def conv_strings(g) -> list[str]:
    """The conv stage's request strings: ["conv-premised"] when KCERT_WGMMA_CONV_PREMISED=1 and g selects the im2col
    form, ["conv-gw"] when KCERT_WGMMA_CONV_GUARD_WARPS=1 and g selects the im2col form, else ["conv"]."""
    premised, guard_warps = premised_requested(), _flag(GUARD_WARPS_ENV)
    if premised and guard_warps:
        raise ValueError(f'{PREMISED_ENV} and {GUARD_WARPS_ENV} exclude each other (the guard-free kernel has no guard)')
    if premised and im2col_shape(g):
        return [premised_variant()]
    return ['conv-gw'] if guard_warps and im2col_shape(g) else list(STRINGS)


def premised_stage(stages) -> bool:
    """Whether a pipeline's stages request the guard-free kernel."""
    return any(v in (step[3] or []) for stage in stages for step in stage.steps for v in (PREMISED_STRING, PINGPONG_STRING))


def check_model_words(torch, tensors, proved=True):
    """The host-side check of the caller's premises, on the model input and weight words the prefix's exact stages
    round: every word finite, zero or normal (|v| >= 2^-126), and |v| < 2^55, which is the value premise of power 55
    with the no-subnormal premise (spec/problem/ValuePremise.v). With a proved prefix (`proved`: the standard transpose
    prefix, WgmmaConvPremiseRange, or the phase route, WgmmaPhasePremiseRange) these premises are the hypotheses of
    the composed theorem, which proves the conv stages' input-range precondition from them; otherwise the
    precondition itself is a hypothesis and this check is its caller's side (WgmmaConvPremised.wcf_rna_in_range).
    Raises AssertionError outside the premises; returns the record. Python, before the run."""
    if proved:
        record = {'precondition': 'conditional on the caller premises (unchecked): the conv stage input-range precondition '
                                  '(wc_stage_precondition) is discharged in the composed pipeline theorem '
                                  '(WgmmaConvPremiseRange.source_mixed_pipeline_premised_conv_sound_documented / _h100; '
                                  'the gather routes: WgmmaPhasePremiseRange.source_mixed_pipeline_premised_phase_sound_*), '
                                  'whose hypotheses are a value premise of power 55 and a no-subnormal premise on the '
                                  'model input and weight (value_premises_valid, normal_premises_valid) and the extracted '
                                  'prefix check wcr_prefix_checkedb (wpr_prefix_checkedb)',
                  'premises': 'every model input and weight word finite, |v| < 2^55 (value premise, power 55) and zero '
                              'or normal (no-subnormal premise)',
                  'checked': 'the premises on the caller data: host side, before the run (wgmma_conv.check_model_words)',
                  'status': 'unchecked-precondition (checked in Python only: wgmma_conv.check_model_words)',
                  'tensors': {}}
    else:
        record = {'precondition': 'a hypothesis of the stage relation (wc_stage_precondition), not proved for this '
                                  'prefix: every model input and weight word finite, zero or normal, |v| < 2^55 '
                                  '(WgmmaConvPremised.wcf_model_wordb; its tf32-rna/v1 rounding is in range)',
                  'checked': 'host side, before the run (wgmma_conv.check_model_words)',
                  'status': 'unchecked-precondition (checked in Python only: wgmma_conv.check_model_words)', 'tensors': {}}
    for name, t in tensors.items():
        a = t.detach().float().abs()
        finite = bool(torch.isfinite(a).all())
        small = bool((a < MODEL_LIMIT).all()) if finite else False
        normal = bool(((a == 0) | (a >= NORMAL_MIN)).all())
        record['tensors'][name] = {'words': t.numel(), 'finite': finite, 'below_2^55': small, 'zero_or_normal': normal,
                                   'max_abs': float(a.max()) if finite and t.numel() else None}
        if not (finite and small and normal):
            raise AssertionError(f'{name} is outside the caller premises (finite, zero or normal, |v| < 2^55)')
    return record


# The weight stage of the guard-free prefix: the rounded transpose source over (batch = OC, channels = IC,
# plane = TAPS), KRSC[(oc*TAPS + tap)*IC + ic] = tf32-rna/v1(w[(oc*IC + ic)*TAPS + tap]), the same index map as
# krsc_source (oc*K + tap*IC + ic = (oc*TAPS + tap)*IC + ic), mapped with one block of IC lanes per (oc, tap) row.
WEIGHT_FOLD_PASS = 'loop.map_output_folds'
WEIGHT_FOLD_SITE = 12          # the transpose source's row loop after its 7 constants and the 5 tf32-rna/v1 constants


def weight_geometry(g):
    """The weight as a transpose operand: OC images of IC channels and TAPS pixels."""
    return C.Conv(g.oc, 1, g.ic, (g.taps,), (1,))


def weight_transpose_stage(g):
    wg = weight_geometry(g)
    rows = nhwc.transpose_rows(wg)
    return Stage('weight', nhwc.transpose_source(wg, rounded=True), nhwc.transpose_contract(wg),
                 ['w', 'krsc', ('index', rows)], [(WEIGHT_FOLD_PASS, [WEIGHT_FOLD_SITE], [min(65535, rows), g.ic], [])])


def proved_prefix(stages) -> bool:
    """Recognize the workload builders for the composed transpose and gather proofs.
    The runner reads actual per-stage coverage from the checked pipeline description."""
    standard = (len(stages) >= 3 and [s.name for s in stages[:2]] == ['transpose', 'weight'] and
                b'@to_nhwc' in stages[1].source and WEIGHT_FOLD_PASS in [step[0] for step in stages[1].steps])
    gathers = [s for s in stages[1:] if s.name.startswith('weight') and b'@phase_krsc' in s.source]
    # the phase convs, or (#1108, proved since #1106) their folds: L2 #36's `fold0..3` after the phase gathers
    phase = (bool(stages) and stages[0].name == 'transpose' and bool(gathers) and
             any(s.name.startswith(('phase', 'fold')) for s in stages))
    split = ([s.name for s in stages[:7]] ==
             ['transpose', 'slice0', 'weight0', 'conv0', 'slice1', 'weight1', 'conv1'] and
             all(premised_stage([stages[i]]) for i in (3, 6)))
    # #1092: the RoundedGather gathers of the walk (WgmmaPhasePremiseRange.rgx_source_effect): #25's pair gather,
    # L1 #73's stacked width-phase gathers, #2's folded sub-pixel gathers; and #10's pre-layout prefix (a rounded
    # gather of the weight, the input transpose, the rounded transpose of the pre-layout)
    names = [s.name for s in stages]
    pair = names[:2] == ['transpose', 'weight'] and b'@pair_krsc' in stages[1].source
    stacked = (bool(stages) and names[0] == 'transpose' and
               any(s.name.startswith('weight') and b'@stacked_krsc' in s.source for s in stages[1:]))
    folded = names[:3] == ['transpose', 'fold0', 'fold1'] and all(b'@fold_krsc' in s.source for s in stages[1:3])
    prelayout = (names[:3] == ['prelayout', 'transpose', 'weight'] and b'@weight_prelayout' in stages[0].source and
                 b'@to_nhwc' in stages[2].source)
    return standard or phase or split or pair or stacked or folded or prelayout


GRID = 228                     # two blocks per SM of the 114-SM H100 PCIe (32-word chunks)
MARKER = b'nvvm.wgmma.mma_async'
RELATION = 'tf32-wgmma-conv-output-budget/v1'
ALLOWANCES = 20                # wgmma_tf32_documented_parameters: allowances of 2^-23 (and 2^-126) per k8 instruction
TRANSPOSE_TILE = nhwc.TRANSPOSE_TILE


def prefix(g, grid=GRID, transpose_tile=TRANSPOSE_TILE, weight_transpose=None):
    """The three wgmma prefix stages, named and bound as the mma.sync prefix (`transpose`, `weight`, `conv` over
    the allocations x, w, nhwc, krsc, y and the scalars pixels, rows). `weight_transpose` (default: when the conv
    stage requests the guard-free kernel) builds the weight stage as the rounded transpose (weight_transpose_stage)
    instead of krsc_source, so that the composed theorem proves the guard-free kernel's precondition."""
    flat = nhwc.flattened(g)
    if len(g.spatial) != 2 or g.ic % 16 or any(s != 1 for s in g.stride) or any(d != 1 for d in g.dilation):
        raise ValueError('the wgmma conv prefix serves 2D stride-1 undilated convolutions with IC a multiple of 16')
    strings = conv_strings(g)
    if weight_transpose is None:
        weight_transpose = PREMISED_STRING in strings or PINGPONG_STRING in strings
    transpose = Stage('transpose', nhwc.transpose_source(g, rounded=True), nhwc.transpose_contract(g),
                      ['x', 'nhwc', ('scalar', 'pixels')],
                      [(nhwc.TRANSPOSE_PASS, [], [transpose_tile, min(65535, -(-nhwc.transpose_rows(g) // transpose_tile))], [])])
    weight = weight_transpose_stage(g) if weight_transpose else Stage(
        'weight', W.krsc_source(g), nhwc.copy_contract(g.weights), ['w', 'krsc'],
        [('loop.parallelize', [W.krsc_site(False)], [W.parallel_grid(g.weights), W.BLOCK], [])])
    conv = Stage('conv', C.source(flat), C.contract(flat), ['nhwc', 'krsc', 'y', ('scalar', 'rows')],
                 [(PASS, [], [grid], strings)], marker=MARKER, policy=C.POLICY,
                 producers=[{'stage': 0}, {'stage': 1}, None, None])
    return [transpose, weight, conv]


def swap(stages, g, grid=GRID):
    """Replace the mma.sync NHWC prefix (the first three stages, named transpose, weight, conv) by the wgmma one."""
    if [s.name for s in stages[:3]] != ['transpose', 'weight', 'conv'] or stages[2].policy != C.POLICY:
        raise ValueError('the pipeline does not start with the NHWC TF32 prefix')
    return prefix(g, grid) + list(stages[3:])


def native_envelope(terms):
    """(factor, noise) of the guarded native chain around the exact sum of the rounded products
    (WgmmaConvNumerics / WgmmaTf32Numerics wg_guarded_output_error_within): |native - ideal| <=
    tc_budget(ceil(K/8) * 20) * mass, evaluated in FP64 and rounded up."""
    k = (terms + 7) // 8
    factor = math.expm1(ALLOWANCES * k * math.log1p(2.0 ** -23)) * (1 + 2.0 ** -40)
    noise = ALLOWANCES * k * (1 + factor) * (2.0 ** -126 + 2.0 ** -298)
    return factor, noise


def exact_factor(terms):
    """wpc_exact_factor 20 (analyses/numerics/Tf32ConvExactAt.v):
    (2 gamma_24(n) + gamma_23(20 ceil(n/8))) (1 + 2^-11)^2 + 2^-10 + 2^-22, evaluated in FP64 and rounded up."""
    g24 = math.expm1(terms * math.log1p(2.0 ** -24))
    g23 = math.expm1(ALLOWANCES * ((terms + 7) // 8) * math.log1p(2.0 ** -23))
    delta = 2.0 ** -11
    return ((2 * g24 + g23) * (1 + delta) ** 2 + 2 * delta + delta * delta) * (1 + 2.0 ** -40)


def rounded_layouts(torch, x, w):
    """The words the two exact prefix stages write: tf32-rna/v1 of the NHWC input and of the KRSC weight."""
    from bench.kernelbench.l1.conv.conv_standard.prerounded import rna_tensor
    return (rna_tensor(torch, x.permute(0, 2, 3, 1).contiguous()).reshape(-1),
            rna_tensor(torch, w.permute(0, 2, 3, 1).contiguous()).reshape(-1))


def conv_oracle(torch, g, x, weight, y):
    """Every CONV word within the wgmma native envelope of the exact sum of the rounded products, one batch at a
    time (the wgmma form of the packages' convolution_oracle; the link to the source budget is the triangle with
    the proved ordered-source FMA envelope, as there)."""
    from bench.kernelbench.l1.conv.conv_standard.prerounded import rna_tensor
    factor, noise = native_envelope(g.terms)
    if not all(bool(torch.isfinite(a).all()) for a in (x, weight)):
        raise AssertionError('non-finite convolution operand')
    rounded_weight = rna_tensor(torch, weight.contiguous()).double()
    worst = 0.0
    for b in range(g.batches):
        rounded = rna_tensor(torch, x[b:b + 1].contiguous()).double()
        ideal = torch.nn.functional.conv2d(rounded, rounded_weight, padding=g.padding, stride=g.stride,
                                           dilation=g.dilation)
        mass = torch.nn.functional.conv2d(rounded.abs(), rounded_weight.abs(), padding=g.padding, stride=g.stride,
                                          dilation=g.dilation)
        bound = (factor * mass + noise + 1e-12 * mass) * (1 + 2.0 ** -30)
        difference = (y[b:b + 1].double() - ideal).abs()
        if not bool((difference <= bound).all()):
            raise AssertionError('native wgmma convolution outside the rounded-product envelope')
        worst = max(worst, float((difference / bound).max()))
    return {'relation': 'wgmma native TF32 chain envelope around exact rounded products '
                        f'({ALLOWANCES} allowances per k8 instruction)',
            'stage_relation': RELATION, 'all_output_words': y.numel(), 'max_error_over_native_envelope': worst,
            'terms': g.terms, 'factor': factor, 'noise': noise,
            'source_budget_link': 'triangle with the proved ordered-source FMA envelope'}


def certificate_note(number, terms):
    """The record a wgmma run keeps in place of the package certificate."""
    from bench.kernelbench.l2.common.experiment import proved_bound
    from bench.kernelbench.l2.l2_norm_chain.certificate import tf32_factor
    return {'evaluated': False, 'problem': number, 'h100_proved_bound_over_tolerance': proved_bound(number),
            'reason': 'the package theorem is stated at the mma.sync envelope (tg_published_exact, 10 allowances per '
                      'k8 instruction); the wgmma stage has 20, so no package certificate applies. The h100@v0 '
                      'proved bound is above the evaluator tolerance, so the eager comparison runs on either envelope.',
            'mma_exact_factor': tf32_factor(terms), 'wgmma_exact_factor_numerical': exact_factor(terms)}
