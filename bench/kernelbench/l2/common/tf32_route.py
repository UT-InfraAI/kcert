"""The opt-in one-product TF32 GEMM route of the Level 2 GEMM-chain runners, for the GH200 "TF32 on" evaluation cell.

`--tf32-wide [--tf32-grid N]` replaces the GEMM stage of a chain by the single-TF32 source under
`contraction.tf32_wgmma [N] ["wide"]` (h100@v0: one tensor-core product per K step, a TMA producer and two consumer
warpgroups on 128 x 256 tiles; kernelbench_tf32_wgmma/gemm.py `--variant wide` for L1). The split-TF32 presplit route
(kernelbench_l2_gemm/wgmma.py) does three products per output and a pre-pass; this route does one and reads the
operands directly. Later stages are the chain's unchanged exact stages, bitwise over the observed GEMM words.

Checks (every existing oracle and check of the runner is kept):
- the GEMM words against the FP64 consequence of the proved relation `tf32-wgmma-wide-output-budget/v1`
  (`envelope`: |native - ideal| <= kernelbench_tf32_wgmma/gemm.py `bound(norm, K, 1)`, ideal and norm the exact sum and
  magnitude sum of the single products rna(x) rna(w) in FP64), as gemm.py checks the wide variant on L1;
- the model gate (user, 2026-11-24): every output allclose against the pinned Model's eager output with
  `torch.backends.cuda.matmul.allow_tf32` and `torch.backends.cudnn.allow_tf32` both True, at atol = rtol = 1e-4
  (tight) or else 1e-2 (flagged '(1e-2 tier)', as `experiment.accuracy_tier`); the comparison with FP32 eager is
  recorded as information only. The flags are restored afterwards.
"""
from contextlib import contextmanager
import math

GRID = 132                 # one block per SM of the GH200
DEPTH_LIMIT = 16384        # wg_kact_limit (forms/tf32_wgmma/Extension.v)
RELATION = 'tf32-wgmma-wide-output-budget/v1'
MMA_RELATION = 'tf32-mma-gemm-output-budget/v1'
H100_MMA_ALLOWANCES = 11   # spec/profiles/h100_v0/MmaTf32Numerics.v
MARKER = b'nvvm.wgmma.mma_async'
REFERENCE = ('pinned Model eager, torch.backends.cuda.matmul.allow_tf32 = True and torch.backends.cudnn.allow_tf32 = True '
             '(restored afterwards)')


def add_arguments(parser):
    parser.add_argument('--tf32-wide', action='store_true',
                        help='h100@v0: the GEMM stage is the one-product single-TF32 wgmma GEMM '
                             '(contraction.tf32_wgmma ["wide"]); gated against TF32 eager, FP32 eager informational')
    if '--tf32-grid' not in parser._option_string_actions:
        parser.add_argument('--tf32-grid', type=int, default=0, metavar='N',
                            help='the persistent grid: of --tf32-wide (default %d, one block per GH200 SM)' % GRID)


def served(m, n, k):
    """Why the wide GEMM does not serve an M x N x K stage, or None."""
    if k % 4:
        return f'K = {k} is not a multiple of 4 (16-byte TMA strides of A and of the transposed B)'
    if k > DEPTH_LIMIT:
        return f'K = {k} exceeds the wide kernel depth limit {DEPTH_LIMIT}'
    if min(m, n, k) < 1:
        return 'empty GEMM'
    return None


def resolve(parser, args, exclusive=()):
    """The persistent grid of ``--tf32-wide`` (an int) or None. ``exclusive`` names other route options (dest names)
    that must be unset; on an architecture other than h100@v0 the flag is refused."""
    if not getattr(args, 'tf32_wide', False):
        return None
    clashes = [name for name in exclusive if getattr(args, name, None) not in (None, False, 0)]
    if clashes:
        parser.error('--tf32-wide excludes ' + ', '.join('--' + c.replace('_', '-') for c in clashes))
    args.tf32_grid = args.tf32_grid or GRID
    if args.tf32_grid < 1 or args.tf32_grid > 65535:
        parser.error('--tf32-grid must be in 1..65535')
    from bench.common import target
    if target.PROFILE != 'h100@v0':
        parser.error(f'--tf32-wide needs the h100@v0 profile (wgmma, sm_90a); KCERT_PROFILE selects {target.PROFILE}')
    return args.tf32_grid


def require_device(torch):
    """Refuse a device that cannot run sm_90a code (the A100)."""
    major, _ = torch.cuda.get_device_capability(0)
    if major < 9:
        raise SystemExit(f'--tf32-wide: {torch.cuda.get_device_name(0)} (sm_{major}x) cannot run the sm_90a wgmma GEMM')


def require_shapes(parser_or_exit, shapes):
    """Refuse a chain whose GEMM shapes the wide kernel does not serve. ``shapes`` is [(M, N, K)]."""
    for shape in shapes:
        reason = served(*shape)
        if reason:
            message = f'--tf32-wide does not serve the {shape[0]} x {shape[1]} x {shape[2]} GEMM: {reason}'
            if hasattr(parser_or_exit, 'error'):
                parser_or_exit.error(message)
            raise SystemExit(message)


@contextmanager
def tf32_eager(torch):
    """Both TF32 flags True, restored on exit."""
    saved = (torch.backends.cuda.matmul.allow_tf32, torch.backends.cudnn.allow_tf32)
    torch.backends.cuda.matmul.allow_tf32 = True
    torch.backends.cudnn.allow_tf32 = True
    try:
        yield
    finally:
        torch.backends.cuda.matmul.allow_tf32, torch.backends.cudnn.allow_tf32 = saved


@contextmanager
def fp32_eager(torch):
    """Both TF32 flags False (strict FP32 eager, the information of a run under --torch-tf32), restored on exit."""
    saved = (torch.backends.cuda.matmul.allow_tf32, torch.backends.cudnn.allow_tf32)
    torch.backends.cuda.matmul.allow_tf32 = False
    torch.backends.cudnn.allow_tf32 = False
    try:
        yield
    finally:
        torch.backends.cuda.matmul.allow_tf32, torch.backends.cudnn.allow_tf32 = saved


def run_fp32_eager(torch, function):
    """``function()`` with both TF32 flags False; the flags are checked back to their earlier values."""
    before = (torch.backends.cuda.matmul.allow_tf32, torch.backends.cudnn.allow_tf32)
    with fp32_eager(torch):
        result = function()
    assert (torch.backends.cuda.matmul.allow_tf32, torch.backends.cudnn.allow_tf32) == before
    return result


def run_tf32_eager(torch, function):
    """``function()`` with both TF32 flags True; the flags are checked back to their earlier values."""
    before = (torch.backends.cuda.matmul.allow_tf32, torch.backends.cudnn.allow_tf32)
    with tf32_eager(torch):
        result = function()
    assert (torch.backends.cuda.matmul.allow_tf32, torch.backends.cudnn.allow_tf32) == before
    return result


def comparison(torch, out, ref):
    out, ref = out.reshape(-1), ref.reshape(-1)
    record = {}
    for name, tolerance in (('tight', 1e-4), ('loose', 1e-2)):
        violations = int((~torch.isclose(ref, out, atol=tolerance, rtol=tolerance)).sum())
        record[f'allclose_{name}'] = violations == 0
        record[f'violations_{name}'] = violations
    record['words'] = int(ref.numel())
    record['max_abs_difference'] = float((out.double() - ref.double()).abs().max()) if ref.numel() else 0.0
    return record


NO_WORSE_FLAG = '(\u2264 torch TF32 error)'
# Historical #14 exception: no additional violations, with 5% slack in maximum error.
NO_WORSE_MAX_ABS_SLACK = 1.05


def versus_fp32(torch, out, fp32_ref):
    """max |out - FP32 eager| and the KernelBench allclose(1e-2, 1e-2) violation count against it."""
    out, ref = out.reshape(-1), fp32_ref.reshape(-1)
    return {'max_abs': float((out.double() - ref.double()).abs().max()) if ref.numel() else 0.0,
            'violations_1e-2': int((~torch.isclose(ref, out, atol=1e-2, rtol=1e-2)).sum()),
            'words': int(ref.numel())}


def gate(torch, out, tf32_ref, fp32_ref=None, *, literal_torch_limit=False):
    """The model gate of the TF32-on cell: (ok, record). ``tier`` is
    - 'tight': allclose(1e-4, 1e-4) against TF32 eager;
    - 'loose': allclose(1e-2, 1e-2) against TF32 eager, flagged '(1e-2 tier)';
    - 'no_worse_than_torch_tf32', flagged '(\u2264 torch TF32 error)': against the same-input eager output with both
      TF32 flags disabled, the candidate has no more allclose(1e-2, 1e-2) violations than Torch TF32. The literal
      rule also requires a maximum absolute error at most Torch TF32's. The historical #14 rule permits 5% slack
      in maximum error and remains available to reproduce earlier callers;
    - 'fail'.
    The first two stay sufficient; the third is the second way to pass. The record always holds the KCert and torch TF32
    errors against FP32 eager (``kcert_vs_fp32``, ``torch_tf32_vs_fp32``) when ``fp32_ref`` is given.
    With ``literal_torch_limit``, third-tier acceptance uses exactly Torch's maximum error."""
    record = comparison(torch, out, tf32_ref)
    tier = 'tight' if record['allclose_tight'] else 'loose' if record['allclose_loose'] else None
    result = {'reference': REFERENCE, **record}
    if fp32_ref is not None:
        info = comparison(torch, out, fp32_ref)
        result['fp32_eager_informational'] = {'reference': 'pinned Model eager with both TF32 flags False', **info}
        kcert, torch_tf32 = versus_fp32(torch, out, fp32_ref), versus_fp32(torch, tf32_ref, fp32_ref)
        no_worse = (kcert['max_abs'] <= NO_WORSE_MAX_ABS_SLACK * torch_tf32['max_abs'] and
                    kcert['violations_1e-2'] <= torch_tf32['violations_1e-2'])
        literal = (kcert['max_abs'] <= torch_tf32['max_abs'] and kcert['violations_1e-2'] <= torch_tf32['violations_1e-2'])
        result.update(kcert_vs_fp32=kcert, torch_tf32_vs_fp32=torch_tf32, no_worse_than_torch_tf32=no_worse,
                      no_worse_than_torch_tf32_without_slack=literal)
        if tier is None and (literal if literal_torch_limit else no_worse):
            tier = 'no_worse_than_torch_tf32'
    tier = tier or 'fail'
    result['tier'] = tier
    result['flag'] = {'loose': '(1e-2 tier)', 'no_worse_than_torch_tf32': NO_WORSE_FLAG}.get(tier)
    return tier != 'fail', result


def _strict_normalized_comparison(torch, value, reference):
    reference = reference.reshape(-1).double()
    delta = (value.reshape(-1).double() - reference).abs()
    normalized = delta / (1 + reference.abs())
    assert bool(torch.isfinite(delta).all())
    return {
        'words': reference.numel(),
        'max_abs': float(delta.max().item()),
        'normalized_max': float(normalized.max().item()),
        'violations_1e-4_strict': int((normalized >= 1e-4).sum().item()),
        'violations_1e-2_strict': int((normalized >= 1e-2).sum().item()),
        'violations_1e-2_inclusive_bound': int((normalized > 1e-2).sum().item()),
    }


def literal_accuracy(torch, candidate, tf32_eager, tf32_compiled, strict_call):
    """Measure literal tiers on the full same-input TF32 and independent FP32 outputs."""
    assert torch.backends.cuda.matmul.allow_tf32 and torch.backends.cudnn.allow_tf32
    fp32 = run_fp32_eager(torch, strict_call)
    kdsl = _strict_normalized_comparison(torch, candidate, fp32)
    eager = _strict_normalized_comparison(torch, tf32_eager, fp32)
    compiled = _strict_normalized_comparison(torch, tf32_compiled, fp32)
    same_eager = _strict_normalized_comparison(torch, candidate, tf32_eager)
    same_compile = _strict_normalized_comparison(torch, candidate, tf32_compiled)
    return {
        'denominator': '1 + abs(reference), measured in FP64',
        'tier_1e-4_vs_tf32_eager': same_eager['violations_1e-4_strict'] == 0,
        'tier_1e-2_vs_tf32_eager': same_eager['violations_1e-2_strict'] == 0,
        'no_worse_than_tf32_eager_vs_fp32': (
            kdsl['max_abs'] <= eager['max_abs'] and
            kdsl['violations_1e-2_inclusive_bound'] <= eager['violations_1e-2_inclusive_bound']),
        'candidate_vs_tf32_eager': same_eager,
        'candidate_vs_tf32_compiled': same_compile,
        'candidate_vs_strict_fp32_eager': kdsl,
        'tf32_eager_vs_strict_fp32_eager': eager,
        'tf32_compiled_vs_strict_fp32_eager': compiled,
        'output_scope': 'all original output words from the same caller as the event and graph samples',
    }


def tier_of_errors(errors):
    """Tier of the worst of ``errors`` (each |difference| / (1e-4 + 1e-4 |reference|), as wgmma.error_over_tolerance)."""
    from bench.kernelbench.l2.gemm import wgmma
    return wgmma.model_tier(errors)


def mma_bound(norm, k, allowances):
    """FP64 upper bound for tm_output_budget_at about the single-TF32 ideal."""
    source = (norm + 2**-126) * math.expm1(k * math.log1p(2**-24))
    native_steps = ((k + 7) // 8) * allowances
    native = (norm + 2**-103) * math.expm1(native_steps * math.log1p(2**-23))
    return (2 * source + native + 2**-149) * (1 + 1e-9) + norm * 3 * k * 2**-52


def envelope(torch, x, w, published, k, name='gemm', chunk=1024, *, mma_allowances=None):
    """Every published GEMM word against the FP64 consequence of the proved relation (gemm.py `bound`): |native -
    ideal| <= bound(norm, K, 1) with ideal and norm the exact sum and the magnitude sum of the single products
    rna(x) rna(w), each exact in FP64; also the error against the FP64 product. ``x`` is [M, K], ``w`` [N, K],
    ``published`` [M, N]. ``mma_allowances`` selects the single-pass m16n8k8 budget for the active target."""
    from bench.kernelbench.l2.gemm.wgmma import rna, ATOL, RTOL
    from bench.kernelbench.l1.gemm.tf32_wgmma.gemm import bound
    m = x.shape[0]
    wh = rna(torch, w).double()
    wf = w.double()
    worst = {'max_error_over_bound': 0.0, 'max_abs_error_vs_ideal': 0.0, 'max_abs_error_vs_fp64': 0.0,
             'max_ratio_fp64_to_allclose_bound': 0.0, 'all_finite': True}
    for start in range(0, m, chunk):
        rows = x[start:start + chunk]
        ah = rna(torch, rows).double()
        ideal = ah @ wh.t()
        norm = ah.abs() @ wh.abs().t()
        got32 = published[start:start + rows.shape[0]]
        worst['all_finite'] &= bool(torch.isfinite(got32).all())
        got = got32.double()
        error = (got - ideal).abs()
        limit = bound(norm, k, 1) if mma_allowances is None else mma_bound(norm, k, mma_allowances)
        worst['max_error_over_bound'] = max(worst['max_error_over_bound'], (error / limit).max().item())
        worst['max_abs_error_vs_ideal'] = max(worst['max_abs_error_vs_ideal'], error.max().item())
        del ah, ideal, norm, error
        exact = rows.double() @ wf.t()
        d = (got - exact).abs()
        worst['max_abs_error_vs_fp64'] = max(worst['max_abs_error_vs_fp64'], d.max().item())
        worst['max_ratio_fp64_to_allclose_bound'] = max(worst['max_ratio_fp64_to_allclose_bound'],
                                                         (d / (ATOL + RTOL * exact.abs())).max().item())
        del exact, got, d
    relation = (RELATION + ': FP64 consequence of the source and native WGMMA envelopes'
                if mma_allowances is None else
                MMA_RELATION + ': FP64 consequence of tm_output_budget_at')
    worst.update(stage=name, rows=int(m), within_bound=worst['all_finite'] and worst['max_error_over_bound'] <= 1.0,
                 relation=relation)
    return worst
