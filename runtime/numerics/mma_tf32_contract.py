"""Host mirror of the TF32 rounding and TF32-input FP32-accumulator MMA envelope (#366).

The definitions and laws are in spec/target/Tf32Numerics.v and the A100
constants in spec/profiles/a100_v0/MmaTf32Numerics.v; the H100 constants are in
spec/profiles/h100_v0/MmaTf32Numerics.v and the TF32 wgmma guard and
documented-derived constants in spec/target/WgmmaTf32Numerics.v. Values are integers in
units of 2**-298, so every product of two FP32 operands is exact. Native
conformance is an explicit premise; these functions only evaluate it.
"""
from dataclasses import dataclass

from runtime.numerics.dot_contract import ceil_div, finite_units


@dataclass(frozen=True)
class Tf32MmaParameters:
    inner_dimension: int
    denominator: int
    flush_noise: int
    rounding_allowances: int


A100_TF32_MMA = Tf32MmaParameters(8, 1 << 23, 1 << 172, 10)
A100_TF32_MMA_NAME = "a100-mma-f32-tf32-m16n8k8-envelope/v1"
A100_TF32_MMA_INSTRUCTION = "mma.sync.aligned.m16n8k8.row.col.f32.tf32.tf32.f32"
H100_TF32_MMA = Tf32MmaParameters(8, 1 << 23, 1 << 172, 11)
H100_TF32_MMA_NAME = "h100-mma-f32-tf32-m16n8k8-envelope/v1"
WGMMA_TF32_DOCUMENTED = Tf32MmaParameters(8, 1 << 23, 1 << 172, 20)
WGMMA_TF32_DOCUMENTED_NAME = "h100-wgmma-f32-tf32-m64nNk8-documented-envelope/v0"
WGMMA_TF32_INSTRUCTION = "wgmma.mma_async.sync.aligned.m64nNk8.f32.tf32.tf32"
TF32_ROUNDING_NAME = "tf32-rna/v1"
SEED_SCALE = 1 << 149
MAXIMUM_UNITS = ((1 << 24) - 1) << 402
CANONICAL_NAN = 0x7FC00000


def _word(raw):
    if type(raw) is not int or not 0 <= raw < 1 << 32:
        raise ValueError("invalid FP32 word")
    return raw


def is_nan(raw):
    return (_word(raw) & 0x7FFFFFFF) > 0x7F800000


def tf32_rna_word(raw):
    """Declared rounding tf32-rna/v1: ties away from zero; NaN becomes 0x7fc00000."""
    if is_nan(raw):
        return CANONICAL_NAN
    return (raw + 0x1000) & 0xFFFFE000


def tf32_word(raw):
    return (_word(raw) & 0x1FFF) == 0


def finite(raw):
    return finite_units(_word(raw), "f32") is not None


def not_subnormal(raw):
    """mma_tf32_not_subnormalb: zero, normal, infinite or NaN."""
    word = _word(raw)
    return not ((word & 0x7F800000) == 0 and (word & 0x007FFFFF) != 0)


def operand_supported(raw):
    """mma_tf32_operandb (spec/target/Tf32Numerics.v): a finite TF32 word that is zero or normal. Subnormal
    operands are outside the mma.sync premise (#588: the devices exceed the envelope on them)."""
    return tf32_word(raw) and finite(raw) and not_subnormal(raw)


def error_budget(norm, parameters=A100_TF32_MMA, allowances=None):
    """accumulation_error_budget with the profile denominator and noise."""
    if type(norm) is not int or norm < 0:
        raise ValueError("invalid MMA norm")
    error = 0
    for _ in range(parameters.rounding_allowances if allowances is None else allowances):
        error += ceil_div(norm + error, parameters.denominator) + parameters.flush_noise
    return error


def decode_dot(left, right, accumulator=0, parameters=A100_TF32_MMA):
    """Return (ideal, norm) in units of 2**-298, or None when the input is unsupported."""
    if len(left) != parameters.inner_dimension or len(right) != parameters.inner_dimension:
        return None
    if not finite(accumulator) or not all(operand_supported(raw) for raw in (*left, *right)):
        return None
    initial = SEED_SCALE * finite_units(accumulator, "f32")
    products = [finite_units(a, "f32") * finite_units(b, "f32") for a, b in zip(left, right)]
    return initial + sum(products), abs(initial) + sum(map(abs, products))


def allowances_needed(norm, error, parameters=A100_TF32_MMA, limit=64):
    """The least j <= limit with error <= E(j) of the profile's denominator and noise; None above limit."""
    budget = 0
    for j in range(limit + 1):
        if error <= budget:
            return j
        budget += ceil_div(norm + budget, parameters.denominator) + parameters.flush_noise
    return None


def wgmma_operand_supported(raw):
    """wgmma_tf32_operandb: a finite TF32 word that is zero or normal (not subnormal). Since #1026 this is
    mma_tf32_operandb (operand_supported), which already excludes subnormal words."""
    return operand_supported(raw)


def wgmma_guard(left, right, accumulator=0, parameters=WGMMA_TF32_DOCUMENTED):
    """wgmma_tf32_guardb: the mma guard and zero-or-normal operands."""
    return guard(left, right, accumulator, parameters) and all(wgmma_operand_supported(raw) for raw in (*left, *right))


def guard(left, right, accumulator=0, parameters=A100_TF32_MMA):
    decoded = decode_dot(left, right, accumulator, parameters)
    return decoded is not None and decoded[1] + error_budget(decoded[1], parameters) <= MAXIMUM_UNITS


def output_error(left, right, accumulator, actual, parameters=A100_TF32_MMA):
    """(error, budget) of a finite actual result; None when undecodable or non-finite."""
    units = finite_units(_word(actual), "f32")
    decoded = decode_dot(left, right, accumulator, parameters)
    if units is None or decoded is None:
        return None
    return abs(SEED_SCALE * units - decoded[0]), error_budget(decoded[1], parameters)


def output_in_envelope(left, right, accumulator, actual, parameters=A100_TF32_MMA):
    """Scalar envelope relation. Check the guard separately."""
    checked = output_error(left, right, accumulator, actual, parameters)
    return checked is not None and checked[0] <= checked[1]


def chain_budget(steps, norm, parameters=A100_TF32_MMA):
    """Error bound of `steps` chained instructions over the complete norm (mma_tf32_chain_error)."""
    return error_budget(norm, parameters, steps * parameters.rounding_allowances)


SOURCE_PARAMETERS = Tf32MmaParameters(0, 1 << 24, 1 << 148, 0)
GUARD_LIMIT = 0x5B800000


def source_budget(terms, norm):
    """tf32_source_budget: sequential FP32 FMA chain from +0 (analyses/numerics/Tf32SourceChain.v)."""
    return error_budget(norm, SOURCE_PARAMETERS, terms)


def output_budget(terms, norm):
    """Declared per-output distance in units of 2**-149 between the TF32 kernel and the source chain."""
    return ceil_div(source_budget(terms, norm) + chain_budget(terms // 8, norm), SEED_SCALE)


def small(raw):
    return (raw & 0x7FFFFFFF) < GUARD_LIMIT


def _round_f32(n, d, negative):
    """Round the positive rational n/d to FP32 nearest-even; return the word."""
    exponent = n.bit_length() - d.bit_length()
    if (n < d << exponent) if exponent >= 0 else (n << -exponent) < d:
        exponent -= 1
    unit = max(exponent, -126) - 23
    if unit >= 0:
        d <<= unit
    else:
        n <<= -unit
    significand, remainder = divmod(n, d)
    if 2 * remainder > d or (2 * remainder == d and significand & 1):
        significand += 1
    if significand >= 1 << 24:
        significand >>= 1
        unit += 1
    stored = 0 if significand < 1 << 23 else unit + 23 + 127
    if stored >= 255:
        return (negative << 31) | 0x7F800000
    return (negative << 31) | (stored << 23) | (significand - ((1 << 23) if stored else 0))


def fp32_fma(a, b, c):
    """Exact binary32 fma(a, b, c) with nearest-even rounding; NaN results are 0x7fffffff."""
    ua, ub, uc = (finite_units(_word(v), "f32") for v in (a, b, c))
    if ua is None or ub is None or uc is None:
        if is_nan(a) or is_nan(b) or is_nan(c):
            return 0x7FFFFFFF
        product_sign = (a >> 31) ^ (b >> 31)
        product_infinite = ua is None or ub is None
        if product_infinite and ((ua is None and ub == 0) or (ub is None and ua == 0)):
            return 0x7FFFFFFF  # infinity times zero
        if product_infinite and uc is None and product_sign != (c >> 31):
            return 0x7FFFFFFF  # opposite infinities
        sign = product_sign if product_infinite else c >> 31
        return (sign << 31) | 0x7F800000
    exact = ua * ub + (uc << 149)  # units of 2**-298
    if exact == 0:
        product_negative = (a >> 31) ^ (b >> 31)
        return 0x80000000 if product_negative and (c >> 31) else 0
    negative = exact < 0
    return _round_f32(abs(exact), 1 << 298, int(negative))


def conv1d_terms(x, w, shape, b, oc, j):
    """Exact products (units 2**-298) of output (b, oc, j) in source order t = ic*KW + k."""
    oc_count, ic_count, kw, length = shape
    terms = []
    for t in range(ic_count * kw):
        ic, k = divmod(t, kw)
        wr = tf32_rna_word(w[(oc * ic_count + ic) * kw + k])
        xr = tf32_rna_word(x[(b * ic_count + ic) * length + j + k])
        terms.append((wr, xr))
    return terms


def conv1d_source_word(x, w, shape, b, oc, j):
    acc = 0
    for wr, xr in conv1d_terms(x, w, shape, b, oc, j):
        acc = fp32_fma(wr, xr, acc)
    return acc


def tc_ok(raw):
    """tc_okb (#1116): small and zero or not subnormal (the raw word)."""
    return small(raw) and not_subnormal(raw)


def conv1d_tile_guard(x, w, shape, b, n0, tile=64):
    """The machine guard tc_guardb: every weight and every input word of the tile window (NT+KW-1) passes tc_okb."""
    oc_count, ic_count, kw, length = shape
    if not all(tc_ok(v) for v in w[:oc_count * ic_count * kw]):
        return False
    return all(tc_ok(x[(b * ic_count + ic) * length + n0 + p]) for ic in range(ic_count)
               for p in range(tile + kw - 1) if n0 + p < length)


def conv1d_check_output(x, w, shape, b, oc, j, actual, tile=64):
    """Check one native output against the declared TF32 contract; return the error ratio used.

    The machine guard (conv1d_tile_guard, tc_guardb) checks magnitudes only. Since #1026 the mma.sync premise
    covers zero-or-normal operands only (mma_tf32_operandb), so a guarded output whose own dot has a subnormal
    rounded operand is outside the contract: the theorems assume no such word (tc_words_normal, an unchecked
    caller precondition). The check makes no claim about it and returns 0.0, as for a fallback output, so that
    the callers' worst-ratio aggregation is unchanged (#1116)."""
    oc_count, ic_count, kw, length = shape
    source = conv1d_source_word(x, w, shape, b, oc, j)
    if not conv1d_tile_guard(x, w, shape, b, (j // tile) * tile, tile):
        same = actual == source or (is_nan(actual) and is_nan(source))
        if not same:
            raise AssertionError(("fallback output differs from the source chain", b, oc, j, hex(actual), hex(source)))
        return 0.0
    terms = conv1d_terms(x, w, shape, b, oc, j)
    if not all(not_subnormal(a) and not_subnormal(v) for a, v in terms):
        return 0.0
    products = [finite_units(a, "f32") * finite_units(v, "f32") for a, v in terms]
    ideal, norm = sum(products), sum(map(abs, products))
    units = finite_units(_word(actual), "f32")
    if units is None:
        raise AssertionError(("non-finite guarded output", b, oc, j, hex(actual)))
    native_error = abs(SEED_SCALE * units - ideal)
    if native_error > chain_budget(len(terms) // 8, norm):
        raise AssertionError(("guarded output outside the chained envelope", b, oc, j, hex(actual)))
    distance = abs(units - finite_units(source, "f32"))
    budget = output_budget(len(terms), norm)
    if distance > budget:
        raise AssertionError(("guarded output outside the declared output budget", b, oc, j, hex(actual), hex(source)))
    return native_error / max(1, chain_budget(len(terms) // 8, norm))
