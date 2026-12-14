"""Independent references and exact oracles for the declared hardware profiles
`fp32-exp-hw/v1`, `fp32-div-hw/v1` (#370) and `fp32-log-hw/v1` (#373, at the end).

Nothing here uses the compiler. The model references are the source semantics
with the hardware model realized by the witness model fp32_witness_hardware
(spec/numerics/FloatingHardwareConsistency.v), as in the extracted CPU model:
`ex2_witness(mul.rn(x, 0x3fb8aa3b))`, where `ex2_witness` is the nearest-even
FP32 value of 2^t computed here with exact rationals and 80-digit decimal
powers (independent of libm), and `mul.rn(a, rcp_witness(b))` with the
correctly rounded FP32 reciprocal. NaN results are the canonical NaN. The
oracles check, with exact
rationals or 80-digit decimal `exp`, the permitted sets and declared bounds of
spec/ir/FloatingHardware.v and spec/numerics/FloatingHardwareBound.v:

- `ex2_permitted(t, y)` and `rcp_permitted(b, r)`: the documented PTX reading
  (relative 2^-22.5 plus 2^-147 for ex2; 2^(-23-e) plus 2^-149 for rcp);
- `exp_hw_permitted(x, y)`: y is permitted for some t in the NaN class of
  mul.rn(x, 0x3fb8aa3b);
- `exp_hw_declared(x, y)`: the declared exponential bound;
- `div_hw_permitted(a, b, y)`: y = mul.rn(a, r) up to NaN class for a permitted
  r; this needs r, so the native check uses `div_hw_declared`, the declared
  quotient bound on 2^-126 <= |b| < 2^126 and the documented special classes.
"""
from __future__ import annotations
import decimal
from fractions import Fraction
import math
import random
import struct
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from fp32_approx_fixtures import exp_trace, is_nan, exact, as_float, bits, word, EXP_EDGE

EXP_PROFILE = 'fp32-exp-hw/v1'
DIV_PROFILE = 'fp32-div-hw/v1'
LOG2E = 0x3FB8AA3B
ONE = 0x3F800000
POS_INF, NEG_INF, NEG_ZERO = 0x7F800000, 0xFF800000, 0x80000000
decimal.getcontext().prec = 80
D = decimal.Decimal
LN2 = D(2).ln()
SQRT2 = D(2).sqrt()


def finite(w):
    return (w >> 23) & 0xFF != 0xFF


def subnormal(w):
    return (w & 0x7FFFFFFF) and (w >> 23) & 0xFF == 0


def to_decimal(q: Fraction) -> D:
    return D(q.numerator) / D(q.denominator)


def mul_rn(a, b):
    with np.errstate(all='ignore'):
        return bits(np.float32(as_float(a)) * np.float32(as_float(b)))


def div_rn(a, b):
    with np.errstate(all='ignore'):
        return bits(np.float32(as_float(a)) / np.float32(as_float(b)))


CANONICAL_NAN = 0x7FC00000


def round_fp32(q: Fraction) -> int:
    """Nearest-even FP32 word of a positive rational, overflowing to +inf."""
    if q >= Fraction(2 ** 128) - Fraction(2 ** 103):
        return POS_INF
    e = max(q.numerator.bit_length() - q.denominator.bit_length(), -126)
    if Fraction(2) ** e > q:
        e -= 1
    e = max(e, -126)
    ulp = Fraction(2) ** (e - 23)
    n, rest = divmod(q / ulp, 1)
    if rest > Fraction(1, 2) or (rest == Fraction(1, 2) and n % 2):
        n += 1
    value = n * ulp
    return POS_INF if value >= 2 ** 128 else word(float(value))


def ex2_witness(t):
    """The consistency witness for hw_ex2: the nearest-even FP32 value of 2^t
    on normal inputs and the documented special values elsewhere."""
    if is_nan(t):
        return CANONICAL_NAN
    if not finite(t):
        return 0 if t >> 31 else POS_INF
    if not t & 0x7FFFFFFF or subnormal(t):
        return ONE
    q = exact(t)
    if q > 128:
        return POS_INF
    if q < -151:
        return 0
    if q.denominator == 1:
        return round_fp32(Fraction(2) ** q.numerator)
    with decimal.localcontext() as context:
        context.prec = 80
        value = Fraction(D(2) ** to_decimal(q))
    return round_fp32(value)


def rcp_witness(b):
    """The consistency witness for hw_rcp: the correctly rounded FP32 1/b."""
    r = div_rn(ONE, b)
    return CANONICAL_NAN if is_nan(r) else r


def exp_reference(x):
    """Model reference of fp32-exp-hw/v1: ex2_witness(mul.rn(x, 0x3fb8aa3b))."""
    return ex2_witness(mul_rn(x, LOG2E))


def div_reference(a, b):
    """Model reference of fp32-div-hw/v1: mul.rn(a, rcp_witness(b))."""
    return mul_rn(a, rcp_witness(b))


def ex2_permitted(t, y):
    """Documented ex2.approx.f32 reading (no .ftz)."""
    if is_nan(t):
        return is_nan(y)
    if not finite(t):
        return y == (0 if t >> 31 else POS_INF)
    if (t & 0x7FFFFFFF) < 0x00800000:
        return y == ONE
    if y >> 31 or is_nan(y):
        return False
    if exact(t) > 200:
        return y == POS_INF
    if exact(t) < -200:
        return finite(y) and exact(y) <= Fraction(1, 1 << 147)
    power = (to_decimal(exact(t)) * LN2).exp()
    allowance = power / D(2) ** 23 * SQRT2
    if y == POS_INF:
        return power * (1 + allowance / power) >= D(2) ** 128
    return abs(to_decimal(exact(y)) - power) <= allowance + D(2) ** -147


def binade(b):
    value = abs(exact(b))
    e = value.numerator.bit_length() - value.denominator.bit_length()
    while Fraction(2) ** e > value:
        e -= 1
    while Fraction(2) ** (e + 1) <= value:
        e += 1
    return e


def rcp_permitted(b, r):
    """Documented rcp.approx.f32 reading (no .ftz)."""
    if is_nan(b):
        return is_nan(r)
    if not finite(b):
        return r == (NEG_ZERO if b >> 31 else 0)
    if not b & 0x7FFFFFFF:
        return r == (NEG_INF if b >> 31 else POS_INF)
    if (r >> 31) != (b >> 31) or is_nan(r):
        return False
    if not finite(r):
        return bool(subnormal(b))
    allowance = Fraction(2) ** (-23 - binade(b)) + Fraction(2) ** -149
    return abs(exact(r) - 1 / exact(b)) <= allowance


def exp_hw_permitted(x, y):
    return ex2_permitted(mul_rn(x, LOG2E), y) or (is_nan(x) and is_nan(y))


def exp_hw_declared(x, y):
    """Declared fp32-exp-hw/v1 outcome (FloatingHardwareBound.fp32_exp_hw_declared)."""
    if is_nan(x):
        return is_nan(y)
    if not finite(x):
        return y == (0 if x >> 31 else POS_INF)
    if not x & 0x7FFFFFFF:
        return y == ONE
    if y >> 31 or is_nan(y):
        return False
    value = exact(x)
    rho = Fraction(1, 1 << 20) + Fraction(1, 1 << 23) * abs(value)
    if value > 100:
        return y == POS_INF
    if value < -110:
        return finite(y) and exact(y) <= Fraction(1, 1 << 125)
    e = to_decimal(value).exp()
    if y == POS_INF:
        return e * (1 + to_decimal(rho)) >= D(2) ** 128
    return abs(to_decimal(exact(y)) - e) <= to_decimal(rho) * e + D(2) ** -125


def div_in_core(a, b):
    return finite(a) and 0x00800000 <= (b & 0x7FFFFFFF) < 0x7E800000


def div_hw_declared(a, b, y):
    """Declared fp32-div-hw/v1 outcome: the core bound, the documented classes, and
    otherwise y = mul.rn(a, r) for some permitted reciprocal r (checked by search)."""
    if div_in_core(a, b):
        q = exact(a) / exact(b)
        if y in (POS_INF, NEG_INF):
            return abs(q) >= Fraction(1 << 128) * Fraction(2097151, 2097152)
        if not finite(y):
            return False
        return abs(exact(y) - q) <= Fraction(1, 1 << 21) * abs(q) + Fraction(1, 1 << 149)
    return any(same_class(mul_rn(a, r), y) for r in reciprocal_candidates(b))


def same_class(reference, actual):
    return reference == actual or (is_nan(reference) and is_nan(actual))


def reciprocal_candidates(b):
    """Every permitted rcp.approx.f32 result for b (the set is small outside the core)."""
    if is_nan(b):
        return [0x7FC00000]
    if not finite(b):
        return [NEG_ZERO if b >> 31 else 0]
    if not b & 0x7FFFFFFF:
        return [NEG_INF if b >> 31 else POS_INF]
    sign = b & 0x80000000
    center = div_rn(ONE, b)
    out = [sign | 0x7F800000] if subnormal(b) else []
    if finite(center):
        magnitude = center & 0x7FFFFFFF
        for delta in range(-64, 65):
            candidate = sign | max(0, min(0x7F7FFFFF, magnitude + delta))
            if rcp_permitted(b, candidate):
                out.append(candidate)
    else:
        for candidate in range(0x7F7FFF00, 0x7F800000):
            if rcp_permitted(b, sign | candidate):
                out.append(sign | candidate)
    return out


def exp_cases(count=2000, seed=370):
    rng = random.Random(seed)
    words = list(EXP_EDGE)
    for _ in range(count):
        words.append(word(rng.uniform(-110.0, 100.0)))
        words.append(rng.getrandbits(32))
    return words


DIV_EDGE = [0, 0x80000000, 1, 0x80000001, 0x007FFFFF, 0x807FFFFF, 0x00800000, 0x80800000,
            0x7E7FFFFF, 0xFE7FFFFF, 0x7E800000, 0xFE800000, 0x7F7FFFFF, 0xFF7FFFFF,
            0x7F800000, 0xFF800000, 0x7FC00000, 0xFFC12345, 0x3F800000, 0xBF800000, 0x40000000,
            0x3F7FFFFF, 0x3FC00000, word(3.0), word(-7.0), word(1e-30), word(1e30), word(1.5e-38), word(1.2e-38)]


def div_cases(count=2000, seed=370):
    rng = random.Random(seed)
    pairs = [(a, b) for a in DIV_EDGE for b in DIV_EDGE]
    for _ in range(count):
        pairs.append((rng.getrandbits(32), rng.getrandbits(32)))
        pairs.append((word(rng.uniform(-4, 4)), word(rng.uniform(1, 2) * 2.0 ** rng.randint(-126, 125))))
    return pairs


# ---- fp32-log-hw/v1 (#373) ----
# lg2.approx.f32 then mul.rn.f32 by 0x3f317218. The witness hw_lg2 is the correctly
# rounded FP32 log2(a) on positive finite words, computed here with 80-digit decimal
# logarithms (independent of libm); NaN and negative inputs give the canonical NaN,
# both zeros -inf and +inf +inf. The permitted lg2 set is |y - log2 a| <= A + 2^-22 |E|
# for the binade 2^E <= a < 2^(E+1), A = 11459177 / 2^46 (spec/ir/FloatingHardware.v);
# a positive subnormal may also give -inf, a negative subnormal -inf or a NaN.
LOG_PROFILE = 'fp32-log-hw/v1'
LN2_WORD = 0x3F317218
LG2_ABSOLUTE = Fraction(11459177, 1 << 46)


def positive_finite(w):
    return not w >> 31 and bool(w & 0x7FFFFFFF) and finite(w)


def log2_exact(q: Fraction) -> D:
    """log2 of a positive rational to 80 digits."""
    with decimal.localcontext() as context:
        context.prec = 80
        return to_decimal(q).ln() / LN2


def round_signed(value: Fraction) -> int:
    if value == 0:
        return 0
    magnitude = round_fp32(abs(value))
    return magnitude | 0x80000000 if value < 0 else magnitude


def lg2_witness(a):
    """The consistency witness for hw_lg2: the correctly rounded FP32 log2(a)."""
    if is_nan(a) or (a >> 31 and a & 0x7FFFFFFF):
        return CANONICAL_NAN
    if not a & 0x7FFFFFFF:
        return NEG_INF
    if not finite(a):
        return POS_INF
    q = exact(a)
    if q.numerator & (q.numerator - 1) == 0 and q.denominator & (q.denominator - 1) == 0:
        return word(float(q.numerator.bit_length() - q.denominator.bit_length()))
    return round_signed(Fraction(log2_exact(q)))


def log_reference(x):
    """Model reference of fp32-log-hw/v1: mul.rn(lg2_witness(x), 0x3f317218); NaN inputs give the canonical NaN."""
    return CANONICAL_NAN if is_nan(x) else mul_rn(lg2_witness(x), LN2_WORD)


def lg2_close(a, y):
    allowance = LG2_ABSOLUTE + Fraction(1, 1 << 22) * abs(binade(a))
    return finite(y) and abs(to_decimal(exact(y)) - log2_exact(exact(a))) <= to_decimal(allowance)


def lg2_permitted(a, y):
    """Permitted lg2.approx.f32 results (FloatingHardware.fp32_lg2_approx_permitted)."""
    if is_nan(a):
        return is_nan(y)
    if not finite(a):
        return is_nan(y) if a >> 31 else y == POS_INF
    if not a & 0x7FFFFFFF:
        return y == NEG_INF
    if a >> 31:
        return (y == NEG_INF or is_nan(y)) if subnormal(a) else is_nan(y)
    if subnormal(a) and y == NEG_INF:
        return True
    return lg2_close(a, y)


def log_bound(x):
    value = exact(x)
    ln = abs(log2_exact(value) * LN2)
    return D(2) ** -23 + 3 * D(2) ** -24 * abs(binade(x)) + D(2) ** -23 * ln + D(2) ** -150


def log_hw_declared(x, y):
    """Declared fp32-log-hw/v1 outcome (FloatingHardwareBound.fp32_log_hw_declared)."""
    if is_nan(x):
        return is_nan(y)
    if not finite(x):
        return is_nan(y) if x >> 31 else y == POS_INF
    if not x & 0x7FFFFFFF:
        return y == NEG_INF
    if x >> 31:
        return (y == NEG_INF or is_nan(y)) if subnormal(x) else is_nan(y)
    if subnormal(x) and y == NEG_INF:
        return True
    if not finite(y):
        return False
    return abs(to_decimal(exact(y)) - log2_exact(exact(x)) * LN2) <= log_bound(x)


LOG_EDGE = [0, 0x80000000, 1, 0x80000001, 0x007FFFFF, 0x807FFFFF, 0x00800000, 0x80800000, 0x7F7FFFFF, 0xFF7FFFFF,
            0x7F800000, 0xFF800000, 0x7FC00000, 0xFFC00000, 0x7FA12345, 0x3F800000, 0xBF800000, 0x3F7FFFFF,
            0x3F800001, 0x3F855FFF, 0x3F000000, 0x40000000, 0x3FB504F3, 0x402DF854, 0x38D1B717, 0x3EB5FE4E,
            0x0010AFF7, 0x001D6F18, 0x1F73FF77, 0x5F800000]


def log_cases(count=2000, seed=373):
    rng = random.Random(seed)
    words = list(LOG_EDGE)
    for _ in range(count):
        words.append(rng.getrandbits(31))                                   # positive words of every binade
        words.append(word(rng.uniform(0.5, 2.0)))                           # near 1
        words.append(rng.getrandbits(32))
    return words
