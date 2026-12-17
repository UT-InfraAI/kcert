"""Executable diagnostics for the constructive dot-product numerical contract.

These functions mirror the Rocq budget formulas. The public source compiler
continues to accept exact passes. A diagnostic comparison does not certify a pass.
"""
from enum import Enum


class Accuracy(str, Enum):
    FP16 = "fp16-rounded-dot/v1"
    FP32 = "fp32-rounded-dot/v1"
    MMA_FP16 = "a100-mma-fp16/v1"
    H100_MMA_FP16 = "h100-mma-fp16/v1"
    FP32_REASSOCIATED = "fp32-reassociated-fma/v1"
    FP16_REASSOCIATED = "fp16-reassociated-fma/v1"


DEFAULT_ACCURACY = Accuracy.FP16
PRODUCT_TO_HALF_UNITS = 1 << 24
FLOATING_LAYOUT = {"f8E5M2": (2, 5), "f8E4M3FN": (3, 4), "f16": (10, 5), "bf16": (7, 8), "f32": (23, 8)}
# Finite formats whose top binade is normal except the all-ones fraction (NaN).
FINITE_ONE_NAN = frozenset({"f8E4M3FN"})


def finite_units(raw, format="f16"):
    """Return units of the format's smallest subnormal, or None for NaN/Inf."""
    if format not in FLOATING_LAYOUT:
        raise ValueError("unsupported floating format")
    fraction_bits, exponent_bits = FLOATING_LAYOUT[format]
    width = 1 + fraction_bits + exponent_bits
    if type(raw) is not int or not 0 <= raw < 1 << width:
        raise ValueError("invalid floating bits")
    exponent = (raw >> fraction_bits) & ((1 << exponent_bits)-1)
    fraction = raw & ((1 << fraction_bits)-1)
    if exponent == (1 << exponent_bits)-1 and (format not in FINITE_ONE_NAN or fraction == (1 << fraction_bits)-1):
        return None
    magnitude = fraction if exponent == 0 else ((1 << fraction_bits)+fraction) << (exponent-1)
    return -magnitude if raw >> (width-1) else magnitude


def is_nan(raw, format):
    fraction_bits, exponent_bits = FLOATING_LAYOUT[format]
    top = ((raw >> fraction_bits) & ((1 << exponent_bits)-1)) == (1 << exponent_bits)-1
    fraction = raw & ((1 << fraction_bits)-1)
    if format in FINITE_ONE_NAN:
        return top and fraction == (1 << fraction_bits)-1
    return top and bool(fraction)


def result_admitted(reference, actual, budget, format="f16"):
    """Keep nonfinite classes strict; compare finite values in exact integers."""
    left, right = finite_units(reference, format), finite_units(actual, format)
    if budget is not None and (type(budget) is not int or budget < 0):
        raise ValueError("invalid numerical budget")
    if reference == actual or (is_nan(reference, format) and is_nan(actual, format)):
        return True
    return budget is not None and left is not None and right is not None and abs(left-right) <= budget


def ceil_div(numerator, denominator):
    return (numerator+denominator-1)//denominator


def accumulation_budget(steps, norm, accuracy=DEFAULT_ACCURACY):
    """Bound a finite trace with the profile's proved local rounding premise."""
    accuracy = Accuracy(accuracy)
    if type(steps) is not int or steps < 0 or type(norm) is not int or norm < 0:
        raise ValueError("invalid reduction count or norm")
    if accuracy is Accuracy.MMA_FP16:
        steps = 18 * ceil_div(steps, 16)
        denominator, noise = 1024, 1 << 34
    else:
        denominator, noise = ((1 << 11, 1 << 23) if accuracy is Accuracy.FP16 else (1 << 24, 0))
    error = 0
    for _ in range(steps):
        error += ceil_div(norm+error, denominator)+noise
    return error


def stored_budget(steps, norm, accuracy=DEFAULT_ACCURACY):
    accuracy = Accuracy(accuracy)
    accumulated = accumulation_budget(steps, norm, accuracy)
    if accuracy is Accuracy.MMA_FP16:
        return accumulated  # The approved envelope already includes its FP16 output.
    return accumulated+ceil_div(norm+accumulated, 1 << 11)+(1 << 23)


def output_budget(steps, norm, accuracy=DEFAULT_ACCURACY):
    """Bound candidate versus ordered FP32 source, both stored as FP16."""
    accuracy = Accuracy(accuracy)
    accumulation_budget(steps, norm, accuracy)  # Validate even for an empty fold.
    if steps == 0:
        return 0
    return ceil_div(stored_budget(steps, norm, Accuracy.FP32)+stored_budget(steps, norm, accuracy), PRODUCT_TO_HALF_UNITS)


def _fp32_fma_accumulation(steps, norm):
    """[accumulation_error_budget steps 2^24 2^148 norm], units of 2^-298."""
    error = 0
    for _ in range(steps):
        error += ceil_div(norm+error, 1 << 24)+(1 << 148)
    return error


def reassociated_fma_budget(count, norm):
    """Mirror [reassociated_fma_output_budget]: FP32 output units of 2^-149.

    [count] is the number of FMA terms of one output and [norm] the sum of
    |a*b| over its terms in units of 2^-298. The bound covers the serial chain
    and every interleaved-lane chain plus join tree over the same terms.
    """
    if type(count) is not int or count < 0 or type(norm) is not int or norm < 0:
        raise ValueError("invalid term count or norm")
    if count == 0:
        return 0
    return ceil_div(_fp32_fma_accumulation(count, norm)+_fp32_fma_accumulation(2*count-1, norm), 1 << 149)


def _fp32_fma_fp16_stored(steps, norm):
    """[reassociated_fma_fp16_stored_budget steps norm], units of 2^-298."""
    err = _fp32_fma_accumulation(steps, norm)
    return err+ceil_div(norm+err, 1 << 11)+(1 << 273)


def reassociated_fma_fp16_budget(count, norm):
    """Mirror [reassociated_fma_fp16_output_budget]: FP16 output units of 2^-24.

    [count] is the number of FMA terms of one output and [norm] the sum of
    |a*b| over its terms in units of 2^-298. The bound covers the serial FP32
    FMA chain and every interleaved-lane chain plus join tree over the same
    terms, followed by nearest-even FP32 -> FP16 truncation without overflow.
    """
    if type(count) is not int or count < 0 or type(norm) is not int or norm < 0:
        raise ValueError("invalid term count or norm")
    if count == 0:
        return 0
    return ceil_div(_fp32_fma_fp16_stored(count, norm)+_fp32_fma_fp16_stored(2*count-1, norm), 1 << 274)
