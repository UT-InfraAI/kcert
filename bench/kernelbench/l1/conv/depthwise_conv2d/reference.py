"""Independent integer-rational binary32 FMA oracle for the depthwise source trace.

It uses neither MLIR, Torch, host floating arithmetic nor the compiler's floating semantics:
every finite value is an exact Fraction and each FMA result is rounded once to nearest-even
binary32, with IEEE 754 signed-zero, infinity and NaN rules. NaN results use the canonical
quiet encoding; native comparisons compare NaN outputs by class only.
"""
from __future__ import annotations
from fractions import Fraction

from bench.kernelbench.l1.conv.depthwise_conv2d.workload import KERNEL

QNAN = 0x7FC00000
POS_INF, NEG_INF = 0x7F800000, 0xFF800000


def is_nan(bits):
    return (bits & 0x7F800000) == 0x7F800000 and bits & 0x7FFFFF


def is_inf(bits):
    return bits & 0x7FFFFFFF == 0x7F800000


def sign(bits):
    return bits >> 31


def value(bits):
    """Exact rational value of a finite binary32 word."""
    exponent, fraction = (bits >> 23) & 0xFF, bits & 0x7FFFFF
    magnitude = Fraction(fraction, 1 << 149) if exponent == 0 else Fraction((1 << 23) | fraction) * Fraction(2) ** (exponent - 150)
    return -magnitude if sign(bits) else magnitude


def round_binary32(q):
    """Nearest-even binary32 word for a nonzero exact rational."""
    negative = q < 0
    q = -q if negative else q
    e = q.numerator.bit_length() - q.denominator.bit_length()
    if Fraction(2) ** e > q:
        e -= 1
    quantum = max(e, -126) - 23
    scaled = q / Fraction(2) ** quantum
    m = scaled.numerator // scaled.denominator
    remainder = scaled - m
    if remainder > Fraction(1, 2) or (remainder == Fraction(1, 2) and m & 1):
        m += 1
    if m >= 1 << 24:
        m >>= 1
        quantum += 1
    if quantum == -149 and m < 1 << 23:
        bits = m  # subnormal or zero after rounding
    else:
        biased = quantum + 23 + 127
        bits = 0x7F800000 if biased >= 255 else (biased << 23) | (m - (1 << 23))
    return bits | (0x80000000 if negative else 0)


def fma(a, b, c):
    """Binary32 fused multiply-add a*b+c with one rounding, on raw words."""
    if is_nan(a) or is_nan(b) or is_nan(c):
        return QNAN
    product_sign = sign(a) ^ sign(b)
    a_zero, b_zero = not a & 0x7FFFFFFF, not b & 0x7FFFFFFF
    if (is_inf(a) and b_zero) or (is_inf(b) and a_zero):
        return QNAN
    if is_inf(a) or is_inf(b):
        if is_inf(c) and sign(c) != product_sign:
            return QNAN
        return NEG_INF if product_sign else POS_INF
    if is_inf(c):
        return c
    product, addend = value(a) * value(b), value(c)
    exact = product + addend
    if exact == 0:
        product_negative = product_sign if product == 0 else product < 0
        addend_negative = sign(c) if addend == 0 else addend < 0
        if product == 0 and addend == 0:
            return 0x80000000 if product_negative and addend_negative else 0
        return 0  # exact cancellation of nonzero values rounds to +0 under nearest-even
    return round_binary32(exact)


def multiply_then_add(a, b, c):
    """Two-rounding control used only to show that the oracle observes fusion."""
    if is_nan(a) or is_nan(b) or is_nan(c):
        return QNAN
    p = fma(a, b, 0x80000000 if sign(a) ^ sign(b) else 0)
    return fma(p, 0x3F800000, c)


def depthwise(inputs, weights, planes, channels, height, width, step=fma):
    """Output words for the first `planes` planes, in source order."""
    out_h, out_w = height - KERNEL + 1, width - KERNEL + 1
    result = []
    for p in range(planes):
        base, w_base = p * height * width, (p % channels) * KERNEL * KERNEL
        for oh in range(out_h):
            for ow in range(out_w):
                acc = 0
                for tap in range(KERNEL * KERNEL):
                    kh, kw = divmod(tap, KERNEL)
                    acc = step(weights[w_base + tap], inputs[base + (oh + kh) * width + ow + kw], acc)
                result.append(acc)
    return result
