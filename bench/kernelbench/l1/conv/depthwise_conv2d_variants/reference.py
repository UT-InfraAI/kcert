"""Independent integer-rational oracle for KH x KW depthwise source traces.

It reuses the #82 package's exact binary32 FMA (Fraction arithmetic, one nearest-even rounding,
IEEE signed-zero, infinity and NaN rules) and generalizes only the window.
"""
from __future__ import annotations

from bench.kernelbench.l1.conv.depthwise_conv2d.reference import (  # noqa: F401
    QNAN, fma, is_nan, multiply_then_add)


def depthwise(inputs, weights, planes, channels, height, width, kh, kw, step=fma):
    """Output words for the first `planes` planes, in source order."""
    out_h, out_w = height - kh + 1, width - kw + 1
    taps = kh * kw
    result = []
    for p in range(planes):
        base, w_base = p * height * width, (p % channels) * taps
        for oh in range(out_h):
            for ow in range(out_w):
                acc = 0
                for tap in range(taps):
                    r, s = divmod(tap, kw)
                    acc = step(weights[w_base + tap], inputs[base + (oh + r) * width + ow + s], acc)
                result.append(acc)
    return result
