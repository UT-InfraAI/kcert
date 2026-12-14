"""Independent integer-rational oracle for the padded depthwise source trace (stage 1).

It reuses the #82 package's exact binary32 FMA (Fraction arithmetic, one nearest-even rounding,
IEEE signed-zero, infinity and NaN rules). A tap whose input position lies outside the plane is
skipped, as in PyTorch's conv_depthwise2d_forward_kernel; it is not an FMA with zero.
The pointwise stage uses the exact chain of runtime/numerics/mma_tf32_contract.py.
"""
from __future__ import annotations

from bench.kernelbench.l1.conv.depthwise_conv2d.reference import (  # noqa: F401
    QNAN, fma, is_nan, multiply_then_add)

KERNEL, PADDING = 3, 1


def depthwise_padded(inputs, weights, planes, channels, height, width, step=fma):
    """Output words for the first `planes` planes, in source order (output plane = input plane)."""
    result = []
    for p in range(planes):
        base, w_base = p * height * width, (p % channels) * KERNEL * KERNEL
        for oh in range(height):
            for ow in range(width):
                acc = 0
                for tap in range(KERNEL * KERNEL):
                    kh, kw = divmod(tap, KERNEL)
                    r, s = oh + kh - PADDING, ow + kw - PADDING
                    if 0 <= r < height and 0 <= s < width:
                        acc = step(weights[w_base + tap], inputs[base + r * width + s], acc)
                result.append(acc)
    return result
