"""Independent integer-rational binary32 oracle for the Conv1d source trace.

It reuses the #82 rational FMA (exact Fractions, one nearest-even binary32 rounding per step,
IEEE 754 signed-zero, infinity and NaN rules) and generalizes only the window and channel sum.
It uses neither MLIR, Torch, host floating arithmetic nor the compiler's floating semantics.
"""
from __future__ import annotations

from bench.kernelbench.l1.conv.depthwise_conv2d.reference import (  # noqa: F401
    QNAN, fma, is_nan, multiply_then_add)
from bench.kernelbench.l1.conv.conv1d.workload import KERNEL


def conv1d(inputs, weights, rows, out_channels, in_channels, length, step=fma):
    """Output words for the first `rows` rows (row = batch * out_channels + out_channel), in source order."""
    out_length = length - KERNEL + 1
    terms = in_channels * KERNEL
    result = []
    for r in range(rows):
        batch, channel = divmod(r, out_channels)
        base, w_base = batch * in_channels * length, channel * terms
        for j in range(out_length):
            acc = 0
            for ic in range(in_channels):
                for k in range(KERNEL):
                    acc = step(weights[w_base + ic * KERNEL + k], inputs[base + ic * length + j + k], acc)
            result.append(acc)
    return result
