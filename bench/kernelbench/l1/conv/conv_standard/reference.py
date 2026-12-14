"""Independent integer-rational binary32 oracle for the standard-convolution source traces.

It reuses the #82 rational FMA (exact Fractions, one nearest-even binary32 rounding per step,
IEEE 754 signed-zero, infinity and NaN rules) and the #366 tf32-rna/v1 word rule. It computes
input coordinates directly from the PyTorch definition (o*stride + k*dilation - padding) and
skips taps outside the input, independently of the source's remui wrap. It uses neither MLIR,
Torch, host floating arithmetic nor the compiler's floating semantics.
"""
from __future__ import annotations

from bench.kernelbench.l1.conv.depthwise_conv2d.reference import (  # noqa: F401
    QNAN, fma, is_nan, multiply_then_add)
from bench.kernelbench.l1.conv.conv1d.tf32_workload import rna

ONE = 0x3F800000


def identity(word):
    return word


def add(a, b):
    """Binary32 a + b with one rounding: fma(a, 1, b) (the product a*1 is exact)."""
    return fma(a, ONE, b)


def conv(g, inputs, weights, bias=None, rows=None, rounded=True, step=fma):
    """Output words for the first `rows` rows (row = batch * oc + oc), in source order."""
    rows = g.rows if rows is None else rows
    round_ = rna if rounded else identity
    result = []
    for r in range(rows):
        batch, channel = divmod(r, g.oc)
        w_base = channel * g.terms
        for position in range(g.out_plane):
            acc = 0
            for ic in range(g.ic):
                for tap in range(g.taps):
                    address = g.input_coordinates(batch, ic, position, tap)
                    if address is None:
                        continue
                    acc = step(round_(weights[w_base + ic * g.taps + tap]), round_(inputs[address]), acc)
            result.append(add(acc, bias[channel]) if g.bias else acc)
    return result
