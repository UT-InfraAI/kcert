"""Independent integer-rational binary32 oracle for the transposed-convolution source traces.

It reuses the #82 rational FMA and the #366 tf32-rna/v1 word rule (through the #423 oracle). Terms
are enumerated in source order (ic within the group outer, flipped taps k' row-major inside), but the
input coordinate and the weight address come directly from the PyTorch definition of the transposed
convolution: original tap k = K-1-k', and output o receives x[i] w[k] exactly when i*s - p + k*d = o
with 0 <= i < L. It uses neither the source's remui wrap, MLIR, Torch, host floating arithmetic nor
the compiler's floating semantics.
"""
from __future__ import annotations

from bench.kernelbench.l1.conv.conv_standard.reference import (  # noqa: F401
    QNAN, fma, is_nan, rna, identity, add)
from bench.kernelbench.l1.conv.conv_standard.workload import unravel, ravel


def term(g, batch, channel, position, ic_local, flipped):
    """(input address, weight address) of a term, or None when no input position contributes."""
    o = unravel(position, g.out)
    kp = unravel(flipped, g.kernel)
    k = tuple(K - 1 - x for K, x in zip(g.kernel, kp))
    coordinate = []
    for oi, ki, s, p, d, L in zip(o, k, g.stride, g.padding, g.dilation, g.spatial):
        numerator = oi + p - ki * d
        if numerator < 0 or numerator % s:
            return None
        i = numerator // s
        if i >= L:
            return None
        coordinate.append(i)
    group, local = divmod(channel, g.oc // g.groups)
    ic = group * (g.ic // g.groups) + ic_local
    address = (batch * g.ic + ic) * g.plane + ravel(coordinate, g.spatial)
    weight = (ic * (g.oc // g.groups) + local) * g.taps + ravel(k, g.kernel)
    return address, weight


def conv_transpose(g, inputs, weights, rows=None, rounded=True, step=fma):
    """Output words for the first `rows` rows (row = batch * oc + oc), in source order."""
    rows = g.rows if rows is None else rows
    round_ = rna if rounded else identity
    result = []
    for r in range(rows):
        batch, channel = divmod(r, g.oc)
        for position in range(g.out_plane):
            acc = 0
            for ic_local in range(g.ic // g.groups):
                for flipped in range(g.taps):
                    found = term(g, batch, channel, position, ic_local, flipped)
                    if found is None:
                        continue
                    address, weight = found
                    acc = step(round_(weights[weight]), round_(inputs[address]), acc)
            result.append(acc)
    return result
