"""Word oracles for the volumetric phase-order certificates (#989).

Input is the logical tensor assembled from the producer's published words.
Slicing the logical words by parity makes this trace independent of the
printer's physical address arithmetic. Leading dimensions can be batched
or chunked. The last partial dimension is the flat slot p * lanes + j.
"""
from itertools import product
from math import prod

from bench.kernelbench.l2.l2_27.trace import divide, fold_axis
from bench.kernelbench.l2.common.exp_approx import exp_approx


def halving_tree_total(torch, slots):
    """Reduce the final slot dimension in FP32, pairing i with i + half."""
    if slots.dtype != torch.float32 or slots.ndim < 1:
        raise ValueError("tree leaves must be FP32 slots")
    width = slots.shape[-1]
    if width == 0 or width & (width - 1):
        raise ValueError("tree slot count must be a positive power of two")
    while width > 1:
        width //= 2
        slots = slots[..., :width] + slots[..., width:]
    return slots[..., 0]


def _phase_sum(torch, words, axes, lanes, *, tree=False):
    shape = words.shape[-axes:]
    if words.dtype != torch.float32 or len(shape) != axes or any(n <= 0 or n % 2 for n in shape):
        raise ValueError("phase folds require FP32 words and positive even spatial extents")
    live = prod(n // 2 for n in shape)
    if lanes <= 0 or live % lanes:
        raise ValueError("lanes per phase must divide the live word count")

    partials = []
    for parity in product(range(2), repeat=axes):
        slices = tuple(slice(a, None, 2) for a in parity)
        plane = words[(Ellipsis,) + slices]
        packets = plane.reshape(*words.shape[:-axes], live // lanes, lanes)
        partials.append(fold_axis(torch, packets, -2))
    slots = torch.cat(partials, dim=-1)
    return slots, halving_tree_total(torch, slots) if tree else fold_axis(torch, slots, -1)


def softmax_trace(torch, y, bias, scale, lanes):
    """#38, for y shaped [batch, channel, depth, height, width]."""
    z = y + bias.reshape(1, -1, 1, 1, 1)
    z = torch.where(z <= 0, torch.zeros_like(z), z)
    z = torch.where(z >= 1, torch.ones_like(z), z)
    numerator = exp_approx(torch, z - 1)
    partials, total = _phase_sum(torch, numerator, 3, lanes)
    softmax = numerator / total[..., None, None, None]
    out = softmax.flatten(2) * scale.reshape(1, -1, 1)
    return dict(rowsum_p=partials, rowsum=total, out=out, _z=z.flatten(2), _softmax=softmax.flatten(2))


def layernorm_moments(torch, biased, lanes, *, tree=False):
    """#34 width rows have two phases and G = 2 * lanes leaves in tree mode."""
    sums, t1 = _phase_sum(torch, biased, 1, lanes, tree=tree)
    mean = divide(torch, t1, biased.shape[-1])
    centered = biased - mean.unsqueeze(-1)
    squares, t2 = _phase_sum(torch, centered * centered, 1, lanes, tree=tree)
    return dict(sums=sums, t1=t1, mean=mean, squares=squares, t2=t2)
