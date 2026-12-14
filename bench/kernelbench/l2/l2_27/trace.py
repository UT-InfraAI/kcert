"""Independent FP32 stage trace for the shifted GroupNorm channel means."""
from bench.kernelbench.l2.common.norms import nearest
from bench.kernelbench.l2.l2_27 import workload as W


def fold_axis(torch, words, axis):
    values = words.movedim(axis, 0)
    total = torch.zeros_like(values[0])
    for value in values.unbind(0):
        total = total + value
    return total


def divide(torch, words, value):
    # A device tensor divisor exercises division, including on CUDA where
    # Torch's CPU-scalar fast path would multiply by a rounded reciprocal.
    return words / torch.full((), value, dtype=words.dtype, device=words.device)


def sqrt_word(torch, words):
    if words.device.type == 'cpu':
        # CPU Torch sqrt has an adjacent-word counterexample in the compact
        # fixture. NumPy gives the same RNE word as CUDA sqrt.rn.f32.
        import numpy as np
        return torch.from_numpy(np.sqrt(words.numpy(), dtype=np.float32))
    return words.sqrt()


def hard_swish(torch, biased):
    shifted = biased + 3.0
    zero = torch.zeros((), dtype=biased.dtype, device=biased.device)
    six = torch.full((), 6.0, dtype=biased.dtype, device=biased.device)
    low = torch.where(zero > shifted, zero, shifted)
    gate = torch.where(low > six, six, low)
    product = biased * gate
    return product * nearest(1 / 6), gate, product


def tail(torch, spec, y, parameters, *, details=False):
    g = spec.geometry
    depth, height, width = g.out
    y = y.reshape((-1, g.oc, depth, height, width))
    batch = y.shape[0]
    biased = y + parameters['conv_bias'].reshape(1, g.oc, 1, 1, 1)
    activated, gate, product = hard_swish(torch, biased)
    z = activated.reshape(-1, spec.cpg, depth, height, width)
    first = z[:, 0, 0, 0, 0]
    shift = divide(torch, torch.zeros_like(first) + first, 1.0)
    deviation = z - shift.reshape(-1, 1, 1, 1, 1)
    squares = deviation * deviation
    s1, s2 = fold_axis(torch, deviation, 3), fold_axis(torch, squares, 3)
    c1, c2 = fold_axis(torch, s1, 2), fold_axis(torch, s2, 2)
    t1 = fold_axis(torch, c1.reshape(-1, spec.cpg * width), 1)
    t2 = fold_axis(torch, c2.reshape(-1, spec.cpg * width), 1)
    m1 = divide(torch, t1, spec.elements)
    second = divide(torch, t2, spec.elements)
    square = m1 * m1
    raw = second - square
    var = torch.where(raw <= 0.0, torch.zeros_like(raw), raw)
    shifted = var + nearest(W.EPS)
    mean, denom = shift + m1, sqrt_word(torch, shifted)
    tc = fold_axis(torch, c1, 2)
    mc = divide(torch, tc, g.out_plane)
    average = mc + shift[:, None]
    centered = average - mean[:, None]
    normalized = centered / denom[:, None]
    gamma = parameters['gamma'].repeat(batch).reshape(-1, spec.cpg)
    beta = parameters['beta'].repeat(batch).reshape(-1, spec.cpg)
    scaled = normalized * gamma
    output = scaled + beta
    written = dict(k=shift, s1=s1, s2=s2, c1=c1, c2=c2, mean=mean, denom=denom, out=output)
    intermediate = dict(biased=biased, z=z, gate=gate, product=product, deviation=deviation, squares=squares,
                        t1=t1, t2=t2, m1=m1, second=second, square=square, var=var, shifted=shifted,
                        tc=tc, mc=mc, average=average, centered=centered, normalized=normalized, scaled=scaled)
    return written, intermediate if details else None
