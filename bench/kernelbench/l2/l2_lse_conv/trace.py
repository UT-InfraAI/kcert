"""Independent torch FP32 traces of the #498 channel-logsumexp stages (kernelbench_l2_common.reductions.channel_lse
and the `sources._apply` operations), one rounding per strict operation in source order.

- `apply_trace(torch, ops, value, operands)`: the elementwise operations of `sources._apply` on FP32 tensors. Every
  operand is a tensor (a scalar divisor is a tensor: torch divides by a Python scalar through its reciprocal).
  The declared exponential is the bitwise device trace `kernelbench_l2_common.exp_approx.exp_approx`.
- `channel_lse_trace(torch, v)`: for `v` of shape [rows, channels, plane] (the prologue words), the ordered max
  over channels (L1 #365: a larger value or a NaN replaces it, from -inf), the ordered sum from +0 of the declared
  `exp(v - max)`, the declared `fp32-log-approx/v1` of the sum (`kernelbench_logsoftmax.workload.log_words`, NumPy
  with an exact FMA) and `log + max`. Returns (max, sum, lse), each [rows, plane].
"""
from __future__ import annotations


def _like(torch, value, like):
    return torch.full_like(like, float(value)) if not torch.is_tensor(value) else value


def exp_words(torch, x):
    from bench.kernelbench.l2.common.exp_approx import exp_approx
    return exp_approx(torch, x)


def log_words(torch, x):
    import numpy as np
    from bench.kernelbench.l1.norm.logsoftmax.workload import log_words as words
    raw = x.contiguous().view(torch.int32).cpu().numpy().view(np.uint32)
    out = words(raw.reshape(-1)).reshape(raw.shape).view(np.int32)
    return torch.from_numpy(out.copy()).to(x.device).view(torch.float32)


def sigmoid_trace(torch, x, zero, one, minus_one):
    negative = zero > x
    argument = torch.where(negative, x, x * minus_one)
    e = exp_words(torch, argument)
    return torch.where(negative, e, one) / (one + e)


def tanh_trace(torch, x, zero, one, two, minus_two, minus_one):
    negative = zero > x
    argument = torch.where(negative, x * two, x * minus_two)
    e = exp_words(torch, argument)
    q = (one - e) / (one + e)
    return torch.where(negative, q * minus_one, q)


def apply_trace(torch, ops, value, operands):
    """`sources._apply` on tensors; `operands` maps names to FP32 tensors broadcastable to `value`."""
    operands = dict(operands)
    for kind, operand in ops:
        if kind == 'addf':
            value = value + operands[operand]
        elif kind == 'subf':
            value = value - operands[operand]
        elif kind == 'mulf':
            value = value * operands[operand]
        elif kind == 'divf':
            value = value / operands[operand]
        elif kind == 'clamp':
            low, high = (operands[o] for o in operand)
            raised = torch.where(low > value, low, value)
            value = torch.where(raised > high, high, raised)
        elif kind == 'sigmoid':
            value = sigmoid_trace(torch, value, *(operands[o] for o in operand))
        elif kind == 'tanh':
            value = tanh_trace(torch, value, *(operands[o] for o in operand))
        elif kind == 'save':
            operands[operand] = value
        elif kind == 'relu':
            zero = operands[operand]
            value = torch.where(zero > value, zero, value)
        elif kind == 'hardswish':
            zero, three, six = (operands[o] for o in operand)
            s = value + three
            s = torch.where(zero > s, zero, s)
            s = torch.where(s > six, six, s)
            value = (value * s) / six
        else:
            raise ValueError(kind)
        value = value.to(torch.float32)
    return value


def channel_lse_trace(torch, v):
    """(max, sum, lse) of the channel_lse source over axis 1 of `v` [rows, channels, plane]."""
    rows, channels, plane = v.shape
    m = torch.full((rows, plane), float('-inf'), device=v.device, dtype=torch.float32)
    for c in range(channels):
        x = v[:, c, :]
        m = torch.where(torch.isnan(x), x, torch.where(x > m, x, m))
    s = torch.zeros((rows, plane), device=v.device, dtype=torch.float32)
    for c in range(channels):
        s = s + exp_words(torch, v[:, c, :] - m)
    return m, s, log_words(torch, s) + m
