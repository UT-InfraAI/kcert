"""Device traces of the declared `fp32-exp-approx/v1` exponential (#343) for Level 2 oracles (#481).

Bitwise the graph of `fp32_exp_approx` (spec/ir/FloatingApproxSoftware.v), as in
`test/compiler/fp32_approx_fixtures.exp_trace`, with each FMA computed by the
Conv1d oracle's exact FP64 product, TwoSum, round-to-odd and single FP32 rounding.
"""
from __future__ import annotations

COEFFICIENTS = (0x3AB60B61, 0x3C088889, 0x3D2AAAAB, 0x3E2AAAAB, 0x3F000000, 0x3F800000, 0x3F800000)


def _word(torch, bits, like):
    return torch.tensor([bits], dtype=torch.int64).to(torch.int32).view(torch.float32).to(like.device).expand_as(like)


def _fma(torch, weight, value, accumulator):
    """Keep the low part of a binary64 sum when rounding the FMA to binary32."""
    product = weight.double() * value.double()
    addend = accumulator.double()
    total = product + addend
    virtual_product = total - addend
    virtual_addend = total - virtual_product
    residual = (product - virtual_product) + (addend - virtual_addend)
    even = (total.view(torch.int64) & 1) == 0
    round_to_odd = (residual != 0) & even & torch.isfinite(total)
    toward = torch.where(residual > 0, torch.full_like(total, float('inf')), torch.full_like(total, float('-inf')))
    return torch.where(round_to_odd, torch.nextafter(total, toward), total).float()


def exp_approx(torch, x):
    x = x.contiguous()
    raw = x.view(torch.int32).to(torch.int64) & 0xFFFFFFFF
    shifter = _fma(torch, x, _word(torch, 0x3FB8AA3B, x), _word(torch, 0x4B400000, x))
    integer = shifter + _word(torch, 0xCB400000, x)
    reduced = _fma(torch, integer, _word(torch, 0xBF317218, x), x)
    p = _word(torch, COEFFICIENTS[0], x)
    for c in COEFFICIENTS[1:]:
        p = _fma(torch, p, reduced, _word(torch, c, x))
    p_bits = p.contiguous().view(torch.int32).to(torch.int64) & 0xFFFFFFFF
    s_bits = shifter.contiguous().view(torch.int32).to(torch.int64) & 0xFFFFFFFF
    word = (p_bits + ((s_bits << 23) & 0xFFFFFFFF)) & 0xFFFFFFFF
    nan = (raw & 0x7FFFFFFF) > 0x7F800000
    word = torch.where(raw > 0xC2AE0000, torch.zeros_like(word), word)
    word = torch.where((raw >= 0x42B17218) & (raw < 0x80000000), torch.full_like(word, 0x7F800000), word)
    word = torch.where(nan, torch.full_like(word, 0x7FC00000), word)
    return torch.where(word >= 0x80000000, word - (1 << 32), word).to(torch.int32).view(torch.float32)
