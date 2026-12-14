"""The proved end-to-end bounds of ChainPolicy.v, evaluated in FP64 on the device from the computed words (#486).

Notation as in spec/numerics/PolicyNormalization.v and PolicyMoments.v; `u = 2^-24`, `tiny = 2^-150`.
FP64 evaluation slack: every exact real sum or product of two FP32 words is computed in FP64 and multiplied by
(1 + 2^-50); the FP64 convolution of the caller words is within `FP64_CONV * M` of the exact convolution.
"""
from __future__ import annotations
import math

U = 2.0 ** -24
TINY = 2.0 ** -150
SLACK = 1 + 2.0 ** -50
FP64_CONV = 1e-12
CONV_FLOOR = 2.0 ** -60


def gamma(n):
    """((1+u)^n - 1), rounded up."""
    return math.expm1(n * math.log1p(U)) * (1 + 2.0 ** -40)


def tf32_factor(terms):
    """tg_exact_factor(terms) of analyses/numerics/Tf32ConvExact.v, rounded up."""
    g24 = math.expm1(terms * math.log1p(2.0 ** -24))
    g23 = math.expm1(10 * ((terms + 7) // 8) * math.log1p(2.0 ** -23))
    delta = 2.0 ** -11
    return ((2 * g24 + g23) * (1 + delta) ** 2 + 2 * delta + delta * delta) * (1 + 2.0 ** -40)


def mean_error(n, A1, Sa1, t1, k, m1):
    """policy_mean_error n A1 Sa1 t1 k m1 (all FP64 tensors or floats)."""
    return (A1 + U * Sa1) / n + U * (t1 / n).abs() + TINY + U * (k + m1).abs() * SLACK


def scale_error(n, A1, A2, Sa1, Sa2, t1, t2, m1, sec, sq, var, eps, sh, S):
    """policy_scale_error n A1 A2 Sa1 Sa2 t1 t2 m1 sec sq var eps sh S."""
    em1 = (A1 + U * Sa1) / n + U * (t1 / n).abs() + TINY
    second = (A2 + U * (3 + 3 * U + U * U) * Sa2 + n * TINY) / n + U * (t2 / n).abs() + TINY
    square = U * (m1 * m1) * SLACK + TINY + em1 * (2 * m1.abs() + em1)
    evar = second + square + U * (sec - sq).abs() * SLACK
    return U * sh.sqrt() + TINY + (evar + U * (var + eps) * SLACK) / S


def normalize_error(x, mean, denom, s, dmu, ds, S):
    """policy_normalize_error x mean denom s Dmu DS S."""
    return U * (s / denom).abs() + TINY + U * (x - mean).abs() * SLACK / denom + (dmu + ((x - mean) / denom).abs() * ds) / S


def norm_carry(E, z, mean_axes, scale_axes, eps):
    """policy_norm_carry with gamma = 1: `E` the input envelope and `z` the computed input (FP64), the mean and
    scale groups the `mean_axes` / `scale_axes` reductions. Returns (carry, computed statistics)."""
    mu = z.mean(dim=mean_axes, keepdim=True)
    zs = z.mean(dim=scale_axes, keepdim=True)
    var = ((z - zs) ** 2).mean(dim=scale_axes, keepdim=True)
    S = (var + eps).sqrt()
    mean_e = E.mean(dim=mean_axes, keepdim=True)
    rms_e = (E * E).mean(dim=scale_axes, keepdim=True).sqrt()
    zn = (z - mu) / S
    gain = (S - rms_e).clamp(min=math.sqrt(eps))
    return (E + mean_e + zn.abs() * rms_e) / gain, {'S': S, 'mu': mu}
