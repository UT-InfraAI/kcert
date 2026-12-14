"""Device oracles shared by the #87 and #86 original-shape runs.

- DeviceInput: seeded per-batch torch.rand generation on the device, regenerable for bitwise
  input checks (no tensor is written to disk).
- tf32_chain: the declared TF32 source chain of the KW=1 Conv1d (per term tf32-rna/v1 of w and x,
  then a correctly rounded binary32 FMA chain from +0 in increasing ic) and its per-output FP64
  limit for tc_output_budget, evaluated in column chunks.
- depthwise_oracle: the strict padded depthwise source trace (in-plane taps only, (kh, kw) order).
- sampled_exact_checks: the exact integer contract of runtime/numerics/mma_tf32_contract.py on
  sampled outputs.
FMAs use the #359 device emulation (exact FP64 product, TwoSum, round-to-odd, one FP32 rounding).
"""
from __future__ import annotations
import random

from bench.kernelbench.l1.conv.conv1d.experiment import fma_f32_via_f64
from bench.kernelbench.l1.conv.conv1d.experiment_tf32 import rna_tensor
from bench.kernelbench.l1.conv.conv1d.tf32_workload import device_budget_factor
from runtime.numerics import mma_tf32_contract as contract

CHUNK = 1 << 18


class DeviceInput:
    def __init__(self, torch, batch_shape, batches, seed):
        self.torch, self.batch_shape, self.batches, self.seed = torch, tuple(batch_shape), batches, seed

    def batch(self, b, out=None):
        g = self.torch.Generator(device='cuda')
        g.manual_seed(self.seed + b)
        return self.torch.rand(*self.batch_shape, generator=g, device='cuda', dtype=self.torch.float32, out=out)

    def fill(self, data):
        for b in range(self.batches):
            self.batch(b, out=data[b])

    def check(self, data):
        scratch = self.torch.empty(*self.batch_shape, device='cuda', dtype=self.torch.float32)
        for b in range(self.batches):
            self.batch(b, out=scratch)
            if not self.torch.equal(scratch.view(self.torch.int32), data[b].view(self.torch.int32)):
                raise AssertionError(f'initialized input bytes changed in batch {b}')


def budget_factor(terms):
    """(m, noise) with the declared budget <= m*T + noise (FP64, rounded in the budget's favour only)."""
    return device_budget_factor(terms)


def tf32_chain(torch, x, w, factor, noise):
    """x [IC, L], w [OC, IC]: source chain [OC, L] (FP32) and per-output limit (FP64)."""
    ic_count, length = x.shape
    oc_count = w.shape[0]
    wr = rna_tensor(torch, w.contiguous())
    chain = torch.empty(oc_count, length, device='cuda', dtype=torch.float32)
    limit = torch.empty(oc_count, length, device='cuda', dtype=torch.float64)
    for start in range(0, length, CHUNK):
        stop = min(length, start + CHUNK)
        xr = rna_tensor(torch, x[:, start:stop].contiguous())
        acc = torch.zeros(oc_count, stop - start, device='cuda', dtype=torch.float32)
        norm = torch.zeros(oc_count, stop - start, device='cuda', dtype=torch.float64)
        for ic in range(ic_count):
            a, b = wr[:, ic:ic + 1], xr[ic:ic + 1]
            acc = fma_f32_via_f64(torch, a, b, acc)
            norm += (a.double() * b.double()).abs()
        chain[:, start:stop] = acc
        limit[:, start:stop] = norm * (factor * (1 + 2.0 ** -40)) + noise
    return chain, limit


def depthwise_oracle(torch, x, w):
    """x [B, C, H, W], w [C, 1, 3, 3]: strict padded depthwise trace, one batch at a time."""
    batches, channels, height, width = x.shape
    out = torch.empty_like(x)
    rows = torch.arange(height, device='cuda').view(height, 1)
    cols = torch.arange(width, device='cuda').view(1, width)
    for b in range(batches):
        padded = torch.nn.functional.pad(x[b], (1, 1, 1, 1))
        acc = torch.zeros(channels, height, width, device='cuda', dtype=torch.float32)
        for tap in range(9):
            kh, kw = divmod(tap, 3)
            inside = ((rows + kh - 1 >= 0) & (rows + kh - 1 < height) & (cols + kw - 1 >= 0) & (cols + kw - 1 < width))
            product = fma_f32_via_f64(torch, w[:, 0, kh, kw].view(channels, 1, 1), padded[:, kh:kh + height, kw:kw + width], acc)
            acc = torch.where(inside, product, acc)
        out[b] = acc
    return out


class _Words(dict):
    def __getitem__(self, key):
        if isinstance(key, slice):
            raise TypeError('sparse input words')
        return dict.__getitem__(self, key)


def sampled_exact_checks(torch, data, weight, candidate, batches, count, seed):
    """data [B, IC, L], weight [OC, IC], candidate [B, OC, L]: exact integer contract on sampled outputs."""
    _, ic_count, length = data.shape
    oc_count = weight.shape[0]
    rng = random.Random(seed)
    w = [v & 0xFFFFFFFF for v in weight.reshape(-1).view(torch.int32).cpu().tolist()]
    worst, positions = 0.0, []
    for _ in range(count):
        b, oc, j = rng.randrange(batches), rng.randrange(oc_count), rng.randrange(length)
        lo = (j // 64) * 64
        window = data[b, :, lo:min(length, lo + 68)].contiguous().view(torch.int32).cpu()
        x = _Words()
        for ic in range(ic_count):
            for p, v in enumerate(window[ic].tolist()):
                x[(b * ic_count + ic) * length + lo + p] = v & 0xFFFFFFFF
        word = int(candidate[b, oc, j].view(torch.int32).item()) & 0xFFFFFFFF
        worst = max(worst, contract.conv1d_check_output(x, w, (oc_count, ic_count, 1, length), b, oc, j, word))
        positions.append([b, oc, j])
    return {'outputs': count, 'worst_error_ratio': worst, 'first_positions': positions[:8]}
