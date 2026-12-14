"""Exhaustive check over FP32 word ranges: every word of a range, rounded with tf32-rna/v1, and its split lo part
rna(a - rna(a)), is never subnormal. Ranges (positive and negative):
  [2^-33, 1)   : every possible nonzero output of PyTorch CUDA torch.rand(float32) (curand_uniform: x*2^-32 + 2^-33)
  [2^-103, 2^-33): extends the claim to any word of magnitude >= 2^-103
"""
import sys
from pathlib import Path
import numpy as np
sys.path.insert(0, str(Path(__file__).resolve().parent))
from scan import rna_bits, subnormal  # noqa: E402


def check(lo_word, hi_word):
    bad_r = bad_l = n = 0
    for start in range(lo_word, hi_word, 1 << 24):
        u = np.arange(start, min(start + (1 << 24), hi_word), dtype=np.uint32)
        for sign in (np.uint32(0), np.uint32(0x80000000)):
            w = u | sign
            a = w.view(np.float32)
            r = rna_bits(w)
            lo = rna_bits((a - r.view(np.float32)).astype(np.float32).view(np.uint32))
            bad_r += int(np.count_nonzero(subnormal(r)))
            bad_l += int(np.count_nonzero(subnormal(lo)))
            n += w.size
    return n, bad_r, bad_l


w = lambda x: int(np.array(x, dtype=np.float32).view(np.uint32))
for name, a, b in (('[2^-33,1)', w(2.0 ** -33), w(1.0)), ('[2^-103,2^-33)', w(2.0 ** -103), w(2.0 ** -33)),
                   ('[2^-126,2^-103) (control)', w(2.0 ** -126), w(2.0 ** -103))):
    n, br, bl = check(a, b)
    print(f'{name}: {n} words (both signs); rna subnormal {br}; split lo subnormal {bl}', flush=True)
