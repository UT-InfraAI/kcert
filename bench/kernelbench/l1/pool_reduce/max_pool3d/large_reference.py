"""Vectorized independent signed-coordinate oracles for complete native checks."""
from functools import lru_cache
import hashlib
from pathlib import Path

from bench.kernelbench.l1.pool_reduce.max_pool3d.reference import DEFAULTS, output_shape


def digest_file(path):
    h = hashlib.sha256()
    with Path(path).open('rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()


def samples(x, **parameters):
    """Yield matching output/input slices using direct signed coordinates."""
    p = dict(DEFAULTS, **parameters)
    out = output_shape(x.shape[1:], **p)
    for kd in range(p['window'][0]):
        for kh in range(p['window'][1]):
            for kw in range(p['window'][2]):
                dst, src = [], []
                for n, count, k, stride, pad, dilation in zip(x.shape[1:], out, (kd,kh,kw),
                        p['stride'], p['padding'], p['dilation']):
                    offset = k*dilation-pad
                    lo = max(0, (-offset+stride-1)//stride)
                    hi = min(count, (n-offset+stride-1)//stride)
                    dst.append(slice(lo, hi))
                    src.append(slice(lo*stride+offset, hi*stride+offset, stride))
                yield (slice(None), *dst), x[(slice(None), *src)]


def finite_oracle(x, **parameters):
    import numpy as np
    if x.ndim != 4 or x.dtype != np.float32 or not np.all(np.isfinite(x) & ~np.signbit(x)):
        raise ValueError('finite oracle requires nonnegative finite FP32 without negative zero')
    y = np.full((x.shape[0], *output_shape(x.shape[1:], **parameters)), -np.inf, dtype=np.float32)
    for dst, value in samples(x, **parameters):
        np.maximum(y[dst], value, out=y[dst])
    return y


def word_oracle(x, **parameters):
    """First equal numeric maximum, last NaN; preserve every selected bit."""
    import numpy as np
    if x.ndim != 4 or x.dtype != np.uint32:
        raise ValueError('raw uint32 volumes required')
    y = np.full((x.shape[0], *output_shape(x.shape[1:], **parameters)), 0xFF800000, dtype=np.uint32)
    def nan(w):
        return (w & 0x7FFFFFFF) > 0x7F800000
    def key(w):
        z = np.where((w & 0x7FFFFFFF) == 0, np.uint32(0), w)
        return np.where(z & 0x80000000, ~z, z ^ 0x80000000)
    for dst, value in samples(x, **parameters):
        acc = y[dst]
        np.copyto(acc, value, where=nan(value) | (~nan(acc) & (key(value) > key(acc))))
    return y


@lru_cache(maxsize=1)
def exceptional_volume():
    import numpy as np
    # Coordinate bands exercise ties, holes, NaN payloads and all six boundaries.
    patterns = np.asarray([
        [0xBF800000,0xC0000000,0xC0400000,0xC0800000],
        [0xFF800000]*4,
        [0x80000000,0,0x80000000,0],
        [0,0x80000000,0,0x80000000],
        [0x7F800123,0xFFC00456,0x7FC00789,0xFF800ABC],
        [0xFF800000,0x7F800000,0xFF800000,0x7F800000],
        [1,0x80000001,0x007FFFFF,0x807FFFFF],
        [0x80000000,0x7FA00123,0xFFC00456,0x7F800000]],dtype=np.uint32)
    z, y, x = np.ogrid[:128, :128, :128]
    words = patterns[z//16,(z+3*y+x)%4]
    expected = word_oracle(words[None])
    return words.astype('<u4', copy=False).tobytes(), expected.astype('<u4', copy=False).tobytes()
