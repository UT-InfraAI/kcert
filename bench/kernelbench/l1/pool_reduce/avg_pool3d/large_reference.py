"""Ordered NumPy binary32 arithmetic for complete native checks; crosschecked with the bit oracle."""
from bench.kernelbench.l1.pool_reduce.avg_pool3d.reference import DEFAULTS, output_shape


def samples(x, **parameters):
    """Yield (output slice, input slice) for each window lane in D/H/W order; padding is skipped."""
    p = dict(DEFAULTS, **parameters)
    out = output_shape(x.shape[1:], **p)
    for kd in range(p['window'][0]):
        for kh in range(p['window'][1]):
            for kw in range(p['window'][2]):
                dst, src = [], []
                for n, count, k, stride, pad in zip(x.shape[1:], out, (kd, kh, kw), p['stride'], p['padding']):
                    offset = k-pad
                    lo = max(0, (-offset+stride-1)//stride)
                    hi = min(count, (n-offset+stride-1)//stride)
                    dst.append(slice(lo, hi))
                    src.append(slice(lo*stride+offset, (hi-1)*stride+offset+1, stride))
                if any(d.start >= d.stop for d in dst):
                    continue
                yield (slice(None), *dst), x[(slice(None), *src)]


def ordered_sums(x, **parameters):
    import numpy as np
    if x.ndim != 4 or x.dtype != np.float32:
        raise ValueError('FP32 volumes required')
    acc = np.zeros((x.shape[0], *output_shape(x.shape[1:], **parameters)), dtype=np.float32)
    with np.errstate(all='ignore'):
        for dst, value in samples(x, **parameters):
            np.add(acc[dst], value, out=acc[dst])
    return acc


def ordered_mean(x, **parameters):
    import numpy as np
    p = dict(DEFAULTS, **parameters)
    count = np.float32(p['window'][0]*p['window'][1]*p['window'][2])
    with np.errstate(all='ignore'):
        return np.divide(ordered_sums(x, **parameters), count, dtype=np.float32)


def crosscheck(seed=26501):
    """Exact non-NaN words and NaN class against the integer-rational oracle."""
    import numpy as np
    from bench.kernelbench.l1.pool_reduce.avg_pool3d.reference import pool_bits
    from bench.kernelbench.l1.pool_reduce.avg_pool3d.workload import ALTERNATE, SMALL, value_cases
    rng = np.random.default_rng(seed)
    count = 0
    for shape in (SMALL, ALTERNATE):
        cases = list(value_cases(shape).values())
        size = int(np.prod(shape))
        for _ in range(8):
            cases.append(rng.uniform(-100, 100, size).astype(np.float32).view(np.uint32).tolist())
            cases.append(rng.random(size, dtype=np.float32).view(np.uint32).tolist())
        for words in cases:
            x = np.asarray(words, dtype=np.uint32).view(np.float32).reshape(shape)
            for sum_only, actual in [(False, ordered_mean(x)), (True, ordered_sums(x))]:
                expected = np.asarray(pool_bits(words, shape, sum_only=sum_only), dtype=np.uint32)
                got = actual.view(np.uint32).reshape(-1)
                nan = lambda a: (a & 0x7fffffff) > 0x7f800000
                if np.any((got != expected) & ~(nan(got) & nan(expected))):
                    raise AssertionError('vectorized arithmetic differs from the integer oracle')
                count += 1
    return dict(cases=count, status='pass', scope='exact non-NaN words; arithmetic NaNs by class')
