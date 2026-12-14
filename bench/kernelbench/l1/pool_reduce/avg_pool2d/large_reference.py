"""Ordered NumPy arithmetic for full native checks; crosschecked with bit oracle."""
import hashlib
from pathlib import Path


def digest_file(path):
    h = hashlib.sha256()
    with Path(path).open('rb') as stream:
        for data in iter(lambda: stream.read(8 << 20), b''):
            h.update(data)
    return h.hexdigest()


def ordered_sums(x):
    import numpy as np
    if x.ndim != 3 or x.dtype != np.float32 or min(x.shape[1:]) < 11:
        raise ValueError('FP32 planes with complete 11x11 windows required')
    oh, ow = ((n-11)//11+1 for n in x.shape[1:])
    acc = np.zeros((x.shape[0], oh, ow), dtype=np.float32)
    with np.errstate(all='ignore'):
        for row in range(11):
            for column in range(11):
                np.add(acc, x[:, row:row+oh*11:11, column:column+ow*11:11], out=acc)
    return acc


def ordered_mean(x):
    import numpy as np
    with np.errstate(all='ignore'):
        return np.divide(ordered_sums(x), np.float32(121), dtype=np.float32)


def crosscheck():
    import numpy as np
    from bench.kernelbench.l1.pool_reduce.avg_pool2d.reference import pool_bits
    from bench.kernelbench.l1.pool_reduce.avg_pool2d.workload import SMALL, value_cases
    cases = list(value_cases(SMALL).values())
    rng = np.random.default_rng(15901)
    for _ in range(12):
        cases.append(rng.uniform(-100, 100, np.prod(SMALL)).astype(np.float32).view(np.uint32).tolist())
    for words in cases:
        x = np.asarray(words, dtype=np.uint32).view(np.float32).reshape(SMALL)
        for sum_only, actual in [(False, ordered_mean(x)), (True, ordered_sums(x))]:
            expected = np.asarray(pool_bits(words, SMALL, sum_only=sum_only), dtype=np.uint32)
            got = actual.view(np.uint32).reshape(-1)
            nan = lambda a: (a & 0x7fffffff) > 0x7f800000
            if np.any((got != expected) & ~(nan(got) & nan(expected))):
                raise AssertionError('vectorized arithmetic differs from independent integer oracle')
    return dict(cases=len(cases)*2, status='pass', scope='exact non-NaN words; arithmetic NaNs by class')
