"""Independent integer Philox and ordered FP32 row-softmax references."""
import numpy as np

from bench.kernelbench.l2.l2_dropout.philox import A100, geometry
from bench.kernelbench.l2.gemm.oracle import exp

MASK32 = (1 << 32) - 1


def kept_words(words, seed, offset, limits=A100):
    threads, _ = geometry(words, limits)
    if not 0 <= seed < 1 << 64 or not 0 <= offset < 1 << 64 or offset % 4:
        raise ValueError('Philox needs a uint64 seed and a four-aligned uint64 offset')
    quartets = np.arange(words // 4, dtype=np.uint64)
    counter = offset // 4 + quartets // threads
    subsequence = quartets % threads
    x, y, z, w = counter & MASK32, counter >> 32, subsequence & MASK32, subsequence >> 32
    key0, key1 = seed & MASK32, seed >> 32
    for _ in range(10):
        p0, p1 = 0xD2511F53 * x, 0xCD9E8D57 * z
        x, y, z, w = (p1 >> 32) ^ y ^ key0, p1 & MASK32, (p0 >> 32) ^ w ^ key1, p0 & MASK32
        key0, key1 = (key0 + 0x9E3779B9) & MASK32, (key1 + 0xBB67AE85) & MASK32
    raw = np.stack((x, y, z, w), axis=1).astype(np.uint32)
    uniform = raw.astype(np.float32) * np.float32(2**-32) + np.float32(2**-33)
    return (uniform < np.float32(0.8)).reshape(-1)


def join(partials):
    result = np.zeros_like(partials[0])
    for values in partials:
        result = result + values
    return result


def tail(gemm, bias, keep):
    """Match the packet order of the registered row reduction sources."""
    rows, columns = gemm.shape
    packets = min(256, max(1, columns // 4))
    rounds = columns // packets
    values = (gemm + bias) * keep.reshape(gemm.shape).astype(np.float32) * np.float32(1.25)
    maximum_partial = np.full((rows, packets), -np.inf, dtype=np.float32)
    grouped = values.reshape(rows, rounds, packets)
    for i in range(rounds):
        x = grouped[:, i]
        maximum_partial = np.where(x <= maximum_partial, maximum_partial, x)
    maximum = np.full(rows, -np.inf, dtype=np.float32)
    for i in range(packets):
        x = maximum_partial[:, i]
        maximum = np.where(x <= maximum, maximum, x)
    terms = exp(values - maximum[:, None])
    sum_partial = np.zeros((rows, packets), dtype=np.float32)
    grouped = terms.reshape(rows, rounds, packets)
    for i in range(rounds):
        sum_partial += grouped[:, i]
    total = np.zeros(rows, dtype=np.float32)
    for i in range(packets):
        total += sum_partial[:, i]
    return dict(dropped=values, rowmax_p=maximum_partial, rowmax=maximum,
                rowsum_p=sum_partial, rowsum=total, out=terms / total[:, None])
