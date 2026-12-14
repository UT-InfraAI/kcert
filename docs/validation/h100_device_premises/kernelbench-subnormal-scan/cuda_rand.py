"""CPU reproduction of PyTorch's CUDA torch.rand(float32) (Philox4x32-10, curand_uniform4) on an A100.

PyTorch 2.11 `distribution_nullary_kernel` (aten/src/ATen/native/cuda/DistributionTemplates.h):
block 256, grid = min(ceil(numel/256), SMs * (maxThreadsPerSM/256)), unroll 4; thread idx draws
curand_uniform4 from curand_init(seed, subsequence=idx, offset=philox_offset) and writes element
`li = linear_index + stride*ii` (stride = 256*grid) from lane ii, with linear_index += 4*stride.
The A100 80GB PCIe has 108 SMs and 2048 threads per SM, so the grid is at most 864 blocks.
uniform: rand = float(x) * 2^-32 + 2^-33 (in (0,1]); value == 1 -> 0.
"""
import numpy as np

M0, M1 = np.uint64(0xD2511F53), np.uint64(0xCD9E8D57)
W0, W1 = np.uint32(0x9E3779B9), np.uint32(0xBB67AE85)
MASK = np.uint64(0xFFFFFFFF)
A100_MAX_BLOCKS = 108 * (2048 // 256)


def philox(c0, c1, c2, c3, k0, k1):
    """Vectorised Philox4x32-10; counters are uint32 arrays, keys uint32 scalars."""
    k0 = np.uint32(k0); k1 = np.uint32(k1)
    for r in range(10):
        p0 = M0 * c0.astype(np.uint64)
        p1 = M1 * c2.astype(np.uint64)
        hi0, lo0 = (p0 >> np.uint64(32)).astype(np.uint32), (p0 & MASK).astype(np.uint32)
        hi1, lo1 = (p1 >> np.uint64(32)).astype(np.uint32), (p1 & MASK).astype(np.uint32)
        c0, c1, c2, c3 = hi1 ^ c1 ^ k0, lo1, hi0 ^ c3 ^ k1, lo0
        if r < 9:
            k0 = np.uint32((int(k0) + int(W0)) & 0xFFFFFFFF); k1 = np.uint32((int(k1) + int(W1)) & 0xFFFFFFFF)
    return c0, c1, c2, c3


def to_uniform(x):
    f = x.astype(np.float32) * np.float32(2.0 ** -32) + np.float32(2.0 ** -33)
    f[f == np.float32(1.0)] = np.float32(0.0)
    return f


def cuda_rand(numel, seed, max_blocks=A100_MAX_BLOCKS, offset=0):
    """Flat float32 array equal to torch.rand(numel, generator=Generator('cuda').manual_seed(seed))."""
    assert offset == 0
    grid = min((numel + 255) // 256, max_blocks)
    stride = 256 * grid
    out = np.empty(numel, dtype=np.float32)
    k0, k1 = seed & 0xFFFFFFFF, (seed >> 32) & 0xFFFFFFFF
    idx = np.arange(stride, dtype=np.uint64)
    sub_lo = (idx & MASK).astype(np.uint32)
    sub_hi = (idx >> np.uint64(32)).astype(np.uint32)
    loops = (numel - 1) // (stride * 4) + 1
    for it in range(loops):
        # counter = (it, 0, subseq_lo, subseq_hi): the it-th curand4 call of each thread
        c0 = np.full(stride, it, dtype=np.uint32)
        c1 = np.zeros(stride, dtype=np.uint32)
        lanes = philox(c0, c1, sub_lo.copy(), sub_hi.copy(), k0, k1)
        base = it * 4 * stride
        for ii in range(4):
            lo = base + ii * stride
            if lo >= numel:
                break
            hi = min(lo + stride, numel)
            out[lo:hi] = to_uniform(lanes[ii][:hi - lo])
    return out
