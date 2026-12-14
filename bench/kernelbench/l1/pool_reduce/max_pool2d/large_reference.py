"""Independent complete oracles and content checks for resident experiments."""
from functools import lru_cache
import hashlib
from pathlib import Path
import struct

from bench.kernelbench.l1.pool_reduce.max_pool2d.reference import output_shape, pool_bits
from bench.kernelbench.l1.pool_reduce.max_pool2d.run import cases


def digest_file(path):
    digest = hashlib.sha256()
    with Path(path).open('rb') as stream:
        for data in iter(lambda: stream.read(1 << 20), b''):
            digest.update(data)
    return digest.hexdigest()


def finite_oracle(x):
    """Direct signed-coordinate slices, independent of biased source addressing.

    This fast oracle is deliberately restricted to the finite nonnegative benchmark
    input. Exceptional validation uses the independent raw-bit ordered oracle.
    """
    import numpy as np
    if x.ndim != 3 or x.dtype != np.float32 or not np.all(np.isfinite(x) & ~np.signbit(x)):
        raise ValueError('finite slice oracle requires nonnegative finite FP32 planes without negative zero')
    height, width = x.shape[1:]
    rows, columns = output_shape(height, width)
    y = np.full((x.shape[0], rows, columns), -np.inf, dtype=np.float32)
    for dy in range(4):
        for dx in range(4):
            sy, sx = dy-1, dx-1
            yl, yu = max(0, -sy), min(rows, height-sy)
            xl, xu = max(0, -sx), min(columns, width-sx)
            np.maximum(y[:, yl:yu, xl:xu], x[:, yl+sy:yu+sy, xl+sx:xu+sx],
                       out=y[:, yl:yu, xl:xu])
    return y


@lru_cache(maxsize=1)
def exceptional_plane(height=512, width=512):
    """Tile a compact pattern of ordered exceptional regions across each plane."""
    if height % 32 or width != 512:
        raise ValueError('exceptional pattern requires whole 32-by-512 tiles')
    patterns = [bits for _, bits in cases(64)]
    tile = [patterns[(row//4) % len(patterns)][column % 64]
            for row in range(32) for column in range(width)]
    bits = tile * (height//32)
    expected = pool_bits(bits, 1, height, width)
    return (struct.pack('<'+str(len(tile))+'I', *tile),
            struct.pack('<'+str(len(expected))+'I', *expected))
