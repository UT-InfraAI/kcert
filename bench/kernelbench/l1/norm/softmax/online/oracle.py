"""Build and call the independent C trace; cross-check it against the NumPy trace.

``trace`` returns pm, ps, q, maximum, t, inverse and y as float32 arrays.
"""
from __future__ import annotations

import ctypes
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[6]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from bench.kernelbench.l1.norm.softmax.online import workload

SOURCE = Path(__file__).with_name('oracle.c')
FLAGS = ['-O2', '-fopenmp', '-ffp-contract=off', '-fno-fast-math', '-shared', '-fPIC']


def build(directory=None):
    directory = Path(directory or tempfile.gettempdir()) / 'kdv-softmax-online-oracle'
    directory.mkdir(parents=True, exist_ok=True)
    digest = hashlib.sha256(SOURCE.read_bytes() + ' '.join(FLAGS).encode()).hexdigest()[:16]
    library = directory / f'oracle-{digest}.so'
    if not library.exists():
        subprocess.run(['cc', *FLAGS, '-o', str(library), str(SOURCE), '-lm'], check=True)
    handle = ctypes.CDLL(str(library))
    handle.softmax_trace.restype = ctypes.c_int
    handle.softmax_trace.argtypes = [ctypes.c_void_p] + [ctypes.c_long] * 5 + [ctypes.c_void_p] * 7
    return handle, digest


def trace(x, shape, active=None, handle=None):
    import numpy as np
    rows, width, steps, lanes, rows2 = shape
    _, packets, width2 = workload.dimensions(*shape)
    active = rows if active is None else active
    x = np.ascontiguousarray(np.asarray(x).reshape(-1).view(np.float32))
    handle = handle or build()[0]
    out = [np.empty(active * n, dtype=np.float32) for n in (packets, packets, width2, 1, width2, 1, width)]
    status = handle.softmax_trace(x.ctypes.data, width, steps, lanes, rows2, active,
                                  *[o.ctypes.data for o in out])
    if status:
        raise ValueError('incomplete tree')
    return out


def same(a, b, exact):
    """Bitwise, or NaN class for arithmetic buffers."""
    import numpy as np
    a, b = np.asarray(a, dtype=np.float32).reshape(-1), np.asarray(b, dtype=np.float32).reshape(-1)
    if exact:
        return a.view(np.uint32).tobytes() == b.view(np.uint32).tobytes()
    na, nb = np.isnan(a), np.isnan(b)
    return bool(np.array_equal(na, nb) and np.array_equal(a.view(np.uint32)[~na], b.view(np.uint32)[~nb]))


EXACT = (True, False, True, True, False, False, False)


def crosscheck(shapes=('3x64x4x4x2', '3x256x2x16x2', '2x512x4x16x2', '2x6144x16x16x24')):
    """The C trace equals the NumPy trace on every family of the small-caller checks."""
    from bench.kernelbench.l1.norm.softmax.online.run import families
    handle, digest = build()
    records = []
    for text in shapes:
        shape = tuple(map(int, text.split('x')))
        for name, values in families(*shape[:2]).items():
            words = values.view('<u4')
            expected = workload.oracle(words, shape)
            observed = trace(values, shape, handle=handle)
            ok = all(same(o, e, x) for o, e, x in zip(observed, expected, EXACT))
            records.append({'shape': text, 'family': name, 'equal': ok})
            if not ok:
                raise AssertionError(f'C and NumPy traces differ: {text} {name}')
    return {'library_digest': digest, 'cases': len(records), 'all_equal': True}


if __name__ == '__main__':
    print(crosscheck())
