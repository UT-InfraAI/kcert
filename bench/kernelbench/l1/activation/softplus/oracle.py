"""Build and cross-check the independent C trace used for complete outputs."""
from __future__ import annotations
import ctypes
import hashlib
from pathlib import Path
import random
import struct
import subprocess
import sys

from bench.kernelbench.l1.activation.softplus.workload import EDGE_WORDS, reference_word

SOURCE = Path(__file__).resolve().with_name('oracle.c')
ROOT = Path(__file__).resolve().parents[5]
FLAGS = ('-O2', '-std=c11', '-fno-fast-math', '-ffp-contract=off', '-fopenmp', '-shared', '-fPIC')


def fixture_trace():
    """The shared #358/#343 fixture traces, a third implementation of both graphs."""
    from bench.common.fp32_fixtures.fp32_approx_fixtures import exp_trace
    from bench.common.fp32_fixtures.fp32_log_fixtures import log1p_trace, as_float, is_nan

    def trace(raw):
        if not is_nan(raw) and float(as_float(raw)) > 20.0:
            return raw
        word = log1p_trace(exp_trace(raw))
        return 0x7FC00000 if is_nan(word) else word
    return trace


class Oracle:
    def __init__(self, directory):
        directory = Path(directory)
        directory.mkdir(parents=True, exist_ok=True)
        self.library = directory / 'softplus_oracle.so'
        subprocess.run(['gcc', *FLAGS, '-o', str(self.library), str(SOURCE), '-lm'], check=True)
        self.binding = {'source_sha256': hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
                        'library_sha256': hashlib.sha256(self.library.read_bytes()).hexdigest(),
                        'flags': list(FLAGS),
                        'compiler': subprocess.run(['gcc', '--version'], check=True, capture_output=True,
                                                   text=True).stdout.splitlines()[0]}
        self.lib = ctypes.CDLL(str(self.library))
        self.lib.softplus_word.argtypes = [ctypes.c_uint32]
        self.lib.softplus_word.restype = ctypes.c_uint32
        self.lib.softplus_reference.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_int64]
        self.lib.compare_words.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_int64,
                                           ctypes.POINTER(ctypes.c_int64)]
        self.lib.compare_words.restype = ctypes.c_int64

    def word(self, raw):
        return self.lib.softplus_word(raw)

    def cross_check(self, random_words=150000, seed=360):
        """The C trace must equal the package Python trace and the shared fixture traces."""
        rng = random.Random(seed)
        words = list(EDGE_WORDS) + [rng.getrandbits(32) for _ in range(random_words)]
        # The upstream input domain: torch.rand produces k * 2^-24, 0 <= k < 2^24.
        words += [struct.unpack('<I', struct.pack('<f', k / 16777216))[0]
                  for k in rng.sample(range(1 << 24), random_words)]
        # Negative, threshold-neighbouring and exponential-limit inputs.
        words += [struct.unpack('<I', struct.pack('<f', rng.uniform(-100.0, 100.0)))[0]
                  for _ in range(random_words // 2)]
        for centre in (0x41A00000, 0xC2AE0000, 0x42B17218, 0x00000000, 0x80000000, 0xBF800000):
            words += [(centre + d) & 0xFFFFFFFF for d in range(-256, 257)]
        shared = fixture_trace()
        for word in words:
            c = self.word(word)
            if c != reference_word(word):
                raise AssertionError(f'C and Python Softplus traces differ at {word:08x}')
            if c != shared(word):
                raise AssertionError(f'C and shared fixture Softplus traces differ at {word:08x}')
        self.binding['cross_checked_words'] = len(words)
        return self.binding

    def reference(self, input_array, output_array):
        """Fill output_array (uint32 numpy) from input_array (uint32 numpy)."""
        assert input_array.dtype.str == '<u4' and output_array.dtype.str == '<u4'
        assert input_array.size == output_array.size and input_array.flags.c_contiguous
        self.lib.softplus_reference(input_array.ctypes.data, output_array.ctypes.data, input_array.size)

    def mismatches(self, actual, expected):
        first = ctypes.c_int64()
        count = self.lib.compare_words(actual.ctypes.data, expected.ctypes.data, actual.size, ctypes.byref(first))
        return count, first.value


if __name__ == '__main__':
    import json
    print(json.dumps(Oracle(sys.argv[1] if len(sys.argv) > 1 else '/tmp/softplus-oracle').cross_check()))
