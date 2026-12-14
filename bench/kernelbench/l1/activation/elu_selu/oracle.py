"""Build and cross-check the independent C trace used for complete outputs."""
from __future__ import annotations
import ctypes
import hashlib
from pathlib import Path
import random
import struct
import subprocess

from bench.kernelbench.l1.activation.elu_selu.workload import CONSTANTS, EDGE_WORDS, check_problem, reference_word

SOURCE = Path(__file__).resolve().with_name('oracle.c')
FLAGS = ('-O2', '-std=c11', '-fno-fast-math', '-ffp-contract=off', '-fopenmp', '-shared', '-fPIC')


class Oracle:
    def __init__(self, problem, directory):
        check_problem(problem)
        self.problem = problem
        self.scale = CONSTANTS[problem]['scale']
        self.negcoef = CONSTANTS[problem]['negcoef']
        directory = Path(directory)
        directory.mkdir(parents=True, exist_ok=True)
        self.library = directory / 'elu_selu_oracle.so'
        subprocess.run(['gcc', *FLAGS, '-o', str(self.library), str(SOURCE), '-lm'], check=True)
        self.binding = {'problem': problem, 'source_sha256': hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
                        'library_sha256': hashlib.sha256(self.library.read_bytes()).hexdigest(),
                        'flags': list(FLAGS),
                        'compiler': subprocess.run(['gcc', '--version'], check=True, capture_output=True,
                                                   text=True).stdout.splitlines()[0]}
        self.lib = ctypes.CDLL(str(self.library))
        self.lib.elu_word.argtypes = [ctypes.c_uint32] * 3
        self.lib.elu_word.restype = ctypes.c_uint32
        self.lib.elu_reference.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_int64,
                                           ctypes.c_uint32, ctypes.c_uint32]
        self.lib.compare_words.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_int64,
                                           ctypes.POINTER(ctypes.c_int64)]
        self.lib.compare_words.restype = ctypes.c_int64

    def word(self, raw):
        return self.lib.elu_word(raw, self.scale, self.negcoef)

    def cross_check(self, random_words=200000, seed=334):
        """The C trace must equal the separate Python/numpy trace word for word."""
        rng = random.Random(seed)
        words = list(EDGE_WORDS) + [rng.getrandbits(32) for _ in range(random_words)]
        # The upstream input domain: torch.rand produces k * 2^-24, 0 <= k < 2^24.
        words += [struct.unpack('<I', struct.pack('<f', k / 16777216))[0]
                  for k in rng.sample(range(1 << 24), random_words)]
        # Negative and near-zero inputs exercise the exponential branch.
        words += [struct.unpack('<I', struct.pack('<f', -k / 16777216))[0]
                  for k in rng.sample(range(1 << 24), random_words // 4)]
        for word in words:
            if self.word(word) != reference_word(self.problem, word):
                raise AssertionError(f'C and Python {self.problem} traces differ at {word:08x}')
        self.binding['cross_checked_words'] = len(words)
        return self.binding

    def reference(self, input_array, output_array):
        """Fill output_array (uint32 numpy) from input_array (uint32 numpy)."""
        assert input_array.dtype.str == '<u4' and output_array.dtype.str == '<u4'
        assert input_array.size == output_array.size and input_array.flags.c_contiguous
        self.lib.elu_reference(input_array.ctypes.data, output_array.ctypes.data, input_array.size,
                               self.scale, self.negcoef)

    def mismatches(self, actual, expected):
        first = ctypes.c_int64()
        count = self.lib.compare_words(actual.ctypes.data, expected.ctypes.data, actual.size, ctypes.byref(first))
        return count, first.value
