"""CPU checks of the device-derived Philox geometry of L2 #66 and #83 (issue #1067).

`kernelbench_l2_dropout/philox.py` mirrors the pinned PyTorch dropout launch
(aten/src/ATen/native/cuda/Dropout.cu at 70d99e998b49, lines 392-398, UNROLL at line 35):
- for the A100's limits (108 SMs, 2048 threads per SM) it gives the numbers the A100 evidence and proofs use:
  221,184 subsequences for both problems, reservation 12 for #66 and 500 for #83 (PhiloxPolicy.v, ChainPolicy.v);
- for the GH200's limits (132 SMs, 2048 threads per SM) it gives 270,336 subsequences, reservation 8 and 408;
- the reference's (subsequence, draw) per vec4 quartet is the one the pinned vec4 kernel's grid-stride loop gives
  (lines 55-57, 68-70), and the reservation covers every draw;
- the #66 mask stage changes only in its subsequence count, and the A100 construction arguments stay empty.
No compiler and no GPU are needed.
"""
from pathlib import Path
import sys
import unittest

import numpy as np

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from bench.kernelbench.l2.l2_dropout import philox  # noqa: E402
from bench.kernelbench.l2.l2_dropout import workload as W83  # noqa: E402
from bench.kernelbench.l2.l2_dropout66 import mask, reference, workload as W66  # noqa: E402

GH200 = philox.LaunchLimits(132, 2048)
WORDS_66 = W66.BATCH * W66.FEATURES


def torch_launch(nelem, sms, max_threads_per_sm):
    """Dropout.cu lines 392-398, transcribed with C++ unsigned and int64 arithmetic."""
    block_size = 256
    blocks_per_sm = max_threads_per_sm // block_size
    grid_x = (nelem + block_size - 1) // block_size
    grid_x = min(sms * blocks_per_sm, grid_x)
    unroll = 4
    counter_offset = ((nelem - 1) // (block_size * grid_x * unroll) + 1) * unroll
    return grid_x, counter_offset


def kernel_quartets(nelem, grid_x):
    """(subsequence, draw) of each vec4 quartet in the pinned vec4 kernel's grid-stride loop (VEC = 4)."""
    threads = 256 * grid_x
    subsequence = np.full(nelem // 4, -1, dtype=np.int64)
    draw = np.full(nelem // 4, -1, dtype=np.int64)
    idx = np.arange(threads, dtype=np.int64)
    j = 0
    while True:
        linear = idx * 4 + j * threads * 4
        live = linear < nelem
        if not live.any():
            return subsequence, draw, j
        subsequence[linear[live] // 4] = idx[live]
        draw[linear[live] // 4] = j
        j += 1


class Geometry(unittest.TestCase):
    def test_a100_matches_evidence(self):
        self.assertEqual(philox.A100, philox.LaunchLimits(108, 2048))
        self.assertEqual(philox.geometry(WORDS_66), (221184, 12))
        self.assertEqual(philox.geometry(W83.WORDS), (221184, 500))
        self.assertEqual(philox.geometry(W83.WORDS, philox.A100), (221184, 500))

    def test_gh200(self):
        self.assertEqual(philox.geometry(WORDS_66, GH200), (270336, 8))
        self.assertEqual(philox.geometry(W83.WORDS, GH200), (270336, 408))

    def test_matches_torch_launch(self):
        limits = [philox.A100, GH200, philox.LaunchLimits(114, 2048), philox.LaunchLimits(3, 512),
                  philox.LaunchLimits(7, 1536), philox.LaunchLimits(1, 256)]
        sizes = [4, 256, 1020, 1024, 1028, 4096, 65536, 221184 * 4, 270336 * 4, 270336 * 4 + 4,
                 WORDS_66, W83.WORDS, 3 * 270336 * 4 - 4]
        for limit in limits:
            for words in sizes:
                grid_x, counter_offset = torch_launch(words, limit.sms, limit.sm_threads)
                self.assertEqual(philox.geometry(words, limit), (256 * grid_x, counter_offset), (limit, words))

    def test_refuses_unvectorized_and_bad_limits(self):
        for words in (0, -4, 6):
            with self.assertRaises(ValueError):
                philox.geometry(words, GH200)
        for sms, sm_threads in ((0, 2048), (132, 128)):
            with self.assertRaises(ValueError):
                philox.LaunchLimits(sms, sm_threads)

    def test_reference_follows_kernel_loop(self):
        for limit, words in [(philox.A100, WORDS_66), (GH200, WORDS_66), (GH200, 270336 * 4 * 3 + 40),
                             (philox.LaunchLimits(3, 512), 7 * 1536 * 4 + 12)]:
            grid_x, counter_offset = torch_launch(words, limit.sms, limit.sm_threads)
            subsequence, draw, iterations = kernel_quartets(words, grid_x)
            threads, increment = philox.geometry(words, limit)
            quartet = np.arange(words // 4, dtype=np.int64)
            self.assertTrue(np.array_equal(quartet % threads, subsequence), (limit, words))
            self.assertTrue(np.array_equal(quartet // threads, draw), (limit, words))
            # each curand_uniform4 call advances the subsequence's counter by one quartet (offset / 4)
            self.assertLessEqual(4 * iterations, increment)
            self.assertGreater(4 * iterations, increment - 4)

    def test_reference_stream_depends_on_limits(self):
        seed, offset = 0x0012345601234567, (1 << 34) + 20
        a100 = reference.kept_words(WORDS_66, seed, offset)
        self.assertTrue(np.array_equal(a100, reference.kept_words(WORDS_66, seed, offset, philox.A100)))
        gh200 = reference.kept_words(WORDS_66, seed, offset, GH200)
        # the first 221,184 quartets are draw 0 on both devices, with the same subsequence
        self.assertTrue(np.array_equal(a100[:4 * 221184], gh200[:4 * 221184]))
        self.assertFalse(np.array_equal(a100, gh200))
        self.assertAlmostEqual(float(gh200.mean()), 0.8, delta=0.002)


class MaskStage(unittest.TestCase):
    def test_only_subsequence_count_changes(self):
        default = mask.stage(WORDS_66, columns=W66.FEATURES)
        a100 = mask.stage(WORDS_66, columns=W66.FEATURES, limits=philox.A100)
        gh200 = mask.stage(WORDS_66, columns=W66.FEATURES, limits=GH200)
        self.assertEqual(default.source, a100.source)
        self.assertNotEqual(a100.source, gh200.source)
        self.assertEqual(a100.source.replace(b'221184', b'270336'), gh200.source)


if __name__ == '__main__':
    unittest.main()
