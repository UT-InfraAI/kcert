"""Post-projection value and pitched mask controls; runs on CPU or CUDA tensors."""
import unittest

from bench.kernelbench.l1.gemm.sdpa.guarded import guarded_words


class GuardedWords(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        try:
            import torch
        except ImportError:
            raise unittest.SkipTest('requires Torch')
        cls.torch = torch

    def test_raw_fp32_guards(self):
        torch = self.torch
        data = [torch.zeros(3, dtype=torch.float32) for _ in range(3)]
        valid = lambda mma: guarded_words(torch, *data, None, qk_bound=0.5, native_mma=mma)
        for i in range(3):
            for raw, good_strict, good_mma in ((0, True, True), (-2147483648, True, True),
                    (1, True, i == 2), (0x7f800000, False, False), (0x7fc00003, False, False)):
                with self.subTest(i=i, raw=raw):
                    data[i].view(torch.int32)[-1] = raw
                    self.assertEqual(valid(False), good_strict)
                    self.assertEqual(valid(True), good_mma)
            data[i][-1] = 0.5 if i < 2 else 1.0
            self.assertFalse(valid(False))
            data[i].zero_()

    def test_pitch_and_both_mask_zero_signs(self):
        torch = self.torch
        data = [torch.zeros(1, dtype=torch.float32)] * 3
        root = torch.full((1024, 1024), 2.0)
        live = root[:512, :512]
        live.copy_(torch.ones(512, 512).tril())
        live[0, 1] = -0.0
        def valid(mask):
            return guarded_words(torch, *data, mask, qk_bound=1.0, native_mma=False)
        self.assertTrue(valid(live))
        with self.assertRaises(ValueError):
            valid(live.contiguous())
        for row, col, incorrect in ((0, 0, 0.0), (0, 1, 1.0), (511, 511, 0.5), (480, 511, float('nan'))):
            original = live[row, col].clone()
            live[row, col] = incorrect
            self.assertFalse(valid(live))
            live[row, col] = original

    def test_exact_integer_bins_and_packed_k_pitch(self):
        import math
        import random
        import struct
        from fractions import Fraction
        from bench.kernelbench.l1.gemm.sdpa.guarded import squared_bin_max
        torch = self.torch
        rng = random.Random(2026)
        words = [(sign << 31) | (exponent << 23) | rng.randrange(1 << 23)
                 for sign in range(2) for exponent in range(129)]
        for word in words + [0, 0x80000000, 0x3b800000, 0x407fffff]:
            value, = struct.unpack('<f',struct.pack('<I', word))
            exact = Fraction.from_float(abs(value)) * 256
            one = torch.tensor([[value]], dtype=torch.float32)
            self.assertEqual(int(squared_bin_max(torch, one)), (1 + math.floor(exact))**2)
        q = torch.zeros(1,512,96)
        k = torch.zeros(1,96,512)
        v = torch.full_like(q, 3.5)
        def accepted():
            return guarded_words(torch, q, k, v, None, qk_bound=4.0, native_mma=True, norm_model=43)
        self.assertTrue(accepted())
        k[..., 77] = 2.0
        self.assertFalse(accepted())
        k.zero_()
        q[0, 20] = 1.5
        self.assertFalse(accepted())
