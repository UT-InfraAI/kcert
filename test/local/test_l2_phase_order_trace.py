"""Distinguish the published phase/lane order from a logical or tree fold."""
import unittest

import numpy as np

from bench.kernelbench.l2.common.exp_approx import exp_approx
from bench.kernelbench.l2.common.phase_order_trace import layernorm_moments, softmax_trace


class PhaseOrderTrace(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        try:
            import torch
        except ImportError:
            raise unittest.SkipTest('torch is not installed')
        cls.torch = torch

    def test_width_cancellation(self):
        torch = self.torch
        words = torch.tensor([[2**24, 1., -2**24, 1.], [1., 2., 3., 4.]])
        trace = layernorm_moments(torch, words, lanes=1)
        self.assertEqual(trace["sums"].tolist(), [[0., 2.], [4., 6.]])
        self.assertEqual(trace["t1"].tolist(), [2., 10.])
        self.assertEqual(trace["mean"].tolist(), [0.5, 2.5])
        self.assertEqual(trace["squares"][1].tolist(), [2.5, 2.5])
        self.assertEqual(trace["t2"][1].item(), 5.)

    def test_tree_shape_and_singleton(self):
        torch = self.torch
        from bench.kernelbench.l2.common.phase_order_trace import halving_tree_total

        singleton = torch.tensor([[-0.]])
        self.assertTrue(torch.equal(halving_tree_total(torch, singleton).view(torch.int32),
                                    singleton[:, 0].view(torch.int32)))
        for width in (0, 3, 6):
            with self.subTest(width=width), self.assertRaises(ValueError):
                halving_tree_total(torch, torch.zeros(1, width))
        with self.assertRaises(ValueError):
            layernorm_moments(torch, torch.zeros(2, 12), 3, tree=True)

    def test_softmax_slots_from_logical_coordinates(self):
        torch = self.torch
        lanes = 2
        depth, height, width = 4, 2, 8
        y = torch.linspace(-0.3, 1.2, depth * height * width).reshape(1, 1, depth, height, width)
        bias, scale = torch.tensor([0.125]), torch.tensor([-1.5])
        trace = softmax_trace(torch, y, bias, scale, lanes)
        terms = exp_approx(torch, (y + bias.item()).clamp(0, 1) - 1)
        partials = torch.zeros(8 * lanes)
        for d in range(depth):
            for h in range(height):
                for w in range(width):
                    plane = 4 * (d % 2) + 2 * (h % 2) + w % 2
                    local = ((d // 2) * (height // 2) + h // 2) * (width // 2) + w // 2
                    partials[plane * lanes + local % lanes] += terms[0, 0, d, h, w]
        total = torch.zeros(())
        for word in partials:
            total += word
        self.assertTrue(torch.equal(partials.view(torch.int32), trace["rowsum_p"].reshape(-1).view(torch.int32)))
        self.assertEqual(total.view(torch.int32).item(), trace["rowsum"].view(torch.int32).item())
        expected = terms.flatten(2) / total * scale
        self.assertTrue(torch.equal(expected.view(torch.int32), trace["out"].view(torch.int32)))

    def test_invalid_rectangle(self):
        torch = self.torch
        for width, lanes in ((7, 1), (8, 3), (8, 0)):
            with self.subTest(width=width, lanes=lanes), self.assertRaises(ValueError):
                layernorm_moments(torch, torch.zeros(2, width), lanes)
