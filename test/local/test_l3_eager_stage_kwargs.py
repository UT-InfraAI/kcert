"""runner.eager_stage converts the captured graph's keyword strings (memory_format, dtype, device) to torch objects."""
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / 'bench/kernelbench/l3'))

import runner  # noqa: E402


class EagerStageKeywords(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        try:
            import torch
        except ImportError:
            raise unittest.SkipTest('torch is not installed')
        cls.torch = torch

    def test_clone_memory_format_string(self):
        torch = self.torch
        x = torch.arange(6, dtype=torch.float32).reshape(2, 3).t()
        node = {'op': 'aten.clone.default', 'args': [{'tensor': 'x'}],
                'kwargs': {'memory_format': 'torch.contiguous_format'}}
        y = runner.eager_stage(torch, node, {}, {'x': x}.__getitem__)
        self.assertTrue(y.is_contiguous())
        self.assertTrue(torch.equal(y, x))

    def test_ones_dtype_and_meta_device(self):
        torch = self.torch
        node = {'op': 'aten.ones.default', 'args': [[3, 3]],
                'kwargs': {'dtype': 'torch.bool', 'device': 'meta', 'pin_memory': False}}
        y = runner.eager_stage(torch, node, {}, {}.__getitem__, device='cpu')
        self.assertEqual(y.dtype, torch.bool)
        self.assertEqual(y.device.type, 'cpu')
        self.assertTrue(bool(y.all()))

    def test_plain_values_unchanged(self):
        torch = self.torch
        self.assertEqual(runner.torch_keyword(torch, 'dim', 1, 'cpu'), 1)
        self.assertEqual(runner.torch_keyword(torch, 'approximate', 'none', 'cpu'), 'none')
        self.assertIs(runner.torch_keyword(torch, 'memory_format', 'contiguous_format', 'cpu'),
                      torch.contiguous_format)


if __name__ == '__main__':
    unittest.main()
