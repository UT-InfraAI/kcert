"""The printed grid barrier is the text the 2026-11-18 A100 litmus recorded (#1705)."""
import importlib.util
import json
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
RECORD = ROOT / "docs/validation/grid_barrier/a100-printed-2026-11-18.json"


class GridBarrierTextTests(unittest.TestCase):
    def test_litmus_text(self):
        spec = importlib.util.spec_from_file_location("litmus", ROOT / "test/native/check_a100_grid_barrier.py")
        litmus = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(litmus)
        # test/ir/GridBarrierRegression.v proves that the printer's text is this literal.
        self.assertEqual(litmus.printed_asm(), json.loads(RECORD.read_text())["printed_asm"])


if __name__ == "__main__":
    unittest.main()
