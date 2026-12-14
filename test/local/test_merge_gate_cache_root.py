"""Tests for configurable merge_gate cache root (#1635)."""
import importlib.util
import os
import sys
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
spec = importlib.util.spec_from_file_location("merge_gate", ROOT / "scripts/merge_gate.py")
merge_gate = importlib.util.module_from_spec(spec)
spec.loader.exec_module(merge_gate)


class MergeGateCacheRootTests(unittest.TestCase):
    def test_cache_root_precedence(self):
        with mock.patch.dict(os.environ, {}, clear=False):
            os.environ.pop("KCERT_CACHE_ROOT", None)
            self.assertEqual(merge_gate.resolve_cache_root(None), (ROOT / "outputs/gate-cache").resolve())
        with mock.patch.dict(os.environ, {"KCERT_CACHE_ROOT": "/tmp/env-kcert-cache"}):
            self.assertEqual(merge_gate.resolve_cache_root(None), Path("/tmp/env-kcert-cache").resolve())
            self.assertEqual(merge_gate.resolve_cache_root(Path("/tmp/cli-kcert-cache")), Path("/tmp/cli-kcert-cache").resolve())


if __name__ == "__main__":
    unittest.main()
