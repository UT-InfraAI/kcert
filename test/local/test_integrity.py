"""Integrity checks using isolated fixtures, without CUDA or a proof compiler."""
import contextlib
import io
import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from ci import check_protected_paths as protected
from ci import run_all_ci as ci


class ProtectedManifestTests(unittest.TestCase):
    def test_ci_reports_do_not_enter_protected_manifest(self):
        with tempfile.TemporaryDirectory(prefix="kdsl-integrity-") as tmp:
            root = Path(tmp)
            for name, value in (("ci/check.py", "input"), ("ci/ci_report.json", "mutable legacy report")):
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(value)
            with patch.object(protected, "ROOT", root):
                before = protected.generate_manifest()
                (root / "ci/ci_report.json").write_text("changed")
                self.assertEqual(before, protected.generate_manifest())
                (root / "ci/check.py").write_text("tampered")
                self.assertNotEqual(before, protected.generate_manifest())


class RequiredVerificationTests(unittest.TestCase):
    def test_missing_proof_tools_cannot_produce_green_ci(self):
        with tempfile.TemporaryDirectory(prefix="kdsl-required-ci-") as tmp:
            root = Path(tmp)
            def successful_step(name, cmd):
                return {"name": name, "passed": True, "duration_s": 0, "returncode": 0}
            with patch.object(ci, "ROOT", root), \
                    patch.object(ci.shutil, "which", return_value=None), \
                    patch.object(ci, "run_step", side_effect=successful_step), \
                    patch.object(sys, "argv", ["run_all_ci.py"]), \
                    contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(ci.main(), 1)
            report = json.loads((root / "outputs/ci/ci_report.json").read_text())
            self.assertFalse(report["all_passed"])
            failures = {step["name"] for step in report["steps"] if not step["passed"]}
            self.assertEqual(failures, {"Build Rocq Proofs", "Source Intake Regressions",
                                        "Tile Compiler Regressions",
                                        "Source API Regressions", "Bytecode Public API Smoke", "Check Assumptions"})
            self.assertFalse((root / "ci/ci_report.json").exists())


if __name__ == "__main__":
    unittest.main()
