"""Default CI excludes prebuilt binaries and simulated search evidence."""
import contextlib
import io
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
from ci import run_all_ci as ci


class CiModeTests(unittest.TestCase):
    def commands(self, arguments):
        calls = []
        def run(name, command, **unused):
            calls.append((name, command))
            return {"name": name, "passed": True, "returncode": 0}
        with tempfile.TemporaryDirectory() as directory, \
             patch.object(ci, "ROOT", Path(directory)), \
             patch.object(ci, "run_step", run), \
             patch.object(ci.shutil, "which", return_value="rocq"), \
             contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(ci.main(arguments), 0)
        return calls

    def test_default_runs_session_suites_and_excludes_legacy(self):
        calls = self.commands([])
        self.assertTrue(any("test/session" in str(command) for _, command in calls))
        self.assertTrue(any("test/differential" in str(command) for _, command in calls))
        self.assertFalse(any("test_gpu_conformance" in str(command) for _, command in calls))
        self.assertFalse(any("legacy" in str(command) for _, command in calls))

    def test_gpu_flag_runs_gpu_conformance(self):
        calls = self.commands(["--gpu"])
        self.assertTrue(any("test_gpu_conformance" in str(command) for _, command in calls))

    def test_legacy_flags_are_removed(self):
        for argv in (["--legacy-artifacts", "/tmp/declared-legacy"], ["--legacy-demos"]):
            with self.subTest(argv=argv), \
                 contextlib.redirect_stderr(io.StringIO()), \
                 self.assertRaises(SystemExit) as ctx:
                ci.parse_args(argv)
            self.assertEqual(ctx.exception.code, 2)


if __name__ == "__main__":
    unittest.main()
