"""Native builds must use and retain the exact pins bound at source intake."""
import os
from pathlib import Path
import tempfile
import subprocess
import sys
import unittest


class SourceToolchainPinsTests(unittest.TestCase):
    def test_environment_selects_same_pins_for_intake_and_backend(self):
        with tempfile.TemporaryDirectory() as tmp:
            pins = Path(tmp) / 'toolchain_pins.json'
            pins.write_text('{}')
            result = subprocess.run(
                [sys.executable, '-c',
                 'from kcert._mlir_parser import PINS as intake; '
                 'from runtime.backend.mlir_nvvm import PINS as backend; '
                 'assert intake == backend; print(intake)'],
                env={**os.environ, 'KCERT_TOOLCHAIN_PINS': str(pins)},
                capture_output=True, text=True, check=True)
            self.assertEqual(result.stdout.strip(), str(pins.resolve()))
