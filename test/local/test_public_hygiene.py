"""Unit tests for ci/check_public_hygiene.py including .gz and .tar.gz scanning."""
from __future__ import annotations

import gzip
import io
import sys
import tarfile
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from ci import check_public_hygiene as hygiene


class PublicHygieneArchiveTests(unittest.TestCase):
    def test_detects_leak_in_plain_gz(self) -> None:
        with tempfile.TemporaryDirectory(prefix="kcert-hygiene-") as tmp:
            p = Path(tmp) / "probe.json.gz"
            leak_path = "/" + "mnt" + "/nfs/example/cuda/bin/nvcc"
            home_path = "/" + "home" + "/testuser/repo/file.cu"
            payload = f'{{"nvcc": "{leak_path}", "src": "{home_path}"}}\n'.encode()
            with gzip.open(p, "wb") as gf:
                gf.write(payload)
            violations: list[tuple[str, str, int, str]] = []
            hygiene.scan_file("probe.json.gz", p, violations)
            names = {v[1] for v in violations}
            self.assertIn("local-path-mnt-nfs", names)
            self.assertIn("local-home-path", names)

    def test_detects_leak_in_tar_gz_member(self) -> None:
        with tempfile.TemporaryDirectory(prefix="kcert-hygiene-") as tmp:
            p = Path(tmp) / "bundle.tar.gz"
            fake_uuid = "GPU" + "-01234567-89ab-cdef-0123-456789abcdef"
            with tarfile.open(p, "w:gz") as tf:
                payload = f'{{"gpu": "{fake_uuid}"}}\n'.encode()
                info = tarfile.TarInfo(name="run/result.json")
                info.size = len(payload)
                tf.addfile(info, io.BytesIO(payload))
            violations: list[tuple[str, str, int, str]] = []
            hygiene.scan_file("bundle.tar.gz", p, violations)
            self.assertEqual(len(violations), 1)
            self.assertEqual(violations[0][0], "bundle.tar.gz:run/result.json")
            self.assertEqual(violations[0][1], "gpu-uuid")

    def test_clean_archives_pass(self) -> None:
        with tempfile.TemporaryDirectory(prefix="kcert-hygiene-") as tmp:
            gz_path = Path(tmp) / "clean.json.gz"
            with gzip.open(gz_path, "wb") as gf:
                gf.write(b'{"nvcc": "<toolchain>/cuda-12.3/bin/nvcc", "uuid": "<redacted-gpu-uuid>"}\n')
            tar_path = Path(tmp) / "clean.tar.gz"
            with tarfile.open(tar_path, "w:gz") as tf:
                payload = b'{"status": "ok"}\n'
                info = tarfile.TarInfo(name="nested/summary.json")
                info.size = len(payload)
                tf.addfile(info, io.BytesIO(payload))
            violations: list[tuple[str, str, int, str]] = []
            hygiene.scan_file("clean.json.gz", gz_path, violations)
            hygiene.scan_file("clean.tar.gz", tar_path, violations)
            self.assertEqual(violations, [])


if __name__ == "__main__":
    unittest.main()
