"""The per-process file digest cache (runtime/file_digest.py) never returns a stale digest."""
import hashlib
import os
import tempfile
import time
import unittest
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from runtime import file_digest  # noqa: E402


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


class FileDigestTest(unittest.TestCase):
    def setUp(self):
        self.directory = tempfile.TemporaryDirectory()
        self.path = Path(self.directory.name) / "tool"
        self.path.write_bytes(b"first contents")

    def tearDown(self):
        self.directory.cleanup()

    def test_matches_hashlib_and_is_reused(self):
        self.assertEqual(file_digest.file_sha256(self.path), digest(b"first contents"))
        self.assertIn(file_digest.file_identity(self.path), file_digest._digests)
        self.assertEqual(file_digest.file_sha256(str(self.path)), digest(b"first contents"))

    def test_same_size_rewrite_with_restored_mtime_is_rehashed(self):
        file_digest.file_sha256(self.path)
        before = os.stat(self.path)
        time.sleep(0.01)
        self.path.write_bytes(b"other contents")  # same length
        os.utime(self.path, ns=(before.st_atime_ns, before.st_mtime_ns))
        self.assertEqual(file_digest.file_sha256(self.path), digest(b"other contents"))

    def test_replacement_is_rehashed(self):
        file_digest.file_sha256(self.path)
        replacement = self.path.with_name("replacement")
        replacement.write_bytes(b"replaced")
        os.replace(replacement, self.path)
        self.assertEqual(file_digest.file_sha256(self.path), digest(b"replaced"))

    def test_symlink_retarget_is_rehashed(self):
        other = self.path.with_name("other")
        other.write_bytes(b"other tool")
        link = self.path.with_name("link")
        link.symlink_to(self.path)
        self.assertEqual(file_digest.file_sha256(link), digest(b"first contents"))
        link.unlink()
        link.symlink_to(other)
        self.assertEqual(file_digest.file_sha256(link), digest(b"other tool"))

    def test_memo_follows_the_file(self):
        calls = []
        compute = lambda: calls.append(1) or len(calls)
        self.assertEqual(file_digest.file_memo(self.path, "version", compute), 1)
        self.assertEqual(file_digest.file_memo(self.path, "version", compute), 1)
        time.sleep(0.01)
        self.path.write_bytes(b"new version")
        self.assertEqual(file_digest.file_memo(self.path, "version", compute), 2)


if __name__ == "__main__":
    unittest.main()
