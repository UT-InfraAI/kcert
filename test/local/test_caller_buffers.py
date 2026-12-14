"""Check bounded byte transfers and stable binary snapshots."""
from pathlib import Path
import tempfile
import unittest
from runtime.launch.caller_buffers import buffer_bytes, allocation_chunks, snapshot_caller, CHUNK_BYTES


class CallerBuffersTests(unittest.TestCase):
    def test_patterns_across_chunk_boundaries(self):
        entry = {"size": CHUNK_BYTES + 7, "buffer": {"kind": "pattern", "bytes": [1, 2, 3]}}
        chunks = list(allocation_chunks(entry))
        self.assertEqual([len(data) for _, data in chunks], [CHUNK_BYTES, 7])
        self.assertEqual(chunks[1][1], bytes([2, 3, 1, 2, 3, 1, 2]))
        self.assertEqual(buffer_bytes(entry["buffer"], entry["size"], 3, 5), bytes([1, 2, 3, 1, 2]))

    def test_segment_ranges_preserve_offsets_and_holes(self):
        source = {"kind": "segments", "segments": [
            {"size": 3, "buffer": {"kind": "pattern", "bytes": [7]}},
            {"size": 4, "buffer": {"kind": "holes"}},
            {"size": 3, "buffer": {"kind": "pattern", "bytes": [8, 9]}}]}
        self.assertEqual(buffer_bytes(source, 10, 2, 7), bytes([7, 0, 0, 0, 0, 8, 9]))
        with self.assertRaises(ValueError):
            buffer_bytes(source, 10, 8, 3)

    def test_binary_snapshot_survives_original_file_changes_and_is_removed(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "input.bin"
            path.write_bytes(b"prefix1234suffix")
            caller = {"allocations": [{"size": 4, "buffer": {"kind": "file", "path": str(path), "offset": 6}}]}
            with snapshot_caller(caller) as copied:
                buffer = copied["allocations"][0]["buffer"]
                snapshot_path = Path(buffer["path"])
                path.write_bytes(b"changed")
                self.assertEqual(buffer_bytes(buffer, 4, 0, 4), b"1234")
                self.assertNotEqual(buffer["path"], caller["allocations"][0]["buffer"]["path"])
            self.assertFalse(snapshot_path.exists())

    def test_short_binary_buffer_is_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "input.bin"
            path.write_bytes(b"ab")
            caller = {"allocations": [{"size": 4, "buffer": {"kind": "file", "path": str(path)}}]}
            with self.assertRaisesRegex(ValueError, "short binary"):
                with snapshot_caller(caller):
                    self.fail("short file admitted")


if __name__ == "__main__":
    unittest.main()
