"""Label propagation for loop.reindex (issue #1640, extract/public/labels.ml).

Before labels.ml had a loop.reindex case, labels after a split followed the positional fallback: the
one-trip wrapper kept "col", and the fold loop's label "k" moved to the new group loop. These tests
fail on that fallback and pass with the loop.reindex case.
"""
from __future__ import annotations

import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
for entry in (ROOT, Path(__file__).resolve().parent):
    if str(entry) not in sys.path:
        sys.path.insert(0, str(entry))

from kcert import Session  # noqa: E402
from test_loop_reindex import (  # noqa: E402
    EXE, MINI_CONTRACT, MINI_MLIR, NEST_CONTRACT, NEST_MLIR, callers, nest_callers)


def inside(labels: dict[str, list[int]], parent: str, child: str) -> bool:
    p, c = labels[parent], labels[child]
    return len(c) > len(p) and c[:len(p)] == p


@unittest.skipUnless(EXE.is_file(), "requires extracted public compiler")
class LoopReindexLabelTests(unittest.TestCase):
    def assert_bitwise(self, s0: Session, s: Session, cases: list[dict]) -> None:
        for caller in cases:
            ref = s0.execute(caller, original=True)["allocations"]
            self.assertEqual(s.execute(caller)["allocations"], ref)

    def test_split_labels(self) -> None:
        s0 = Session(MINI_MLIR, MINI_CONTRACT, target="a100@v0", executable=EXE)
        s = s0.lower("stats", "loop.reindex", at="col", integers=[0, 8, 1])
        labels = s.labels("stats")
        for name in ("row", "col", "col.outer", "col.inner", "col.tail", "k", "k.tail"):
            self.assertIn(name, labels)
        self.assertTrue(inside(labels, "col", "col.outer"))
        self.assertTrue(inside(labels, "col.outer", "col.inner"))
        self.assertTrue(inside(labels, "col.inner", "k"))   # the fold loop keeps "k"; the fallback gave it to a group loop
        self.assertTrue(inside(labels, "col", "col.tail"))
        self.assertTrue(inside(labels, "col.tail", "k.tail"))
        self.assertFalse(inside(labels, "col.inner", "col.tail"))
        # "k" still addresses the fold loop, so a split of it is exact.
        s = s.lower("stats", "loop.reindex", at="k", integers=[0, 2, 1])
        self.assert_bitwise(s0, s, callers())

    def test_coalesce_labels(self) -> None:
        s0 = Session(NEST_MLIR, NEST_CONTRACT, target="a100@v0", executable=EXE)
        s = s0.lower("nest", "loop.reindex", at="row", integers=[2])
        labels = s.labels("nest")
        for name in ("row", "row.flat", "k"):
            self.assertIn(name, labels)
        self.assertNotIn("col", labels)
        self.assertTrue(inside(labels, "row", "row.flat"))
        self.assertTrue(inside(labels, "row.flat", "k"))
        s = s.lower("nest", "loop.reindex", at="k", integers=[0, 2, 1])
        self.assert_bitwise(s0, s, nest_callers())

    def test_split_then_coalesce(self) -> None:
        # Coalescing the group nest of a split, addressed by label, restores one flat loop.
        s0 = Session(NEST_MLIR, NEST_CONTRACT, target="a100@v0", executable=EXE)
        s = s0.lower("nest", "loop.reindex", at="col", integers=[0, 8, 1])
        s = s.lower("nest", "loop.reindex", at="col.outer", integers=[2])
        self.assertIn("col.outer.flat", s.labels("nest"))
        self.assert_bitwise(s0, s, nest_callers())


if __name__ == "__main__":
    unittest.main()
