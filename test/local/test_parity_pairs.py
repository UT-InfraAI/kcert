#!/usr/bin/env python3
"""The allocation-controlled schedule and pooled statistic of bench/common/parity_pairs.py (#1706). CPU only: the
timer is a model of a GPU whose launch time depends on the buffer set it runs on."""
from pathlib import Path
import statistics
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from bench.common import parity_pairs as pp  # noqa: E402

# GH200, #1702: one cubin pair, one launch, ~27.5 us on one allocation and ~30 us on the other.
FAST, SLOW = 0.0275, 0.030


class Launch:
    """A launch whose time is its variant's speed times its slot's allocation factor."""

    def __init__(self, variant, slot, log):
        self.variant, self.slot, self.log = variant, slot, log

    def __call__(self):
        self.log.append((self.variant, self.slot))


def model(speed, slot_ms, log=None):
    """launch map and timer: time of (variant, slot) = slot_ms[slot] / speed[variant]."""
    log = [] if log is None else log
    launch = {(v, s): Launch(v, s, log) for v in pp.VARIANTS for s in pp.SLOTS}

    def timer(go, n):
        go()  # one call stands for the n launches of the sample
        return slot_ms[go.slot] / speed[go.variant]

    return launch, timer


class ScheduleTests(unittest.TestCase):
    def test_balanced(self):
        plan = pp.schedule()
        self.assertEqual(len(plan), 100)
        for name in pp.ASSIGNMENTS:
            self.assertEqual(sum(a == name for a, _ in plan), 50)
            for order in (pp.VARIANTS, pp.VARIANTS[::-1]):
                self.assertEqual(sum(a == name and o == order for a, o in plan), 25)

    def test_rule_order_and_alternating_assignment(self):
        plan = pp.schedule(8)
        flat = [v for _, order in plan for v in order]
        self.assertEqual(flat, ["legacy", "proved", "proved", "legacy"] * 4)
        self.assertEqual([a for a, _ in plan], ["legacyA_provedB"] * 2 + ["legacyB_provedA"] * 2 + ["legacyA_provedB"] * 2
                         + ["legacyB_provedA"] * 2)

    def test_every_variant_runs_on_every_slot(self):
        seen = {(v, slots[v]) for a, _ in pp.schedule() for slots in [pp.ASSIGNMENTS[a]] for v in pp.VARIANTS}
        self.assertEqual(seen, {(v, s) for v in pp.VARIANTS for s in pp.SLOTS})

    def test_refuses_unbalanced_counts(self):
        for pairs in (0, 2, 99, 102):
            with self.subTest(pairs=pairs), self.assertRaises(ValueError):
                pp.schedule(pairs)


class StatisticTests(unittest.TestCase):
    def test_identical_kernels_pool_to_one(self):
        """The #1702 case: the same launch on two allocations. The fixed-order runner (legacy always on the fast
        allocation) reports 30/27.5 = 1.09; the swap reports 1.0 and shows the effect per assignment."""
        launch, timer = model({"legacy": 1.0, "proved": 1.0}, {"A": FAST, "B": SLOW})
        r = pp.measure(launch, "swap", timer=timer)
        self.assertAlmostEqual(r["ratio"], 1.0, places=12)
        self.assertAlmostEqual(r["by_assignment"]["legacyA_provedB"]["ratio"], FAST / SLOW, places=12)
        self.assertAlmostEqual(r["by_assignment"]["legacyB_provedA"]["ratio"], SLOW / FAST, places=12)
        self.assertEqual(r["alloc_control"], "swap")
        biased = statistics.median(SLOW / FAST for _ in range(100))  # what a fixed assignment legacy@B, proved@A gives
        self.assertGreater(abs(biased - 1), 0.08)

    def test_true_gap_survives_the_allocation_effect(self):
        launch, timer = model({"legacy": 1.0, "proved": 0.95}, {"A": FAST, "B": SLOW})
        r = pp.measure(launch, "swap-outputs", timer=timer)
        self.assertAlmostEqual(r["ratio"], 0.95, places=12)
        self.assertAlmostEqual(r["legacy_ms"] / r["proved_ms"], r["ratio"], places=12)

    def test_samples_and_calibration(self):
        log = []
        launch, timer = model({"legacy": 1.0, "proved": 1.0}, {"A": FAST, "B": SLOW}, log)
        r = pp.measure(launch, "swap", timer=timer)
        self.assertTrue(r["samples_at_least_min"])
        self.assertGreaterEqual(r["min_sample_ms"], 2.0)
        self.assertEqual(len(r["pairs_raw"]), 100)
        self.assertEqual({(v, s) for v, s in log}, {(v, s) for v in pp.VARIANTS for s in pp.SLOTS})
        with self.assertRaises(RuntimeError):
            pp.calibrate(launch, timer, target_ms=1e9, limit=1000)

    def test_summarize_pools_sums_not_medians(self):
        rows = ([{"assignment": "legacyA_provedB", "legacy_ms": 1.0, "proved_ms": 2.0}] * 3
                + [{"assignment": "legacyB_provedA", "legacy_ms": 4.0, "proved_ms": 1.0}] * 3)
        r = pp.summarize(rows, "swap", 4)
        self.assertAlmostEqual(r["ratio"], 15.0 / 9.0)
        self.assertEqual(r["by_assignment"]["legacyA_provedB"]["ratio"], 0.5)
        self.assertEqual(r["by_assignment"]["legacyB_provedA"]["ratio"], 4.0)
        self.assertEqual(r["by_assignment"]["legacyB_provedA"]["slots"], {"legacy": "B", "proved": "A"})
        self.assertEqual(r["min_sample_ms"], 4.0)

    def test_summarize_refuses(self):
        good = {"assignment": "legacyA_provedB", "legacy_ms": 1.0, "proved_ms": 1.0}
        other = {**good, "assignment": "legacyB_provedA"}
        for rows, control in (([good, good, other], "swap"), ([good], "swap"), ([], "swap"), ([good, other], "clone"),
                              ([{**good, "assignment": "x"}, other], "swap"), ([{**good, "legacy_ms": 0}, other], "swap")):
            with self.subTest(rows=rows, control=control), self.assertRaises(ValueError):
                pp.summarize(rows, control)

    def test_measure_needs_every_slot(self):
        launch, timer = model({"legacy": 1.0, "proved": 1.0}, {"A": FAST, "B": SLOW})
        del launch["proved", "A"]
        with self.assertRaises(ValueError):
            pp.measure(launch, "swap", timer=timer)

    def test_cell_is_median_of_three(self):
        launch, timer = model({"legacy": 1.0, "proved": 0.97}, {"A": FAST, "B": SLOW})
        runs = [pp.measure(launch, "swap", timer=timer) for _ in range(3)]
        runs[1] = {**runs[1], "ratio": 0.5}
        c = pp.cell(runs)
        self.assertAlmostEqual(c["ratio"], 0.97, places=12)
        self.assertAlmostEqual(c["legacy_ms"] / c["proved_ms"], c["ratio"], places=12)
        self.assertEqual(c["alloc_control"], "swap")
        with self.assertRaises(ValueError):
            pp.cell(runs[:2])
        with self.assertRaises(ValueError):
            pp.cell([runs[0], runs[1], {**runs[2], "alloc_control": "swap-outputs"}])


class CrossCheckTests(unittest.TestCase):
    def run_check(self, proved):
        slots, resets = {"A": [0], "B": [0]}, []
        kernels = {"legacy": lambda x: x + 1, "proved": proved}
        launch = {(v, s): (lambda v=v, s=s: slots[s].__setitem__(0, kernels[v](slots[s][0])))
                  for v in pp.VARIANTS for s in pp.SLOTS}

        def reset():
            resets.append(1)
            slots["A"][0] = slots["B"][0] = 7

        return pp.cross_check(reset, launch, lambda s: slots[s][0], lambda a, b: a == b), len(resets)

    def test_equal_kernels(self):
        result, resets = self.run_check(lambda x: x + 1)
        self.assertEqual(result, {"equal_before": True, "legacyA_provedB": True, "legacyB_provedA": True, "bitwise": True})
        self.assertEqual(resets, 4)

    def test_different_kernels(self):
        result, _ = self.run_check(lambda x: x + 2)
        self.assertFalse(result["bitwise"])


if __name__ == "__main__":
    unittest.main()
