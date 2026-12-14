"""The cooperative-launch contract (P2): plan-time co-residency, the occupancy hint and the watchdog."""
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from runtime.launch.cooperative import (COUNTER_BYTES, CooperativePlanRejected, GridBarrierCounter, LaunchWatchdog,
                                        check_cooperative_grid, grid_blocks, launch_cooperative,
                                        launch_with_private_counter, minimum_blocks_per_sm)


class _Fn:
    """A driver entry point that records its calls; ctypes attributes may be set on it."""

    def __init__(self, body):
        self.body = body

    def __call__(self, *args):
        return self.body(*args)


class FakeCuda:
    """Records driver calls; allocations return ``address``; the occupancy query allows 4 blocks per SM."""
    _kdsl_cooperative_bound = True

    def __init__(self, address):
        self.calls = []
        record = self.calls.append

        def alloc(pointer, size, *stream):
            pointer._obj.value = address
            record(("alloc_async" if stream else "alloc", size))
            return 0

        def occupancy(per_sm, function, threads, smem):
            per_sm._obj.value = 4
            return 0

        self.cuMemAlloc_v2 = _Fn(alloc)
        self.cuMemAllocAsync = _Fn(alloc)
        self.cuMemFree_v2 = _Fn(lambda p: record(("free", p)) or 0)
        self.cuMemFreeAsync = _Fn(lambda p, s: record(("free_async", p)) or 0)
        self.cuMemsetD32Async = _Fn(lambda p, v, n, s: record(("memset", p, v, n, s)) or 0)
        self.cuOccupancyMaxActiveBlocksPerMultiprocessor = _Fn(occupancy)
        self.cuLaunchCooperativeKernel = _Fn(lambda *a: record(("launch",) + a[:7]) or 0)


def binding(grid, threads=256, cooperative=True):
    return {"grid_dim": [grid, 1, 1], "block_dim": [threads, 1, 1], "dynamic_smem_bytes": 0,
            "cooperative": cooperative}


class CooperativeTests(unittest.TestCase):
    def test_prototype_shapes(self):
        """REQUEST.md: v4 x5 (640 threads) fits #35's 64 blocks but not #38's 128; 256-thread U=1 fits 256."""
        receipt = {"resources": {"reg_count": 64, "static_smem_bytes": 40000}}
        self.assertEqual(check_cooperative_grid("a100@v0", receipt, binding(64, 640), 108)["grid"], 64)
        with self.assertRaises(CooperativePlanRejected):
            check_cooperative_grid("a100@v0", receipt, binding(128, 640), 108)
        small = {"resources": {"reg_count": 40, "static_smem_bytes": 8192}}
        self.assertGreaterEqual(check_cooperative_grid("a100@v0", small, binding(256), 108)["co_resident_capacity"], 256)

    def test_grid_shape(self):
        with self.assertRaises(CooperativePlanRejected):
            grid_blocks({"grid_dim": [4, 2, 1]})
        with self.assertRaises(CooperativePlanRejected):
            grid_blocks({"grid_dim": [0, 1, 1]})
        with self.assertRaises(CooperativePlanRejected):
            grid_blocks({"grid_dim": [2 ** 31, 1, 1]})
        self.assertEqual(grid_blocks({"grid_dim": [128, 1, 1]}), 128)

    def test_grid_shape_each_inequality(self):
        """The six launch conditions of grid_barrier_launch_checkb (#1705), checked here instead of in the runtime:
        dim_y = 1, dim_z = 1 and 1 <= dim_x < 2^31 here; the zeroed counter and its alignment below."""
        for grid in ([4, 2, 1], [4, 1, 2], [0, 1, 1], [2 ** 31, 1, 1], [4, 1]):
            with self.subTest(grid=grid), self.assertRaises(CooperativePlanRejected):
                grid_blocks({"grid_dim": grid})
        self.assertEqual(grid_blocks({"grid_dim": [1, 1, 1]}), 1)
        self.assertEqual(grid_blocks({"grid_dim": [2 ** 31 - 1, 1, 1]}), 2 ** 31 - 1)

    def test_counter_zeroed_before_launch(self):
        cuda = FakeCuda(address=0x10000)
        counter = GridBarrierCounter(cuda)
        launch_cooperative(cuda, "f", binding(4), "params", counter, 108, stream="s")
        self.assertEqual(cuda.calls[-2], ("memset", 0x10000, 0, COUNTER_BYTES // 4, "s"))
        self.assertEqual(cuda.calls[-1][0], "launch")

    def test_counter_alignment(self):
        cuda = FakeCuda(address=0x10040)
        with self.assertRaises(RuntimeError):
            GridBarrierCounter(cuda)
        self.assertIn(("free", 0x10040), cuda.calls)
        self.assertFalse([c for c in cuda.calls if c[0] == "launch"])

    def test_private_counter_zeroed_and_aligned(self):
        cuda = FakeCuda(address=0x20000)
        launch_with_private_counter(cuda, "f", binding(4), [], "s")
        kinds = [c[0] for c in cuda.calls]
        self.assertEqual(kinds, ["alloc_async", "memset", "launch", "free_async"])
        self.assertEqual(cuda.calls[1], ("memset", 0x20000, 0, COUNTER_BYTES // 4, "s"))
        misaligned = FakeCuda(address=0x20040)
        with self.assertRaises(RuntimeError):
            launch_with_private_counter(misaligned, "f", binding(4), [], "s")
        self.assertEqual([c[0] for c in misaligned.calls], ["alloc_async", "free_async"])

    def test_minimum_blocks_per_sm(self):
        self.assertEqual(minimum_blocks_per_sm(64, 108), 1)
        self.assertEqual(minimum_blocks_per_sm(216, 108), 2)
        self.assertEqual(minimum_blocks_per_sm(217, 108), 3)

    def test_watchdog(self):
        exits = []
        with LaunchWatchdog("quick", seconds=5, exit=exits.append) as dog:
            pass
        self.assertFalse(dog.fired)
        dog = LaunchWatchdog("hang", seconds=0.05, exit=exits.append)
        with dog:
            dog._thread.join(2)
        self.assertTrue(dog.fired)
        self.assertEqual(exits, [86])


if __name__ == "__main__":
    unittest.main()
