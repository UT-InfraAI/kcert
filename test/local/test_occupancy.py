"""The occupancy model behind the persistent wgmma grid (#600), on recorded H100 and A100 resources."""
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from runtime.build.occupancy import (check_occupancy_request, launch_registers_per_block, persistent_grid,
                                     receipt_occupancy, requested_occupancy, resident_blocks)


class OccupancyTests(unittest.TestCase):
    def test_measured_h100_grid_sweep(self):
        """The #594 sweep builds: the model's grid is the measured fastest one, 396, for plain and TMA."""
        for registers, shared in ((167, 25616), (164, 25616), (143, 37912)):
            with self.subTest(registers=registers):
                grid = persistent_grid('h100@v0', 132, 128, registers, shared)
                self.assertEqual(grid['blocks_per_sm'], 3)
                self.assertEqual(grid['limited_by'], ['registers'])
                self.assertEqual(grid['grid'], 396)

    def test_split_kernel_is_register_bound_at_two(self):
        for registers in (243, 254, 255):
            grid = persistent_grid('h100@v0', 132, 128, registers, 25616)
            self.assertEqual((grid['blocks_per_sm'], grid['grid']), (2, 264))

    def test_register_allocation_rounds_per_warp(self):
        # 128 registers: 4096 per warp, 16 warps, 4 blocks; 129 registers round to 4352 per warp, 15 warps, 3 blocks.
        self.assertEqual(resident_blocks('h100@v0', 128, 128, 0)['allowed']['registers'], 4)
        self.assertEqual(resident_blocks('h100@v0', 128, 129, 0)['allowed']['registers'], 3)
        self.assertNotIn('registers', resident_blocks('h100@v0', 128, 0, 0)['allowed'])

    def test_register_sub_partitions_measured_on_the_a100(self):
        """#1115: A100 GPU 1, a register-sink kernel, peak resident blocks per SM by %smid (2026-11-24)."""
        measured = {(288, 200): 0, (256, 200): 1, (288, 168): 1, (288, 112): 1, (288, 104): 1, (288, 96): 2,
                    (256, 112): 2, (384, 112): 1}
        for (threads, registers), blocks in measured.items():
            with self.subTest(threads=threads, registers=registers):
                self.assertEqual(resident_blocks('a100@v0', threads, registers, 0)['allowed']['registers'], blocks)
        # 288 x 200 = 57,600 fits the flat pool, but 12 warps of 6,400 do not: the launch is refused.
        self.assertEqual(launch_registers_per_block('a100@v0', 288, 200), 76800)
        with self.assertRaises(ValueError):
            persistent_grid('a100@v0', 108, 288, 200, 0)

    def test_shared_memory_counts_the_reservation_and_the_optin(self):
        # 24 KB static + 1 KB reserved = 25,600 B: 9 blocks of the 228 KB SM; 192 KB dynamic leaves room for 1.
        self.assertEqual(resident_blocks('h100@v0', 128, 0, 24576)['allowed']['shared_memory'], 9)
        self.assertEqual(resident_blocks('h100@v0', 128, 0, 0, 196608)['blocks_per_sm'], 1)
        self.assertEqual(resident_blocks('h100@v0', 128, 0, 0, 232448)['blocks_per_sm'], 1)
        with self.assertRaises(ValueError):
            resident_blocks('h100@v0', 128, 0, 0, 232449)
        with self.assertRaises(ValueError):
            resident_blocks('a100@v0', 128, 0, 0, 166913)

    def test_a100_optin_convolution(self):
        """The padded VGG16 block: 255 registers and a 55,220-byte arena give the 216 = 2 x 108 grid it is built with."""
        grid = persistent_grid('a100@v0', 108, 128, 255, 1024, 55220)
        self.assertEqual(grid['grid'], 216)
        self.assertEqual(grid['limited_by'], ['registers', 'shared_memory'])

    def test_warp_and_block_limits(self):
        self.assertEqual(resident_blocks('h100@v0', 1024, 0, 0)['blocks_per_sm'], 2)
        self.assertEqual(resident_blocks('h100@v0', 32, 0, 0)['blocks_per_sm'], 32)
        self.assertEqual(persistent_grid('h100@v0', 4096, 32, 0, 0)['grid'], 65535)

    def test_receipt(self):
        receipt = {'resources': {'reg_count': 143, 'static_smem_bytes': 37912, 'local_bytes': 0, 'stack_bytes': 0}}
        binding = {'block_dim': [128, 1, 1], 'dynamic_smem_bytes': 0}
        self.assertEqual(receipt_occupancy('h100@v0', receipt, binding, 132)['grid'], 396)
        self.assertEqual(receipt_occupancy('h100@v0', receipt, binding, 114)['grid'], 342)

    def test_refusals(self):
        for arguments in ((0, 32, 0), (2048, 32, 0), (128, 256, 0), (128, 32, -1), (128, 32.0, 0)):
            with self.subTest(arguments=arguments), self.assertRaises(ValueError):
                resident_blocks('h100@v0', *arguments)
        with self.assertRaises(ValueError):
            persistent_grid('h100@v0', 0, 128, 32, 0)
        with self.assertRaises(ValueError):
            resident_blocks('h200@v0', 128, 32, 0)

    def test_occupancy_request_record(self):
        """The ELU width-8 build with min_blocks_per_sm 2 (kdsl_h100.py l1-31-elu-w8-occ): met, with its spill bytes."""
        binding = {'block_dim': [1024, 1, 1]}
        receipt = {'resources': {'reg_count': 32, 'stack_bytes': 16, 'static_smem_bytes': 0, 'local_bytes': 0}}
        record = requested_occupancy('h100@v0', receipt, binding, 2)
        self.assertEqual((record['blocks_per_sm'], record['met'], record['stack_bytes_per_thread']), (2, True, 16))
        unmet = requested_occupancy('h100@v0', {'resources': {**receipt['resources'], 'reg_count': 43}}, binding, 2)
        self.assertEqual((unmet['blocks_per_sm'], unmet['met']), (1, False))
        # Three 1,024-thread blocks exceed the 64 resident warps; 33 blocks exceed the 32 resident blocks.
        for block, blocks in ((1024, 3), (32, 33)):
            with self.subTest(block=block, blocks=blocks), self.assertRaises(ValueError):
                check_occupancy_request('h100@v0', {'block_dim': [block, 1, 1]}, blocks)
        check_occupancy_request('h100@v0', {'block_dim': [256, 1, 1]}, 8)


if __name__ == '__main__':
    unittest.main()
