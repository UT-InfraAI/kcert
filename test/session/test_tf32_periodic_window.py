"""Checked pre-rounded window schedules through the public pass and native emitter."""
import re
import unittest

from bench.export.l1 import export_l1_kernel
from bench.kernelbench.l1.conv.conv_standard import prerounded
from bench.kernelbench.l1.conv.conv_standard.workload import Conv
from kcert import Rejected

PERIODIC = 'contraction.tf32_window_prerounded_periodic'


def session_for(shape):
    exported = export_l1_kernel(prerounded.conv_source(shape), prerounded.conv_contract(shape),
                                name='window_table', stage_id='conv', policy='a100-tf32-mma/v1')
    return exported.open_session(target='a100@v0', device='test-window-table')


def lower(session, request):
    return session.lower('conv', request, grid=432, policy='a100-tf32-mma/v1')


class PeriodicWindowTests(unittest.TestCase):
    def test_window_table_and_publication(self):
        session = session_for(Conv(5120, 512, 512, (28, 28), (3, 3), padding=(1, 1)))
        for schedule in (prerounded.PASS, PERIODIC):
            with self.subTest(schedule=schedule):
                lowered = lower(session, schedule)
                emission = lowered.emit_one('conv').decode()
                self.assertEqual(lowered.emission_assurance('conv')['label'], 'async-sync-proved')
                # Table-free async-sync-proved composite uses far less dynamic SMEM than legacy (85876 / 67636)
                m_smem = re.search(r'// kcert\.dynamic_smem_bytes = (\d+)\n', emission)
                self.assertIsNotNone(m_smem)
                self.assertLess(int(m_smem.group(1)), 67636)
                # Flag test on last elements of x (4014080) and w (2359296) against 1.0f (0x3f800000 = 1065353216)
                self.assertIn('value = 4014080 : index', emission)
                self.assertIn('value = 2359296 : index', emission)
                self.assertIn('value = 1065353216 : i32', emission)
                self.assertIn('nvvm.cp.async.shared.global', emission)
                self.assertIn('nvvm.mma.sync', emission)
                self.assertNotIn('bar.warp', emission)

    def test_no_space_saving_refused(self):
        # With 27 terms the full table holds 32 words, fewer than the 48-word period.
        session = session_for(Conv(128, 128, 3, (28, 28), (3, 3), padding=(1, 1)))
        lower(session, prerounded.PASS)
        with self.assertRaises(Rejected):
            lower(session, PERIODIC)

    def test_nonunit_horizontal_dilation_refused(self):
        shape = Conv(128, 128, 64, (28, 28), (3, 3), padding=(1, 2), dilation=(1, 2))
        session = session_for(shape)
        with self.assertRaises(Rejected):
            lower(session, PERIODIC)
