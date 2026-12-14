"""Level 3 tuner, beam.py tied rounds (#1445): a member whose check was inherited from a tied sample is never
launched without a build.

Reproduces the GH200 #30 crash (KCERT_L3_TIED_GROUPS=600): a round whose candidate union is over TIED_GROUPS builds
and checks a few members of each signature, and the other members inherit the worst sample's check without a
build. The assembled configuration (470 groups, under the gate) was then re-evaluated untied, so every passing
group was timed on its own, the unbuilt members included: KeyError in engine.launcher, raised from _measure.

CPU only: a fake executor whose launcher raises KeyError for an unbuilt kernel, as engine.Executor.launcher does,
and whose compile_all refuses to run inside a GPU phase, as engine.Executor.compile_all does.
"""
import contextlib
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
TUNER = ROOT / 'bench/kernelbench/l3'
for path in (str(ROOT), str(TUNER)):
    if path not in sys.path:
        sys.path.insert(0, path)

import beam  # noqa: E402
import runner as R  # noqa: E402


class Kernel:
    def __init__(self, key):
        self._key = key

    def key(self):
        return self._key


class FakeExecutor:
    """Each group lowers to one kernel; `shared` gives every group of a signature the same kernel key (an RNN's
    timesteps: same text, different storages), otherwise each group's key is its own (#30: different texts)."""

    def __init__(self, shared=False, failing=()):
        self.shared, self.failing = shared, set(failing)
        self.builds, self.compiled = {}, {}
        self.built_groups, self.checked, self.timed = [], [], []

    def kernel_key(self, group):
        return f"k-{group['plan']['kind']}" if self.shared else f"k-{group['first']}-{group['plan']['kind']}"

    def group_lowering(self, group):
        return [Kernel(self.kernel_key(group))], {}

    def group_bytes(self, group, seen):
        return 0, set()

    def compile_all(self, kernels):
        todo = [k for k in kernels if k.key() not in self.builds and k.key() not in self.compiled]
        if todo and R.gpu_phase_active():
            raise RuntimeError('precompile every kernel before entering a GPU phase')
        for k in todo:
            self.compiled[k.key()] = object()
        return {k.key(): self.builds.get(k.key(), self.compiled.get(k.key())) for k in kernels}

    def build_all(self, kernels):
        self.compile_all(kernels)
        for k in kernels:
            if k.key() in self.compiled:
                self.builds[k.key()] = self.compiled.pop(k.key())
        return {k.key(): self.builds[k.key()] for k in kernels}

    def allocate_workspaces(self, workspaces):
        pass

    def evict_workspaces(self, keep):
        pass

    def check_group(self, group, run):
        self.checked.append(group['first'])
        if group['first'] in self.failing:
            return {'passed': False, 'error_over_tolerance': 2.0}
        return {'passed': True, 'error_over_tolerance': 0.0}

    def launcher(self, kernels):
        return [self.builds[k.key()] for k in kernels]        # KeyError for an unbuilt kernel, as engine's

    @contextlib.contextmanager
    def preserved(self, groups):
        yield

    def time(self, live):
        self.timed.extend(live)
        return {k: 1.0 for k in live}


@contextlib.contextmanager
def fake_phase(what='gpu'):
    if R.gpu_phase_active():
        yield
        return
    R._PHASE.active = True
    try:
        yield
    finally:
        R._PHASE.active = False


def group(first, kind='p'):
    return {'first': first, 'count': 1, 'plan': {'kind': kind}}


class TiedSampling(unittest.TestCase):
    def setUp(self):
        self.saved = (beam.TIED_GROUPS, beam.TIED_CHECKS, beam.TIED_SAMPLES, beam.signature, R.gpu_phase)
        # 12 groups of one signature over a gate of 8: 9 checked samples (0..8, then the last, 11), so 9 and 10
        # inherit their check; the tied timing samples (0, 4, 8) are built
        beam.TIED_GROUPS, beam.TIED_CHECKS, beam.TIED_SAMPLES = 8, 9, 3
        beam.signature = lambda ex, g: g['plan']['kind']
        R.gpu_phase = fake_phase

    def tearDown(self):
        beam.TIED_GROUPS, beam.TIED_CHECKS, beam.TIED_SAMPLES, beam.signature, R.gpu_phase = self.saved

    def test_untied_reevaluation_builds_inherited_members(self):
        ex = FakeExecutor()
        search = beam.Search(ex, [])
        union = [group(i) for i in range(12)]
        search.evaluate([union])                         # tied: sampled checks, tied timing
        inherited = [i for i in range(12) if search.checks[beam.engine.group_key(group(i))].get('sampled')]
        self.assertEqual(inherited, [9, 10])
        self.assertTrue(all(search.cost[beam.engine.group_key(group(i))] == 1.0 for i in range(12)))
        # the assembled configuration: 4 groups, under the gate, two of them never built (the #30 crash)
        assembled = [group(i) for i in (3, 8, 9, 11)]
        ex.timed.clear()
        search.evaluate([assembled])
        for i in (3, 8, 9, 11):
            key = beam.engine.group_key(group(i))
            self.assertTrue(search.checks[key]['passed'])
            self.assertNotIn('sampled', search.checks[key])  # 9 is now checked on its own
            self.assertIn(key, ex.timed)                      # and timed on their own
        self.assertEqual(search.total(assembled), 4.0)
        self.assertEqual(ex.checked.count(9), 1)

    def test_tied_round_times_only_built_members(self):
        beam.TIED_CHECKS = 4          # checked samples 0, 3, 6, 9 and 11; timing samples 0, 4, 8 (4, 8 unbuilt)
        ex = FakeExecutor()
        search = beam.Search(ex, [])
        search.evaluate([[group(i) for i in range(12)]])
        self.assertEqual(search.checks[beam.engine.group_key(group(8))].get('sampled'), 5)
        self.assertEqual(ex.timed, [beam.engine.group_key(group(0))])
        self.assertTrue(all(search.cost[beam.engine.group_key(group(i))] == 1.0 for i in range(12)))

    def test_shared_kernels_keep_their_inherited_checks(self):
        ex = FakeExecutor(shared=True)                 # an RNN: one kernel text for the whole signature
        search = beam.Search(ex, [])
        search.evaluate([[group(i) for i in range(12)]])
        checked = list(ex.checked)
        search.evaluate([[group(i) for i in (3, 8, 9, 11)]])
        self.assertEqual(ex.checked, checked)           # launchable as they are: nothing rebuilt or re-checked
        self.assertEqual(search.checks[beam.engine.group_key(group(9))].get('sampled'), 10)
        self.assertEqual(search.total([group(i) for i in (3, 8, 9, 11)]), 4.0)

    def test_failing_member_checked_on_its_own(self):
        ex = FakeExecutor(failing=(9,))                 # member 9 inherits a pass, but fails when checked itself
        search = beam.Search(ex, [])
        search.evaluate([[group(i) for i in range(12)]])
        self.assertTrue(search.checks[beam.engine.group_key(group(9))]['passed'])
        search.evaluate([[group(i) for i in (3, 9, 11)]])
        self.assertFalse(search.checks[beam.engine.group_key(group(9))]['passed'])
        self.assertEqual(search.total([group(i) for i in (3, 9, 11)]), float('inf'))


if __name__ == '__main__':
    unittest.main()
