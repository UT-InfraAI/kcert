#!/usr/bin/env python3
"""Bench target selection (#568): the default reproduces the A100 / GPU 1 literals; the environment selects others."""
import json
import os
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from runtime import profiles  # noqa: E402

ENVIRONMENT = ('KCERT_PROFILE', 'KCERT_BENCH_DEVICE', 'KCERT_BENCH_LOCK', 'KCERT_BENCH_TARGET', 'CUDA_VISIBLE_DEVICES')


def describe(**overrides):
    """`bench/common/target.py json` in a fresh process with only the given selection variables."""
    env = {k: v for k, v in os.environ.items() if k not in ENVIRONMENT}
    env.update(overrides)
    result = subprocess.run([sys.executable, str(ROOT / 'bench/common/target.py'), 'json'], env=env, cwd='/',
                            capture_output=True, text=True)
    return result.returncode, (json.loads(result.stdout) if result.returncode == 0 else result.stderr)


class BenchTargetTest(unittest.TestCase):
    def test_default_profile_and_env_selection(self):
        dev = 'cuda-uuid:' + 'a' * 32
        code, values = describe(KCERT_BENCH_DEVICE=dev)
        self.assertEqual(code, 0, values)
        self.assertEqual(values, {'profile': 'a100@v0', 'family': 'A100', 'sm': 'sm_80', 'arch': '-arch=sm_80',
                                  'compute_capability': [8, 0], 'device_name': 'A100',
                                  'device': dev,
                                  'lock': f'/tmp/kcert-a100-v0-{"a" * 12}-timing.lock'})

    def test_default_follows_the_runtime_profile(self):
        from bench.common import target
        description = profiles.profile(profiles.DEFAULT_PROFILE)
        self.assertEqual(target.PROFILE, profiles.DEFAULT_PROFILE)
        self.assertEqual(target.SM, description['sm_target'])
        self.assertEqual(target.PTX_FEATURE, description['ptx_feature'])
        self.assertEqual(list(target.COMPUTE_CAPABILITY), description['device']['compute_capability'])
        self.assertTrue(target.device_matches((8, 0), 'NVIDIA A100 80GB PCIe'))
        self.assertFalse(target.device_matches((9, 0), 'NVIDIA H100 80GB HBM3'))
        self.assertFalse(target.device_matches((8, 0), 'NVIDIA A30'))
        with self.assertRaisesRegex(ValueError, 'resident benchmark requires the admitted A100 profile'):
            target.require_device((8, 6), 'NVIDIA A100', ValueError, 'resident benchmark')

    def test_environment_selects_device_and_lock(self):
        code, values = describe(KCERT_BENCH_DEVICE='cuda-uuid:' + '0' * 32, KCERT_BENCH_LOCK='/tmp/other.lock')
        self.assertEqual(code, 0, values)
        self.assertEqual((values['device'], values['lock']), ('cuda-uuid:' + '0' * 32, '/tmp/other.lock'))

    def test_compiler_target_is_per_architecture_by_default(self):
        env = {k: v for k, v in os.environ.items() if k not in ENVIRONMENT}
        program = 'from bench.common import target; print(target.TARGET_DEVICE)'

        def target_device(**overrides):
            return subprocess.run([sys.executable, '-c', program], env={**env, **overrides}, cwd=str(ROOT),
                                  capture_output=True, text=True)
        self.assertEqual(target_device().stdout.strip(), 'cuda-arch:a100@v0')
        self.assertEqual(target_device(KCERT_BENCH_TARGET='device', KCERT_BENCH_DEVICE='cuda-uuid:' + '1' * 32).stdout.strip(),
                         'cuda-uuid:' + '1' * 32)
        self.assertNotEqual(target_device(KCERT_BENCH_TARGET='card').returncode, 0)

    def test_unknown_profile_and_malformed_device_are_refused(self):
        code, error = describe(KCERT_PROFILE='b200@v0')
        self.assertNotEqual(code, 0)
        self.assertIn('unknown target profile', error)
        code, error = describe(KCERT_BENCH_DEVICE='GPU-1')
        self.assertNotEqual(code, 0)
        self.assertIn('malformed bench device', error)

    def test_pinned_driver_and_toolkit(self):
        from bench.common import target
        pins = json.loads((ROOT / 'docs/toolchain_pins.json').read_text())
        self.assertEqual(target.pinned_driver(pins), pins['tools']['cuda_driver'])
        toolkit = target.toolkit(ROOT / 'docs/toolchain_pins.json')
        self.assertEqual((toolkit['profile'], toolkit['cuda'], toolkit['ptxas_version']), ('a100@v0', '12.3', '12.3.107'))
        if 'ptxas' in toolkit['paths']:
            self.assertEqual(Path(toolkit['nvcc']).parent, Path(toolkit['paths']['ptxas']).parent)


if __name__ == '__main__':
    unittest.main()
