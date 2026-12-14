"""Shared publication, input consistency, and fail-closed comparison regressions."""
import concurrent.futures
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from ci import audit_cache, audit_inputs, audit_compare, check_assumptions


class SharedCacheTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.root = Path(self.temporary.name)
        (self.root / '_CoqProject').write_text('-Q lib Kcert.Lib\n')
        (self.root / 'lib').mkdir()
        (self.root / 'lib/A.v').write_text('Lemma a : True. Proof. exact I. Qed.\n')
        (self.root / 'lib/A.vo').write_bytes(b'fixture object')
        self.shared = self.root / 'shared'
        self.environment = patch.dict(os.environ, {'KCERT_AUDIT_CACHE': str(self.shared)})
        self.environment.start()

    def tearDown(self):
        self.environment.stop()
        self.temporary.cleanup()

    def context(self):
        return audit_cache.Context(self.root, compiler='rocq')

    def test_publish_is_explicit_and_exception_discards(self):
        key = 'a' * 64
        with audit_cache.staging(self.root):
            self.context().write_entry(key, 'unpublished\n')
            self.assertEqual(self.context().read_entry(key), 'unpublished\n')
        self.assertIsNone(self.context().read_entry(key))
        with audit_cache.staging(self.root) as publish:
            self.context().write_entry(key, 'checked\n')
            publish()
        self.assertEqual(self.context().read_entry(key), 'checked\n')
        with self.assertRaises(RuntimeError):
            with audit_cache.staging(self.root):
                self.context().write_entry('b' * 64, 'incomplete\n')
                raise RuntimeError('input changed')
        self.assertIsNone(self.context().read_entry('b' * 64))
        self.assertEqual(list((self.root / 'outputs/audit-staging').iterdir()), [])

    def test_concurrent_publish_and_corruption(self):
        ctx, key = self.context(), 'c' * 64
        with concurrent.futures.ThreadPoolExecutor(max_workers=8) as pool:
            list(pool.map(lambda _: self.context().write_entry(key, 'same bytes\n'), range(32)))
        self.assertEqual(ctx.read_entry(key), 'same bytes\n')
        ctx.entry_path(key).write_text('truncated')
        self.assertIsNone(ctx.read_entry(key))
        self.assertFalse(list(self.shared.rglob('.entry-*')))

    def test_changed_input_rejects_run_and_does_not_publish(self):
        def run(root):
            self.context().write_entry('d' * 64, 'old inputs\n')
            (root / 'lib/A.vo').write_bytes(b'changed during the audit')
            return True
        with patch.object(audit_inputs, 'audit_toolchain', return_value='toolchain'), \
             patch.object(check_assumptions, '_check_cached', side_effect=run):
            self.assertFalse(check_assumptions.check_cached(self.root))
        self.assertIsNone(self.context().read_entry('d' * 64))

    def test_identical_failed_verdicts_do_not_pass_comparison(self):
        (self.root / 'outputs/ci').mkdir(parents=True)
        outputs = {'statement': 'Closed under the global context', 'division': 'Closed under the global context'}
        passed = {'statement': False, 'division': True, 'floating': True, 'hardware': True}
        reports = {name: {} for name in audit_compare.REPORTS}
        with patch.object(audit_compare, 'ROOT', self.root), \
             patch.object(audit_inputs, 'snapshot', return_value={'stable': True}), \
             patch.object(check_assumptions, 'check_statement_hash', return_value=True), \
             patch.object(audit_compare, 'full_mode', return_value=(outputs, {}, passed, reports)), \
             patch.object(audit_compare, 'cached_mode', return_value=({k: [v] for k, v in outputs.items()}, {}, passed, reports)):
            self.assertFalse(audit_compare.compare())
        evidence = json.loads((self.root / 'outputs/ci/audit_equivalence.json').read_text())
        self.assertTrue(evidence['equivalent'])
        self.assertFalse(evidence['all_passed'])
        self.assertFalse(evidence['passed'])

    def test_startup_script_disables_reuse(self):
        (self.root / '.coqrc').write_text('Load "external".\n')
        with patch.object(Path, 'home', return_value=self.root), \
             patch.dict(os.environ, {'XDG_CONFIG_HOME': str(self.root / '.config')}):
            with self.assertRaises(audit_inputs.Uncacheable):
                audit_inputs.audit_toolchain('rocq')


if __name__ == '__main__':
    unittest.main()
