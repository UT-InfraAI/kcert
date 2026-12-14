"""Reject incomplete audits and mathematical exceptions outside numerical scope."""
import copy
import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch
from types import SimpleNamespace

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from ci import floating_foundations as audit
from ci.check_assumptions import strict_output_closed


class DependencyAuditTests(unittest.TestCase):
    def setUp(self):
        self.name = 'Kcert.Spec.numerics.Reference.correct'
        self.axiom = 'Classical_Prop.classic'
        self.type = 'forall P : Prop, P \\/ ~ P'
        self.results = {self.name: [self.axiom]}
        self.axioms = {self.axiom: self.type}
        self.body = 'Axioms:\n' + self.axiom + ' : ' + self.type

    def output(self, body=None):
        return audit.BEGIN + self.name + '\n' + (body or self.body) + '\n' + audit.END + self.name + '\n'

    def check(self, output):
        return audit.validate_output(output, self.results, self.axioms)

    def test_exact_dependencies_and_types_accepted(self):
        self.assertEqual(self.check(self.output()), {self.name: self.axioms})
        wrapped = 'Axioms:\n' + self.axiom + ' : forall P : Prop,\n  P \\/ ~ P'
        self.assertEqual(self.check(self.output(wrapped)), {self.name: self.axioms})

    def test_closed_result_accepted_only_when_registered_closed(self):
        output = self.output('Closed under the global context')
        self.assertEqual(audit.validate_output(output, {self.name: []}, self.axioms), {self.name: {}})
        with self.assertRaises(ValueError):
            self.check(output)

    def test_unreviewed_axiom_rejected(self):
        with self.assertRaises(ValueError):
            self.check(self.output(self.body + '\nGPU.correct : False'))

    def test_changed_axiom_type_rejected(self):
        with self.assertRaises(ValueError):
            self.check(self.output('Axioms:\n' + self.axiom + ' : False'))

    def test_missing_dependency_rejected(self):
        with self.assertRaises(ValueError):
            self.check(self.output('Axioms:'))

    def test_duplicate_and_unknown_results_rejected(self):
        for output in [self.output() * 2, self.output().replace(self.name, 'Flocq.Unknown')]:
            with self.subTest(output=output), self.assertRaises(ValueError):
                self.check(output)

    def test_truncated_or_malformed_output_rejected(self):
        for output in ['', self.output().split(audit.END)[0], self.output().replace(audit.END, audit.BEGIN),
                       self.output(self.body + '\nextra'), self.output(self.body.replace('Prop', '...')),
                       'unexpected\n' + self.output(), self.output() + 'unexpected\n']:
            with self.subTest(output=output), self.assertRaises(ValueError):
                self.check(output)

    def test_duplicate_axiom_rejected(self):
        with self.assertRaises(ValueError):
            self.check(self.output(self.body + '\n' + self.axiom + ' : ' + self.type))

    def test_mathematical_axiom_still_fails_strict_group(self):
        self.assertTrue(strict_output_closed('Closed under the global context\n', 1))
        self.assertFalse(strict_output_closed('Closed under the global context\n' + self.body, 1))
        self.assertFalse(strict_output_closed(self.body, 1))
        self.assertFalse(strict_output_closed('', 0))


class RegistryCoverageTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix='kdsl-foundations-')
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        for name, content in [('_CoqProject', '-Q src/spec Kcert.Spec\n'),
                              ('src/spec/numerics/Reference.v', 'Definition value := 0.\nTheorem correct : True. Proof. exact I. Qed.\n'),
                              ('test/check_statement_assumptions.v', 'Print Assumptions Original.strict.\n'),
                              ('docs/toolchain_pins.json', json.dumps({'tools': {'rocq': '9.1.1', 'flocq': '4.2.2'}}))]:
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content)
        self.policy = {'schema': 'kcert.floating-foundations/v1',
                       'library': {'package': 'coq-flocq', 'version': '4.2.2', 'version_number': 40202},
                       'strict_audit_sha256': audit.digest(self.root / 'test/check_statement_assumptions.v'),
                       'modules': {'src/spec/numerics/Reference.v': 'Kcert.Spec.numerics.Reference'},
                       'axioms': {}, 'results': {'Kcert.Spec.numerics.Reference.value': [],
                                                'Kcert.Spec.numerics.Reference.correct': []}}
        self.source = 'Goal Flocq_version = 40202%N. Proof. vm_compute. reflexivity. Qed.\n' + ''.join(
            'Print Assumptions ' + name + '.\n' for name in self.policy['results'])

    def check(self, policy=None, source=None):
        return audit.validate_registry(self.root, policy or self.policy, source or self.source)

    def test_complete_declarations_accepted(self):
        self.assertEqual(set(self.check()), set(self.policy['results']))

    def test_new_theorem_and_proof_valued_definition_require_entries(self):
        path = self.root / 'src/spec/numerics/Reference.v'
        original = path.read_text()
        for declaration in ['Lemma added : True. Proof. exact I. Qed.',
                            'Definition witness : True. Proof. exact I. Defined.']:
            path.write_text(original + declaration)
            with self.subTest(declaration=declaration), self.assertRaises(ValueError):
                self.check()

    def test_unregistered_source_rejected(self):
        (self.root / 'src/spec/numerics/Hidden.v').write_text('Definition hidden := 0.')
        with self.assertRaises(ValueError):
            self.check()

    def test_strict_results_cannot_move_into_exception(self):
        path = self.root / 'test/check_statement_assumptions.v'
        path.write_text('')
        with self.assertRaises(ValueError):
            self.check()
        policy = copy.deepcopy(self.policy)
        policy['strict_audit_sha256'] = audit.digest(path)
        policy['results']['Kcert.Core.strict'] = []
        with self.assertRaises(ValueError):
            self.check(policy, self.source + 'Print Assumptions Kcert.Core.strict.\n')

    def test_duplicate_missing_or_unknown_audit_entry_rejected(self):
        for source in [self.source + self.source, self.source.split('Print Assumptions')[0],
                       self.source + 'Print Assumptions Flocq.Unknown.\n']:
            with self.subTest(source=source), self.assertRaises(ValueError):
                self.check(source=source)

    def test_version_pin_and_compiled_assertion_required(self):
        for field, value in [('rocq', '9.2.0'), ('flocq', '4.2.3')]:
            (self.root / 'docs/toolchain_pins.json').write_text(json.dumps({'tools': {'rocq': '9.1.1', 'flocq': '4.2.2', field: value}}))
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.check()
        (self.root / 'docs/toolchain_pins.json').write_text(json.dumps({'tools': {'rocq': '9.1.1', 'flocq': '4.2.2'}}))
        with self.assertRaises(ValueError):
            self.check(source=self.source.replace('40202%N', '40203%N'))

    def test_nested_module_cannot_bypass_name_coverage(self):
        path = self.root / 'src/spec/numerics/Reference.v'
        path.write_text(path.read_text() + 'Module Hidden. Definition extra := 0. End Hidden.')
        with self.assertRaises(ValueError):
            self.check()

    def test_nested_comments_do_not_create_false_entries(self):
        path = self.root / 'src/spec/numerics/Reference.v'
        path.write_text(path.read_text() + '(* Definition fake := 0. (* Lemma nested : True. *) *)')
        self.check()

    def test_unused_global_axiom_rejected(self):
        path = self.root / 'src/spec/numerics/Reference.v'
        path.write_text(path.read_text() + 'Axiom unused_device_claim : True.')
        with self.assertRaises(ValueError):
            self.check()

    def prepare_live_checker(self):
        (self.root / 'ci').mkdir()
        (self.root / 'ci/floating_foundation_policy.json').write_text(json.dumps(self.policy))
        (self.root / 'test/check_floating_assumptions.v').write_text(self.source)

    def test_missing_compiler_fails_closed(self):
        self.prepare_live_checker()
        with patch.object(audit.shutil, 'which', return_value=None), patch('builtins.print'):
            self.assertFalse(audit.check_floating_assumptions(self.root))
        report = json.loads((self.root / 'outputs/ci/floating_foundation_report.json').read_text())
        self.assertEqual(report['error'], 'Proof compiler unavailable')

    def test_running_compiler_version_mismatch_rejected(self):
        self.prepare_live_checker()
        with patch.object(audit.shutil, 'which', return_value='/tools/rocq'), \
                patch.object(audit.subprocess, 'run', return_value=SimpleNamespace(returncode=0, stdout='The Rocq Prover, version 9.2.0')), \
                patch('builtins.print'):
            self.assertFalse(audit.check_floating_assumptions(self.root))
        report = json.loads((self.root / 'outputs/ci/floating_foundation_report.json').read_text())
        self.assertIn('Running proof compiler differs', report['error'])

    def test_failure_overwrites_old_success_report(self):
        report = self.root / 'outputs/ci/floating_foundation_report.json'
        report.parent.mkdir(parents=True)
        report.write_text('{"passed": true}')
        with patch('builtins.print'):
            self.assertFalse(audit.check_floating_assumptions(self.root))
        self.assertFalse(json.loads(report.read_text())['passed'])


if __name__ == '__main__':
    unittest.main()
