"""The strict audit admits no axioms, and the library declares none: hardware functions are a parameter (#370, #383)."""
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from ci.check_assumptions import strict_output_closed
from ci import hardware_axioms

CLOSED = 'Closed under the global context'
SYMBOLS = 'Axioms:\nHardwareArithmetic.hw_rcp : BinNums.Z -> BinNums.Z\nHardwareArithmetic.hw_ex2 : BinNums.Z -> BinNums.Z'


class StrictAuditTests(unittest.TestCase):
    def test_closed_outputs_accepted(self):
        self.assertTrue(strict_output_closed('\n'.join([CLOSED, CLOSED]), 2))

    def test_any_axiom_rejected(self):
        for body in (SYMBOLS, 'Axioms:\nClassical_Prop.classic : forall P : Prop, P \\/ ~ P'):
            with self.subTest(body=body):
                self.assertFalse(strict_output_closed('\n'.join([CLOSED, body]), 1))

    def test_count_mismatch_rejected(self):
        self.assertFalse(strict_output_closed(CLOSED, 2))
        self.assertFalse(strict_output_closed('', 0))


class DeclarationTests(unittest.TestCase):
    def test_policy_is_the_hardware_hypothesis(self):
        policy = hardware_axioms.load_policy(ROOT)
        self.assertEqual(policy['schema'], 'kcert.hardware-hypothesis/v2')
        # Every profile names its instance, and each instance has a profile-parametric form (#561).
        names = {name.split('.')[-1] for name in policy['hypotheses']}
        self.assertLessEqual({'fp32_approx_instructions_conformance', 'a100_fp32_approx_instructions_conformance',
                              'mma_tf32_numerical_conformance', 'a100_mma_tf32_numerical_conformance',
                              'mma_tf32_native_responds_at', 'mma_tf32_native_responds'}, names)
        self.assertIn('a100-fp32-approx-instructions/v1', policy['profiles'])
        self.assertIn('a100-mma-f32-tf32-m16n8k8-envelope/v1', policy['profiles'])

    def test_library_declares_no_axioms(self):
        hardware_axioms.check_declarations(hardware_axioms.library_sources(ROOT))

    def test_axiom_declaration_detected(self):
        with self.assertRaises(ValueError):
            hardware_axioms.check_declarations({'spec/Fake.v': hardware_axioms.code_only('Axiom real : nat.')})

    def test_code_only_ignores_comments_and_strings(self):
        source = '(* Axiom fake : nat. *)\nDefinition s := "(* Axiom x : nat. *)".\nAxiom real : nat.'
        self.assertEqual([name for _, _, name in hardware_axioms.declared_axioms(hardware_axioms.code_only(source))], ['real'])


if __name__ == '__main__':
    unittest.main()
