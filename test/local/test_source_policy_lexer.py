"""The Rocq-aware source policy checks: no Admitted/admit (ci/check_admitted.py) and no axiom declarations
(ci/hardware_axioms.py), both lexed by ci/rocq_lexer.py."""
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from ci import check_admitted, hardware_axioms, rocq_lexer


def admitted(source):
    return [(line, token) for line, token, _ in check_admitted.admitted_in(source)]


def declared(source):
    return [(kind, name) for _, kind, name in hardware_axioms.declared_axioms(hardware_axioms.code_only(source))]


class LexerTests(unittest.TestCase):
    def test_nested_comments_and_strings_are_blanked_keeping_lines(self):
        source = 'A (* x (* "*)" *) y *) B "s (* t" C\nD'
        code = rocq_lexer.code_only(source)
        self.assertEqual(len(code), len(source))
        self.assertEqual(code.split(), ['A', 'B', 'C', 'D'])
        self.assertEqual(code.count('\n'), 1)

    def test_escaped_quote(self):
        self.assertEqual(rocq_lexer.code_only('"a "" Admitted." X').split(), ['X'])

    def test_unclosed_comment_or_string_rejected(self):
        for source in ('(* a', '(* a (* b *)', '"a', '(* "a *)'):
            with self.subTest(source=source), self.assertRaises(ValueError):
                rocq_lexer.code_only(source)

    def test_sentences_strip_bullets_and_selectors(self):
        code = 'Proof. - intros. + all: auto. { 2: exact x. } Qed.'
        self.assertEqual([text for _, text in rocq_lexer.sentences(code)],
                         ['Proof', 'intros', 'auto', 'exact x', 'Qed'])

    def test_sentence_end_needs_blank(self):
        self.assertEqual([text for _, text in rocq_lexer.sentences('exact M.x. Qed.')], ['exact M.x', 'Qed'])


class AdmittedTests(unittest.TestCase):
    # Failure mode 1 of the line grep: a line that starts with a comment and ends with one hid the code between.
    def test_code_between_comments_on_one_line_is_checked(self):
        self.assertEqual(admitted('Lemma l : True.\nProof.\n(* a *) Admitted. (* b *)\n'), [(3, 'Admitted')])
        self.assertEqual(admitted('Lemma l : True.\nProof. (* a *) admit. (* b *)\nAdmitted.'),
                         [(2, 'admit'), (3, 'Admitted')])

    def test_comment_closing_mid_line_then_code(self):
        self.assertEqual(admitted('(* a\n b *) Admitted.'), [(2, 'Admitted')])

    # Failure mode 2: identifiers named Admitted or admit are not the command or the tactic.
    def test_identifiers_named_admitted_are_not_flagged(self):
        source = ('Lemma l (Admitted : True) (admit : False) : True.\n'
                  'Proof. intros admit2. exact Admitted. Qed.\n'
                  'Lemma m : forall admit : nat, admit = admit.\nProof. intros admit. apply eq_refl. Qed.\n'
                  'Definition Admitted_count := 0. Definition x := M.admit.\n'
                  'Ltac admit_all := idtac "admit". Lemma n (h : True) : True. Proof. exact (h). Qed.')
        self.assertEqual(admitted(source), [])

    def test_comments_and_strings_are_ignored(self):
        self.assertEqual(admitted('(* Admitted. admit. *) Definition s := "Admitted. admit.". Qed.'), [])
        self.assertEqual(admitted('(* nested (* Admitted. *) admit. *)'), [])

    def test_admit_in_tactic_positions(self):
        cases = ['admit.', '- admit.', '+ admit.', '* admit.', 'all: admit.', '2: admit.', '{ admit. }',
                 'try admit.', 'split; admit.', 'split; [admit | auto].', 'first [ auto | admit ].',
                 'do 2 admit.', 'now admit.', '(admit).', 'auto || admit.', 'Ltac t := admit.',
                 'Local Ltac t := idtac; admit.', 'repeat (admit).']
        for case in cases:
            with self.subTest(case=case):
                self.assertEqual([token for _, token in admitted('Proof. ' + case + ' Qed.')], ['admit'])

    def test_admitted_needs_its_own_sentence(self):
        self.assertEqual(admitted('Proof.\n  - Admitted.'), [(2, 'Admitted')])
        self.assertEqual(admitted('Proof. exact Admitted. Qed.'), [])

    def test_library_tree(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'src/spec').mkdir(parents=True)
            (root / 'src/spec/A.v').write_text('Lemma a : True. Proof. exact I. Qed.\n')
            self.assertTrue(check_admitted.check_no_admitted(root))
            (root / 'src/spec/B.v').write_text('(* c *) Lemma b : True. (* d *)\n(* e *) Admitted. (* f *)\n')
            self.assertFalse(check_admitted.check_no_admitted(root))
            (root / 'src/spec/B.v').write_text('(* unclosed\n')
            self.assertFalse(check_admitted.check_no_admitted(root))


class DeclarationTests(unittest.TestCase):
    def test_axiom_forms(self):
        cases = {
            'Axiom a : nat.': ('Axiom', 'a'),
            'Axioms a b : nat.': ('Axioms', 'a'),
            'Local Axiom a : nat.': ('Axiom', 'a'),
            'Global Axiom a : nat.': ('Axiom', 'a'),
            '#[local] Axiom a : nat.': ('Axiom', 'a'),
            '#[ local , universes(polymorphic) ] Axiom a : nat.': ('Axiom', 'a'),
            'Polymorphic Axiom a : nat.': ('Axiom', 'a'),
            'Axiom (a : nat).': ('Axiom', 'a'),
            'Parameter a : nat.': ('Parameter', 'a'),
            'Local Parameter a : nat.': ('Parameter', 'a'),
            'Parameters a b : nat.': ('Parameters', 'a'),
            'Conjecture a : True.': ('Conjecture', 'a'),
            'Declare Instance i : C.': ('Declare Instance', 'i'),
            'Hypothesis h : False.': ('Hypothesis', 'h'),
            'Hypotheses h g : False.': ('Hypotheses', 'h'),
            'Variable v : nat.': ('Variable', 'v'),
            'Variables v w : nat.': ('Variables', 'v'),
            '#[local] Hypothesis h : False.': ('Hypothesis', 'h'),
            '- Axiom a : nat.': ('Axiom', 'a'),
        }
        for source, expected in cases.items():
            with self.subTest(source=source):
                self.assertEqual(declared(source), [expected])

    def test_section_variables_are_not_axioms(self):
        source = ('Section S.\n  Variable v : nat.\n  Hypothesis h : v = 0.\n  Context {A : Type}.\n'
                  '  Section T. Variables a b : nat. End T.\n  Hypotheses g k : True.\nEnd S.\n')
        self.assertEqual(declared(source), [])

    def test_hypothesis_after_the_section_ends(self):
        source = 'Section S.\nVariable v : nat.\nEnd S.\nHypothesis h : False.\n'
        self.assertEqual(hardware_axioms.declared_axioms(hardware_axioms.code_only(source)), [(4, 'Hypothesis', 'h')])

    def test_hypothesis_in_a_module_is_an_axiom(self):
        self.assertEqual(declared('Module M.\nHypothesis h : False.\nEnd M.'), [('Hypothesis', 'h')])
        self.assertEqual(declared('Module M.\nSection S. Variable v : nat. End S.\nEnd M.'), [])

    def test_axiom_in_a_section_is_still_an_axiom(self):
        self.assertEqual(declared('Section S. Axiom a : nat. End S.'), [('Axiom', 'a')])

    def test_module_alias_does_not_open_a_scope(self):
        self.assertEqual(declared('Module A := B.\nVariable v : nat.'), [('Variable', 'v')])

    def test_comments_strings_and_identifiers_are_ignored(self):
        source = ('(* Axiom a : nat. *) Definition s := "Axiom b : nat.".\n'
                  'Definition Axiom_count := 0. Lemma Parameter_ok : True. Proof. exact I. Qed.\n'
                  'Definition x := Hypothesis. Notation Variable := 0.')
        self.assertEqual(declared(source), [])

    def test_check_declarations_reports(self):
        with self.assertRaises(ValueError):
            hardware_axioms.check_declarations({'spec/Fake.v': hardware_axioms.code_only('#[local] Axiom a : nat.')})
        hardware_axioms.check_declarations({'spec/Fake.v': hardware_axioms.code_only('Section S. Variable a : nat. End S.')})


if __name__ == '__main__':
    unittest.main()
