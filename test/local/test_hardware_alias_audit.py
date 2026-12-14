"""The hardware audit finds a premise that a statement reaches without naming it (#1694).

Each test builds a small scratch library in a temporary directory and runs the whole audit on it."""
import json
import shutil
import subprocess
import tempfile
import unittest
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from ci import hardware_axioms

COMPILER = shutil.which("rocq")
PREMISE = "Kcert.Spec.Premise.device_premise"
HEADER = "From Kcert.Spec Require Import Premise.\n"
PROOF = "Proof. intros; exact I. Qed.\n"
# Statements that assume the premise without printing its name: (source, the unlisted constants).
HIDDEN = {
    "definition": ("Definition alias n := device_premise n.\nTheorem t : forall n, alias n -> True.\n" + PROOF, ["t"]),
    "chain of definitions": ("Definition one n := device_premise n.\nDefinition two n := one n /\\ True.\n"
                             "Theorem t : forall n, two n -> True.\n" + PROOF, ["t"]),
    "record field": ("Record bundle n : Prop := { field : device_premise n }.\n"
                     "Theorem t : forall n, bundle n -> True.\n" + PROOF, ["field", "t"]),
    "class": ("Class Device (n : nat) : Prop := device : device_premise n.\n"
              "Theorem t `{Device 1} : True.\n" + PROOF, ["device", "t"]),
    "inductive": ("Inductive holds n : Prop := holds_intro : device_premise n -> holds n.\n"
                  "Theorem t : forall n, holds n -> True.\n" + PROOF, ["holds_ind", "holds_rec", "holds_rect", "holds_sind", "t"]),
    "section variable": ("Section S.\nVariable n : nat.\nLet alias := device_premise n.\nHypothesis h : alias.\n"
                         "Theorem t : True.\nProof using h. exact I. Qed.\nEnd S.\n", ["t"]),
    "notation": ("Notation \"'DEVICE' n\" := (device_premise n) (at level 10).\n"
                 "Theorem t : forall n, DEVICE n -> True.\n" + PROOF, ["t"]),
    "theorem declared as a definition": ("Definition t : forall n, device_premise n -> True.\n" + PROOF, ["t"]),
    "theorem declared as an example": ("Example t : forall n, device_premise n -> True.\n" + PROOF, ["t"]),
    "instance": ("Definition alias n := device_premise n.\nClass C (n : nat) : Prop := c : True.\n"
                 "#[export] Instance t n : alias n -> C n.\n" + PROOF, ["t"]),
    "opaque alias": ("Definition alias n := device_premise n.\nGlobal Opaque alias.\n"
                     "Theorem t : forall n, alias n -> True.\n" + PROOF, ["t"]),
    "inner module": ("Module Inner.\nDefinition alias n := device_premise n.\nEnd Inner.\n"
                     "Theorem t : forall n, Inner.alias n -> True.\n" + PROOF, ["t"]),
    "module alias": ("Module A := Premise.\nDefinition alias n := A.device_premise n.\n"
                     "Theorem t : forall n, alias n -> True.\n" + PROOF, ["t"]),
    "module alias of an inductive": ("Module B.\nInductive holds n : Prop := holds_intro : device_premise n -> holds n.\nEnd B.\n"
                                     "Module A := B.\nTheorem t : forall n, A.holds n -> True.\n" + PROOF,
                                     [m + ".holds_" + s for m in "AB" for s in ("ind", "rec", "rect", "sind")] + ["t"]),
}
# The printed statement names the premise: section variables are generalized, and notations are not imported.
PRINTED = ("section variable", "notation")


@unittest.skipUnless(COMPILER and shutil.which("ocamlfind"), "needs rocq and ocamlfind")
class HiddenPremiseTests(unittest.TestCase):
    def audit(self, source, **tables):
        """(passed, report) of the audit on a library whose file core/Use.v is source."""
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            files = {
                "_CoqProject": "-Q src/spec Kcert.Spec\n-Q src/core Kcert.Core\n",
                "src/spec/Premise.v": "Definition device_premise (n : nat) : Prop := n = 0.\n",
                "src/core/Use.v": HEADER + source,
                "test/check_hardware_assumptions.v": f"Require {PREMISE.rpartition('.')[0]}.\nPrint Assumptions {PREMISE}.\n",
                "ci/floating_foundation_policy.json": json.dumps({"axioms": {}}),
                "ci/hardware_hypothesis_policy.json": json.dumps({
                    "schema": "kcert.hardware-hypothesis/v2", "profiles": {"p": [PREMISE]}, "hypotheses": {PREMISE: ""},
                    "modules": {"src/spec/Premise.v": "Kcert.Spec.Premise"}, "results": {PREMISE: []},
                    "hypothesis_statements": {}, "kernel_statements": {}, "kernel_mentions": {}, **tables})}
            for path, text in files.items():
                (root / path).parent.mkdir(parents=True, exist_ok=True)
                (root / path).write_text(text)
            for path in ("src/spec/Premise.v", "src/core/Use.v"):
                subprocess.run([COMPILER, "compile", "-Q", "src/spec", "Kcert.Spec", "-Q", "src/core", "Kcert.Core", path],
                               cwd=root, check=True, capture_output=True, text=True)
            with redirect_stdout(StringIO()):
                passed = hardware_axioms.check_hardware_assumptions(root)
            return passed, json.loads((root / "outputs/ci/hardware_hypothesis_report.json").read_text())

    def test_hidden_premise_must_be_listed(self):
        for name, (source, constants) in HIDDEN.items():
            with self.subTest(name):
                passed, report = self.audit(source)
                self.assertFalse(passed)
                printed = {"Kcert.Core.Use.t": ["device_premise"]} if name in PRINTED else {}
                if not printed:
                    self.assertIn("behind definitions", report["error"])
                listed = {} if printed else {"Kcert.Core.Use." + c: ["device_premise"] for c in constants}
                passed, report = self.audit(source, hypothesis_statements=printed, kernel_statements=listed)
                self.assertTrue(passed, report.get("error"))

    def test_mention_must_be_listed_too(self):
        source = "Definition f n (_ : device_premise n) := n.\n"
        self.assertFalse(self.audit(source)[0])
        self.assertTrue(self.audit(source, kernel_mentions={"Kcert.Core.Use.f": ["device_premise"]})[0])

    def test_unrelated_statement_passes(self):
        # A same-named definition of another module, and a proof that uses the premise, state nothing.
        source = ("Module Other.\nDefinition alias (n : nat) := n = n.\nEnd Other.\nDefinition alias n := device_premise n.\n"
                  "Theorem t : forall n, Other.alias n -> True.\nProof. intros n _; assert (device_premise 0) by reflexivity; exact I. Qed.\n")
        passed, report = self.audit(source)
        self.assertTrue(passed, report.get("error"))

    def test_stale_entry_rejected(self):
        self.assertFalse(self.audit("Definition d := 1.\n", kernel_statements={"Kcert.Core.Use.d": ["device_premise"]})[0])

    def test_include_rejected(self):
        # Include copies a premise under a new kernel name, which no reference connects to the original.
        use = "Definition alias n := A.device_premise n.\nTheorem t : forall n, alias n -> True.\n" + PROOF
        for module in ("Module A.\nInclude Premise.\nEnd A.\n", "Module E.\nEnd E.\nModule A := E <+ Premise.\n"):
            with self.subTest(module):
                passed, report = self.audit(module + use)
                self.assertFalse(passed)
                self.assertIn("Include", report["error"])

    def test_functor_rejected(self):
        # A functor parameter could carry a premise; the library has no functors or module types.
        source = "Module Type T.\nEnd T.\nModule F (X : T).\nDefinition d := 1.\nEnd F.\n"
        passed, report = self.audit(source)
        self.assertFalse(passed)
        self.assertIn("functors", report["error"])


if __name__ == "__main__":
    unittest.main()
