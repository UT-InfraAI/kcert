"""Per-module, content-addressed Print Assumptions cache (#401).

The library tests build a small scratch library in a temporary directory, never the real one: module
A, module B that requires A, and an independent module C, with reviewed audit files printing their
statements under the original imports."""
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from ci import audit_cache
from ci.check_assumptions import check_acceptance_assumptions

COMPILER = shutil.which("rocq")
CLOSED = "Closed under the global context"
A_CLOSED = "Lemma a_true : True.\nProof. exact I. Qed.\n"
A_AXIOM = "Axiom injected : True.\nLemma a_true : True.\nProof. exact injected. Qed.\n"
SOURCES = {
    "_CoqProject": "-Q lib Kcert.Lib\n",
    "lib/A.v": A_CLOSED,
    "lib/B.v": "From Kcert.Lib Require Import A.\nLemma b_true : True /\\ True.\nProof. split; apply a_true. Qed.\n",
    "lib/sub/C.v": "Definition c := 1.\nModule Inner.\nDefinition d := c.\nEnd Inner.\n",
    # Unqualified, partially qualified and nested names, resolved under the file's imports.
    "test/check_statement_assumptions.v": ("From Kcert.Lib Require Import A B.\n(* a comment *)\n"
                                           "Print Assumptions b_true.\nPrint Assumptions A.a_true.\n"
                                           "From Kcert.Lib.sub Require Import C.\nPrint Assumptions c.\n"
                                           "Print Assumptions Inner.d.\n"),
    "test/check_division_assumptions.v": "From Kcert.Lib Require Import sub.C.\nPrint Assumptions c.\n",
}


class CoverageTests(unittest.TestCase):
    def text(self, *labels):
        return "".join(f"{audit_cache.marker_sentence(label)}\nPrint Assumptions X.{label}.\n" for label in labels)

    def test_exact_cover_accepted(self):
        audit_cache.check_coverage([self.text("s:a", "s:b"), self.text("d:a")], ["s:a", "s:b", "d:a"])

    def test_missing_duplicate_or_unmarked_statement_rejected(self):
        for texts, expected in (([self.text("s:a")], ["s:a", "s:b"]),
                                ([self.text("s:a"), self.text("s:a")], ["s:a"]),
                                ([self.text("s:a", "s:b")], ["s:a"]),
                                ([self.text("s:a") + "Print Assumptions extra.\n"], ["s:a"])):
            with self.subTest(expected=expected):
                with self.assertRaises(audit_cache.AuditCacheError):
                    audit_cache.check_coverage(texts, expected)

    def test_markers_must_match_the_audit_file(self):
        out = f"{audit_cache.MARK}s:a\n{CLOSED}\n{audit_cache.MARK}s:b\n{CLOSED}\n"
        self.assertEqual(audit_cache.split_marked(out, ["s:a", "s:b"]), {"s:a": CLOSED, "s:b": CLOSED})
        for labels in (["s:a"], ["s:b", "s:a"], ["s:a", "s:b", "s:c"]):
            with self.assertRaises(audit_cache.AuditCacheError):
                audit_cache.split_marked(out, labels)
        with self.assertRaises(audit_cache.AuditCacheError):
            audit_cache.split_marked("stray\n" + out, ["s:a", "s:b"])


@unittest.skipUnless(COMPILER and shutil.which("coqdep") and shutil.which("make"), "Rocq toolchain unavailable")
class ScratchLibraryTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix="kdsl-audit-cache-")
        self.root = Path(self.tmp.name)
        for rel, text in SOURCES.items():
            (self.root / rel).parent.mkdir(parents=True, exist_ok=True)
            (self.root / rel).write_text(text)
        self.build()

    def tearDown(self):
        self.tmp.cleanup()

    def build(self, *names):
        for name in names or ("A", "B", "sub/C"):
            run = subprocess.run([COMPILER, "compile", "-Q", "lib", "Kcert.Lib", f"lib/{name}.v"], cwd=self.root,
                                 capture_output=True, text=True)
            self.assertEqual(run.returncode, 0, run.stderr)

    def audit(self):
        ctx = audit_cache.Context(self.root)
        plan, outputs, pending = audit_cache.statement_outputs(ctx, 4)
        return ctx, plan, outputs, pending

    def passes(self, outputs, tag="statement"):
        source = self.root / ("test/check_statement_assumptions.v" if tag == "statement"
                              else "test/check_division_assumptions.v")
        return check_acceptance_assumptions(source, outputs[tag])

    def test_split_covers_each_statement_once(self):
        _, plan, outputs, pending = self.audit()
        self.assertEqual(pending, 3)
        self.assertEqual(sorted(str(path.relative_to(self.root)) for _, path, _ in plan.files),
                         ["outputs/audit/lib/A.v", "outputs/audit/lib/B.v", "outputs/audit/lib/sub/C.v"])
        texts = {module: path.read_text() for module, path, _ in plan.files}
        self.assertIn("Require Kcert.Lib.sub.C.", texts["Kcert.Lib.sub.C"])
        self.assertIn("Print Assumptions Kcert.Lib.sub.C.Inner.d.", texts["Kcert.Lib.sub.C"])
        self.assertEqual(sum(text.count("Print Assumptions") for text in texts.values()), 5)
        self.assertEqual(outputs, {"statement": [CLOSED] * 4, "division": [CLOSED]})
        self.assertTrue(self.passes(outputs) and self.passes(outputs, "division"))
        for _, path, _ in plan.files:
            self.assertTrue(path.with_suffix(".out").exists())

    def test_warm_run_compiles_nothing(self):
        self.audit()
        ctx, _, outputs, pending = self.audit()
        self.assertEqual(pending, 0)
        self.assertEqual(ctx.stats["misses"], 0)
        self.assertTrue(self.passes(outputs))

    def test_transitive_dependency_invalidates_key(self):
        ctx, plan, _, _ = self.audit()
        keys = {module: key for module, _, key in plan.files}
        # A new A.vo with the same statements: B depends on A only transitively through its audit file.
        (self.root / "lib/A.v").write_text(A_CLOSED + "Definition extra := 0.\n")
        self.build("A", "B")
        ctx = audit_cache.Context(self.root)
        texts = {module: path.read_text() for module, path, _ in plan.files}
        self.assertNotEqual(ctx.key(texts["Kcert.Lib.B"]), keys["Kcert.Lib.B"])
        self.assertNotEqual(ctx.key(texts["Kcert.Lib.A"]), keys["Kcert.Lib.A"])
        self.assertEqual(ctx.key(texts["Kcert.Lib.sub.C"]), keys["Kcert.Lib.sub.C"])
        # Changing the dependency's .vo alone, without B.vo, also changes the key.
        ctx = audit_cache.Context(self.root)
        before = ctx.key(texts["Kcert.Lib.B"])
        with open(self.root / "lib/A.vo", "ab") as stream:
            stream.write(b"\0")
        self.assertNotEqual(audit_cache.Context(self.root).key(texts["Kcert.Lib.B"]), before)

    def test_injected_axiom_fails_cached_run(self):
        _, _, outputs, _ = self.audit()
        self.assertTrue(self.passes(outputs))
        (self.root / "lib/A.v").write_text(A_AXIOM)
        self.build("A", "B")
        ctx, _, outputs, pending = self.audit()
        self.assertEqual(pending, 2)  # A and B are audited again, C is reused.
        self.assertEqual(outputs["statement"][2:], [CLOSED, CLOSED])
        for out in outputs["statement"][:2]:
            self.assertIn("Axioms:", out)
            self.assertIn("injected", out)
        self.assertFalse(self.passes(outputs))
        self.assertTrue(self.passes(outputs, "division"))

    def test_corrupted_entry_is_ignored_and_recomputed(self):
        _, plan, _, _ = self.audit()
        key = dict((module, key) for module, _, key in plan.files)["Kcert.Lib.B"]
        entry = audit_cache.Context(self.root).entry_path(key)
        good = entry.read_text()
        forged = good.replace(CLOSED, "Closed under the global context\nClosed under the global context")
        for corrupt in (forged, good[:-5], "garbage", good.replace(key, "0" * 64, 1)):
            with self.subTest(corrupt=corrupt[:40]):
                entry.write_text(corrupt)
                ctx = audit_cache.Context(self.root)
                self.assertIsNone(ctx.read_entry(key))
                self.assertEqual(ctx.stats["ignored"], 1)
                ctx, _, outputs, pending = self.audit()
                self.assertEqual(pending, 1)
                self.assertEqual(outputs["statement"], [CLOSED] * 4)
                self.assertEqual(entry.read_text(), good)

    def test_stale_out_file_is_not_trusted(self):
        _, plan, _, _ = self.audit()
        path = dict((module, path) for module, path, _ in plan.files)["Kcert.Lib.B"]
        (self.root / "lib/A.v").write_text(A_AXIOM)
        self.build("A", "B")
        # A manually rerun worker must reject a stale .key too.
        with self.assertRaisesRegex(audit_cache.AuditCacheError, "proof inputs changed"):
            audit_cache.compile_module(audit_cache.Context(self.root), path)
        # Make the old result look newer than every input: make would skip it on timestamps alone.
        os.utime(path.with_suffix(".out"))
        _, _, outputs, _ = self.audit()
        self.assertIn("Axioms:", outputs["statement"][0])

    def test_split_harness_reproduces_whole_output(self):
        from ci.floating_foundations import instrument
        # Results of A, B and C interleaved with imports: each part replays the preceding setup.
        source = ("From Kcert.Lib Require Import A.\nSet Printing Width 100000.\n"
                  "Print Assumptions Kcert.Lib.A.a_true.\nFrom Kcert.Lib Require Import B.\n"
                  "Print Assumptions Kcert.Lib.B.b_true.\nRequire Kcert.Lib.sub.C.\n"
                  "Print Assumptions Kcert.Lib.sub.C.Inner.d.\nPrint Assumptions Kcert.Lib.A.a_true.\n")
        self.assertIsNone(audit_cache.harness_items(instrument(source)))  # duplicate result: compiled whole
        source = source.replace("Kcert.Lib.A.a_true.\n", "Kcert.Lib.sub.C.c.\n").replace(
            "Kcert.Lib.sub.C.c.\n", "Kcert.Lib.A.a_true.\n", 1)
        harness = self.root / "outputs/ci/Harness.v"
        harness.parent.mkdir(parents=True)
        harness.write_text(instrument(source))
        original = audit_cache.SPLIT_MIN_RESULTS
        audit_cache.SPLIT_MIN_RESULTS = 1
        try:
            for a_source in (A_CLOSED, A_AXIOM):
                with self.subTest(axiom=a_source == A_AXIOM):
                    (self.root / "lib/A.v").write_text(a_source)
                    self.build()
                    ctx = audit_cache.Context(self.root)
                    whole = subprocess.run(ctx.command + ctx.flags + [str(harness)], capture_output=True, text=True)
                    split = ctx.runner(jobs=2)(ctx.command + ctx.flags + [str(harness)])
                    self.assertEqual(whole.returncode, 0, whole.stderr)
                    self.assertEqual(split.returncode, 0, split.stderr)
                    self.assertEqual(split.stdout, whole.stdout)
                    self.assertEqual(len(list((self.root / "outputs/audit/_harness/Harness").glob("Part*.v"))), 3)
                    self.assertEqual("Axioms:" in split.stdout, a_source == A_AXIOM)
        finally:
            audit_cache.SPLIT_MIN_RESULTS = original

    def test_required_modules_follow_require_forms(self):
        ctx = audit_cache.Context(self.root)
        text = ('(* Require Kcert.Lib.Nope. *) From Stdlib Require Import ZArith.\nFrom Kcert.Lib Require Import sub.C.\n'
                'Goal True. idtac "Require Kcert.Lib.Nope.". Abort.\nRequire Import Kcert.Lib.A.\n')
        self.assertEqual(ctx.required_modules(text), {"Kcert.Lib.sub.C", "Kcert.Lib.A"})
        self.assertEqual(ctx.required_modules("From Kcert Require Import B.\n"), {"Kcert.Lib.B"})
        self.assertEqual(ctx.closure({"Kcert.Lib.B"}), ["lib/A.vo", "lib/B.vo"])
        with self.assertRaises(audit_cache.AuditCacheError):
            ctx.required_modules("Require Kcert.Lib.Nope.\n")
        with self.assertRaises(audit_cache.AuditCacheError):
            ctx.required_modules("Require Import -(notations) Kcert.Lib.A.\n")

    def test_missing_library_object_fails(self):
        self.audit()
        (self.root / "lib/A.vo").unlink()
        with self.assertRaises(audit_cache.AuditCacheError):
            self.audit()

    def test_trimmed_harnesses_match_whole_and_narrow_keys(self):
        from ci.floating_foundations import instrument
        from ci.hardware_axioms import CHECK_BEGIN, CHECK_END
        # 1. FloatingAssumptions / HardwareAssumptions trimming
        source = ("From Kcert.Lib Require Import A sub.C.\nSet Printing Width 100000.\n"
                  "Print Assumptions Kcert.Lib.A.a_true.\nFrom Kcert.Lib Require Import B.\n"
                  "Print Assumptions Kcert.Lib.B.b_true.\n"
                  "Print Assumptions Kcert.Lib.sub.C.c.\n")
        for stem in ("FloatingAssumptions", "HardwareAssumptions"):
            harness = self.root / "outputs/ci" / f"{stem}.v"
            harness.parent.mkdir(parents=True, exist_ok=True)
            harness.write_text(instrument(source))
            ctx = audit_cache.Context(self.root)
            whole = subprocess.run(ctx.command + ctx.flags + [str(harness)], capture_output=True, text=True)
            split = ctx.runner(jobs=2)(ctx.command + ctx.flags + [str(harness)])
            self.assertEqual(whole.returncode, 0, whole.stderr)
            self.assertEqual(split.returncode, 0, split.stderr)
            self.assertEqual(split.stdout, whole.stdout)
        # 2. HardwareStatements trimming + single-part-per-module grouping
        stmt_lines = [
            "Require Kcert.Lib.A.",
            "Require Kcert.Lib.B.",
            "Require Kcert.Lib.sub.C.",
        ]
        for name in ("Kcert.Lib.A.a_true", "Kcert.Lib.B.b_true", "Kcert.Lib.sub.C.c", "Kcert.Lib.sub.C.Inner.d"):
            stmt_lines += [
                f'Goal True. Proof. idtac "{CHECK_BEGIN}{name}". exact I. Qed.',
                f"Check @{name}.",
                f'Goal True. Proof. idtac "{CHECK_END}{name}". exact I. Qed.',
            ]
        hw_stmt = self.root / "outputs/ci/HardwareStatements.v"
        hw_stmt.write_text("\n".join(stmt_lines) + "\n")
        ctx = audit_cache.Context(self.root)
        whole = subprocess.run(ctx.command + ctx.flags + [str(hw_stmt)], capture_output=True, text=True)
        split = ctx.runner(jobs=2)(ctx.command + ctx.flags + [str(hw_stmt)])
        self.assertEqual(whole.returncode, 0, whole.stderr)
        self.assertEqual(split.returncode, 0, split.stderr)
        self.assertEqual(split.stdout, whole.stdout)
        parts = audit_cache.harness_parts(ctx, audit_cache.harness_items(hw_stmt.read_text()), trim=True, max_results=None)
        self.assertEqual(len(parts), 3)  # 1 part per module (A, B, sub.C)
        keys_before = {p[1][0][1]: ctx.key(p[0]) for p in parts}
        # Editing A invalidates A and B, but NOT sub.C!
        (self.root / "lib/A.v").write_text(A_CLOSED + "Definition extra_trim := 1.\n")
        self.build("A", "B")
        ctx2 = audit_cache.Context(self.root)
        parts2 = audit_cache.harness_parts(ctx2, audit_cache.harness_items(hw_stmt.read_text()), trim=True, max_results=None)
        keys_after = {p[1][0][1]: ctx2.key(p[0]) for p in parts2}
        self.assertNotEqual(keys_before["Kcert.Lib.A.a_true"], keys_after["Kcert.Lib.A.a_true"])
        self.assertNotEqual(keys_before["Kcert.Lib.B.b_true"], keys_after["Kcert.Lib.B.b_true"])
        self.assertEqual(keys_before["Kcert.Lib.sub.C.c"], keys_after["Kcert.Lib.sub.C.c"])


if __name__ == "__main__":
    unittest.main()
