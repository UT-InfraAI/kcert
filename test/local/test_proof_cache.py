"""Full-prover integration and concurrent/corrupt artifact-store regression tests."""
import concurrent.futures
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

HELPER = Path(os.environ.get("KCERT_PROOF_CACHE_HELPER", Path(__file__).resolve().parents[2] / "scripts/proof_cache.py"))
spec = importlib.util.spec_from_file_location("proof_cache", HELPER)
cache = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cache)


class StoreTests(unittest.TestCase):
    def test_external_commands_are_distinct_from_proof_variable_names(self):
        for text in ('Load "file".', 'Time Load "file".', 'Cd "path".',
                     'Declare ML Module "external".', 'Add LoadPath "external".',
                     'Extraction "file.ml" theorem.', 'Recursive Extraction theorem.'):
            self.assertIsNotNone(cache.UNSUPPORTED.search(cache.code_text(text)), text)
        self.assertIsNone(cache.UNSUPPORTED.search(cache.code_text(
            'Lemma ok (Load : True) : True. Proof. exact Load. Qed.')))

    def test_concurrent_publish_and_corruption(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            source = root / "Example.v"
            source.write_text("")
            for suffix in cache.SUFFIXES:
                source.with_suffix(suffix).write_bytes(b"" if suffix in (".vos", ".vok") else (suffix * 100).encode())
            store = cache.Store(root / "store")
            key = "a" * 64
            with concurrent.futures.ThreadPoolExecutor(max_workers=8) as pool:
                list(pool.map(lambda _: store.publish(key, source), range(16)))
            self.assertIsNotNone(store.validate(key))
            (store.entry(key) / "object.vo").write_bytes(b"damaged")
            self.assertFalse(store.restore(key, source))
            store.publish(key, source)
            self.assertIsNotNone(store.validate(key))
            destination = root / "Restored.v"
            self.assertTrue(store.restore(key, destination))
            for suffix in cache.SUFFIXES:
                self.assertEqual(source.with_suffix(suffix).read_bytes(), destination.with_suffix(suffix).read_bytes())
            self.assertFalse(list((root / "store").rglob(".publish-*")))

    def test_nonempty_quick_proof_stamp_rejected(self):
        with tempfile.TemporaryDirectory() as temporary:
            source = Path(temporary) / "Bad.v"
            for suffix in cache.SUFFIXES:
                source.with_suffix(suffix).write_bytes(b"not a full compilation")
            with self.assertRaises(ValueError):
                cache.Store(Path(temporary) / "store").publish("b" * 64, source)


@unittest.skipUnless(shutil.which("rocq") and shutil.which("coq_makefile"), "activate Rocq")
class ProverIntegrationTests(unittest.TestCase):
    def test_cross_tree_reuse_dependency_change_and_broken_proof(self):
        # One scenario retains real evidence between steps: the cache must not
        # satisfy a new key using the passing output from an earlier step.
        with tempfile.TemporaryDirectory(prefix="kdv-proof-test-") as temporary:
            base = Path(temporary)
            store = base / "store"
            first, second = base / "first", base / "second"
            sources = {
                "_CoqProject": "-Q lib Kcert.Lib\n",
                "Makefile": "proof: Makefile.coq\n\t$(MAKE) -f Makefile.coq\nMakefile.coq: _CoqProject $(wildcard lib/*.v)\n\tcoq_makefile -f _CoqProject $(wildcard lib/*.v) -o Makefile.coq\n",
                "lib/A.v": "Lemma a : True. Proof. exact I. Qed.\n",
                "lib/B.v": "From Kcert.Lib Require Import A.\nLemma b : True. Proof. exact a. Qed.\n",
                "lib/C.v": "Lemma c : True. Proof. exact I. Qed.\n",
            }
            for root in (first, second):
                for relative, text in sources.items():
                    p = root / relative
                    p.parent.mkdir(parents=True, exist_ok=True)
                    p.write_text(text)

            def build(root, success=True):
                result = subprocess.run([sys.executable, "-B", str(HELPER), "build", "--root", str(root),
                                         "--cache", str(store), "--jobs", "4"], capture_output=True, text=True)
                self.assertEqual(result.returncode == 0, success, result.stdout + result.stderr)
                report = root / "outputs/proof-cache/report.json"
                if success:
                    return json.loads(report.read_text())
                self.assertFalse(report.exists(), "a failed build must not leave a passing report")

            (first / ".lia.cache").write_bytes(b"untrusted prior tactic state")
            (second / ".lia.cache").write_bytes(b"different prior tactic state")
            cold = build(first)
            self.assertEqual((first / ".lia.cache").read_bytes(), b"untrusted prior tactic state")
            self.assertEqual((cold["hits"], cold["compiled"]), (0, 3))
            warm = build(second)
            self.assertEqual((second / ".lia.cache").read_bytes(), b"different prior tactic state")
            self.assertEqual((warm["hits"], warm["compiled"]), (3, 0))
            for name in ("A", "B", "C"):
                self.assertEqual(cache.digest(first / f"lib/{name}.vo"), cache.digest(second / f"lib/{name}.vo"))
            before = {r["source"]: r["key"] for r in warm["modules"]}
            source = second / "lib/A.v"
            stamp = source.stat()
            source.write_text(sources["lib/A.v"] + "Definition extra := 42.\n")
            os.utime(source, ns=(stamp.st_atime_ns, stamp.st_mtime_ns))
            changed = build(second)
            self.assertEqual((changed["hits"], changed["compiled"]), (1, 2))
            after = {r["source"]: r["key"] for r in changed["modules"]}
            self.assertNotEqual(before["lib/A.v"], after["lib/A.v"])
            self.assertNotEqual(before["lib/B.v"], after["lib/B.v"])
            self.assertEqual(before["lib/C.v"], after["lib/C.v"])
            source.write_text("Lemma a : True. Proof. exact 0. Qed.\n")
            (second / "lib/C.v").write_text(sources["lib/C.v"] + "Definition fresh := 99.\n")
            shared_before = {str(p.relative_to(store)): cache.digest(p) for p in store.rglob("*") if p.is_file()}
            build(second, success=False)
            self.assertFalse(source.with_suffix(".vo").exists())
            self.assertEqual((second / ".lia.cache").read_bytes(), b"different prior tactic state")
            self.assertEqual(shared_before, {str(p.relative_to(store)): cache.digest(p)
                                            for p in store.rglob("*") if p.is_file()},
                             "a failed build must not publish even successful independent compilations")

    def test_zero_write_hit_and_extraction_caching(self):
        with tempfile.TemporaryDirectory(prefix="kdv-proof-ext-") as temporary:
            base = Path(temporary)
            store = base / "store"
            first, second = base / "first", base / "second"
            sources = {
                "_CoqProject": "-Q lib Kcert.Lib\n",
                "lib/A.v": "Definition x : nat := 42.\n",
                "lib/Export.v": (
                    "From Stdlib Require Extraction.\n"
                    "Extraction Language OCaml.\n"
                    "From Kcert.Lib Require Import A.\n"
                    'Extraction "out/core.ml" x.\n'
                ),
            }
            for root in (first, second):
                for relative, text in sources.items():
                    p = root / relative
                    p.parent.mkdir(parents=True, exist_ok=True)
                    p.write_text(text)
                (root / "out").mkdir(exist_ok=True)

            def build(root):
                result = subprocess.run([sys.executable, "-B", str(HELPER), "build", "--root", str(root),
                                         "--cache", str(store), "--jobs", "4"], capture_output=True, text=True)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                return json.loads((root / "outputs/proof-cache/report.json").read_text())

            cold = build(first)
            self.assertEqual((cold["hits"], cold["compiled"]), (0, 2))
            self.assertTrue((first / "out/core.ml").is_file() and (first / "out/core.mli").is_file())
            # Second build in the same tree: zero-write hit preserves .vo and .ml inodes.
            ino_vo = (first / "lib/A.vo").stat().st_ino
            ino_ml = (first / "out/core.ml").stat().st_ino
            warm_same = build(first)
            self.assertEqual((warm_same["hits"], warm_same["compiled"]), (2, 0))
            self.assertEqual((first / "lib/A.vo").stat().st_ino, ino_vo)
            self.assertEqual((first / "out/core.ml").stat().st_ino, ino_ml)
            # Second tree restores identical .ml and .mli from cache.
            warm_other = build(second)
            self.assertEqual((warm_other["hits"], warm_other["compiled"]), (2, 0))
            self.assertEqual((first / "out/core.ml").read_bytes(), (second / "out/core.ml").read_bytes())
            self.assertEqual((first / "out/core.mli").read_bytes(), (second / "out/core.mli").read_bytes())

    def test_extraction_targets_parsing(self):
        self.assertEqual(cache.extraction_targets('From Stdlib Require Extraction.\nExtraction Language OCaml.\n'), [])
        self.assertEqual(cache.extraction_targets('Extraction "a/b.ml" foo.\n'), ["a/b.ml", "a/b.mli"])
        self.assertIsNone(cache.extraction_targets('Recursive Extraction foo.\n'))
        self.assertIsNone(cache.extraction_targets('Separate Extraction foo.\n'))
        self.assertIsNone(cache.extraction_targets('Extraction "../escape.ml" foo.\n'))


if __name__ == "__main__":
    unittest.main()
