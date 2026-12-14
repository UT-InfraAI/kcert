#!/usr/bin/env python3
"""
Gate G0 Negative Acceptance Test Suite.
Verifies that CI mechanically rejects:
1. Planted Admitted proof
2. Planted Axiom declaration
3. Unapproved extraction override
4. Unreviewed modification to protected paths
Corresponds to Roadmap Gate G0 exit criteria.
"""

import sys
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent

def test_planted_admitted():
    print("Testing rejection of planted Admitted...")
    for directory in ("src/core", "src/policies/fma_scalar"):
        bad_file = ROOT / directory / "PlantedAdmitted.v"
        try:
            bad_file.write_text("Theorem bad : True. Admitted.\n")
            res = subprocess.run([sys.executable, "ci/check_admitted.py"], cwd=ROOT, capture_output=True, text=True)
            assert res.returncode != 0, f"CI failed to reject planted proof in {directory}!"
            assert "FAILED" in res.stdout, "Missing FAILED message in output"
            print(f"  PASSED: Planted unfinished proof in {directory} rejected.")
        finally:
            bad_file.unlink(missing_ok=True)
    return True

def test_planted_axiom():
    print("Testing rejection of planted Axiom...")
    # Check if compiler is available
    has_compiler = any(subprocess.run(["which", cmd], capture_output=True).returncode == 0 for cmd in ["coqc", "rocq"])
    if not has_compiler:
        if "--allow-skipped" in sys.argv:
            print("  SKIPPED: Proof compiler (rocq/coqc) not available locally; allowed via flag.")
            return True
        print("  FAILED: Proof compiler (rocq/coqc) not available. Gate G0 cannot be certified without compiler.")
        return False

    bad_file = ROOT / "test" / "check_statement_assumptions.v"
    orig_text = bad_file.read_text()
    try:
        bad_file.write_text(orig_text + "\nAxiom planted_fake_axiom : False.\nTheorem bad_thm : False.\nProof. exact planted_fake_axiom. Qed.\nPrint Assumptions bad_thm.\n")
        res = subprocess.run([sys.executable, "ci/check_assumptions.py"], cwd=ROOT, capture_output=True, text=True)
        assert res.returncode != 0, "CI failed to reject planted axiom with non-zero exit code!"
        assert "Unexpected axioms" in res.stdout or "Axioms:" in res.stdout or "FAILED" in res.stdout, \
            "CI output missing explicit rejection failure message"
        print("  PASSED: Planted Axiom successfully rejected with exit code 1.")
        return True
    finally:
        bad_file.write_text(orig_text)

def test_planted_extraction():
    print("Testing rejection of unapproved extraction override...")
    # Test 1: Extraction directive outside src/extract/Extraction.v
    bad_file = ROOT / "src" / "core" / "BadExtract.v"
    try:
        bad_file.write_text('Extract Constant nat => "int".\n')
        res = subprocess.run([sys.executable, "ci/check_extraction.py"], cwd=ROOT, capture_output=True, text=True)
        assert res.returncode != 0, "CI failed to reject extraction directive outside Extraction.v!"
        assert "FAILED" in res.stdout, "Missing FAILED message in output"
        print("  PASSED: Extraction directive outside Extraction.v rejected with exit code 1.")
    finally:
        bad_file.unlink(missing_ok=True)

    # Test 2: Unapproved directive INSIDE src/extract/Extraction.v
    extract_v = ROOT / "src" / "extract" / "Extraction.v"
    orig_extract = extract_v.read_text()
    try:
        extract_v.write_text(orig_extract + '\nExtract Constant api_intake => "Obj.magic".\n')
        res2 = subprocess.run([sys.executable, "ci/check_extraction.py"], cwd=ROOT, capture_output=True, text=True)
        assert res2.returncode != 0, "CI failed to reject unapproved extraction directive inside Extraction.v!"
        assert "Unapproved extraction directive" in res2.stdout or "FAILED" in res2.stdout, \
            "Missing unapproved directive message"
        print("  PASSED: Unapproved directive inside Extraction.v rejected with exit code 1.")
    finally:
        extract_v.write_text(orig_extract)

    # Test 3: Same-line unapproved directive inside Extraction.v
    try:
        extract_v.write_text(orig_extract + '\nExtraction Language OCaml. Extract Constant api_intake => "Obj.magic".\n')
        res3 = subprocess.run([sys.executable, "ci/check_extraction.py"], cwd=ROOT, capture_output=True, text=True)
        assert res3.returncode != 0, "CI failed to reject same-line unapproved extraction directive inside Extraction.v!"
        assert "Unapproved extraction directive" in res3.stdout or "FAILED" in res3.stdout
        print("  PASSED: Same-line unapproved directive inside Extraction.v rejected with exit code 1.")
    finally:
        extract_v.write_text(orig_extract)

    return True

def test_protected_path_tamper():
    print("Testing detection and rejection of protected path change...")
    bad_file = ROOT / "src" / "spec" / "Tamper.v"
    try:
        bad_file.write_text("Definition tampered := true.\n")
        res = subprocess.run([sys.executable, "ci/check_protected_paths.py"], cwd=ROOT, capture_output=True, text=True)
        assert res.returncode != 0, "CI failed to exit non-zero on protected path tamper!"
        assert "FAILED" in res.stdout, "CI failed to report FAILED on protected path tamper!"
        assert "Newly added protected file" in res.stdout, "CI failed to detect newly added protected file!"
        print("  PASSED: Protected path change successfully rejected with exit code 1.")
        return True
    finally:
        bad_file.unlink(missing_ok=True)

def main():
    print("Running Gate G0 Negative Tests...")
    results = [
        test_planted_admitted(),
        test_planted_axiom(),
        test_planted_extraction(),
        test_protected_path_tamper(),
    ]
    if all(results):
        print("\nALL GATE G0 NEGATIVE TESTS PASSED! Assurance policy mechanically enforced.")
        return 0
    else:
        print("\nGATE G0 NEGATIVE TESTS FAILED.")
        return 1

if __name__ == "__main__":
    sys.exit(main())
