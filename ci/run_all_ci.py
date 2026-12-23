#!/usr/bin/env python3
"""
CI Orchestrator: Runs full verification, policy checks, extraction and test suite.
Produces a structured report.
"""
import argparse
import sys
import subprocess
import time
import json
import shutil
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

def run_step(name, cmd, cwd=ROOT):
    print(f"\n--- [CI STEP] {name} ---")
    start = time.monotonic()
    res = subprocess.run(cmd, cwd=cwd, shell=isinstance(cmd, str), capture_output=True, text=True)
    duration = round(time.monotonic() - start, 3)
    if res.stdout:
        print(res.stdout.strip())
    if res.stderr:
        print(res.stderr.strip(), file=sys.stderr)
    passed = (res.returncode == 0)
    print(f"Status: {'PASSED' if passed else 'FAILED'} ({duration}s)")
    return {"name": name, "passed": passed, "duration_s": duration, "returncode": res.returncode}

def parse_args(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gpu", action="store_true", help="Run optional GPU execution conformance tests")
    return parser.parse_args(argv)


def main(argv=None):
    args = parse_args(argv)
    steps = []
    
    # 1. Policy Checks
    steps.append(run_step("Check Protected Paths", [sys.executable, "ci/check_protected_paths.py"]))
    steps.append(run_step("Check No Admitted Proofs", [sys.executable, "ci/check_admitted.py"]))
    steps.append(run_step("Check Layer Imports", [sys.executable, "ci/check_layers.py"]))
    steps.append(run_step("Check Public Hygiene", [sys.executable, "ci/check_public_hygiene.py"]))
    steps.append(run_step("Check Extraction Directives", [sys.executable, "ci/check_extraction.py"]))
    
    # 2. Build proofs if Makefile.coq or _CoqProject exists
    # If on Linux or running locally, compile via make or rocq compile
    coqc_cmd = shutil.which("rocq") or shutil.which("coqc")
    if coqc_cmd:
        steps.append(run_step("Build Rocq Proofs", ["make", "proof"]))
        steps.append(run_step("Source Intake Regressions", ["make", "regression"]))
        steps.append(run_step("Tile Compiler Regressions", ["make", "tile-regressions"]))
        steps.append(run_step("Source API Regressions", ["make", "source-public-regression"]))
        steps.append(run_step("Bytecode Public API Smoke", ["make", "bytecode-public-smoke"]))
        steps.append(run_step("Check Assumptions", [sys.executable, "ci/check_assumptions.py"]))
    else:
        print("FAILED: Proof compiler unavailable; required verification cannot be skipped.")
        for name in [
            "Build Rocq Proofs",
            "Source Intake Regressions",
            "Tile Compiler Regressions",
            "Source API Regressions",
            "Bytecode Public API Smoke",
            "Check Assumptions",
        ]:
            steps.append({"name": name, "passed": False, "duration_s": 0,
                          "returncode": 127, "reason": "Proof compiler unavailable"})

    # 3. Tests
    steps.append(run_step("Session Test Suite", [sys.executable, "-m", "unittest",
                                                 "discover", "-s", "test/session", "-v"]))
    steps.append(run_step("Session Conformance Suite", [sys.executable, "-m", "unittest",
                                                        "discover", "-s", "test/differential",
                                                        "-p", "test_session_*.py", "-v"]))
    steps.append(run_step("Local Integrity Regressions", [sys.executable, "-m", "unittest",
                                                         "discover", "-s", "test/local", "-v"]))
    steps.append(run_step("NKI Translation Validator Suite", [sys.executable, "test/trainium/test_nki_translation_validator.py", "-v"]))
    steps.append(run_step("Mosaic Translation Validator Suite", [sys.executable, "test/tpu/test_mosaic_translation_validator.py", "-v"]))
    steps.append(run_step("NKI ISA Simulator Suite", [sys.executable, "test/trainium/test_nki_isa_sim.py", "-v"]))
    steps.append(run_step("Mosaic ISA Simulator Suite", [sys.executable, "-m", "pytest", "-q", "-p", "no:cacheprovider", "test/tpu/test_mosaic_sim.py"]))
    roundtrip_test = ROOT / "test" / "roundtrip" / "test_roundtrip.py"
    if roundtrip_test.exists():
        steps.append(run_step("MLIR Roundtrip Tests", [sys.executable, str(roundtrip_test)]))

    negative_test = ROOT / "test" / "negative" / "test_g0_rejections.py"
    if negative_test.exists():
        steps.append(run_step("Gate G0 Negative Tests", [sys.executable, str(negative_test)]))

    g1_negative_test = ROOT / "test" / "negative" / "test_g1_rejections.py"
    if g1_negative_test.exists():
        steps.append(run_step("Gate G1 Negative Tests", [sys.executable, str(g1_negative_test)]))

    litmus_test = ROOT / "runtime" / "litmus" / "test_litmus.py"
    if litmus_test.exists():
        steps.append(run_step("A100 PTX Litmus Tests", [sys.executable, str(litmus_test)]))

    # Core Freeze Verification
    freeze_verifier = ROOT / "ci" / "freeze_core.py"
    if freeze_verifier.exists():
        steps.append(run_step("Core Snapshot Freeze Verification", [sys.executable, str(freeze_verifier)]))

    # Live GPU execution conformance is optional; run with --gpu on GPU hosts
    if args.gpu:
        steps.append(run_step("GPU Execution Conformance", [sys.executable, "-m", "unittest",
                                                            "discover", "-s", "test/differential",
                                                            "-p", "test_gpu_conformance.py", "-v"]))

    all_passed = all(s["passed"] for s in steps)
    report = {
        "timestamp": time.time(),
        "all_passed": all_passed,
        "steps": steps,
    }
    report_file = ROOT / "outputs" / "ci" / "ci_report.json"
    report_file.parent.mkdir(parents=True, exist_ok=True)
    report_file.write_text(json.dumps(report, indent=2) + "\n")
    print(f"\nCI Complete. Overall Status: {'ALL PASSED' if all_passed else 'SOME STEPS FAILED'}")
    return 0 if all_passed else 1

if __name__ == "__main__":
    sys.exit(main())
