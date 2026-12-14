#!/usr/bin/env python3
"""Equivalence of the monolithic (--full) and cached Print Assumptions audits on this checkout (#401).

Needs a built library and takes as long as ci/check_assumptions.py --full. For the strict and division
audits it compares the monolithic output of each reviewed file with the per-statement outputs of the
cached per-module audit, joined in the order of the file; for the numerical and hardware audits it
compares the compiler output of every harness and the reports. Pass/fail results must agree.
Writes outputs/ci/audit_equivalence.json."""
import json
import shutil
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from ci import audit_cache
from ci.check_assumptions import check_acceptance_assumptions, compile_audit
from ci.floating_foundations import check_floating_assumptions, load_path_flags
from ci.hardware_axioms import check_hardware_assumptions

SOURCES = dict(audit_cache.SPLIT_SOURCES)
REPORTS = ("outputs/ci/floating_foundation_report.json", "outputs/ci/hardware_hypothesis_report.json")


def recording(run, record):
    def wrapped(args):
        result = run(args)
        record[Path(args[-1]).name] = result.stdout
        return result
    return wrapped


def reports():
    return {path: json.loads((ROOT / path).read_text()) for path in REPORTS}


def full_mode(evidence):
    start = time.monotonic()
    compiler = shutil.which("rocq") or shutil.which("coqc")
    command = [compiler] + (["compile"] if Path(compiler).name == "rocq" else []) + load_path_flags(ROOT)
    outputs, passed = {}, {}
    for tag, source in SOURCES.items():
        code, stdout, stderr = compile_audit(command, ROOT / source)
        if code != 0:
            raise SystemExit(f"monolithic {source} failed:\n{stderr}")
        outputs[tag] = stdout.strip()
        passed[tag] = check_acceptance_assumptions(ROOT / source, [stdout])
    harnesses = {}
    import subprocess
    passed["floating"] = check_floating_assumptions(
        ROOT, recording(lambda a: subprocess.run(a, capture_output=True, text=True), harnesses))
    passed["hardware"] = check_hardware_assumptions(
        ROOT, recording(lambda a: subprocess.run(a, capture_output=True, text=True), harnesses))
    evidence["full_seconds"] = round(time.monotonic() - start, 1)
    return outputs, harnesses, passed, reports()


def cached_mode(evidence):
    start = time.monotonic()
    ctx = audit_cache.Context(ROOT)
    plan, per_statement, pending = audit_cache.statement_outputs(ctx, audit_cache.default_jobs())
    passed = {tag: check_acceptance_assumptions(ROOT / source, per_statement[tag]) for tag, source in SOURCES.items()}
    harnesses = {}
    passed["floating"] = check_floating_assumptions(ROOT, recording(ctx.runner(), harnesses))
    passed["hardware"] = check_hardware_assumptions(ROOT, recording(ctx.runner(), harnesses))
    evidence.update(cached_seconds=round(time.monotonic() - start, 1), module_files=len(plan.files),
                    module_files_compiled=pending, cache_stats=ctx.stats)
    return per_statement, harnesses, passed, reports()


def _compare():
    evidence = {"schema": "kcert.audit-equivalence/v1"}
    from ci import audit_inputs
    from ci.check_assumptions import check_statement_hash
    compiler = shutil.which("rocq") or shutil.which("coqc")
    before = audit_inputs.snapshot(ROOT, compiler)
    statements, cached_harness, cached_pass, cached_reports = cached_mode(evidence)
    full_out, full_harness, full_pass, full_reports = full_mode(evidence)
    checks = {}
    for tag, source in SOURCES.items():
        joined = "\n".join(statements[tag]).strip()
        lines = full_out[tag].splitlines()
        checks[f"{tag}_statements"] = len(statements[tag])
        checks[f"{tag}_identical"] = joined == full_out[tag]
        # On a passing audit every statement prints exactly one line, so the monolithic output splits.
        checks[f"{tag}_per_statement_identical"] = (len(lines) == len(statements[tag])
                                                    and lines == [s.strip() for s in statements[tag]])
    checks["harness_outputs_identical"] = full_harness == cached_harness
    checks["harnesses"] = sorted(full_harness)
    for path in REPORTS:
        checks[Path(path).stem + "_identical"] = full_reports[path] == cached_reports[path]
    checks["pass_fail_identical"] = full_pass == cached_pass
    evidence.update(full_passed=full_pass, cached_passed=cached_pass, checks=checks)
    ok = all(v for k, v in checks.items() if k.endswith("identical"))
    evidence["equivalent"] = ok
    evidence["all_passed"] = all(full_pass.values()) and all(cached_pass.values())
    evidence["inputs_unchanged"] = before == audit_inputs.snapshot(ROOT, compiler)
    evidence["statement_pin_passed"] = check_statement_hash()
    evidence["passed"] = (ok and evidence["all_passed"] and evidence["inputs_unchanged"]
                          and evidence["statement_pin_passed"])
    evidence["inputs_sha256"] = audit_inputs.key_of(before)
    out = ROOT / "outputs/ci/audit_equivalence.json"
    out.write_text(json.dumps(evidence, indent=2, sort_keys=True) + "\n")
    print(json.dumps(evidence, indent=2, sort_keys=True))
    return evidence["passed"]


def compare():
    (ROOT / "outputs/ci/audit_equivalence.json").unlink(missing_ok=True)
    from ci import audit_inputs
    output = ROOT / "outputs/audit-staging"
    output.mkdir(parents=True, exist_ok=True)
    with audit_inputs.isolated_solver_state(Path.cwd(), output):
        with audit_cache.staging(ROOT) as publish:
            passed = _compare()
            audit_inputs.check_solver_state(Path.cwd())
            if passed:
                publish()
            return passed


if __name__ == "__main__":
    sys.exit(0 if compare() else 1)
