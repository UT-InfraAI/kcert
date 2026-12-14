#!/usr/bin/env python3
"""
CI Policy Check: Scan for Axioms / Print Assumptions dependencies.
Keeps the existing audit axiom-free and checks numerical dependencies separately.

Every strict entry must be closed under the global context. The declared
hardware arithmetic (#370) computes with a hardware model taken from the memory
configuration, so strict theorems hold for every model; the theorems that need
its documented properties state them as a hypothesis, which ci/hardware_axioms.py
audits together with the absence of axioms in the library.

By default the audits run through the content-addressed, per-module cache of ci/audit_cache.py (#401):
the per-statement outputs come from per-module audit files, and a compilation whose inputs are
unchanged is not repeated. The pass/fail rules are the same in both modes. --full bypasses the cache
and compiles the reviewed audit files directly. --compare-full checks exact agreement with that audit.
Use scripts/merge_gate.py to check a merged tree, including its full proof build and protected paths.
"""
import argparse
import sys
import subprocess
import hashlib
import json
import re
import copy
import os
import shutil
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
from ci.floating_foundations import check_floating_assumptions, load_path_flags
from ci.hardware_axioms import check_hardware_assumptions

SHARD_DIR = ROOT / "outputs" / "assumption_shards"
# Below this many Print Assumptions commands per shard, process start-up dominates.
MIN_PRINTS_PER_SHARD = 150

def strict_output_closed(out, expected_count):
    return (expected_count > 0 and
            out.count("Closed under the global context") == expected_count and "Axioms:" not in out)

def audit_sentences(text):
    """Split an audit file into (kind, text) sentences, or return None if any sentence is unrecognized.

    Kinds are "require", "print" and "comment". Sentences may span lines and end at a final period."""
    sentences = []
    pending = []
    comment = []
    for line in text.splitlines():
        stripped = line.strip()
        if comment:
            comment.append(line)
            if stripped.endswith("*)"):
                sentences.append(("comment", "\n".join(comment)))
                comment = []
            continue
        if not pending:
            if not stripped:
                continue
            if stripped.startswith("(*") and stripped.endswith("*)"):
                sentences.append(("comment", line))
                continue
            if stripped.startswith("(*"):
                comment = [line]
                continue
        pending.append(line)
        if stripped.endswith("."):
            sentence = "\n".join(pending)
            pending = []
            head = sentence.lstrip()
            if head.startswith("Print Assumptions "):
                sentences.append(("print", sentence))
            elif re.match(r"(From\s+\S+\s+)?Require\s", head):
                sentences.append(("require", sentence))
            else:
                return None
    return None if pending or comment else sentences

def audit_shards(sentences, count):
    """Split sentences into at most count shards with balanced Print commands.

    Each shard starts with every Require that precedes it in the original file, in order, and then
    repeats its own sentences verbatim. Every Print therefore sees the same imports as in the
    original file, so unqualified names resolve to the same constants."""
    prints = sum(kind == "print" for kind, _ in sentences)
    target = -(-prints // count)
    shards, prefix, current, seen = [], [], [], 0
    for kind, sentence in sentences:
        current.append((kind, sentence))
        if kind == "print":
            seen += 1
            if seen == target:
                shards.append(prefix + [s for _, s in current])
                prefix = prefix + [s for k, s in current if k == "require"]
                current, seen = [], 0
    if seen or not shards:
        shards.append(prefix + [s for _, s in current])
    return shards

def compile_audit(cmd, test_v):
    """Compile an audit file, sharded in parallel when it is large. Returns (returncode, stdout, stderr)."""
    text = test_v.read_text()
    sentences = audit_sentences(text)
    prints = len(re.findall(r"^Print Assumptions\s", text, re.MULTILINE))
    jobs = int(os.environ.get("KCERT_AUDIT_JOBS", os.cpu_count() or 1))
    count = min(jobs, prints // MIN_PRINTS_PER_SHARD)
    if sentences is None or count < 2 or sum(k == "print" for k, _ in sentences) != prints:
        res = subprocess.run(cmd + [str(test_v)], capture_output=True, text=True)
        return res.returncode, res.stdout, res.stderr
    shard_root = SHARD_DIR / test_v.stem
    if shard_root.exists():
        shutil.rmtree(shard_root)
    shard_root.mkdir(parents=True)
    paths = []
    for index, shard in enumerate(audit_shards(sentences, count)):
        path = shard_root / f"Shard{index:03d}.v"
        path.write_text("\n".join(shard) + "\n")
        paths.append(path)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        results = list(pool.map(lambda path: subprocess.run(cmd + [str(path)], capture_output=True, text=True), paths))
    for path, res in zip(paths, results):
        if res.returncode != 0:
            return res.returncode, "", f"{path.relative_to(ROOT)}:\n{res.stderr}"
    print(f"Checked {prints} statements in {len(paths)} parallel shards of {shown(test_v)}.")
    return 0, "\n".join(res.stdout.strip() for res in results), ""

def shown(path):
    path = Path(path)
    return path.relative_to(ROOT) if path.is_relative_to(ROOT) else path

PINNED_STATEMENT_REL = "src/spec/contract/SourceGuarantee.v"
PINNED_GUARANTEE_STATEMENTS = (
    "Kcert.Spec.contract.SourceGuarantee.source_refines",
    "Kcert.Spec.contract.SourceGuarantee.source_numerical_refines",
)

def check_statement_hash() -> bool:
    statement_file = ROOT / PINNED_STATEMENT_REL
    manifest_file = ROOT / "docs" / "protected_manifest.json"
    if not statement_file.exists():
        print(f"FAILED: Statement file {statement_file} does not exist.")
        return False
    if not manifest_file.exists():
        print(f"FAILED: Protected manifest {manifest_file} does not exist.")
        return False
    try:
        manifest = json.loads(manifest_file.read_text())
    except Exception as e:
        print(f"FAILED: Could not parse protected manifest: {e}")
        return False
    expected_hash = manifest.get(PINNED_STATEMENT_REL)
    if not expected_hash:
        print(f"FAILED: {PINNED_STATEMENT_REL} not found in protected manifest.")
        return False
    actual_hash = hashlib.sha256(statement_file.read_bytes()).hexdigest()
    if actual_hash != expected_hash:
        print(f"FAILED: {PINNED_STATEMENT_REL} hash mismatch! Expected: {expected_hash}, got: {actual_hash}")
        return False
    audit_file = ROOT / "test" / "check_statement_assumptions.v"
    if not audit_file.exists():
        print(f"FAILED: Required audit file {audit_file} not found.")
        return False
    audit_text = audit_file.read_text()
    missing = [
        name for name in PINNED_GUARANTEE_STATEMENTS
        if not re.search(rf"^Print Assumptions\s+{re.escape(name)}\.$", audit_text, re.MULTILINE)
    ]
    if missing:
        print(f"FAILED: {shown(audit_file)} is missing pinned guarantee statements: {', '.join(missing)}")
        return False
    print(f"PASSED: {PINNED_STATEMENT_REL} hash strictly verified against approved manifest ({actual_hash[:16]}...) "
          f"and pinned guarantee statements audited.")
    return True

def check_acceptance_assumptions(test_v=None, outputs=None):
    """Every Print Assumptions of test_v is closed under the global context.

    outputs, when given, are the per-statement outputs of the cached per-module audit in the order of
    test_v; otherwise test_v is compiled directly."""
    test_v = test_v or ROOT / "test" / "check_statement_assumptions.v"
    if not test_v.exists():
        print(f"FAILED: Required file {test_v} not found.")
        return False

    if outputs is not None:
        out = "\n".join(outputs).strip()
    else:
        # Check for rocq/coqc availability
        compiler = shutil.which("rocq") or shutil.which("coqc")

        if compiler is None:
            print("FAILED: Proof compiler (rocq or coqc) not found on PATH. Assumption checking cannot proceed.")
            return False

        cmd = [compiler]
        if Path(compiler).name == "rocq":
            cmd.append("compile")
        cmd += load_path_flags(ROOT)
        returncode, stdout, stderr = compile_audit(cmd, test_v)
        if returncode != 0:
            print(f"FAILED: Prover failed while checking assumptions:\n{stderr}")
            return False

        out = stdout.strip()
    print(f"Assumptions check output:\n{out}")
    closed_count = out.count("Closed under the global context")
    expected_count = len(re.findall(r"^Print Assumptions\s", test_v.read_text(), re.MULTILINE))
    if strict_output_closed(out, expected_count):
        print(f"PASSED: All {closed_count} audited theorems/lemmas of {shown(test_v)} are verified "
              f"closed under the global context (0 axioms).")
        return True
    else:
        print(f"FAILED: Unexpected axioms or unverified assumptions detected (closed count: {closed_count} "
              f"of {expected_count}):\n{out}")
        return False

def check_full():
    """The monolithic audit: every reviewed audit file is compiled directly, without the cache."""
    success = check_acceptance_assumptions()
    if success:
        success = check_acceptance_assumptions(ROOT / "test/check_division_assumptions.v")
    if success:
        success = check_floating_assumptions()
    if success:
        success = check_hardware_assumptions()
    return success

def _check_cached(root=ROOT):
    """The same checks, reading per-statement outputs of the per-module audit through the cache.

    The statement, floating and hardware audits are independent, so they run at the same time:
    each ends in a long tail of a few slow units, which the others fill. Each audit counts its own
    cache hits and misses; all share the library graph, object hashes, and concurrency semaphore."""
    from ci import audit_cache, audit_inputs
    start = time.monotonic()
    jobs = audit_cache.default_jobs()
    try:
        ctx = audit_cache.Context(root)
        ctx._compile_sem = threading.Semaphore(max(1, jobs))
        ctx.graph, ctx.fingerprint  # computed once, before the audits share them
        ctx.preload_library()
    except audit_inputs.Uncacheable:
        raise
    except (audit_cache.AuditCacheError, OSError, ValueError) as error:
        print(f"FAILED: Per-module assumption audit: {error}")
        return False

    def fork():
        child = copy.copy(ctx)
        child.stats = {"hits": 0, "misses": 0, "ignored": 0}
        child._stats_lock = threading.Lock()
        return child

    def statements(child):
        clock = time.monotonic()
        plan, outputs, pending = audit_cache.statement_outputs(child, jobs)
        timing = (f"statement+division {time.monotonic() - clock:.1f}s ({pending} of {len(plan.files)} module "
                  f"files and {child.stats['misses']} of {child.stats['hits'] + child.stats['misses']} name-resolution shards compiled)")
        read_cache = os.environ.get("KCERT_AUDIT_READ_CACHE", str(child.cache_dir))
        print(f"Per-module audit: {len(plan.files)} module audit files, {pending} compiled, "
              f"{len(plan.files) - pending} reused from {read_cache}.", flush=True)
        success = check_acceptance_assumptions(root / "test/check_statement_assumptions.v", outputs["statement"])
        if success:
            success = check_acceptance_assumptions(root / "test/check_division_assumptions.v", outputs["division"])
        return success, timing

    def harness(name, check):
        def run(child):
            clock = time.monotonic()
            success = check(root, child.runner(jobs))
            units = child.stats["misses"] + child.stats["hits"]
            return success, f"{name} {time.monotonic() - clock:.1f}s ({child.stats['misses']} of {units} units compiled)"
        return run

    audits = [statements, harness("floating", check_floating_assumptions), harness("hardware", check_hardware_assumptions)]
    children = [fork() for _ in audits]
    results = []
    with ThreadPoolExecutor(max_workers=len(audits)) as pool:
        futures = [pool.submit(audit, child) for audit, child in zip(audits, children)]
        for future in futures:
            try:
                results.append(future.result())
            except audit_inputs.Uncacheable:
                raise  # check_cached falls back to the uncached full check
            except (audit_cache.AuditCacheError, OSError, ValueError) as error:
                print(f"FAILED: Per-module assumption audit: {error}")
                results.append((False, None))
    print("Audit timing: " + "; ".join(timing for _, timing in results if timing)
          + f"; total {time.monotonic() - start:.1f}s.")
    ignored = sum(child.stats["ignored"] for child in children)
    if ignored:
        print(f"Audit cache: {ignored} unverifiable entries ignored and recomputed.")
    return all(success for success, _ in results)

def check_cached(root=ROOT):
    from ci import audit_inputs
    from ci.audit_cache import AuditCacheError, staging
    compiler = shutil.which("rocq") or shutil.which("coqc")
    try:
        output = Path(root) / "outputs/audit-staging"
        output.mkdir(parents=True, exist_ok=True)
        with audit_inputs.isolated_solver_state(Path.cwd(), output):
            before = audit_inputs.snapshot(root, compiler)
            with staging(root) as publish:
                success = _check_cached(root)
                if before != audit_inputs.snapshot(root, compiler):
                    print("FAILED: Audit inputs changed during the run; rerun on a stable tree.")
                    return False
                audit_inputs.check_solver_state(Path.cwd())
                if success:
                    publish()
                return success
    except audit_inputs.Uncacheable as error:
        print(f"Audit reuse unavailable ({error}); running the uncached full check.")
        if Path(root).resolve() != ROOT:
            raise  # The full checker is intentionally bound to this checkout.
        return check_full()
    except (AuditCacheError, OSError, ValueError) as error:
        print(f"FAILED: Per-module assumption audit: {error}")
        return False


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--full", action="store_true", help="bypass the audit cache and compile every audit file")
    modes.add_argument("--compare-full", action="store_true", help="run both modes; require equal outputs and all checks passing")
    parser.add_argument("--cache-dir", type=Path, help="shared content-addressed observation cache")
    args = parser.parse_args()
    if not args.full and Path.cwd().resolve() != ROOT:
        parser.error("run cached and comparison audits from the repository root")
    if args.cache_dir:
        os.environ["KCERT_AUDIT_CACHE"] = str(args.cache_dir.resolve())
    if not check_statement_hash():
        sys.exit(1)
    if args.compare_full:
        from ci.audit_compare import compare
        success = compare()
    else:
        success = check_full() if args.full else check_cached()
    sys.exit(0 if success else 1)
