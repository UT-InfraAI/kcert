#!/usr/bin/env python3
"""Public repository hygiene check.

Scans all tracked (and non-ignored) repository files — including text members
inside `.gz` and `.tar.gz` archives — for:
- internal hostnames (mew0, mew3, maxcore-h100, vista.tacc, TACC compute nodes)
- local filesystem paths (/mnt/nfs, /work/11936, /home/<user>/)
- personal usernames (lowercase lab usernames)
- raw GPU UUIDs (GPU-..., cuda-uuid:...)
- internal HPC allocations (ASC26140)
- stray .log files outside docs/validation/

Exits 0 with zero violations, 1 otherwise.
"""
from __future__ import annotations

import gzip
import re
import subprocess
import sys
import tarfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SELF_REL = "ci/check_public_hygiene.py"

PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("internal-username-aananthv", re.compile(r"aananthv")),
    ("internal-username-oagrawal", re.compile(r"oagrawal", re.IGNORECASE)),
    ("internal-host-mew0", re.compile(r"\bmew0\b", re.IGNORECASE)),
    ("internal-host-mew3", re.compile(r"\bmew3\b", re.IGNORECASE)),
    ("internal-host-maxcore", re.compile(r"maxcore-h100", re.IGNORECASE)),
    ("local-path-mnt-nfs", re.compile(r"/mnt/nfs")),
    ("local-path-work-11936", re.compile(r"/work/11936")),
    ("internal-host-vista-tacc", re.compile(r"vista\.tacc", re.IGNORECASE)),
    (
        "gpu-uuid",
        re.compile(r"GPU-[0-9a-fA-F]{8}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{12}"),
    ),
    ("cuda-uuid", re.compile(r"cuda-uuid:[0-9a-fA-F]{16,}")),
    ("tacc-compute-node", re.compile(r"\bc6\d\d-\d\d\d\b")),
    ("tacc-allocation", re.compile(r"ASC26140")),
    ("local-home-path", re.compile(r"/home/[a-z0-9_-]+/")),
)

SKIP_SUFFIXES = {
    ".vo", ".vos", ".vok", ".glob", ".aux", ".pyc", ".pyo",
    ".cmx", ".cmi", ".cmo", ".cma", ".cmxa", ".cmxs", ".o", ".a",
    ".so", ".dylib", ".cubin", ".ptx", ".png", ".jpg", ".jpeg", ".gif", ".pdf",
}


def scan_text(rel: str, text: str, violations: list[tuple[str, str, int, str]]) -> None:
    matched_patterns = [(name, rx) for name, rx in PATTERNS if rx.search(text)]
    if not matched_patterns:
        return
    for lineno, line in enumerate(text.splitlines(), 1):
        for name, rx in matched_patterns:
            m = rx.search(line)
            if m:
                violations.append((rel, name, lineno, m.group(0)))


def scan_file(rel: str, p: Path, violations: list[tuple[str, str, int, str]]) -> None:
    lower = rel.lower()
    if lower.endswith(".tar.gz") or lower.endswith(".tgz"):
        try:
            with tarfile.open(p, "r:gz") as tf:
                for member in tf.getmembers():
                    if not member.isfile():
                        continue
                    if Path(member.name).suffix.lower() in SKIP_SUFFIXES:
                        continue
                    fobj = tf.extractfile(member)
                    if fobj is None:
                        continue
                    text = fobj.read().decode("utf-8", errors="ignore")
                    scan_text(f"{rel}:{member.name}", text, violations)
        except (OSError, tarfile.TarError):
            return
        return
    if lower.endswith(".gz"):
        inner_suffix = Path(rel[:-3]).suffix.lower()
        if inner_suffix in SKIP_SUFFIXES:
            return
        try:
            with gzip.open(p, "rb") as gf:
                text = gf.read().decode("utf-8", errors="ignore")
        except (OSError, EOFError):
            return
        scan_text(rel, text, violations)
        return
    if p.suffix.lower() in SKIP_SUFFIXES:
        return
    try:
        text = p.read_text(encoding="utf-8", errors="ignore")
    except OSError:
        return
    scan_text(rel, text, violations)


def list_candidate_files() -> list[str]:
    try:
        out = subprocess.check_output(
            ["git", "-C", str(ROOT), "-c", "safe.directory=*", "ls-files", "--cached", "--others", "--exclude-standard"],
            text=True,
        )
        return sorted(set(line for line in out.splitlines() if line.strip()))
    except Exception:
        files: list[str] = []
        for p in sorted(ROOT.rglob("*")):
            if not p.is_file():
                continue
            if ".git" in p.parts or "outputs" in p.parts or "__pycache__" in p.parts:
                continue
            files.append(str(p.relative_to(ROOT)))
        return files


def main() -> int:
    violations: list[tuple[str, str, int, str]] = []
    files = list_candidate_files()

    for rel in files:
        if rel == SELF_REL:
            continue
        p = ROOT / rel
        if not p.is_file():
            continue
        if p.suffix == ".log" and not rel.startswith("docs/validation/"):
            violations.append((rel, "tracked-log-file", 0, rel))
            continue
        scan_file(rel, p, violations)

    if violations:
        print(f"PUBLIC HYGIENE FAILED: {len(violations)} violation(s) found:", file=sys.stderr)
        for rel, name, lineno, match in violations[:100]:
            loc = f"{rel}:{lineno}" if lineno else rel
            print(f"  [{name}] {loc}: {match!r}", file=sys.stderr)
        if len(violations) > 100:
            print(f"  ... and {len(violations) - 100} more", file=sys.stderr)
        return 1

    print(f"PUBLIC HYGIENE PASSED: scanned {len(files)} files, 0 violations.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
