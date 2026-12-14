#!/usr/bin/env python3
"""
Core Freeze Lock Generator (Gate G3).
Computes deterministic SHA256 digest over the verified core, protocol, and task sets.
Writes cryptographic lockfile core_snapshot.sha256 before study runs commence.
Corresponds to Design Spec Section 12.1 and Roadmap WP3.1 / Gate G3.
"""

import sys
import hashlib
import json
from pathlib import Path
from typing import Dict

ROOT = Path(__file__).resolve().parent.parent

FROZEN_DIRS = [
    "src/spec",
    "src/analyses",
    "src/framework",
    "src/domains",
    "src/forms",
    "src/core",
    "src/numerics",
    "src/emit",
    "src/policies",
    "src/extract",
    "kcert",
    "runtime",
    "ci",
    "test",
]

FROZEN_FILES = ["Makefile", "_CoqProject", "dune-project", "README.md", "docs/toolchain_pins.json"]

# Outputs are mutable artifacts, not inputs to the frozen snapshot.
OUTPUT_DIRS = ("outputs/",)
OUTPUT_FILES = {"ci/ci_report.json"}  # Legacy report location.

LOCK_FILE = ROOT / "ci" / "core_snapshot.sha256"

EXCLUDE_EXTS = (
    ".vo", ".vos", ".vok", ".glob", ".aux", ".pyc", ".pyo",
    ".cmx", ".cmi", ".cmo", ".cma", ".cmxa", ".cmxs", ".o", ".a",
    ".so", ".dylib", ".cubin", ".ptx"
)

# Generated extraction artifacts to distinguish from hand-authored ML interfaces
GENERATED_EXTRACTION_FILES = {
    "src/extract/kcert_core.ml",
    "src/extract/kcert_core.mli"
}

def compute_file_hash(p: Path) -> str:
    h = hashlib.sha256()
    h.update(p.read_bytes())
    return h.hexdigest()

def get_current_core_files() -> Dict[str, str]:
    manifest = {}
    for d in FROZEN_DIRS:
        dp = ROOT / d
        if not dp.exists():
            continue
        for p in sorted(dp.rglob("*")):
            if p.is_file() and not p.name.startswith(".") and not p.name.endswith(EXCLUDE_EXTS):
                if "__pycache__" not in p.parts:
                    rel_path = str(p.relative_to(ROOT))
                    if rel_path == "ci/core_snapshot.sha256":
                        continue
                    if rel_path.startswith(OUTPUT_DIRS) or rel_path in OUTPUT_FILES:
                        continue
                    if rel_path not in GENERATED_EXTRACTION_FILES:
                        manifest[rel_path] = compute_file_hash(p)
    for rel_path in FROZEN_FILES:
        p = ROOT / rel_path
        if p.is_file():
            manifest[rel_path] = compute_file_hash(p)
    return manifest

def freeze_core() -> str:
    manifest = get_current_core_files()

    # Master hash over sorted manifest
    master_hasher = hashlib.sha256()
    for rel_path in sorted(manifest.keys()):
        master_hasher.update(f"{rel_path}:{manifest[rel_path]}\n".encode("utf-8"))

    master_digest = master_hasher.hexdigest()

    LOCK_FILE.parent.mkdir(parents=True, exist_ok=True)
    with open(LOCK_FILE, "w") as f:
        f.write(f"# KCert Verified Core Snapshot Lockfile\n")
        f.write(f"# Master Digest: {master_digest}\n\n")
        for rel_path in sorted(manifest.keys()):
            f.write(f"{manifest[rel_path]}  {rel_path}\n")

    print(f"FROZEN: Core snapshot locked with master digest: {master_digest}")
    print(f"Locked {len(manifest)} files into {LOCK_FILE}")
    return master_digest

def verify_freeze() -> bool:
    if not LOCK_FILE.exists():
        print(f"ERROR: Lockfile {LOCK_FILE} does not exist.")
        return False

    lines = LOCK_FILE.read_text().splitlines()
    file_hashes = {}
    declared_master = None
    for line in lines:
        if line.startswith("# Master Digest: "):
            declared_master = line.removeprefix("# Master Digest: ")
        if line.startswith("#") or not line.strip():
            continue
        parts = line.strip().split("  ", 1)
        if (len(parts) != 2 or len(parts[0]) != 64 or
                any(c not in "0123456789abcdef" for c in parts[0]) or
                parts[1] in file_hashes or Path(parts[1]).is_absolute() or
                ".." in Path(parts[1]).parts):
            print("FREEZE VIOLATION: Malformed or duplicate manifest entry")
            return False
        file_hashes[parts[1]] = parts[0]

    master = hashlib.sha256()
    for rel_path in sorted(file_hashes):
        master.update(f"{rel_path}:{file_hashes[rel_path]}\n".encode("utf-8"))
    if not file_hashes or declared_master != master.hexdigest():
        print("FREEZE VIOLATION: Missing or inconsistent master digest")
        return False

    # 1. Check all expected files exist and match hash
    for rel_path, expected_hash in file_hashes.items():
        actual_path = ROOT / rel_path
        if not actual_path.exists():
            print(f"FREEZE VIOLATION: Missing frozen file {rel_path}")
            return False
        curr_hash = compute_file_hash(actual_path)
        if curr_hash != expected_hash:
            print(f"FREEZE VIOLATION: Modified frozen file {rel_path}")
            return False

    # 2. Check that no unexpected files were added under frozen directories
    current_files = get_current_core_files()
    if set(current_files) != set(file_hashes):
        print("FREEZE VIOLATION: Frozen input membership changed")
        return False
    for rel_path in current_files:
        if rel_path not in file_hashes:
            print(f"FREEZE VIOLATION: Unexpected new file under frozen directory: {rel_path}")
            return False

    print(f"VERIFIED: Current workspace strictly matches frozen core snapshot ({len(file_hashes)} files).")
    return True

if __name__ == "__main__":
    if "--freeze" in sys.argv or "--update" in sys.argv:
        digest = freeze_core()
        sys.exit(0)
    else:
        verified = verify_freeze()
        sys.exit(0 if verified else 1)
