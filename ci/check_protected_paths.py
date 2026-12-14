#!/usr/bin/env python3
"""
CI Policy Check: Verify integrity of protected paths (src/spec/, ci/, src/emit/, src/extract/public/,
runtime/launch/ and runtime/backend/).
Any changes to protected paths must be explicitly recorded and audited.
"""
import sys
import json
import hashlib
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
MANIFEST_FILE = ROOT / "docs" / "protected_manifest.json"

PROTECTED_DIRS = ["src/spec", "ci", "src/emit", "src/extract/public", "runtime/launch", "runtime/backend"]

def compute_sha256(path: Path) -> str:
    h = hashlib.sha256()
    h.update(path.read_bytes())
    return h.hexdigest()

EXCLUDED_SUFFIXES = (
    ".vo", ".vos", ".vok", ".glob", ".aux", ".pyc", ".pyo",
    ".o", ".cmi", ".cmx", ".so", ".dylib", ".cubin"
)

def generate_manifest():
    manifest = {}
    for d in PROTECTED_DIRS:
        dp = ROOT / d
        if not dp.exists():
            continue
        for p in sorted(dp.rglob("*")):
            if p.is_file() and not p.name.startswith(".") and not p.name.endswith(EXCLUDED_SUFFIXES):
                if "__pycache__" not in p.parts:
                    rel_path = str(p.relative_to(ROOT))
                    if rel_path != "ci/ci_report.json":
                        manifest[rel_path] = compute_sha256(p)
    return manifest
def check_protected(update_mode: bool = False) -> bool:
    if not MANIFEST_FILE.exists():
        if not update_mode:
            print(f"FAILED: Protected manifest file {MANIFEST_FILE} is missing. Refusing to create baseline without --update flag.")
            return False
        manifest = generate_manifest()
        MANIFEST_FILE.parent.mkdir(parents=True, exist_ok=True)
        MANIFEST_FILE.write_text(json.dumps(manifest, indent=2) + "\n")
        print(f"Recorded protected manifest with {len(manifest)} files.")
        return True

    if update_mode:
        manifest = generate_manifest()
        MANIFEST_FILE.parent.mkdir(parents=True, exist_ok=True)
        MANIFEST_FILE.write_text(json.dumps(manifest, indent=2) + "\n")
        print(f"Updated protected manifest with {len(manifest)} files.")
        return True

    expected = json.loads(MANIFEST_FILE.read_text())
    current = generate_manifest()
    
    mismatches = []
    for path, exp_hash in expected.items():
        if path not in current:
            mismatches.append(f"Deleted protected file: {path}")
        elif current[path] != exp_hash:
            mismatches.append(f"Modified protected file: {path}")
            
    for path in current:
        if path not in expected:
            mismatches.append(f"Newly added protected file: {path}")

    if mismatches:
        print("FAILED: Protected path violations detected:")
        for m in mismatches:
            print(f"  {m}")
        print("To update protected manifest after formal approval, run: python3 ci/check_protected_paths.py --update")
        return False
    
    print(f"PASSED: All {len(current)} protected paths match recorded manifest.")
    return True

if __name__ == "__main__":
    update = "--update" in sys.argv
    success = check_protected(update_mode=update)
    sys.exit(0 if success else 1)
