#!/usr/bin/env python3
"""Move Rocq library modules and update every reference to them.

Usage: python3 scripts/rename_modules.py MAP [--dry-run]

MAP has one "Old.Logical.Name New.Logical.Name" pair per line ('#' starts a comment).
Files move with `git mv` to the path implied by the -Q roots of _CoqProject.
The tool rewrites:
  * `From P Require Import ...` statements, splitting a statement where a moved module
    changes its prefix so that the import order, and therefore name resolution, is unchanged;
  * fully qualified names (`Kcert.Old.Module` and `Kcert.Old.Module.name`) in .v, .ml, .py,
    .json, .md files and the Makefile;
  * repository-relative file paths (`analyses/Old.v`) in docs, policies and scripts.
Archived evidence (docs/validation, study, bench result directories) is left unchanged.
Regenerate the strict-audit digest and the hash manifests afterwards.
"""
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
from ci.check_layers import REQUIRE, load_paths, resolve  # noqa: E402

SCANNED_SUFFIXES = (".v", ".ml", ".mli", ".py", ".json", ".md")
SKIPPED_PARTS = {"validation", "evidence", "results", "records", "outputs", "study", ".git", "__pycache__"}
BUILD_SUFFIXES = (".vo", ".vok", ".vos", ".glob")


def roots():
    found = []
    for line in (ROOT / "_CoqProject").read_text().splitlines():
        parts = line.split()
        if len(parts) == 3 and parts[0] in ("-Q", "-R"):
            found.append((parts[1], parts[2]))
    return sorted(found, key=lambda r: -len(r[1]))


def module_path(module):
    for directory, prefix in roots():
        if module.startswith(prefix + "."):
            return Path(directory, *module[len(prefix) + 1:].split(".")).with_suffix(".v")
    raise SystemExit(f"No -Q root covers {module}")


def read_map(path):
    mapping = {}
    for line in Path(path).read_text().splitlines():
        line = line.split("#", 1)[0].strip()
        if line:
            old, new = line.split()
            mapping[old] = new
    return mapping


GENERATED = {"docs/protected_manifest.json", "ci/core_snapshot.sha256"}


def scanned_files():
    for path in ROOT.rglob("*"):
        rel = path.relative_to(ROOT)
        if set(rel.parts) & SKIPPED_PARTS or not path.is_file() or str(rel) in GENERATED:
            continue
        # Benchmark packages keep their recorded reports and inputs; only their sources move.
        if rel.parts[0] == "bench" and path.suffix != ".v":
            continue
        if path.suffix in SCANNED_SUFFIXES or path.name == "Makefile":
            yield path


def split_statement(match, mapping, modules, by_suffix):
    """Rewrite one Require statement; return None when it mentions no moved module."""
    prefix, names = match.group(1), match.group(2)
    head = match.group(0)[:match.start(2) - match.start(0)]
    kind = re.search(r"Require\s+(Import\s+|Export\s+)?", head).group(0).strip()
    tokens = names.split()
    resolved = [resolve(prefix, t, modules, by_suffix) for t in tokens]
    if not any(r in mapping for r in resolved):
        return None
    groups = []  # list of (from prefix or None, [tokens])
    for token, target in zip(tokens, resolved):
        if target in mapping:
            new = mapping[target]
            if prefix and new.startswith(prefix + "."):
                entry = (prefix, new[len(prefix) + 1:])
            elif prefix:
                parent, last = new.rsplit(".", 1)
                entry = (parent, last)
            else:
                entry = (None, new)
        else:
            entry = (prefix or None, token)
        if groups and groups[-1][0] == entry[0]:
            groups[-1][1].append(entry[1])
        else:
            groups.append((entry[0], [entry[1]]))
    lines = [(f"From {p} " if p else "") + f"{kind} {' '.join(ts)}." for p, ts in groups]
    return "\n".join(lines)


def main():
    if len(sys.argv) < 2:
        raise SystemExit(__doc__)
    dry = "--dry-run" in sys.argv
    mapping = read_map(sys.argv[1])
    modules = load_paths(ROOT)
    for old, new in mapping.items():
        if old not in modules:
            raise SystemExit(f"Unknown module {old}")
        if new in modules:
            raise SystemExit(f"Target already exists: {new}")
    by_suffix = {}
    for module in modules:
        parts = module.split(".")
        for i in range(len(parts)):
            by_suffix.setdefault(".".join(parts[i:]), []).append(module)
    paths = {str(modules[o].relative_to(ROOT)): str(module_path(n)) for o, n in mapping.items()}
    qualified = re.compile(r"(?<![\w.])(" + "|".join(re.escape(o) for o in sorted(mapping, key=len, reverse=True)) + r")(?![\w])")
    # Paths may follow ../ in relative links but not another path component.
    path_pattern = re.compile(r"(?<![\w-])(?<![\w-]/)(" + "|".join(re.escape(p) for p in sorted(paths, key=len, reverse=True)) + r")(?![\w])")

    changed = []
    for path in scanned_files():
        text = path.read_text(encoding="utf-8", errors="surrogateescape")
        new_text = text
        if path.suffix == ".v":
            pieces, last = [], 0
            for match in REQUIRE.finditer(new_text):
                replacement = split_statement(match, mapping, modules, by_suffix)
                if replacement is not None:
                    pieces.append(new_text[last:match.start()])
                    pieces.append(replacement)
                    last = match.end()
            pieces.append(new_text[last:])
            new_text = "".join(pieces)
        new_text = qualified.sub(lambda m: mapping[m.group(1)], new_text)
        # Paths appear relative to the repository root or behind ../ links.
        new_text = path_pattern.sub(lambda m: paths[m.group(1)], new_text)
        if new_text != text:
            changed.append(str(path.relative_to(ROOT)))
            if not dry:
                path.write_text(new_text, encoding="utf-8", errors="surrogateescape")
    for old_path, new_path in paths.items():
        print(f"move {old_path} -> {new_path}")
        if not dry:
            (ROOT / new_path).parent.mkdir(parents=True, exist_ok=True)
            subprocess.run(["git", "mv", old_path, new_path], cwd=ROOT, check=True)
            stem = ROOT / old_path
            for suffix in BUILD_SUFFIXES:
                stem.with_suffix(suffix).unlink(missing_ok=True)
            stem.with_name("." + stem.stem + ".aux").unlink(missing_ok=True)
    print(f"{'would update' if dry else 'updated'} {len(changed)} files")
    for item in changed:
        print("  " + item)
    if not dry:
        print("Next: remove Makefile.coq, rebuild, re-hash the strict audit, and regenerate the manifests.")


if __name__ == "__main__":
    main()
