#!/usr/bin/env python3
"""
CI Policy Check: library modules import only their own or lower layers.

Layers and ranks are listed in ci/layers.json. Existing violations are listed in
ci/layer_allowlist.txt; the check fails on any violation that is not listed and on
any listed entry that no longer occurs, so the allowlist can only shrink.
Run with --write-allowlist after removing violations to drop stale entries.
"""
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LAYERS = ROOT / "ci" / "layers.json"
ALLOWLIST = ROOT / "ci" / "layer_allowlist.txt"

REQUIRE = re.compile(r"(?:\bFrom\s+(\S+)\s+)?\bRequire\s+(?:(?:Import|Export)\s+)?([\w.\s]*?)\.(?=\s|$)")


COMMENT_TOKEN = re.compile(r"\(\*|\*\)")


def without_comments(text):
    """Remove (possibly nested) Rocq comments; string literals in Require lines are not expected."""
    if "(*" not in text:
        return text
    out, depth, pos = [], 0, 0
    for match in COMMENT_TOKEN.finditer(text):
        if depth == 0:
            out.append(text[pos:match.start()])
        if match.group(0) == "(*":
            depth += 1
        elif depth > 0:
            depth -= 1
        else:
            out.append("*)")
        pos = match.end()
    if depth == 0:
        out.append(text[pos:])
    return "".join(out)


def load_paths(root=ROOT):
    """Map logical module names to source files using the -Q roots of _CoqProject."""
    roots = []
    for line in (root / "_CoqProject").read_text().splitlines():
        parts = line.split()
        if len(parts) == 3 and parts[0] in ("-Q", "-R"):
            roots.append((root / parts[1], parts[2]))
    modules = {}
    for directory, prefix in roots:
        for path in sorted(directory.rglob("*.v")):
            relative = path.relative_to(directory).with_suffix("")
            modules[prefix + "." + ".".join(relative.parts)] = path
    return modules


def resolve(prefix, name, modules, by_suffix):
    full = f"{prefix}.{name}" if prefix else name
    if full in modules:
        return full
    candidates = [m for m in by_suffix.get(full, []) if not prefix or m.startswith(prefix + ".")]
    return candidates[0] if len(candidates) == 1 else None


def imports(path, modules, by_suffix):
    """Yield (imported module or None, written name) for each Kcert Require in a file."""
    text = without_comments(path.read_text(encoding="utf-8"))
    for prefix, names in REQUIRE.findall(text):
        for name in names.split():
            written = f"{prefix}.{name}" if prefix else name
            if not written.startswith("Kcert."):
                continue
            yield resolve(prefix, name, modules, by_suffix), written


def layer_of(module, layers):
    best = None
    for layer in layers:
        for prefix in layer["prefixes"]:
            if (module == prefix or module.startswith(prefix + ".")) and (best is None or len(prefix) > best[0]):
                best = (len(prefix), layer)
    return best[1] if best else None


def violations(root=ROOT):
    layers = json.loads(LAYERS.read_text())["layers"]
    modules = load_paths(root)
    by_suffix = {}
    for module in modules:
        parts = module.split(".")
        for i in range(len(parts)):
            by_suffix.setdefault(".".join(parts[i:]), []).append(module)
    found, unresolved = set(), []
    for module, path in modules.items():
        source_layer = layer_of(module, layers)
        if source_layer is None:
            continue
        for target, written in imports(path, modules, by_suffix):
            if target is None:
                unresolved.append(f"{path.relative_to(root)}: {written}")
                continue
            target_layer = layer_of(target, layers)
            if target_layer is not None and target_layer["rank"] > source_layer["rank"]:
                found.add(f"{module} {target}")
    return found, unresolved


def main():
    found, unresolved = violations()
    if unresolved:
        print("FAILED: Unresolved Kcert imports:")
        for item in unresolved:
            print("  " + item)
        return False
    if "--write-allowlist" in sys.argv:
        ALLOWLIST.write_text("".join(line + "\n" for line in sorted(found)))
        print(f"Wrote {len(found)} allowed layer violations to {ALLOWLIST.relative_to(ROOT)}.")
        return True
    allowed = set(ALLOWLIST.read_text().split("\n")) - {""} if ALLOWLIST.exists() else set()
    new, stale = sorted(found - allowed), sorted(allowed - found)
    if new:
        print(f"FAILED: {len(new)} new upward layer imports (see ci/layers.json):")
        for item in new:
            print("  " + item.replace(" ", " imports "))
    if stale:
        print(f"FAILED: {len(stale)} allowlisted layer imports no longer occur; remove them with --write-allowlist:")
        for item in stale:
            print("  " + item)
    if new or stale:
        return False
    print(f"PASSED: No new upward layer imports ({len(found)} allowlisted remain).")
    return True


if __name__ == "__main__":
    sys.exit(0 if main() else 1)
