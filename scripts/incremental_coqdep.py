#!/usr/bin/env python3
"""Keep .Makefile.coq.d current without rescanning the whole tree on every edit.

coq_makefile regenerates .Makefile.coq.d with `rocq dep` over every file whenever
any .v file changes (about 45 s on NFS). A file's dependencies depend only on its
Require/Load/Declare commands and on the set of files, so this script:

* runs the full `rocq dep` when the file set, _CoqProject or the state is new;
* otherwise re-runs `rocq dep` only for changed files whose import commands
  changed, and splices their entries into the existing dependency file;
* then marks the dependency file current, so Makefile.coq does not regenerate it.

Usage: incremental_coqdep.py <_CoqProject> <file.v>...
       incremental_coqdep.py --check-built <file.v>...   (fail if a file has no .vo)
"""
import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path

DEPFILE = Path(".Makefile.coq.d")
STATE = Path(".Makefile.coq.d.state")
ROCQ = os.environ.get("COQBIN", "") + "rocq"
COMMAND = re.compile(r"\b(?:Require|Load|Declare\s+ML\s+Module|Add\s+LoadPath)\b")
TERMINATOR = re.compile(r"\.(?=\s|$)")


def import_signature(path):
    """Hash of every Require/Load-style sentence, from its line start to its final period."""
    text = path.read_text(encoding="utf-8", errors="replace")
    digest = hashlib.sha256()
    for match in COMMAND.finditer(text):
        start = text.rfind("\n", 0, match.start()) + 1
        end = TERMINATOR.search(text, match.end())
        digest.update(" ".join(text[start:end.end() if end else len(text)].split()).encode() + b"\0")
    return digest.hexdigest()


def project_flags(project):
    flags = []
    for line in Path(project).read_text().splitlines():
        line = line.strip()
        if line.startswith("-"):
            flags.extend(line.split())
    return flags


def rocq_dep(arguments):
    result = subprocess.run([ROCQ, "dep", "-vos", "-dyndep", "var", *arguments], check=True, stdout=subprocess.PIPE, text=True)
    return result.stdout


def entry_owner(line):
    """The source stem an entry line belongs to (its first target without extension)."""
    first = line.split(" ", 1)[0]
    for suffix in (".vo", ".vos"):
        if first.endswith(suffix):
            return first[: -len(suffix)]
    return None


def write_state(project, files):
    state = {"project": hashlib.sha256(Path(project).read_bytes()).hexdigest(),
             "files": {name: import_signature(Path(name)) for name in files}}
    STATE.write_text(json.dumps(state, sort_keys=True))


def full(project, files):
    DEPFILE.write_text(rocq_dep(["-f", project, *files]))
    write_state(project, files)
    print(f"incremental_coqdep: full dependency scan of {len(files)} files")


def main(project, files):
    files = sorted(set(files))
    try:
        state = json.loads(STATE.read_text())
        depfile_time = DEPFILE.stat().st_mtime
    except (OSError, ValueError):
        return full(project, files)
    if state.get("project") != hashlib.sha256(Path(project).read_bytes()).hexdigest() or sorted(state.get("files", {})) != files:
        return full(project, files)
    changed = [name for name in files if Path(name).stat().st_mtime > depfile_time]
    if not changed:
        return
    signatures = {name: import_signature(Path(name)) for name in changed}
    rescan = [name for name in changed if signatures[name] != state["files"][name]]
    if rescan:
        stems = {name[:-2] for name in rescan}
        kept = [line for line in DEPFILE.read_text().splitlines(keepends=True) if entry_owner(line) not in stems]
        DEPFILE.write_text("".join(kept) + rocq_dep([*project_flags(project), *rescan]))
        state["files"].update(signatures)
        STATE.write_text(json.dumps(state, sort_keys=True))
    else:
        os.utime(DEPFILE)
    print(f"incremental_coqdep: {len(changed)} changed, {len(rescan)} rescanned")


def check_built(files):
    """A proof build that skipped files must not pass."""
    missing = [name for name in files if not Path(name + "o").is_file()]
    if not files or missing:
        sys.exit(f"proof build incomplete: {len(missing)} of {len(files)} files have no .vo: " + " ".join(missing[:5]))


if __name__ == "__main__":
    if sys.argv[1] == "--check-built":
        check_built(sys.argv[2:])
        sys.exit(0)
    main(sys.argv[1], sys.argv[2:])
