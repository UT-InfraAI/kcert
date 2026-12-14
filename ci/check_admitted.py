#!/usr/bin/env python3
"""
CI Policy Check: no Admitted / admit in proof sources.
Main branch must have zero Admitted proofs.

The check lexes each library file (ci/rocq_lexer.py): it removes nested
comments and string literals and splits the code into sentences. It then flags

- the vernacular command Admitted: a sentence that is exactly "Admitted";
- the tactic admit: the identifier admit in tactic position, that is at the
  start of a sentence, after a tactical (try, repeat, do n, now, ...), after
  one of ; | || + [ ( or after := in a tactic definition, and followed by the
  end of the sentence or one of ; | || + ] ).

Identifiers such as a hypothesis or binder named Admitted or admit, and
qualified names such as M.admit, are not flagged. The strict assumption audit
(ci/check_assumptions.py) independently rejects any admitted proof in the
dependency cone of its listed statements, since Rocq records an admitted proof
as an axiom.
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
from ci.rocq_lexer import code_only, is_identifier_at, line_of, sentences  # noqa: E402

# Directories subject to the strict no-Admitted policy; every -Q/-R root of _CoqProject is added.
VERIFIED_DIRS = ["src/spec", "src/analyses", "src/framework", "src/domains", "src/forms", "src/core",
                 "src/numerics", "src/emit", "src/extract", "src/policies"]

ADMIT = re.compile(r"admit")
TACTICALS = ("try", "repeat", "progress", "now", "abstract", "solve", "first", "once", "exactly_once", "time",
             "timeout", "do", "by", "unshelve", "tryif", "then", "else", "lazy", "infoH", "fail", "assert_succeeds",
             "assert_fails", "exists")
BEFORE = re.compile(r"(?:^|;|\|\|?|\+|\[|\(|\b(?:" + "|".join(TACTICALS) + r")(?:\s+\d+)?)\s*$")
AFTER = re.compile(r"\s*(?:$|;|\|\|?|\+|\]|\))")
TACTIC_DEFINITION = re.compile(r"(?:Local\s+|Global\s+|#\[[^\]]*\]\s*)*(?:Ltac2?|Tactic\s+Notation)\b")


def library_dirs(root=ROOT):
    dirs = list(VERIFIED_DIRS)
    project = root / "_CoqProject"
    if project.exists():
        for line in project.read_text().splitlines():
            parts = line.split()
            if len(parts) == 3 and parts[0] in ("-Q", "-R") and parts[1] not in dirs:
                dirs.append(parts[1])
    return dirs


def admitted_in(source):
    """(line, token, sentence) of each Admitted command or admit tactic in Rocq source."""
    code = code_only(source)
    found = []
    for offset, text in sentences(code):
        if text.strip() == "Admitted":
            found.append((line_of(code, offset), "Admitted", text.strip()))
            continue
        for match in ADMIT.finditer(text):
            start, end = match.span()
            if not is_identifier_at(text, start, end) or not AFTER.match(text, end):
                continue
            before = text[:start]
            tactic = BEFORE.search(before) or (before.rstrip().endswith(":=") and TACTIC_DEFINITION.match(text))
            if tactic:
                found.append((line_of(code, offset + start), "admit", " ".join(text.split())))
    return found


def check_no_admitted(root=ROOT):
    violations = []
    for dir_name in library_dirs(root):
        dir_path = root / dir_name
        if not dir_path.is_dir():
            continue
        for v_file in sorted(dir_path.rglob("*.v")):
            relative = v_file.relative_to(root)
            try:
                found = admitted_in(v_file.read_text(encoding="utf-8"))
            except ValueError as error:
                violations.append((relative, 0, "lexer", str(error)))
                continue
            violations.extend((relative, line, token, text) for line, token, text in found)

    if violations:
        print(f"FAILED: Found {len(violations)} Admitted/admit occurrences in verified paths:")
        for file_path, line_no, kw, line in violations:
            print(f"  {file_path}:{line_no}: [{kw}] {line[:200]}")
        return False
    print("PASSED: Zero Admitted/admit statements found in verified paths.")
    return True


if __name__ == "__main__":
    sys.exit(0 if check_no_admitted() else 1)
