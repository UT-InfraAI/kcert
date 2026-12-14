"""Audit of the device hypotheses of the hardware profiles (#370, #548, #561).

The development declares no axioms. The declared hardware arithmetic computes
with a hardware model hw : fp32_hardware_functions taken from the memory
configuration (spec/target/HardwareArithmetic.v). Its documented properties,
and the conformance of the device to it, are hypotheses that theorems state
explicitly. The TF32 m16n8k8 envelope premise (spec/target/Tf32Numerics.v) and
its progress premise are hypotheses in the same sense. Each premise has a
profile-parametric form and a named A100 instance; the policy lists both
names and the profiles that instantiate them. This audit checks:

- no library file declares an axiom: no Axiom, Parameter or Conjecture (or
  their plurals), with any locality or attribute prefix such as Local or
  #[local], no Declare Instance, and no Hypothesis, Variable or Context
  outside a section, where Rocq declares it as an axiom. The sentences come
  from ci/rocq_lexer.py, so comments and strings are ignored;
- every declaration of the hardware modules has its exact reviewed dependency
  set (test/check_hardware_assumptions.v): none, or only the approved real
  number foundations of ci/floating_foundation_policy.json;
- the hardware hypotheses of ci/hardware_hypothesis_policy.json occur in the
  statements of exactly the listed theorems. Candidates are every theorem in
  a library file that mentions a hypothesis, or a definition that mentions
  one, directly or through other such definitions; the statement of each
  candidate is printed by the proof compiler (Check) and searched;
- no other declaration reaches a hypothesis (#1694). The printed search sees
  only a hypothesis named in a statement, in theorems declared by a theorem
  keyword. ci/statement_graph.ml therefore reads the types and transparent
  bodies of every library declaration from the compiled files, as the kernel
  stores them. A declaration reaches a hypothesis when its type mentions it,
  or mentions a definition, record or inductive type that does so, directly or
  through others; the search stops at a hypothesis. Every declaration with a
  hypothesis that hypothesis_statements does not list for it must be listed
  exactly, in kernel_statements (its statement assumes the hypothesis, proves
  it, or is conditional on it) or in kernel_mentions (data or a function whose
  type only mentions it, such as a projection of a record with a conditional
  proof field). A premise written out again without its name is not detected;
  Include and <+, which copy declarations that way, are refused in the sources.

The report outputs/ci/hardware_hypothesis_report.json lists, for every
theorem, the hypotheses in its statement.
"""
import json
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from ci import rocq_lexer  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
POLICY = "ci/hardware_hypothesis_policy.json"
AUDIT = "test/check_hardware_assumptions.v"
GRAPH = Path(__file__).with_name("statement_graph.ml")
GRAPH_JOBS = 8
LIBRARY = ("src/spec", "src/analyses", "src/framework", "src/domains", "src/forms", "src/core",
           "src/numerics", "src/emit", "src/extract", "src/policies")
# A declaration that adds an axiom to the global environment. Hypothesis, Variable and Context declare
# section variables inside a section and local axioms outside one.
PREFIX = r"(?:#\[[^\]]*\]\s*|(?:Local|Global|Polymorphic|Monomorphic|Cumulative|NonCumulative|Private|Program)\s+)*"
DECLARED = re.compile(r"\s*" + PREFIX + r"(?P<kind>Axioms?|Parameters?|Conjectures?|Declare\s+Instance|Hypothes[ie]s|Variables?|Context)"
                      r"(?![\w'])\s*\(?\s*(?P<name>[A-Za-z_][A-Za-z_0-9']*|`?\{|`?\[|`?\()?", re.S)
# Include and <+ copy declarations under new kernel names, so a copied premise would not be recognized (#1694).
COPIES = re.compile(r"\s*" + PREFIX + r"(?:Include(?![\w'])|(?:Declare\s+)?Module(?![\w']).*<\+)", re.S)
SECTION_ONLY = ("Hypothesis", "Hypotheses", "Variable", "Variables", "Context")
OPENS = re.compile(r"\s*(?:Section|Module(?:\s+Type)?(?:\s+(?:Import|Export))?)\s+([A-Za-z_][\w']*)(?![\w'])")
CLOSES = re.compile(r"\s*End\s+([A-Za-z_][\w']*)\s*$")
DECLARATION_START = re.compile(r"\b(Definition|Fixpoint|Inductive|Record|Lemma|Theorem|Corollary|Fact|Remark|Proposition|Instance)"
                               r"\s+([A-Za-z_][A-Za-z_0-9']*)")
THEOREM_KINDS = ("Lemma", "Theorem", "Corollary", "Fact", "Remark", "Proposition")
CHECK_BEGIN = "KDSL-HARDWARE-CHECK-BEGIN "
CHECK_END = "KDSL-HARDWARE-CHECK-END "


def load_policy(root=ROOT):
    policy = json.loads((root / POLICY).read_text())
    profiles = policy.get("profiles")
    if policy.get("schema") != "kcert.hardware-hypothesis/v2" or not isinstance(profiles, dict) or not profiles:
        raise ValueError("Unsupported hardware hypothesis policy")
    for profile, names in profiles.items():
        if not isinstance(names, list) or not names or not set(names) <= set(policy["hypotheses"]):
            raise ValueError("Profile " + profile + " names an unlisted hypothesis")
    if len({name.split(".")[-1] for name in policy["hypotheses"]}) != len(policy["hypotheses"]):
        raise ValueError("Two hypotheses have the same short name")
    return policy


def code_only(source):
    """Remove nested comments and string literals ("" escapes a quote) from Rocq source."""
    return rocq_lexer.code_only(source)


def declared_axioms(code):
    """(line, kind, name) of each axiom declaration in blanked code (code_only)."""
    found, scopes = [], []
    for offset, text in rocq_lexer.sentences(code):
        opened = OPENS.match(text)
        if opened and (text.lstrip().startswith("Section") or ":=" not in text):
            scopes.append(("Section" if text.lstrip().startswith("Section") else "Module", opened.group(1)))
            continue
        closed = CLOSES.match(text)
        if closed:
            names = [name for _, name in scopes]
            if closed.group(1) in names:
                del scopes[len(names) - 1 - names[::-1].index(closed.group(1)):]
            continue
        declared = DECLARED.match(text)
        if declared is None:
            continue
        kind = " ".join(declared.group("kind").split())
        if kind in SECTION_ONLY and any(scope == "Section" for scope, _ in scopes):
            continue
        found.append((rocq_lexer.line_of(code, offset), kind, declared.group("name") or ""))
    return found


def library_sources(root):
    sources = {}
    for directory in LIBRARY:
        for path in sorted((root / directory).rglob("*.v")):
            try:
                sources[str(path.relative_to(root))] = code_only(path.read_text())
            except ValueError as error:
                raise ValueError(f"{path.relative_to(root)}: {error}")
    return sources


def check_declarations(sources):
    """No library file declares an axiom or copies a module with Include or <+."""
    found = {path: [f"{kind} {name} (line {line})" for line, kind, name in names]
             for path, source in sources.items() if (names := declared_axioms(source))}
    if found:
        raise ValueError("Axiom declarations in the library: " + json.dumps(found))
    copies = [f"{path}:{rocq_lexer.line_of(source, offset)}" for path, source in sources.items()
              if "Include" in source or "<+" in source
              for offset, text in rocq_lexer.sentences(source) if COPIES.match(text)]
    if copies:
        raise ValueError("Include or <+ in the library: " + ", ".join(copies))


def mentions(text, names):
    """The names of names that occur in text, possibly qualified (Module.name)."""
    return {name for name in names if re.search(r"(?<![\w'])" + re.escape(name) + r"(?![\w'])", text)}


def declarations(source):
    """(kind, name, text) of each top-level declaration, the text running to the next declaration."""
    starts = list(DECLARATION_START.finditer(source))
    return [(m.group(1), m.group(2), source[m.start():starts[i + 1].start() if i + 1 < len(starts) else len(source)])
            for i, m in enumerate(starts)]


IDENTIFIER_RUN = re.compile(r"[\w']+")


def mentions_in(tokens, text, names):
    """mentions(text, names), given tokens = the set of maximal [\w'] runs of text.

    A name made only of [\w'] characters occurs with no [\w'] neighbour exactly when it is one of
    those runs; any other name falls back to the regular expression."""
    return {name for name in names
            if (name in tokens if IDENTIFIER_RUN.fullmatch(name) else mentions(text, {name}))}


def candidates(root, sources, hypotheses):
    """Theorems that may state a hardware hypothesis, with the closure of the hypothesis names
    under definitions that mention them."""
    from ci.floating_foundations import logical_module
    names = set(hypotheses)
    # Each source and declaration is tokenized once; the closure loop then only does set lookups.
    tokens = {path: set(IDENTIFIER_RUN.findall(source)) for path, source in sources.items()}
    parsed = {path: [(kind, name, text, set(IDENTIFIER_RUN.findall(text))) for kind, name, text in declarations(source)]
              for path, source in sources.items()}
    while True:
        added = set()
        for path, source in sources.items():
            if not mentions_in(tokens[path], source, names):
                continue
            for kind, name, text, text_tokens in parsed[path]:
                if kind not in THEOREM_KINDS and name not in names and mentions_in(text_tokens, text, names - {name}):
                    added.add(name)
        if not added:
            break
        names |= added
    found = {}
    for path, source in sources.items():
        if not mentions_in(tokens[path], source, names):
            continue
        module = logical_module(root, path)
        for kind, name, text in declarations(source):
            if kind in THEOREM_KINDS:
                found[module + "." + name] = module
    return found, names


def printed_statements(root, command, flags, found, run_compile=None):
    modules = sorted(set(found.values()))
    lines = [f"Require {module}." for module in modules]
    for name in sorted(found):
        lines += [f'Goal True. Proof. idtac "{CHECK_BEGIN}{name}". exact I. Qed.', f"Check @{name}.",
                  f'Goal True. Proof. idtac "{CHECK_END}{name}". exact I. Qed.']
    harness = root / "outputs/ci/HardwareStatements.v"
    harness.write_text("\n".join(lines) + "\n")
    run = (run_compile or run_compiler)(command + flags + [str(harness)])
    (root / "outputs/ci/hardware_statements.log").write_text(run.stdout + run.stderr)
    if run.returncode != 0:
        raise ValueError("Hardware statement check failed: " + run.stderr)
    statements, current, body = {}, None, []
    for line in run.stdout.splitlines():
        if line.startswith(CHECK_BEGIN):
            current, body = line[len(CHECK_BEGIN):], []
        elif line.startswith(CHECK_END):
            if current != line[len(CHECK_END):]:
                raise ValueError("Mismatched statement boundary")
            statements[current] = " ".join(" ".join(body).split())
            current = None
        elif current is not None:
            body.append(line)
    if set(statements) != set(found):
        raise ValueError("Incomplete statement check")
    return statements


def statement_graph(root, sources):
    """({constant: references of its type}, {declaration: all references another statement can unfold})
    of every library declaration, read from the compiled files by ci/statement_graph.ml."""
    from ci.floating_foundations import logical_module
    objects = [root / (path[:-2] + ".vo") for path in sources]
    missing = [str(path.relative_to(root)) for path in objects if not path.exists()]
    if missing:
        raise ValueError(f"{len(missing)} library files are not compiled: " + ", ".join(missing[:5]))
    ocamlfind = shutil.which("ocamlfind")
    if ocamlfind is None:
        raise ValueError("ocamlfind unavailable")
    prefix = "Kcert."
    with tempfile.TemporaryDirectory(dir=root / "outputs/ci", prefix="statement-graph-") as directory:
        source, reader = Path(directory) / GRAPH.name, Path(directory) / "statement_graph"
        shutil.copyfile(GRAPH, source)
        build = subprocess.run([ocamlfind, "ocamlopt", "-package", "rocq-runtime.kernel", "-thread", "-linkpkg",
                                str(source), "-o", str(reader)], capture_output=True, text=True, cwd=directory)
        if build.returncode != 0:
            raise ValueError("Statement reader compilation failed: " + build.stderr)

        def read(chunk):
            return subprocess.run([str(reader), prefix], input="".join(f"{path}\n" for path in chunk),
                                  capture_output=True, text=True)
        with ThreadPoolExecutor(max_workers=GRAPH_JOBS) as pool:
            runs = list(pool.map(read, [objects[i::GRAPH_JOBS] for i in range(GRAPH_JOBS)]))
    types, references, libraries, unsupported = {}, {}, set(), []
    for run in runs:
        if run.returncode != 0:
            raise ValueError("Statement reader failed: " + run.stderr)
        current = None
        for line in run.stdout.splitlines():
            if line.startswith("\t"):
                current.add(line[1:])
                continue
            kind, name = line.split(" ", 1)
            current = set()
            if kind == "L":
                libraries.add(name)
            elif kind == "T":
                types[name] = current
                references[name] = [current]
            elif kind == "B":
                references[name].append(current)
            elif kind == "I":
                references[name] = [current]
            else:
                unsupported.append(name)
    if unsupported:
        raise ValueError("Axioms, module types or functors in the compiled library: " + ", ".join(sorted(unsupported)))
    if libraries != {logical_module(root, path) for path in sources}:
        raise ValueError("The compiled files do not hold the library modules")
    references = {name: set().union(*parts) for name, parts in references.items()}
    unknown = set().union(*references.values()) - set(references) if references else set()
    if unknown:
        raise ValueError("References to unknown declarations: " + ", ".join(sorted(unknown)[:5]))
    return types, references


def reached_hypotheses(types, references, hypotheses):
    """{constant: hypotheses its type reaches}, for constants other than the hypotheses. The search
    unfolds definitions, records and inductive types, and stops at a hypothesis."""
    if not hypotheses <= set(references):
        raise ValueError("Unknown hypotheses: " + ", ".join(sorted(hypotheses - set(references))))
    users = {}
    for name, used in references.items():
        for target in used:
            users.setdefault(target, set()).add(name)
    reaches = {}
    for hypothesis in hypotheses:
        seen, stack = {hypothesis}, [hypothesis]
        while stack:
            name = stack.pop()
            reaches.setdefault(name, set()).add(hypothesis)
            fresh = users.get(name, set()) - seen - hypotheses
            seen |= fresh
            stack.extend(fresh)
    found = {name: set().union(*(reaches.get(target, ()) for target in used))
             for name, used in types.items() if name not in hypotheses}
    return {name: used for name, used in found.items() if used}


def check_hidden_hypotheses(root, sources, policy):
    """Every hypothesis a declaration reaches is listed: printed by its statement (hypothesis_statements),
    or else in kernel_statements or kernel_mentions."""
    types, references = statement_graph(root, sources)
    reached = {name: {used.split(".")[-1] for used in full}
               for name, full in reached_hypotheses(types, references, set(policy["hypotheses"])).items()}
    printed = policy["hypothesis_statements"]
    unseen = {name: sorted(set(used) - reached.get(name, set())) for name, used in printed.items()}
    unseen = {name: used for name, used in unseen.items() if used}
    if unseen:
        raise ValueError("Printed hypotheses that the compiled statements do not reach: " + json.dumps(unseen))
    hidden = {name: sorted(used - set(printed.get(name, ()))) for name, used in reached.items()}
    hidden = {name: used for name, used in hidden.items() if used}
    statements, mentioned = policy["kernel_statements"], policy["kernel_mentions"]
    if set(statements) & set(mentioned):
        raise ValueError("Listed in both kernel tables: " + ", ".join(sorted(set(statements) & set(mentioned))))
    expected = {name: sorted(used) for name, used in {**statements, **mentioned}.items()}
    if hidden != expected:
        difference = {name: {"reached": hidden.get(name), "expected": expected.get(name)}
                      for name in sorted(set(hidden) | set(expected)) if hidden.get(name) != expected.get(name)}
        raise ValueError("Hardware hypotheses behind definitions differ from the policy: " + json.dumps(difference))
    return hidden, len(types)


def run_compiler(args):
    return subprocess.run(args, capture_output=True, text=True)


def check_hardware_assumptions(root=ROOT, run_compile=run_compiler):
    """run_compile(command + flags + [harness]) compiles a harness; ci/audit_cache.py passes a cached one."""
    from ci.floating_foundations import (DECLARATION, PRINT, digest, instrument, load_path_flags,
                                         logical_module, validate_output, without_comments)
    report_path = root / "outputs/ci/hardware_hypothesis_report.json"
    report_path.parent.mkdir(parents=True, exist_ok=True)
    report = {"schema": "kcert.hardware-hypothesis-report/v1", "passed": False}
    report_path.write_text(json.dumps(report, indent=2) + "\n")
    try:
        policy = load_policy(root)
        floating = json.loads((root / "ci/floating_foundation_policy.json").read_text())
        sources = library_sources(root)
        check_declarations(sources)
        required = set()
        for path, prefix in policy["modules"].items():
            if prefix != logical_module(root, path):
                raise ValueError("Invalid hardware module identity")
            required.update(prefix + "." + name for name in DECLARATION.findall(without_comments((root / path).read_text())))
        results = policy["results"]
        if set(results) != required:
            raise ValueError("Hardware declarations lack exact audit coverage: " + str(sorted(set(results) ^ required)))
        allowed = floating["axioms"]
        for name, dependencies in results.items():
            if not set(dependencies) <= set(allowed) or len(set(dependencies)) != len(dependencies):
                raise ValueError("Unreviewed hardware dependency for " + name)
        audit_path = root / AUDIT
        source = audit_path.read_text()
        printed = PRINT.findall(source)
        if len(printed) != len(set(printed)) or set(printed) != set(results):
            raise ValueError("Hardware audit source and result registry differ")
        compiler = shutil.which("rocq") or shutil.which("coqc")
        if compiler is None:
            raise ValueError("Proof compiler unavailable")
        command = [compiler] + (["compile"] if Path(compiler).name == "rocq" else [])
        flags = load_path_flags(root)
        harness = root / "outputs/ci/HardwareAssumptions.v"
        harness.write_text(instrument(source))
        run = run_compile(command + flags + [str(harness)])
        (root / "outputs/ci/hardware_assumptions.log").write_text(run.stdout + run.stderr)
        if run.returncode != 0:
            raise ValueError("Hardware audit compilation failed: " + run.stderr)
        validate_output(run.stdout, results, allowed)
        # The hypotheses occur in the statements of exactly the listed theorems.
        hypotheses = {name.split(".")[-1]: name for name in policy["hypotheses"]}
        found, closure = candidates(root, sources, set(hypotheses))
        statements = printed_statements(root, command, flags, found, run_compile)
        stated = {name: sorted(mentions(statement.split(":", 1)[-1], set(hypotheses)))
                  for name, statement in statements.items()}
        stated = {name: used for name, used in stated.items() if used}
        expected = {name: sorted(used) for name, used in policy["hypothesis_statements"].items()}
        if stated != expected:
            difference = {name: {"stated": stated.get(name), "expected": expected.get(name)}
                          for name in sorted(set(stated) | set(expected)) if stated.get(name) != expected.get(name)}
            raise ValueError("Hardware hypotheses in theorem statements differ from the policy: " + json.dumps(difference))
        hidden, constants = check_hidden_hypotheses(root, sources, policy)
        report.update(passed=True, kernel_constants=constants, hidden_hypotheses=hidden, policy_sha256=digest(root / POLICY), audit_sha256=digest(audit_path),
                      result_count=len(results), axiom_declarations=0, hypothesis_names=sorted(closure),
                      checked_statements=len(statements), hypothesis_statements=stated)
        print(f"PASSED: no library axioms; {len(results)} hardware results have their exact reviewed dependency sets; "
              f"{len(stated)} of {len(statements)} candidate theorem statements state the hardware hypothesis, "
              f"exactly as listed; {len(hidden)} of {constants} compiled constants reach one otherwise, "
              f"exactly as listed. Report: {report_path}")
        return True
    except (ValueError, KeyError, TypeError, OSError, json.JSONDecodeError) as error:
        report["error"] = str(error)
        print("FAILED: Hardware hypothesis audit: " + str(error))
        return False
    finally:
        report_path.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")


def check_library_declarations(root=ROOT):
    """The declaration scan alone: it needs no proof compiler (the full audit runs it first)."""
    try:
        sources = library_sources(root)
        check_declarations(sources)
    except ValueError as error:
        print("FAILED: Library declaration scan: " + str(error))
        return False
    print(f"PASSED: no axiom declarations in {len(sources)} library files.")
    return True


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--declarations-only", action="store_true",
                        help="only scan library sources for axiom declarations (no proof compiler needed)")
    arguments = parser.parse_args()
    if arguments.declarations_only:
        sys.exit(0 if check_library_declarations() else 1)
    sys.exit(0 if check_hardware_assumptions() else 1)
