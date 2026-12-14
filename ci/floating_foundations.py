"""Exact, result-scoped dependency audit for the pinned numerical reference."""
import hashlib
import json
import re
import shutil
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
NAME = r"[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*"
PRINT = re.compile(r"^Print Assumptions (" + NAME + r")\.$", re.MULTILINE)
DECLARATION = re.compile(r"\b(?:Definition|Fixpoint|CoFixpoint|Inductive|CoInductive|Record|Lemma|Theorem|Corollary|Fact|Remark|Proposition|Instance)\s+(\w+)\b")
AXIOM = re.compile(r"^(" + NAME + r")\s*:\s*(.*)$")
BEGIN = "KDSL-AUDIT-BEGIN "
END = "KDSL-AUDIT-END "


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load_path_roots(root):
    """Return (directory, logical prefix) pairs from the -Q/-R lines of _CoqProject."""
    roots = []
    for line in (root / "_CoqProject").read_text().splitlines():
        parts = line.split()
        if len(parts) == 3 and parts[0] in ("-Q", "-R"):
            roots.append((parts[1].rstrip("/"), parts[2]))
    return roots


def load_path_flags(root):
    flags = []
    for directory, prefix in load_path_roots(root):
        flags += ["-Q", str(root / directory), prefix]
    return flags


def logical_module(root, path):
    """Logical name of a repository-relative .v path under the longest matching load-path root."""
    best = None
    for directory, prefix in load_path_roots(root):
        if path.startswith(directory + "/") and (best is None or len(directory) > len(best[0])):
            best = (directory, prefix)
    if best is None:
        raise ValueError("Numerical module outside every load-path root: " + path)
    return best[1] + "." + path[len(best[0]) + 1:-2].replace("/", ".")


def without_comments(source):
    """Remove nested Rocq comments before checking declaration coverage."""
    depth, pos, result = 0, 0, []
    while pos < len(source):
        pair = source[pos:pos + 2]
        if pair == "(*":
            depth += 1
            result.append(" ")
            pos += 2
        elif pair == "*)":
            if not depth:
                raise ValueError("Unmatched comment terminator")
            depth -= 1
            result.append(" ")
            pos += 2
        else:
            result.append(source[pos] if depth == 0 else " ")
            pos += 1
    if depth:
        raise ValueError("Unclosed comment")
    return "".join(result)


def validate_registry(root, policy, audit_source):
    if policy.get("schema") != "kcert.floating-foundations/v1":
        raise ValueError("Unsupported floating foundation policy")
    if policy.get("library") != {"package": "coq-flocq", "version": "4.2.2", "version_number": 40202}:
        raise ValueError("Unreviewed Flocq version")
    pins = json.loads((root / "docs/toolchain_pins.json").read_text())["tools"]
    if pins.get("flocq") != "4.2.2" or pins.get("rocq") != "9.1.1":
        raise ValueError("Numerical toolchain pins do not match the reviewed policy")
    strict = root / "test/check_statement_assumptions.v"
    if digest(strict) != policy["strict_audit_sha256"]:
        raise ValueError("Existing strict audit changed; review its zero-axiom coverage separately")
    modules = policy["modules"]
    # Every module under a numerical root is registered; the default root is src/spec/numerics.
    numerical_roots = policy.get("roots", ["src/spec/numerics"])
    files = {str(path.relative_to(root)) for directory in numerical_roots for path in (root / directory).rglob("*.v")}
    if files != set(modules):
        raise ValueError("Numerical source registry is incomplete or stale")
    scopes = tuple(logical_module(root, directory + "/_.v")[:-1] for directory in numerical_roots)
    required = set()
    for path, prefix in modules.items():
        if prefix != logical_module(root, path):
            raise ValueError("Invalid numerical module identity")
        source = without_comments((root / path).read_text())
        # Nested modules need an explicit coverage implementation before admission.
        if re.search(r"\bModule\b", source):
            raise ValueError("Nested numerical modules are outside this registry schema")
        if re.search(r"\b(?:Axiom|Axioms|Parameter|Parameters|Hypothesis|Hypotheses|Variable|Variables|Context|Section)\b", source):
            raise ValueError("Global numerical assumptions or section parameters require separate review")
        required.update(prefix + "." + name for name in DECLARATION.findall(source))
    results = policy["results"]
    local = {name for name in results if name.startswith(scopes)}
    if local != required:
        raise ValueError("Numerical declarations lack exact audit coverage: " + str(sorted(local ^ required)))
    for name, dependencies in results.items():
        if not re.fullmatch(NAME, name) or not name.startswith(scopes + ("Flocq.",)):
            raise ValueError("Exception outside numerical or Flocq scope")
        if not isinstance(dependencies, list) or len(dependencies) != len(set(dependencies)):
            raise ValueError("Malformed or duplicate expected dependencies")
        if not set(dependencies) <= set(policy["axioms"]):
            raise ValueError("Unreviewed expected axiom")
    printed = PRINT.findall(audit_source)
    if len(printed) != len(set(printed)) or set(printed) != set(results):
        raise ValueError("Audit source and result registry differ")
    if "Goal Flocq_version = 40202%N. Proof. vm_compute. reflexivity. Qed." not in audit_source:
        raise ValueError("Missing compiled Flocq version assertion")
    return printed


def parse_dependencies(body):
    body = body.strip()
    if body == "Closed under the global context":
        return {}
    lines = body.splitlines()
    if not lines or lines[0] != "Axioms:":
        raise ValueError("Missing or malformed assumptions output")
    dependencies, current = {}, None
    for line in lines[1:]:
        match = AXIOM.match(line)
        if match:
            current, value = match.groups()
            if current in dependencies:
                raise ValueError("Duplicate axiom declaration")
            dependencies[current] = value
        elif current is not None and line[:1].isspace() and line.strip():
            dependencies[current] += " " + line.strip()
        elif line.strip():
            raise ValueError("Unexpected assumptions output: " + line)
    if not dependencies:
        raise ValueError("Empty axiom block")
    for name, value in dependencies.items():
        dependencies[name] = " ".join(value.split())
        if not dependencies[name] or "..." in dependencies[name]:
            raise ValueError("Incomplete axiom type")
    return dependencies


def validate_output(output, results, axioms):
    seen, current, body = {}, None, []
    for line in output.splitlines():
        if line.startswith(BEGIN):
            name = line[len(BEGIN):]
            if current is not None or name in seen or name not in results:
                raise ValueError("Duplicate, nested, or unknown audit result")
            current, body = name, []
        elif line.startswith(END):
            if current is None or line[len(END):] != current:
                raise ValueError("Missing or mismatched result boundary")
            dependencies = parse_dependencies("\n".join(body))
            if set(dependencies) != set(results[current]):
                raise ValueError("Changed axiom dependencies for " + current)
            for name, value in dependencies.items():
                if axioms.get(name) != value:
                    raise ValueError("Changed or unreviewed axiom type: " + name)
            seen[current] = dependencies
            current = None
        elif current is not None:
            body.append(line)
        elif line.strip():
            raise ValueError("Unexpected output outside an audit result")
    if current is not None or set(seen) != set(results):
        raise ValueError("Incomplete assumption audit")
    return seen


def instrument(source):
    def marked(match):
        name = match.group(1)
        return (f'Goal True. Proof. idtac "{BEGIN}{name}". exact I. Qed.\n'
                + match.group(0) + "\n"
                + f'Goal True. Proof. idtac "{END}{name}". exact I. Qed.')
    return PRINT.sub(marked, source)


def run_compiler(args):
    return subprocess.run(args, capture_output=True, text=True)


def check_floating_assumptions(root=ROOT, run_compile=run_compiler):
    """run_compile(command + flags + [harness]) compiles the harness; ci/audit_cache.py passes a cached one."""
    report_path = root / "outputs/ci/floating_foundation_report.json"
    report_path.parent.mkdir(parents=True, exist_ok=True)
    # Overwrite old success evidence before any action that can fail.
    report = {"schema": "kcert.floating-foundation-report/v1", "passed": False}
    report_path.write_text(json.dumps(report, indent=2) + "\n")
    try:
        policy_path = root / "ci/floating_foundation_policy.json"
        policy = json.loads(policy_path.read_text())
        audit_path = root / "test/check_floating_assumptions.v"
        source = audit_path.read_text()
        names = validate_registry(root, policy, source)
        compiler = shutil.which("rocq") or shutil.which("coqc")
        if compiler is None:
            raise ValueError("Proof compiler unavailable")
        version = subprocess.run([compiler, "--version"], capture_output=True, text=True)
        if version.returncode != 0 or not re.search(r"\bversion 9\.1\.1\b", version.stdout):
            raise ValueError("Running proof compiler differs from the reviewed Rocq version")
        command = [compiler] + (["compile"] if Path(compiler).name == "rocq" else [])
        harness = root / "outputs/ci/FloatingAssumptions.v"
        harness.write_text(instrument(source))
        run = run_compile(command + load_path_flags(root) + [str(harness)])
        (root / "outputs/ci/floating_assumptions.log").write_text(run.stdout + run.stderr)
        if run.returncode != 0:
            raise ValueError("Numerical audit compilation failed: " + run.stderr)
        actual = validate_output(run.stdout, policy["results"], policy["axioms"])
        report.update(passed=True, library=policy["library"], compiler_version=version.stdout.strip(),
                      policy_sha256=digest(policy_path),
                      audit_sha256=digest(audit_path), strict_audit_sha256=policy["strict_audit_sha256"],
                      results=actual, result_count=len(names),
                      closed_count=sum(not dependencies for dependencies in actual.values()))
        print(f"PASSED: {len(names)} numerical constants have their exact reviewed dependency sets.")
        print(f"Report: {report_path}")
        return True
    except (ValueError, KeyError, TypeError, OSError, json.JSONDecodeError) as error:
        report["error"] = str(error)
        print("FAILED: Floating foundation audit: " + str(error))
        return False
    finally:
        report_path.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
