#!/usr/bin/env python3
"""Content-addressed, per-module cache for the Print Assumptions audit (#401).

The reviewed audit files stay the source of truth: test/check_statement_assumptions.v (pinned by
strict_audit_sha256 in ci/floating_foundation_policy.json) and test/check_division_assumptions.v
name their statements as they resolve under the file's own imports. The generator

1. resolves every printed name to its constant with About, run on the reviewed file itself with each
   Print Assumptions replaced by About, so names resolve under exactly the original imports;
2. writes one audit file per library module, outputs/audit/<dir>/<Module>.v, which requires only
   that module and prints its statements by their full names, each preceded by a marker; the split is
   checked to cover every statement of every reviewed file exactly once;
3. writes outputs/audit/audit.mk, in which outputs/audit/<dir>/<Module>.out depends on the audit file,
   its key and <dir>/<Module>.vo, so make -j runs the module audits in parallel.

Every compilation is cached under outputs/audit-cache/<prefix>/<key>/stdout (or the
KCERT_AUDIT_CACHE directory for sharing across worktrees). The key is a sha256 over the text of
the compiled file, the sha256 of every .vo in the transitive closure of its requires (coqdep graph of
the library), the proof compiler (binary, version, runtime and installed libraries) and the load-path
flags. A hit skips Rocq. An entry records its key and the sha256 of its body; an entry that does not
verify is ignored and recomputed. Only successful compilations are stored.

The checkers in ci/check_assumptions.py read the per-statement outputs and apply unchanged rules.
`python3 ci/check_assumptions.py --full` bypasses this module and runs the monolithic audit.
"""
import argparse
from contextlib import contextmanager
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import threading
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
from ci.floating_foundations import load_path_roots

SCHEMA = "kcert.audit-cache/v2"
AUDIT_DIR = "outputs/audit"
CACHE_DIR = "outputs/audit-cache"
RESOLVE_DIR = AUDIT_DIR + "/_resolve"
MAKEFILE = AUDIT_DIR + "/audit.mk"
# Reviewed audit files split into per-module audit files, with the tag used in their markers.
SPLIT_SOURCES = (("statement", "test/check_statement_assumptions.v"),
                 ("division", "test/check_division_assumptions.v"))
MARK = "KDSL-AUDIT-MARK "
HEADER = "KDSL-AUDIT-CACHE "
# Resolution shards: fixed, so cache keys do not depend on the number of jobs.
RESOLVE_SHARDS = 16
RESOLVE_MIN_PRINTS = 150
ENVIRONMENT = ("COQPATH", "ROCQPATH", "COQLIB", "ROCQLIB", "COQCORELIB", "ROCQRUNTIMELIB", "OCAMLPATH")
EXPANDS = re.compile(r"^Expands to: (?:Constant|Inductive|Constructor) (\S+)$")
DECLARED_IN = re.compile(r"^Declared in library (\S+), line")
REQUIRE = re.compile(r"(?:\bFrom\s+([A-Za-z_][\w'.]*)\s+)?\bRequire\b(?:\s+(?:Import|Export))?"
                     r"((?:\s+[A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)*)+)\s*\.(?=\s|$)")
UNSAFE = re.compile(
    r"(?:^|\.(?=\s|$))\s*(?:#\[[^\]]*\]\s*|(?:Time|Fail|Succeed|Local|Global)\s+|Timeout\s+\d+\s+)*"
    r"(?:Load|Cd|Redirect|Extraction|Declare\s+ML|(?:Add|Remove)\s+(?:Rec\s+)?(?:LoadPath|ML\s+Path))\b"
    r"|\b(?:native_compute|native_cast_no_check|external|psatz|sos)\b"
)
# Bare single-word prefilter without sentence-boundary or multi-word whitespace anchors,
# so comments before or inside a command never bypass code_text() scanning.
UNSAFE_HINT = re.compile(
    r"\b(?:Load|Cd|Redirect|Extraction|Declare|LoadPath|Path|native_compute|native_cast_no_check|external|psatz|sos)\b"
)


class AuditCacheError(ValueError):
    pass


def sha256_bytes(data):
    return hashlib.sha256(data).hexdigest()


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def write_if_changed(path, text):
    """Write text unless the file already holds it, so make sees unchanged files as up to date."""
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists() and path.read_text() == text:
        return False
    tmp = path.with_name(path.name + ".tmp")
    tmp.write_text(text)
    os.replace(tmp, path)
    return True


CODE_TOKEN = re.compile(r'\(\*|\*\)|"(?:[^"]|"")*"')


def code_text(text):
    """text with comments and string literals blanked, newlines kept. Strings are lexed inside
    comments too, as Rocq does; an unclosed comment blanks the rest of the text."""
    def blank(segment):
        return re.sub(r"[^\n]", " ", segment)
    out, pos, depth = [], 0, 0
    for match in CODE_TOKEN.finditer(text):
        segment, token = text[pos:match.start()], match.group(0)
        out.append(blank(segment) if depth else segment)
        if token == "(*":
            depth += 1
        elif token == "*)":
            depth = max(0, depth - 1)
        out.append(blank(token))
        pos = match.end()
    out.append(blank(text[pos:]) if depth else text[pos:])
    return "".join(out)


def sentences_of(text):
    from ci.check_assumptions import audit_sentences
    sentences = audit_sentences(text)
    if sentences is None:
        raise AuditCacheError("unrecognized sentence in audit file")
    return sentences


def printed_name(sentence):
    return " ".join(sentence.strip()[len("Print Assumptions "):].rstrip(".").split())


def marker_sentence(label):
    return f'Goal True. idtac "{MARK}{label}". Abort.'


def split_marked(stdout, labels):
    """Split compiler output at the markers; the markers must be exactly labels, in order."""
    blocks, current, lines = {}, None, []
    order = []
    for line in stdout.splitlines():
        if line.startswith(MARK):
            if current is not None:
                blocks[current] = "\n".join(lines).strip()
            current, lines = line[len(MARK):], []
            order.append(current)
        elif current is None:
            if line.strip():
                raise AuditCacheError("unexpected output before the first marker: " + line)
        else:
            lines.append(line)
    if current is not None:
        blocks[current] = "\n".join(lines).strip()
    if order != list(labels):
        raise AuditCacheError("audit markers differ from the audit file")
    return blocks


class Context:
    """Toolchain, library graph and cache of one repository root."""

    def __init__(self, root=ROOT, compiler=None):
        self.root = Path(root)
        compiler = compiler or shutil.which("rocq") or shutil.which("coqc")
        if compiler is None:
            raise AuditCacheError("proof compiler (rocq or coqc) not found on PATH")
        self.compiler = compiler
        self.command = [compiler] + (["compile"] if Path(compiler).name == "rocq" else [])
        self.roots = load_path_roots(self.root)
        self.flags = []
        for directory, prefix in self.roots:
            self.flags += ["-Q", str(self.root / directory), prefix]
        self.cache_dir = Path(os.environ.get("KCERT_AUDIT_CACHE", self.root / CACHE_DIR)).resolve()
        self._checked_sources = set()
        self._source_hashes = {}
        self._fingerprint = None
        self._graph = None
        self._modules = None
        self._vo = {}
        self._suffixes = None
        self._found = {}
        self._closures = {}
        self._compile_sem = None
        self._stats_lock = threading.Lock()
        self.stats = {"hits": 0, "misses": 0, "ignored": 0}

    # Library ---------------------------------------------------------------------------------
    @property
    def modules(self):
        """Logical module name -> repository-relative .v path, for every library file."""
        if self._modules is None:
            modules = {}
            for directory, prefix in self.roots:
                base = self.root / directory
                for path in sorted(base.rglob("*.v")) if base.exists() else []:
                    rel = str(path.relative_to(self.root))
                    best = max((d for d, _ in self.roots if rel.startswith(d.rstrip("/") + "/")), key=len)
                    if best != directory:
                        continue
                    name = prefix + "." + rel[len(directory.rstrip("/")) + 1:-2].replace("/", ".")
                    modules[name] = rel
            self._modules = modules
        return self._modules

    @property
    def graph(self):
        """.vo -> required library .vo files, from coqdep over the whole library."""
        if self._graph is None:
            coqdep = shutil.which("coqdep") or shutil.which("rocqdep")
            if coqdep is None:
                raise AuditCacheError("coqdep not found on PATH")
            files = sorted(self.modules.values())
            run = subprocess.run([coqdep, "-f", "_CoqProject"] + files, cwd=self.root,
                                 capture_output=True, text=True)
            if run.returncode != 0 or "has not been found" in run.stderr:
                raise AuditCacheError("coqdep failed: " + run.stderr)
            graph = {}
            for line in run.stdout.splitlines():
                targets, sep, deps = line.partition(":")
                first = targets.split()[0] if targets.split() else ""
                if not sep or not first.endswith(".vo"):
                    continue
                if any(os.path.isabs(d) and d.endswith(".vo") for d in deps.split()):
                    from ci.audit_inputs import Uncacheable
                    raise Uncacheable("external proof dependency: " + line)
                graph[first] = sorted({d for d in deps.split() if d.endswith(".vo") and not os.path.isabs(d)})
            missing = {path[:-2] + ".vo" for path in files} - set(graph)
            if missing:
                raise AuditCacheError("coqdep graph lacks " + ", ".join(sorted(missing)[:5]))
            for deps in graph.values():
                for dep in deps:
                    if dep not in graph:
                        raise AuditCacheError("unmodeled dependency: " + dep)
            self._graph = graph
        return self._graph

    def required_modules(self, text):
        """Library modules named by the Require sentences of text, over-approximating partial names.
        Names outside the Kcert roots are installed libraries, covered by the toolchain fingerprint."""
        code = code_text(text)
        matches = list(REQUIRE.finditer(code))
        if len(matches) != len(re.findall(r"\bRequire\b", code)):
            raise AuditCacheError("unrecognized Require sentence")
        modules = set()
        for match in matches:
            for name in match.group(2).split():
                modules |= self.library_modules(match.group(1), name)
        return modules

    def library_modules(self, base, name):
        """Modules that From base Require name (or Require name) may load: every module whose name is
        base.name, or ends with .name and, with base, starts with base."""
        if self._suffixes is None:
            self._suffixes, self._found = {}, {}
            for module in self.modules:
                parts = module.split(".")
                for n in range(1, len(parts) + 1):
                    self._suffixes.setdefault(".".join(parts[-n:]), set()).add(module)
        if (base, name) not in self._found:
            full = (base + "." + name) if base else name
            found = {m for m in self._suffixes.get(name, ()) if base is None or m.startswith(base + ".")}
            if full in self.modules:
                found.add(full)
            namespaces = {prefix.split(".")[0] for _, prefix in self.roots}
            if not found and full.split(".")[0] in namespaces:
                raise AuditCacheError("required library module not found: " + full)
            if not found and full.split(".")[0] not in ("Coq", "Stdlib", "Flocq"):
                from ci.audit_inputs import Uncacheable
                raise Uncacheable("unmodeled installed Require: " + full)
            self._found[(base, name)] = found
        return self._found[(base, name)]

    def closure(self, modules):
        """Every library .vo that loading modules loads, from the coqdep graph."""
        graph = self.graph
        if len(modules) == 1:
            module = next(iter(modules))
            if module not in self._closures:
                start = self.modules[module][:-2] + ".vo"
                reached, stack = set(), [start]
                while stack:
                    vo = stack.pop()
                    if vo in reached:
                        continue
                    if vo not in graph:
                        raise AuditCacheError("not a library object: " + vo)
                    reached.add(vo)
                    stack.extend(graph[vo])
                self._closures[module] = tuple(sorted(reached))
            return list(self._closures[module])
        seen = set()
        for module in modules:
            if module not in self._closures:
                start = self.modules[module][:-2] + ".vo"
                reached, stack = set(), [start]
                while stack:
                    vo = stack.pop()
                    if vo in reached:
                        continue
                    if vo not in graph:
                        raise AuditCacheError("not a library object: " + vo)
                    reached.add(vo)
                    stack.extend(graph[vo])
                self._closures[module] = tuple(sorted(reached))
            seen.update(self._closures[module])
        return sorted(seen)

    def preload_library(self):
        """Pre-hash and validate all library .vo and .v files once in parallel."""
        from ci.audit_inputs import Uncacheable
        missing = [vo for vo in sorted(self.graph) if vo not in self._checked_sources or vo not in self._vo]
        if not missing:
            return
        root = self.root

        def _load_one(vo):
            vo_path = root / vo
            if not vo_path.exists():
                raise AuditCacheError(f"{vo} is missing; build the library first (make proof)")
            src_path = root / (vo[:-3] + ".v")
            raw = src_path.read_bytes()
            text = raw.decode("utf-8")
            is_unsafe = UNSAFE_HINT.search(text) is not None and UNSAFE.search(code_text(text)) is not None
            return vo, sha256_file(vo_path), hashlib.sha256(raw).hexdigest(), is_unsafe

        with ThreadPoolExecutor(max_workers=16) as pool:
            for vo, vo_sha, src_sha, is_unsafe in pool.map(_load_one, missing):
                self._vo[vo] = vo_sha
                if not is_unsafe:
                    self._source_hashes[vo] = src_sha
                    self._checked_sources.add(vo)

    def vo_hash(self, vo):
        if vo not in self._vo:
            path = self.root / vo
            if not path.exists():
                raise AuditCacheError(f"{vo} is missing; build the library first (make proof)")
            self._vo[vo] = sha256_file(path)
        return self._vo[vo]

    # Toolchain -------------------------------------------------------------------------------
    @property
    def fingerprint(self):
        if self._fingerprint is None:
            from ci.audit_inputs import audit_toolchain, solver_state
            coqdep = shutil.which("coqdep") or shutil.which("rocqdep")
            data = {"schema": SCHEMA, "toolchain": audit_toolchain(self.compiler),
                    "coqdep": sha256_file(coqdep), "implementation": sha256_file(__file__),
                    "solver_state": solver_state(),
                    "input_model": sha256_file(Path(__file__).with_name("audit_inputs.py")),
                    "command": [Path(self.command[0]).name] + self.command[1:],
                    "flags": [flag.replace(str(self.root), ".") for flag in self.flags]}
            self._fingerprint = sha256_bytes(json.dumps(data, sort_keys=True).encode())
        return self._fingerprint

    def key(self, text):
        from ci.audit_inputs import Uncacheable
        if UNSAFE_HINT.search(text) is not None and UNSAFE.search(code_text(text)) is not None:
            raise Uncacheable("audit reads unsupported external inputs")
        deps = self.closure(self.required_modules(text))
        checked = self._checked_sources
        source_hashes = self._source_hashes
        vo_cache = self._vo
        for vo in deps:
            if vo not in checked:
                source = self.root / (vo[:-3] + ".v")
                raw = source.read_bytes()
                src_text = raw.decode("utf-8")
                if UNSAFE_HINT.search(src_text) is not None and UNSAFE.search(code_text(src_text)) is not None:
                    raise Uncacheable("library reads unsupported external inputs: " + str(source))
                source_hashes[vo] = hashlib.sha256(raw).hexdigest()
                checked.add(vo)
        data = {"schema": SCHEMA, "text": sha256_bytes(text.encode()), "toolchain": self.fingerprint,
                "deps": [[vo, vo_cache[vo] if vo in vo_cache else self.vo_hash(vo), source_hashes[vo]] for vo in deps]}
        return sha256_bytes(json.dumps(data, sort_keys=True).encode())

    # Cache -----------------------------------------------------------------------------------
    def entry_path(self, key):
        if not re.fullmatch(r"[0-9a-f]{64}", key):
            raise AuditCacheError("invalid cache key")
        return self.cache_dir / key[:2] / key / "stdout"

    def read_entry(self, key):
        """Cached stdout for key, or None. Entries that do not verify are counted and ignored."""
        paths = [self.entry_path(key)]
        fallback = os.environ.get("KCERT_AUDIT_READ_CACHE")
        if fallback:
            paths.append(Path(fallback) / key[:2] / key / "stdout")
        for path in paths:
            result = self._read_path(path, key)
            if result is not None:
                return result
        return None

    def _read_path(self, path, key):
        if not path.exists():
            return None
        try:
            raw = path.read_bytes().decode()
            head, sep, body = raw.partition("\n")
            header = json.loads(head[len(HEADER):]) if head.startswith(HEADER) and sep else None
            if (header and header.get("schema") == SCHEMA and header.get("key") == key
                    and header.get("bytes") == len(body.encode())
                    and header.get("stdout_sha256") == sha256_bytes(body.encode())):
                return body
        except (OSError, UnicodeDecodeError, json.JSONDecodeError, AttributeError):
            pass
        with self._stats_lock:
            self.stats["ignored"] += 1
        return None

    def write_entry(self, key, stdout):
        destination = self.entry_path(key)
        destination.parent.mkdir(parents=True, exist_ok=True)
        header = {"schema": SCHEMA, "key": key, "bytes": len(stdout.encode()),
                  "stdout_sha256": sha256_bytes(stdout.encode())}
        fd, tmp = tempfile.mkstemp(dir=destination.parent, prefix=".entry-")
        try:
            os.chmod(tmp, 0o644)
            with os.fdopen(fd, "w") as stream:
                stream.write(HEADER + json.dumps(header, sort_keys=True) + "\n" + stdout)
                stream.flush()
                os.fsync(stream.fileno())
            os.replace(tmp, destination)
        finally:
            if os.path.exists(tmp):
                os.unlink(tmp)

    def compile(self, path, key=None):
        """Compile path through the cache. Returns a CompletedProcess with an extra cached flag."""
        path = Path(path)
        key = key or self.key(path.read_text())
        stdout = self.read_entry(key)
        if stdout is not None:
            with self._stats_lock:
                self.stats["hits"] += 1
            result = subprocess.CompletedProcess(self.command + self.flags + [str(path)], 0, stdout, "")
            result.cached = True
            return result
        with self._stats_lock:
            self.stats["misses"] += 1
        sem = self._compile_sem
        if sem is not None:
            with sem:
                result = subprocess.run(self.command + self.flags + [str(path)], capture_output=True, text=True)
        else:
            result = subprocess.run(self.command + self.flags + [str(path)], capture_output=True, text=True)
        if result.returncode == 0:
            self.write_entry(key, result.stdout)
        result.cached = False
        return result

    def runner(self, jobs=None):
        """A drop-in for subprocess.run(command + flags + [harness]) in the audit checkers.

        A harness of instrumented results (ci/floating_foundations.py, ci/hardware_axioms.py) with
        enough results is split by module and the parts compiled in parallel through the cache;
        others are compiled whole through the cache."""
        def run(args):
            if list(args[:-1]) != self.command + self.flags:
                raise AuditCacheError("cached compilation with unexpected flags")
            return compile_harness(self, Path(args[-1]), jobs or default_jobs())
        return run



@contextmanager
def staging(root):
    """New observations become shared only after the caller verifies stable inputs.

    Workers inherit both directories. Readers never inspect another run's staging
    area, and a failed/interrupted run cannot poison the shared store.
    """
    previous = {name: os.environ.get(name) for name in ("KCERT_AUDIT_CACHE", "KCERT_AUDIT_READ_CACHE")}
    destination = Path(previous["KCERT_AUDIT_CACHE"] or Path(root) / CACHE_DIR).resolve()
    parent = Path(root) / "outputs/audit-staging"
    parent.mkdir(parents=True, exist_ok=True)
    try:
        with tempfile.TemporaryDirectory(dir=parent, prefix="run-") as temporary:
            os.environ["KCERT_AUDIT_CACHE"] = temporary
            os.environ["KCERT_AUDIT_READ_CACHE"] = str(destination)
            def publish():
                reader, writer = Context(root), Context(root)
                reader.cache_dir, writer.cache_dir = Path(temporary), destination
                for path in sorted(Path(temporary).glob("*/*/stdout")):
                    key = path.parent.name
                    body = reader._read_path(path, key)
                    if body is None:
                        raise AuditCacheError("unverifiable staged cache entry")
                    writer.write_entry(key, body)
            yield publish
    finally:
        for name, value in previous.items():
            if value is None:
                os.environ.pop(name, None)
            else:
                os.environ[name] = value

# Instrumented harnesses ----------------------------------------------------------------------
# Result markers of the harnesses: (begin, end) idtac prefixes.
HARNESS_MARKERS = (("KDSL-AUDIT-BEGIN ", "KDSL-AUDIT-END "),
                   ("KDSL-HARDWARE-CHECK-BEGIN ", "KDSL-HARDWARE-CHECK-END "))
HARNESS_MARK = re.compile(r'^Goal True\. Proof\. idtac "([A-Z-]+ )([^"]+)"\. exact I\. Qed\.$')
SPLIT_MIN_RESULTS = 2
# Some numerical results take half a minute each to print while a part loads in seconds, so parts
# hold at most this many results of one module. Chunks depend only on the results of their module.
SPLIT_MAX_RESULTS = 4
# Harnesses whose parts load only the closure of the modules that define their results (#1635).
# - FloatingAssumptions / HardwareAssumptions run `Print Assumptions`, whose output depends only on
#   the defining module's transitive closure.
# - HardwareStatements uses `Require M.` (without `Import`) and `Check @name.`, so unrelated
#   modules never open into short-name scope and trimming to the defining module's closure is exact.
TRIMMED_HARNESSES = ("FloatingAssumptions", "HardwareAssumptions", "HardwareStatements")
# HardwareStatements only runs `Check @name.` (~1ms each), so one part per module avoids 4x
# redundant Rocq startup overhead.
SINGLE_PART_HARNESSES = ("HardwareStatements",)


def result_module(ctx, name):
    """The library module that defines result name, or None."""
    parts = name.split(".")
    return next((m for m in (".".join(parts[:n]) for n in range(len(parts) - 1, 0, -1))
                 if m in ctx.modules), None)


def trimmed_setup(ctx, line, allowed):
    """A setup line with each Require keeping only the names whose modules lie in allowed (.vo paths),
    or None when nothing is left. A line with comments or strings is kept whole: a wider key is safe."""
    if not re.search(r"\bRequire\b", line):
        return line
    if code_text(line) != line:
        return line
    pieces, position = [], 0
    for match in REQUIRE.finditer(line):
        names = match.group(2).split()
        candidates = [{ctx.modules[m][:-2] + ".vo" for m in ctx.library_modules(match.group(1), name)} for name in names]
        kept = [name for name, vos in zip(names, candidates) if not vos or vos & allowed]
        pieces.append(line[position:match.start()])
        if kept:
            pieces.append(line[match.start():match.start(2)] + " " + " ".join(kept) + line[match.end(2):match.end()])
        position = match.end()
    pieces.append(line[position:])
    result = "".join(pieces)
    if len(REQUIRE.findall(line)) != len(re.findall(r"\bRequire\b", line)):
        return line
    return result if result.strip() else None


def harness_items(text):
    """("setup", line) and ("result", name, (begin, end), lines) items of an instrumented harness,
    or None when the harness has no instrumented results."""
    lines, items, index = text.splitlines(), [], 0
    while index < len(lines):
        match = HARNESS_MARK.match(lines[index])
        pair = next((p for p in HARNESS_MARKERS if match and match.group(1) == p[0]), None)
        if pair and index + 2 < len(lines) and lines[index + 2] == lines[index].replace(pair[0], pair[1], 1):
            items.append(("result", match.group(2), pair, lines[index:index + 3]))
            index += 3
        else:
            items.append(("setup", lines[index]))
            index += 1
    results = [item for item in items if item[0] == "result"]
    if not results or len({item[1] for item in results}) != len(results):
        return None
    return items


def harness_parts(ctx, items, trim=False, max_results=SPLIT_MAX_RESULTS):
    """Group the results by library module, in chunks of at most max_results (or 1 chunk per module
    when max_results is None). Each part repeats every setup line that precedes its last result, in
    order. With trim, a part keeps only Require names whose modules intersect the closure of its
    own defining module (TRIMMED_HARNESSES)."""
    groups = {}
    for position, item in enumerate(items):
        if item[0] == "result":
            name = item[1]
            module = result_module(ctx, name)
            groups.setdefault(module or ".".join(name.split(".")[:2]), []).append(position)
    if max_results is None:
        chunks = [(group, groups[group]) for group in sorted(groups)]
    else:
        chunks = [(group, positions[i:i + max_results]) for group in sorted(groups)
                  for positions in [groups[group]] for i in range(0, len(positions), max_results)]
    parts = []
    for group, chunk in chunks:
        members, last = set(chunk), chunk[-1]
        allowed = set(ctx.closure([group])) if trim and group in ctx.modules else None
        lines, names = [], []
        for position, item in enumerate(items[:last + 1]):
            if item[0] == "setup":
                line = trimmed_setup(ctx, item[1], allowed) if allowed is not None else item[1]
                if line is not None:
                    lines.append(line)
            elif position in members:
                lines += item[3]
                names.append(item)
        parts.append(("\n".join(lines) + "\n", names))
    return parts


def harness_blocks(stdout, results):
    """Each result's marked block of a part's output, and the output outside the blocks."""
    blocks, outside, current, body = {}, [], None, []
    pending = list(results)
    for line in stdout.splitlines():
        if current is None and pending and line == pending[0][2][0] + pending[0][1]:
            current, body = pending.pop(0), [line]
        elif current is not None:
            body.append(line)
            if line == current[2][1] + current[1]:
                blocks[current[1]] = body
                current = None
        else:
            outside.append(line)
    if current is not None or pending:
        raise AuditCacheError("incomplete result blocks in a harness part")
    return blocks, outside


def compile_harness(ctx, path, jobs):
    text = path.read_text()
    items = harness_items(text)
    if items is None or sum(item[0] == "result" for item in items) < SPLIT_MIN_RESULTS:
        return ctx.compile(path)
    max_res = None if path.stem in SINGLE_PART_HARNESSES else SPLIT_MAX_RESULTS
    parts = harness_parts(ctx, items, trim=path.stem in TRIMMED_HARNESSES, max_results=max_res)
    part_dir = ctx.root / AUDIT_DIR / "_harness" / path.stem
    part_dir.mkdir(parents=True, exist_ok=True)
    paths = [part_dir / f"Part{number:03d}.v" for number in range(len(parts))]
    with ThreadPoolExecutor(max_workers=16) as pool:
        list(pool.map(lambda pt: write_if_changed(pt[0], pt[1][0]), zip(paths, parts)))
    path_set = set(paths)
    for stale in part_dir.glob("*"):
        if stale.with_suffix(".v") not in path_set:
            stale.unlink()
    keys = [ctx.key(part_text) for part_text, _ in parts]
    with ThreadPoolExecutor(max_workers=max(1, jobs)) as pool:
        results = list(pool.map(lambda pk: ctx.compile(*pk), zip(paths, keys)))
    args = ctx.command + ctx.flags + [str(path)]
    for part_path, result in zip(paths, results):
        if result.returncode != 0:
            return subprocess.CompletedProcess(args, result.returncode, result.stdout,
                                               f"{part_path.relative_to(ctx.root)}:\n{result.stderr}")
    blocks, outside = {}, []
    for (_, names), result in zip(parts, results):
        part_blocks, part_outside = harness_blocks(result.stdout, names)
        blocks.update(part_blocks)
        outside += part_outside
    # The output of the whole harness: every result block in harness order, then any other output.
    lines = [line for item in items if item[0] == "result" for line in blocks[item[1]]] + outside
    result = subprocess.CompletedProcess(args, 0, "\n".join(lines) + "\n", "")
    result.cached = all(r.cached for r in results)
    return result


# Resolution and split ------------------------------------------------------------------------
def resolution_shards(sentences, prints):
    from ci.check_assumptions import audit_shards
    count = max(1, min(RESOLVE_SHARDS, prints // RESOLVE_MIN_PRINTS))
    return audit_shards(sentences, count) if count > 1 else [[s for _, s in sentences]]


def resolve_source(ctx, tag, source, jobs):
    """[(label, written name, full name, library module)] for every Print Assumptions of source."""
    text = (ctx.root / source).read_text()
    sentences = sentences_of(text)
    prints = [printed_name(s) for kind, s in sentences if kind == "print"]
    if len(prints) != len(re.findall(r"^Print Assumptions\s", text, re.MULTILINE)):
        raise AuditCacheError(f"{source}: Print Assumptions count differs from the parsed sentences")
    seen, labels = {}, []
    for name in prints:
        seen[name] = seen.get(name, 0) + 1
        labels.append(f"{tag}:{name}" + (f"#{seen[name]}" if seen[name] > 1 else ""))
    shards, index = [], 0
    for shard in resolution_shards(sentences, len(prints)):
        # Printing options change only the layout of About, so that each fact is on one line.
        lines, shard_labels = ["Set Printing Width 100000."], []
        for sentence in shard:
            if sentence.lstrip().startswith("Print Assumptions "):
                lines += [marker_sentence(labels[index]), f"About {printed_name(sentence)}."]
                shard_labels.append(labels[index])
                index += 1
            else:
                lines.append(sentence)
        shards.append(("\n".join(lines) + "\n", shard_labels))
    if index != len(prints):
        raise AuditCacheError(f"{source}: resolution shards do not cover every statement")
    paths = []
    for number, (shard_text, _) in enumerate(shards):
        path = ctx.root / RESOLVE_DIR / f"{tag.capitalize()}{number:03d}.v"
        write_if_changed(path, shard_text)
        paths.append(path)
    keys = [ctx.key(shard_text) for shard_text, _ in shards]
    with ThreadPoolExecutor(max_workers=max(1, jobs)) as pool:
        results = list(pool.map(lambda pk: ctx.compile(*pk), zip(paths, keys)))
    resolved = []
    for path, (_, shard_labels), result in zip(paths, shards, results):
        if result.returncode != 0:
            raise AuditCacheError(f"name resolution failed in {path.relative_to(ctx.root)}:\n{result.stderr}")
        blocks = split_marked(result.stdout, shard_labels)
        for label in shard_labels:
            block = blocks[label].splitlines()
            full = [m.group(1) for line in block if (m := EXPANDS.match(line))]
            library = [m.group(1) for line in block if (m := DECLARED_IN.match(line))]
            if len(full) != 1 or len(library) != 1:
                raise AuditCacheError(f"{source}: cannot resolve {label} to a constant:\n" + "\n".join(block))
            module = library[0]
            if module not in ctx.modules or not full[0].startswith(module + "."):
                module = max((m for m in ctx.modules if full[0].startswith(m + ".")), key=len, default=None)
            if module is None:
                raise AuditCacheError(f"{source}: {label} resolves to {full[0]}, outside the library")
            resolved.append((label, label.split(":", 1)[1].split("#")[0], full[0], module))
    return resolved


def audit_path(ctx, module):
    return ctx.root / AUDIT_DIR / (ctx.modules[module][:-2] + ".v")


def module_audit_text(module, statements):
    lines = ["(* Generated by ci/audit_cache.py (#401) from the reviewed audit files; do not edit. *)",
             f"Require {module}."]
    for label, _, full, _ in statements:
        lines += [marker_sentence(label), f"Print Assumptions {full}."]
    return "\n".join(lines) + "\n"


def audit_labels(text):
    return re.findall(r'^Goal True\. idtac "' + re.escape(MARK) + r'([^"]*)"\. Abort\.$', text, re.MULTILINE)


def check_coverage(texts, expected):
    """The per-module audit files print every statement of the reviewed files exactly once."""
    covered = [label for text in texts for label in audit_labels(text)]
    prints = sum(len(re.findall(r"^Print Assumptions\s", text, re.MULTILINE)) for text in texts)
    if (len(covered) != len(set(covered)) or sorted(covered) != sorted(expected)
            or len(expected) != len(set(expected)) or prints != len(covered)):
        raise AuditCacheError("per-module audit files do not cover every statement exactly once")


class Plan:
    def __init__(self, files, labels, pending, pending_files=None, cached_outputs=None):
        self.files = files      # [(module, audit .v path, key)]
        self.labels = labels    # {tag: [label in source order]}
        self.pending = pending  # module files without a verified cache entry
        self.pending_files = pending_files if pending_files is not None else []
        self.cached_outputs = cached_outputs if cached_outputs is not None else {}


def prepare(ctx, jobs):
    """Resolve, split and key the reviewed audit files; write the audit files and audit.mk."""
    resolved, labels = [], {}
    for tag, source in SPLIT_SOURCES:
        statements = resolve_source(ctx, tag, source, jobs)
        labels[tag] = [label for label, _, _, _ in statements]
        resolved += statements
    groups = {}
    for statement in resolved:
        groups.setdefault(statement[3], []).append(statement)
    # Pre-hash and validate all library .vo and .v files in parallel so ctx.key() is pure dict lookups.
    ctx.preload_library()
    files, texts = [], {}
    for module in sorted(groups):
        text = module_audit_text(module, groups[module])
        path = audit_path(ctx, module)
        texts[path] = text
        files.append((module, path, ctx.key(text)))
    check_coverage(texts.values(), [label for tag, _ in SPLIT_SOURCES for label in labels[tag]])
    audit_root = ctx.root / AUDIT_DIR
    rules = ["# Generated by ci/audit_cache.py (#401); run through python3 ci/check_assumptions.py.",
             "PYTHON ?= python3", f"AUDIT_CACHE := {Path(__file__).resolve()}", f"AUDIT_ROOT := {ctx.root.resolve()}",
             "AUDIT_OUTS :=", "all: audit-outs", ".PHONY: all audit-outs FORCE", "FORCE:", ""]
    with ThreadPoolExecutor(max_workers=16) as pool:
        entries = list(pool.map(lambda item: ctx.read_entry(item[2]), files))
    pending = 0
    pending_files = []
    cached_outputs = {}
    writes = []
    for (module, path, key), cached_stdout in zip(files, entries):
        writes.append((path, texts[path]))
        key_path, out_path = path.with_suffix(".key"), path.with_suffix(".out")
        writes.append((key_path, json.dumps({"key": key, "text_sha256": sha256_bytes(texts[path].encode())}) + "\n"))
        if cached_stdout is None:
            pending += 1
            pending_files.append((module, path, key))
            if out_path.exists():
                out_path.unlink()
        else:
            cached_outputs[key] = cached_stdout
            if not out_path.exists():
                writes.append((out_path, cached_stdout))
        rel = lambda p: str(p.relative_to(ctx.root))
        vo = ctx.modules[module][:-2] + ".vo"
        rules += [f"AUDIT_OUTS += {rel(out_path)}",
                  f"{rel(out_path)}: {rel(path)} {rel(key_path)} {vo} FORCE",
                  f"\t@$(PYTHON) $(AUDIT_CACHE) --root $(AUDIT_ROOT) compile {rel(path)}", ""]
    with ThreadPoolExecutor(max_workers=16) as pool:
        list(pool.map(lambda wt: write_if_changed(wt[0], wt[1]), writes))
    rules.append("audit-outs: $(AUDIT_OUTS)")
    write_if_changed(ctx.root / MAKEFILE, "\n".join(rules) + "\n")
    # Remove audit files of modules that no longer have audited statements.
    current = {path for _, path, _ in files}
    for stale in audit_root.rglob("*"):
        # Directories whose name starts with _ hold resolution shards and harness parts.
        if (stale.is_file() and stale != ctx.root / MAKEFILE
                and not stale.relative_to(audit_root).parts[0].startswith("_")
                and stale.with_suffix(".v") not in current):
            stale.unlink()
    return Plan(files, labels, pending, pending_files=pending_files, cached_outputs=cached_outputs)


def compile_module(ctx, path, planned=False):
    """make recipe: compile one per-module audit file through the cache and write its .out."""
    path = Path(path)
    path = (path if path.is_absolute() else ctx.root / path).resolve()
    text = path.read_text()
    record = json.loads(path.with_suffix(".key").read_text())
    if record["text_sha256"] != sha256_bytes(text.encode()):
        raise AuditCacheError(f"{path}: audit file changed after planning; rerun the planner")
    if not planned and record["key"] != ctx.key(text):
        raise AuditCacheError(f"{path}: proof inputs changed after planning; rerun the planner")
    out = path.with_suffix(".out")
    result = ctx.compile(path, record["key"])
    if result.returncode != 0:
        if out.exists():
            out.unlink()
        raise AuditCacheError(f"{path.relative_to(ctx.root)}:\n{result.stderr}")
    write_if_changed(out, result.stdout)
    return result


def run_make(ctx, plan, jobs):
    make = shutil.which("make")
    if make is None:
        raise AuditCacheError("make not found on PATH")
    run = subprocess.run([make, "--no-print-directory", "-k", "-f", MAKEFILE, f"-j{max(1, jobs)}",
                          f"PYTHON={sys.executable}"], cwd=ctx.root, capture_output=True, text=True,
                         env={**os.environ, "KCERT_AUDIT_ACTIVE_PLAN": str(ctx.root.resolve())})
    if run.returncode != 0:
        raise AuditCacheError("per-module audit failed:\n" + run.stdout + run.stderr)
    return run


def collect(ctx, plan):
    """{tag: [per-statement output in source order]} from the cache entries of the plan."""
    outputs = {}
    for module, path, key in plan.files:
        stdout = plan.cached_outputs.get(key)
        if stdout is None:
            stdout = ctx.read_entry(key)
        if stdout is None:
            raise AuditCacheError(f"no verified audit result for {path.relative_to(ctx.root)}")
        labels = audit_labels(path.read_text())
        outputs.update(split_marked(stdout, labels))
    return {tag: [outputs[label] for label in labels] for tag, labels in plan.labels.items()}


def run_pending(ctx, plan, jobs):
    """Compile only cache-missing per-module audit files in-process (avoids 2,000+ Python spawns)."""
    if not plan.pending_files:
        return
    import copy as _copy
    worker_ctx = _copy.copy(ctx)
    worker_ctx.stats = {"hits": 0, "misses": 0, "ignored": 0}

    def _compile_one(item):
        _module, path, key = item
        result = worker_ctx.compile(path, key)
        if result.returncode != 0:
            out = path.with_suffix(".out")
            if out.exists():
                out.unlink()
            raise AuditCacheError(f"{path.relative_to(ctx.root)}:\n{result.stderr}")
        write_if_changed(path.with_suffix(".out"), result.stdout)
        return key, result.stdout

    with ThreadPoolExecutor(max_workers=max(1, jobs)) as pool:
        for key, stdout in pool.map(_compile_one, plan.pending_files):
            plan.cached_outputs[key] = stdout


def statement_outputs(ctx, jobs):
    plan = prepare(ctx, jobs)
    run_pending(ctx, plan, jobs)
    return plan, collect(ctx, plan), plan.pending


def default_jobs():
    return int(os.environ.get("KCERT_AUDIT_JOBS", os.cpu_count() or 1))


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--root", type=Path, default=ROOT, help="repository root (default: this checkout)")
    sub = parser.add_subparsers(dest="action", required=True)
    sub.add_parser("plan", help="resolve and split the reviewed audit files; write outputs/audit")
    one = sub.add_parser("compile", help="compile one per-module audit file through the cache (make recipe)")
    one.add_argument("path")
    args = parser.parse_args(argv)
    try:
        ctx = Context(args.root)
        if args.action == "plan":
            plan = prepare(ctx, default_jobs())
            print(f"Wrote {len(plan.files)} per-module audit files and {MAKEFILE}.")
        else:
            # Only the foreground planner starts workers with its active key set.
            # A manually rerun generated Makefile may have stale keys.
            planned = os.environ.get("KCERT_AUDIT_ACTIVE_PLAN") == str(ctx.root.resolve())
            compile_module(ctx, args.path, planned=planned)
    except AuditCacheError as error:
        print("FAILED: " + str(error), file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
