#!/usr/bin/env python3
"""Reuse full Rocq compilations across worktrees without trusting file timestamps.

The normal Make recipes still schedule every module. This wrapper either restores
a verified bundle or executes the exact compiler command from that recipe.
Extraction and unsupported commands always execute. No audit verdict is cached.
"""
import argparse
from contextlib import contextmanager
import concurrent.futures
import fcntl
import hashlib
import heapq
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import time

SCHEMA = "kcert.full-proof-cache/v1"
DEFAULT_CACHE = Path(__file__).resolve().parents[1] / "outputs/gate-cache/proof-v1"
SUFFIXES = (".vo", ".vos", ".vok", ".glob")
UNSUPPORTED = re.compile(
    r"(?:^|\.(?=\s|$))\s*(?:#\[[^\]]*\]\s*|(?:Time|Fail|Succeed|Local|Global|Recursive|Separate)\s+|Timeout\s+\d+\s+)*"
    r"(?:Load|Extraction|Cd|Redirect|Declare\s+ML|(?:Add|Remove)\s+(?:Rec\s+)?(?:LoadPath|ML\s+Path))\b"
    r"|\b(?:native_compute|native_cast_no_check|external|psatz|sos)\b")
# Bare single-word prefilter without sentence-boundary or multi-word whitespace anchors,
# so comments before or inside a command never bypass code_text() scanning.
UNSUPPORTED_HINT = re.compile(
    r"\b(?:Load|Extraction|Cd|Redirect|Declare|LoadPath|Path|native_compute|native_cast_no_check|external|psatz|sos)\b"
)

# Extraction commands that only set options, and the single-file form whose literal target is bundled
# with the module's object (#1635). Any other Extraction form (Separate, Recursive, Library,
# TestCompile, printing to stdout) keeps the module volatile.
EXTRACTION_KEYWORD = re.compile(r"\bExtraction\b")
EXTRACTION_OPTION = re.compile(r"\s+(?:Language|Inline|NoInline|Blacklist|Implicit)\b")
EXTRACTION_FILE = re.compile(r'\s+"([A-Za-z0-9_][\w./-]*\.ml)"')
# A Require sentence names modules (Stdlib's Extraction, for one); it is not an Extraction command.
REQUIRE_SENTENCE = re.compile(r"(?:\bFrom\s+[A-Za-z_][\w'.]*\s+)?\bRequire\b(?:\s+(?:Import|Export))?"
                              r"(?:\s+[A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)*)+\s*\.(?=\s|$)")


def extraction_targets(text):
    """The files that text's Extraction commands write (each "f.ml" target and its f.mli), or None
    when the module must stay volatile: an unsupported construct, or an Extraction form other than
    the option commands and the single-file form with a relative target inside the tree."""
    code = REQUIRE_SENTENCE.sub(lambda m: " " * len(m.group()), code_text(text))
    targets, blanked = [], list(code)
    for match in EXTRACTION_KEYWORD.finditer(code):
        if re.search(r"\b(?:Separate|Recursive)\s+$", code[:match.start()]):
            return None
        option = EXTRACTION_OPTION.match(code, match.end())
        target = EXTRACTION_FILE.match(text, match.end())
        if option:
            end = option.end()
        elif target and ".." not in Path(target.group(1)).parts:
            targets += [target.group(1), target.group(1)[:-3] + ".mli"]
            end = target.end()
        else:
            return None
        blanked[match.start():end] = " " * (end - match.start())
    if UNSUPPORTED.search("".join(blanked)) or len(set(targets)) != len(targets):
        return None
    return targets


class Uncacheable(ValueError):
    """The compiler can still check the tree, but reuse is unsupported."""


def digest(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def key_of(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def code_text(text):
    """Blank nested comments and strings before checking unsupported commands."""
    out, pos, depth = [], 0, 0
    for match in re.finditer(r'\(\*|\*\)|"(?:[^"]|"")*"', text):
        segment, token = text[pos:match.start()], match.group()
        out.append(" " * len(segment) if depth else segment)
        if token == "(*":
            depth += 1
        elif token == "*)":
            depth = max(0, depth - 1)
        out.append(" " * len(token))
        pos = match.end()
    out.append(" " * len(text[pos:]) if depth else text[pos:])
    return "".join(out)


def atomic_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, temporary = tempfile.mkstemp(dir=path.parent, prefix=".record-")
    try:
        with os.fdopen(fd, "w") as stream:
            json.dump(value, stream, sort_keys=True)
            stream.write("\n")
            stream.flush()
            os.fsync(stream.fileno())
        os.replace(temporary, path)
    finally:
        if os.path.exists(temporary):
            os.unlink(temporary)


class Store:
    """Immutable, checksum-verified bundles; concurrent writers publish by rename."""
    def __init__(self, root):
        self.root = Path(root)

    def entry(self, key):
        if not re.fullmatch(r"[0-9a-f]{64}", key):
            raise ValueError("invalid cache key")
        return self.root / key[:2] / key

    def validate(self, key, extracted=()):
        entry = self.entry(key)
        try:
            record = json.loads((entry / "manifest.json").read_text())
            if (record.get("schema") != SCHEMA or record.get("key") != key
                    or set(record["outputs"]) != set(SUFFIXES)
                    or set(record.get("extracted", {})) != set(extracted)):
                return None
            for row in record.get("extracted", {}).values():
                artifact = entry / row["file"]
                if not re.fullmatch(r"extracted-\d+", row["file"]) or artifact.is_symlink() or digest(artifact) != row["sha256"]:
                    return None
            # Validate all files before publishing any artifact into the worktree.
            for suffix in SUFFIXES:
                artifact = entry / ("object" + suffix)
                if artifact.is_symlink() or digest(artifact) != record["outputs"][suffix]:
                    return None
                if suffix in (".vos", ".vok") and artifact.stat().st_size:
                    return None  # Only the empty stamps from a full .vo compilation.
                if suffix == ".vo" and not artifact.stat().st_size:
                    return None
            return record
        except (OSError, ValueError, KeyError, TypeError):
            return None

    def restore(self, key, source, root=None, extracted=()):
        entry = self.entry(key)
        record = self.validate(key, extracted)
        if record is None:
            return False
        files = [(entry / ("object" + suffix), source.with_suffix(suffix), record["outputs"][suffix]) for suffix in SUFFIXES]
        files += [(entry / row["file"], Path(root) / relative, row["sha256"])
                  for relative, row in record.get("extracted", {}).items()]
        try:
            for origin, destination, expected in files:
                # Zero-write hit: if the worktree already holds the exact content-addressed bytes,
                # skip unlinking and re-copying on NFS. Never trusts mtimes.
                if destination.is_file() and not destination.is_symlink() and digest(destination) == expected:
                    continue
                destination.parent.mkdir(parents=True, exist_ok=True)
                fd, temporary = tempfile.mkstemp(dir=destination.parent, prefix=".restore-")
                os.close(fd)
                try:
                    shutil.copyfile(origin, temporary)
                    # Also detect a concurrent/corrupt-store change during the copy.
                    if digest(temporary) != expected:
                        return False
                    os.replace(temporary, destination)
                finally:
                    if os.path.exists(temporary):
                        os.unlink(temporary)
            return True
        except (OSError, ValueError, KeyError, TypeError):
            return False

    def publish(self, key, source, extracted=None):
        """Bundle source's proof outputs; extracted maps a tree-relative path to the file to bundle."""
        entry = self.entry(key)
        entry.parent.mkdir(parents=True, exist_ok=True)
        temporary = Path(tempfile.mkdtemp(dir=entry.parent, prefix=".publish-"))
        try:
            outputs = {}
            for suffix in SUFFIXES:
                origin = source.with_suffix(suffix)
                if origin.is_symlink() or (suffix in (".vos", ".vok") and origin.stat().st_size):
                    raise ValueError("not a full proof artifact: " + str(origin))
                if suffix == ".vo" and not origin.stat().st_size:
                    raise ValueError("empty proof object: " + str(origin))
                destination = temporary / ("object" + suffix)
                shutil.copyfile(origin, destination)
                outputs[suffix] = digest(destination)
                with destination.open("rb") as stream:
                    os.fsync(stream.fileno())
            rows = {}
            for number, (relative, origin) in enumerate(sorted((extracted or {}).items())):
                if Path(origin).is_symlink():
                    raise ValueError("symlinked extraction output: " + str(origin))
                destination = temporary / f"extracted-{number}"
                shutil.copyfile(origin, destination)
                rows[relative] = {"file": destination.name, "sha256": digest(destination)}
                with destination.open("rb") as stream:
                    os.fsync(stream.fileno())
            atomic_json(temporary / "manifest.json", {"schema": SCHEMA, "key": key, "outputs": outputs, "extracted": rows})
            try:
                os.rename(temporary, entry)
            except OSError:
                if not entry.is_dir():
                    raise
                if self.validate(key, (extracted or {}).keys()) is None:
                    # Repair by renaming the corrupt directory out of the way.
                    # A reader racing this gap gets a miss, never a partial hit.
                    quarantine = temporary.with_name(temporary.name + "-corrupt")
                    try:
                        os.rename(entry, quarantine)
                        try:
                            os.rename(temporary, entry)
                        except OSError:
                            if not entry.is_dir():
                                raise
                    except FileNotFoundError:
                        pass  # Another repair won the race.
                    finally:
                        if quarantine.exists():
                            shutil.rmtree(quarantine)
        finally:
            if temporary.exists():
                shutil.rmtree(temporary)


def tree_hash(directory):
    """Hash contents and names, including directory symlinks, never mtimes."""
    entries = {}
    files = set()

    def scan(path, ancestors):
        resolved = path.resolve()
        if resolved in ancestors:
            raise ValueError("cyclic toolchain directory: " + str(path))
        if resolved in entries:
            return
        children = []
        for child in sorted(path.iterdir()):
            link = os.readlink(child) if child.is_symlink() else None
            is_dir = child.is_dir()
            if is_dir:
                scan(child, ancestors | {resolved})
                children.append((child.name, link, True, child.resolve()))
            elif child.is_file():
                files.add(child)
                children.append((child.name, link, False, child))
            else:
                raise ValueError("unsupported toolchain file: " + str(child))
        entries[resolved] = children

    scan(directory, set())
    with concurrent.futures.ThreadPoolExecutor(max_workers=16) as pool:
        file_hashes = dict(zip(files, pool.map(digest, files)))

    memo = {}

    def assemble(resolved):
        if resolved not in memo:
            rows = []
            for name, link, is_dir, target in entries[resolved]:
                value = assemble(target) if is_dir else file_hashes[target]
                rows.append((name, link, is_dir, value))
            memo[resolved] = key_of(rows)
        return memo[resolved]

    return assemble(directory.resolve())



def check_implicit_load_paths(prefix, root):
    """Reject local Rocq objects outside the explicitly modeled load paths."""
    home = os.environ.get("HOME")
    if not home or not Path(home).is_absolute():
        raise Uncacheable("unmodeled Rocq home directory")
    data_home = os.environ.get("XDG_DATA_HOME", str(Path(home) / ".local/share"))
    data_dirs = os.environ.get("XDG_DATA_DIRS")
    roots = [data_home] + (data_dirs.split(os.pathsep) if data_dirs is not None else [])
    if any(not Path(directory).is_absolute() for directory in roots):
        raise Uncacheable("relative Rocq XDG load path")
    paths = [prefix / "share/coq"] + [Path(directory) / "coq" for directory in roots]
    if any(path.exists() or path.is_symlink() for path in paths):
        raise Uncacheable("extra Rocq XDG or installation data load path")
    if any(path.suffix in (".vo", ".vos", ".vio") for path in root.iterdir()):
        raise Uncacheable("unmodeled Rocq object in the compiler working directory")


def toolchain(compiler, root):
    where = Path(subprocess.check_output([compiler, "-where"], text=True).strip()).resolve()
    lib = where.parent
    prefix = lib.parent
    check_implicit_load_paths(prefix, root)
    # Arbitrary startup/plugin search paths need a separately reviewed input model.
    for name in ("COQPATH", "ROCQPATH", "COQLIB", "ROCQLIB", "COQCORELIB", "ROCQRUNTIMELIB", "OCAMLPATH", "LD_PRELOAD", "OCAMLFIND_CONF"):
        if os.environ.get(name):
            raise Uncacheable("cache does not cover " + name)
    if any(value for name, value in os.environ.items() if name.startswith("OCAMLFIND_")):
        raise Uncacheable("custom findlib environment")
    for directory in os.environ.get("CAML_LD_LIBRARY_PATH", "").split(os.pathsep):
        if directory and not Path(directory).resolve().is_relative_to(prefix):
            raise Uncacheable("external OCaml runtime path")
    config = lib / "findlib.conf"
    if config.exists():
        paths = re.findall(r'^\s*(?:path|destdir)\s*=\s*"([^"]*)"', config.read_text(), re.M)
        if any(not Path(p).resolve().is_relative_to(prefix) for paths_value in paths for p in paths_value.split(os.pathsep)):
            raise Uncacheable("external findlib search path")
    # Hash the complete installation, including META/findlib files and stublibs.
    # Resolve native dependencies afresh, so LD_LIBRARY_PATH shadowing invalidates.
    native = [lib / "rocq-runtime/rocqworker"] + sorted(lib.rglob("*.cmxs")) + sorted(lib.rglob("*.so"))

    def dependencies(binary):
        result = subprocess.run(["/usr/bin/ldd", str(binary)], capture_output=True, text=True)
        if "not found" in result.stdout:
            raise ValueError("unresolved runtime dependency: " + str(binary))
        if result.returncode and not any(s in result.stderr + result.stdout for s in ("not a dynamic executable", "statically linked")):
            raise ValueError("cannot identify runtime dependencies: " + str(binary))
        if any(not path.startswith("/") for path in re.findall(r"=>\s+(\S+)", result.stdout)):
            raise Uncacheable("relative native-library resolution")
        return re.findall(r"(?:=>\s+|^\s*)(/[^\s]+)", result.stdout, re.M)

    with concurrent.futures.ThreadPoolExecutor(max_workers=8) as pool:
        external = sorted({p for paths in pool.map(dependencies, native) for p in paths})
    return key_of({"version": subprocess.check_output([compiler, "--version"], text=True),
                   "compiler": digest(compiler), "bin": tree_hash(prefix / "bin"), "lib": tree_hash(lib),
                   "dynamic": [(p, digest(p)) for p in external],
                   "environment": {n: os.environ.get(n) for n in ("CAML_LD_LIBRARY_PATH", "LD_LIBRARY_PATH", "OCAMLRUNPARAM", "LANG", "LC_ALL", "LC_CTYPE", "COQ_COLORS")}})


def plan(root, compiler, cache):
    project_args = shlex.split((root / "_CoqProject").read_text(), comments=True)
    if len(project_args) % 3 or any(project_args[i] not in ("-Q", "-R") for i in range(0, len(project_args), 3)):
        raise ValueError("proof cache supports _CoqProject files containing only -Q/-R roots")
    files = set()
    orphan = None
    for index in range(0, len(project_args), 3):
        directory = project_args[index + 1]
        path = root / directory
        forbidden = root / "outputs/public-native/source_core"
        if (not path.resolve().is_relative_to(root) or path.resolve() != path
                or path.is_relative_to(forbidden) or forbidden.is_relative_to(path)):
            raise ValueError("unsupported library path: " + directory)
        if any(p.is_symlink() for p in path.rglob("*")):
            raise ValueError("symlinked library input under " + directory)
        files.update(str(p.relative_to(root)) for p in path.rglob("*.v"))
        orphan = orphan or next((p for p in path.rglob("*.vo") if not p.with_suffix(".v").is_file()), None)
    files = sorted(files)
    if not files:
        raise ValueError("empty proof source set")
    for source in files:
        if (root / source).resolve() != root / source or re.search(r"[\s:\\]", source):
            raise ValueError("symlinked proof source: " + source)
    coqdep = shutil.which("coqdep") or shutil.which("rocqdep")
    if not coqdep:
        raise ValueError("coqdep not found")
    run = subprocess.run([coqdep, "-f", "_CoqProject"] + files, cwd=root, capture_output=True, text=True)
    if run.returncode or "has not been found" in run.stderr:
        raise ValueError("coqdep could not identify every dependency: " + run.stderr)
    graph = {}
    loads = set()
    for line in run.stdout.splitlines():
        targets, separator, dependencies = line.partition(":")
        target = targets.split()[0] if targets.split() else ""
        if separator and target.endswith(".vo"):
            if set(p for p in dependencies.split() if p.endswith(".v")) - {target[:-3] + ".v"}:
                loads.add(target[:-3] + ".v")
            if any(Path(p).is_absolute() and p.endswith(".vo") for p in dependencies.split()):
                raise ValueError("unsupported external proof dependency: " + line)
            graph[target] = sorted({p for p in dependencies.split() if p.endswith(".vo") and not Path(p).is_absolute()})
    if set(graph) != {p[:-2] + ".vo" for p in files}:
        raise ValueError("coqdep graph differs from the proof source set")

    def read_source_info(p):
        raw = (root / p).read_bytes()
        sha = hashlib.sha256(raw).hexdigest()
        text = raw.decode("utf-8")
        if UNSUPPORTED_HINT.search(text) is None:
            extracted = []
        else:
            extracted = extraction_targets(text) if UNSUPPORTED.search(code_text(text)) else []
        return p, sha, extracted, len(raw)

    with concurrent.futures.ThreadPoolExecutor(max_workers=16) as pool:
        source_infos = list(pool.map(read_source_info, files))
    sources = {p: sha for p, sha, _, _ in source_infos}
    extracted_map = {p: ext for p, _, ext, _ in source_infos}
    sizes = {p: sz for p, _, _, sz in source_infos}
    project = digest(root / "_CoqProject")
    disabled = None
    try:
        if orphan:
            raise Uncacheable("library object without its source: " + str(orphan))
        fingerprint = toolchain(compiler, root)
    except Uncacheable as error:
        disabled, fingerprint = str(error), None
    nodes, active = {}, set()
    implementation = digest(__file__)
    dependency_tool = digest(coqdep)

    def node(source):
        if source in active:
            raise ValueError("cyclic proof dependency: " + source)
        if source not in nodes:
            active.add(source)
            dependencies = [p[:-3] + ".v" for p in graph[source[:-2] + ".vo"]]
            inherited = [node(p) for p in dependencies]
            extracted = extracted_map[source]
            volatile = bool(disabled or source in loads or extracted is None) or any(d["volatile"] for d in inherited)
            nodes[source] = {"source_sha256": sources[source], "dependencies": dependencies, "volatile": volatile,
                             "extracted": extracted or [], "size": sizes[source],
                             "input_key": key_of([SCHEMA, implementation, dependency_tool, project, fingerprint, source, sources[source],
                                                  [d["input_key"] for d in inherited]])}
            active.remove(source)
        return nodes[source]

    for source in files:
        node(source)
    return {"root": str(root), "compiler": compiler, "cache": str(cache), "sources": sources,
            "nodes": nodes, "project_sha256": project, "toolchain": fingerprint,
            "project_args": project_args, "disabled": disabled}


def _build_one(source, data, store, staging_store, deps):
    """Restore a single module from cache (zero-write if already matching) or compile it."""
    root = Path(data["root"])
    node = data["nodes"][source]
    path = root / source
    arguments = ["compile", "-q", "-w", "-deprecated-native-compiler-option", "-native-compiler", "no"] + data["project_args"] + [source]
    eligible = not node["volatile"]
    key = key_of([node["input_key"], arguments, deps])
    extracted = node.get("extracted", [])
    start = time.monotonic()
    hit = eligible and not data["uncached"] and store.restore(key, path, root, extracted)
    if not hit:
        # Never let a partial restore or a prior compilation stand in for success.
        for suffix in SUFFIXES:
            path.with_suffix(suffix).unlink(missing_ok=True)
        for relative in extracted:
            (root / relative).unlink(missing_ok=True)
        path.with_name("." + path.stem + ".aux").unlink(missing_ok=True)
        status = subprocess.call([data["compiler"]] + arguments, cwd=root)
        if status:
            for suffix in SUFFIXES:
                path.with_suffix(suffix).unlink(missing_ok=True)
            for relative in extracted:
                (root / relative).unlink(missing_ok=True)
            return status, None
        if digest(path) != node["source_sha256"] or deps != [(p, digest((root / p).with_suffix(".vo"))) for p in node["dependencies"]]:
            raise ValueError("compiler inputs changed during compilation: " + source)
        missing = [relative for relative in extracted if not (root / relative).is_file()]
        if missing:
            raise ValueError("extraction did not write " + ", ".join(missing))
        if eligible:
            staging_store.publish(key, path, {relative: root / relative for relative in extracted})
    vo_sha = digest(path.with_suffix(".vo"))
    record = {
        "source": source, "key": key, "hit": bool(hit), "eligible": eligible, "extracted": extracted,
        "wall": time.monotonic() - start, "vo_sha256": vo_sha,
        "extracted_sha256": {relative: digest(root / relative) for relative in extracted},
    }
    return 0, record


def _run_dag(data, jobs):
    """Execute the proof DAG in-process with critical-path priority scheduling."""
    nodes = data["nodes"]
    dependents = {s: [] for s in nodes}
    in_degree = {}
    for s, info in nodes.items():
        deps = info["dependencies"]
        in_degree[s] = len(deps)
        for d in deps:
            dependents[d].append(s)

    # Longest remaining dependency chain (critical-path depth) so bottleneck modules start first.
    depth_memo = {}
    def crit_depth(s):
        if s not in depth_memo:
            depth_memo[s] = 1 + max((crit_depth(nxt) for nxt in dependents[s]), default=0)
        return depth_memo[s]
    for s in nodes:
        crit_depth(s)

    def priority(s):
        return (-depth_memo[s], -len(dependents[s]), -nodes[s].get("size", 0), s)

    store = Store(data["cache"])
    staging_store = Store(data["staging"])
    ready = []
    for s, deg in in_degree.items():
        if deg == 0:
            heapq.heappush(ready, priority(s))

    vo_hashes = {}
    records = []
    failed_status = 0
    in_flight = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, jobs)) as pool:
        while ready or in_flight:
            while ready and len(in_flight) < jobs and not failed_status:
                _, _, _, s = heapq.heappop(ready)
                deps = [(p, vo_hashes[p]) for p in nodes[s]["dependencies"]]
                fut = pool.submit(_build_one, s, data, store, staging_store, deps)
                in_flight[fut] = s
            if not in_flight:
                break
            done, _ = concurrent.futures.wait(in_flight, return_when=concurrent.futures.FIRST_COMPLETED)
            for fut in done:
                s = in_flight.pop(fut)
                status, record = fut.result()
                if status:
                    if not failed_status:
                        failed_status = status
                    continue
                vo_hashes[s] = record["vo_sha256"]
                records.append(record)
                if not failed_status:
                    for nxt in dependents[s]:
                        in_degree[nxt] -= 1
                        if in_degree[nxt] == 0:
                            heapq.heappush(ready, priority(nxt))
    return failed_status, records


def compile_recipe(plan_file, arguments):
    data = json.loads(plan_file.read_text())
    root = Path(data["root"])
    if not arguments or arguments[0] != "compile":
        return subprocess.call([data["compiler"]] + arguments)
    if any(a in ("-vos", "-vok", "-vio", "-quick", "-schedule-vio-checking", "-schedule-vio2vo") or a.startswith("-async-proofs") for a in arguments):
        raise ValueError("proof cache requires full synchronous proof compilation")
    source = arguments[-1]
    if source not in data["nodes"]:
        raise ValueError("unplanned compiler invocation: " + repr(arguments))
    node = data["nodes"][source]
    path = root / source
    if digest(path) != node["source_sha256"]:
        raise ValueError("source changed after planning: " + source)
    expected = ["compile", "-q", "-w", "-deprecated-native-compiler-option", "-native-compiler", "no"] + data["project_args"] + [source]
    eligible = arguments == expected and not node["volatile"]
    deps = [(p, digest((root / p).with_suffix(".vo"))) for p in node["dependencies"]]
    key = key_of([node["input_key"], arguments, deps])
    store = Store(data["cache"])
    start = time.monotonic()
    extracted = node.get("extracted", [])
    hit = eligible and not data["uncached"] and store.restore(key, path, root, extracted)
    if not hit:
        # Never let a partial restore or a prior compilation stand in for success.
        for suffix in SUFFIXES:
            path.with_suffix(suffix).unlink(missing_ok=True)
        for relative in extracted:
            (root / relative).unlink(missing_ok=True)
        path.with_name("." + path.stem + ".aux").unlink(missing_ok=True)
        status = subprocess.call([data["compiler"]] + arguments, cwd=root)
        if status:
            for suffix in SUFFIXES:
                path.with_suffix(suffix).unlink(missing_ok=True)
            for relative in extracted:
                (root / relative).unlink(missing_ok=True)
            return status
        if digest(path) != node["source_sha256"] or deps != [(p, digest((root / p).with_suffix(".vo"))) for p in node["dependencies"]]:
            raise ValueError("compiler inputs changed during compilation: " + source)
        missing = [relative for relative in extracted if not (root / relative).is_file()]
        if missing:
            raise ValueError("extraction did not write " + ", ".join(missing))
        if eligible:
            Store(data["staging"]).publish(key, path, {relative: root / relative for relative in extracted})
    atomic_json(Path(data["receipts"]) / (key_of(source) + ".json"),
                {"source": source, "key": key, "hit": bool(hit), "eligible": eligible, "extracted": extracted,
                 "wall": time.monotonic() - start, "vo_sha256": digest(path.with_suffix(".vo")),
                 "extracted_sha256": {relative: digest(root / relative) for relative in extracted}})
    return 0


SOLVER_CACHES = (".lia.cache", ".nia.cache", ".nra.cache", ".csdp.cache")


def check_solver_state(root):
    for name in SOLVER_CACHES:
        path = root / name
        if path.is_symlink() or not path.is_dir() or any(path.iterdir()):
            raise ValueError("persistent solver state changed during the build: " + name)


@contextmanager
def isolated_solver_state(root, output):
    """Make the pinned compiler's persistent tactic caches unreadable as files.

    Rocq's Persistent_cache.memo catches a failed file open and computes the
    certificate normally. Directories force that path without changing the
    Make/compiler command or skipping any kernel checking. Preserve prior
    worktree state, including on a failed proof. A fresh module also gets no
    .aux hint file. All restored artifacts were compiled under this same state.
    """
    backup = Path(tempfile.mkdtemp(dir=output, prefix="solver-state-"))
    prepared = []
    try:
        for name in SOLVER_CACHES:
            path = root / name
            if path.exists() or path.is_symlink():
                os.rename(path, backup / name)
            path.mkdir()
            prepared.append(name)
        yield
        check_solver_state(root)
    finally:
        for name in reversed(prepared):
            # If something interfered, retain its files and the backup rather
            # than remove unknown state. The command fails closed.
            (root / name).rmdir()
            saved = backup / name
            if saved.exists() or saved.is_symlink():
                os.rename(saved, root / name)
        backup.rmdir()


def build(args):
    root = args.root.resolve()
    cache = args.cache.resolve()
    compiler = shutil.which("rocq")
    if compiler is None:
        raise ValueError("rocq not found; activate the pinned toolchain")
    output = root / "outputs/proof-cache"
    output.mkdir(parents=True, exist_ok=True)
    with (output / "build.lock").open("w") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        with isolated_solver_state(root, output):
            (output / "report.json").unlink(missing_ok=True)
            start = time.monotonic()
            data = plan(root, compiler, cache)
            if data["disabled"]:
                print("Proof cache disabled; recompiling every module: " + data["disabled"], flush=True)
            with tempfile.TemporaryDirectory(dir=output, prefix="run-") as run_directory:
                run = Path(run_directory)
                data.update(staging=str(run / "pending"), uncached=args.uncached)
                status, records = _run_dag(data, args.jobs)
                if status:
                    return status
                if {r["source"] for r in records} != set(data["sources"]):
                    raise ValueError("proof DAG did not validate every planned proof module")
                # Revalidate _CoqProject, sources, symlinks/orphan .vo, and toolchain without re-running coqdep/code_text.
                if digest(root / "_CoqProject") != data["project_sha256"]:
                    raise ValueError("inputs changed during the build; rerun on a stable tree")
                cur_project_args = shlex.split((root / "_CoqProject").read_text(), comments=True)
                cur_files_set = set()
                for idx in range(0, len(cur_project_args), 3):
                    base_dir = root / cur_project_args[idx + 1]
                    for p in base_dir.rglob("*"):
                        if p.is_symlink():
                            raise ValueError("inputs changed during the build; rerun on a stable tree")
                        if p.suffix == ".vo" and not p.with_suffix(".v").is_file():
                            raise ValueError("inputs changed during the build; rerun on a stable tree")
                        if p.suffix == ".v":
                            cur_files_set.add(str(p.relative_to(root)))
                cur_files = sorted(cur_files_set)
                if cur_files != sorted(data["sources"]):
                    raise ValueError("inputs changed during the build; rerun on a stable tree")
                with concurrent.futures.ThreadPoolExecutor(max_workers=16) as pool:
                    cur_sources = dict(zip(cur_files, pool.map(lambda p: digest(root / p), cur_files)))
                if cur_sources != data["sources"]:
                    raise ValueError("inputs changed during the build; rerun on a stable tree")
                try:
                    cur_toolchain = toolchain(compiler, root) if data["toolchain"] is not None else None
                except Uncacheable:
                    cur_toolchain = None
                if cur_toolchain != data["toolchain"]:
                    raise ValueError("inputs changed during the build; rerun on a stable tree")

                def verify_vo(record):
                    if digest((root / record["source"]).with_suffix(".vo")) != record["vo_sha256"]:
                        raise ValueError("proof object changed during the build: " + record["source"])
                    for relative, expected_sha in record.get("extracted_sha256", {}).items():
                        if digest(root / relative) != expected_sha:
                            raise ValueError("extracted output changed during the build: " + relative)

                with concurrent.futures.ThreadPoolExecutor(max_workers=16) as pool:
                    list(pool.map(verify_vo, records))
                # Publish only after the entire source/toolchain/object snapshot has
                # been revalidated. A failed run leaves no new shared entries.
                check_solver_state(root)
                pending = Store(Path(data["staging"]))
                shared = Store(cache)
                new = [record for record in records if record["eligible"] and not record["hit"]]
                for record in new:
                    bundle = pending.validate(record["key"], record.get("extracted", []))
                    if (not bundle or bundle["outputs"][".vo"] != record["vo_sha256"]
                            or {p: row["sha256"] for p, row in bundle.get("extracted", {}).items()} != record.get("extracted_sha256", {})):
                        raise ValueError("missing or corrupt staged proof bundle")
                for record in new:
                    key = record["key"]
                    source = pending.entry(key)
                    destination = shared.entry(key)
                    destination.parent.mkdir(parents=True, exist_ok=True)
                    try:
                        # A same-filesystem rename publishes the already-fsynced bundle.
                        os.rename(source, destination)
                    except OSError:
                        if shared.validate(key, record.get("extracted", [])) is None:
                            # Cross-device publication and corrupt-entry repair use
                            # the same checksum and atomic-rename path as before.
                            rows = pending.validate(key, record.get("extracted", []))["extracted"]
                            shared.publish(key, source / "object.v", {p: source / row["file"] for p, row in rows.items()})
                report = {"schema": SCHEMA, "wall": time.monotonic() - start, "hits": sum(r["hit"] for r in records),
                          "compiled": sum(not r["hit"] for r in records), "cacheable": sum(r["eligible"] for r in records),
                          "toolchain": data["toolchain"], "solver_caches": "disabled", "sources": data["sources"], "modules": records}
                atomic_json(output / "report.json", report)
                print(f"Proof cache: {report['hits']} restored, {report['compiled']} compiled; {report['wall']:.1f}s.")
                return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="action", required=True)
    command = sub.add_parser("build")
    command.add_argument("--root", type=Path, default=Path.cwd())
    command.add_argument("--cache", type=Path, default=DEFAULT_CACHE)
    command.add_argument("--jobs", type=int, default=48)
    command.add_argument("--uncached", action="store_true", help="compile every module, bypassing cache reads")
    recipe = sub.add_parser("recipe")
    recipe.add_argument("--plan", type=Path, required=True)
    recipe.add_argument("arguments", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    try:
        if args.action == "recipe":
            arguments = args.arguments[1:] if args.arguments[:1] == ["--"] else args.arguments
            return compile_recipe(args.plan, arguments)
        if args.jobs < 1:
            parser.error("--jobs must be positive")
        return build(args)
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        print("FAILED: proof cache: " + str(error), file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
