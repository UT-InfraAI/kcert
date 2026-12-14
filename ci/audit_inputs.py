"""Conservative inputs for shared audit observations; no acceptance rule lives here."""
import concurrent.futures
from contextlib import contextmanager
import tempfile
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import subprocess

class Uncacheable(ValueError):
    pass

def digest(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()

def key_of(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()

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


def audit_toolchain(compiler):
    # The existing audit intentionally does not use -q. An arbitrary startup
    # script can read further files: use the original uncached audit in that case.
    home = Path.home()
    config = Path(os.environ.get("XDG_CONFIG_HOME", home / ".config"))
    if not config.is_absolute():
        raise Uncacheable("relative Rocq XDG config path")
    candidates = list(home.glob(".coqrc*"))
    for directory in (config / "coq", config / "rocq"):
        if directory.exists():
            candidates += list(directory.glob("*rc*"))
    if any(p.is_file() or p.is_symlink() for p in candidates):
        raise Uncacheable("compiler startup script present")
    return toolchain(compiler, Path.cwd())


def snapshot(root, compiler):
    """Byte snapshot, including paths/absence, checked again before a cached pass.

    Policies and their pins are always validated afresh. Their bytes are tracked
    here for run consistency, not used as a substitute for their validators.
    """
    from ci.floating_foundations import load_path_roots
    root = Path(root).resolve()
    project = shlex.split((root / "_CoqProject").read_text(), comments=True)
    if len(project) % 3 or any(project[i] not in ("-Q", "-R") for i in range(0, len(project), 3)):
        raise Uncacheable("unsupported _CoqProject options")
    files = {root / "_CoqProject"}
    for directory, _ in load_path_roots(root):
        base = root / directory
        if base.resolve() != base or not base.is_relative_to(root):
            raise Uncacheable("external or symlinked library root")
        for path in base.rglob("*"):
            if path.is_symlink():
                raise Uncacheable("symlinked library input")
            if path.suffix == ".vo" and not path.with_suffix(".v").is_file():
                raise Uncacheable("library object without its source: " + str(path))
            if path.suffix in (".v", ".vo"):
                files.add(path)
    for directory, patterns in (("ci", ("*.py", "*.ml", "*.json")), ("test", ("check_*.v",))):
        for pattern in patterns:
            files.update((root / directory).rglob(pattern))
    for rel in ("Makefile", "docs/protected_manifest.json", "docs/toolchain_pins.json"):
        if (root / rel).exists():
            files.add(root / rel)
    # Include executing code too when checking a scratch fixture/root.
    code_files = sorted(p for pattern in ("*.py", "*.ml") for p in Path(__file__).parent.glob(pattern))
    sorted_files = sorted(files)
    with concurrent.futures.ThreadPoolExecutor(max_workers=16) as pool:
        code_hashes = list(pool.map(digest, code_files))
        file_hashes = list(pool.map(digest, sorted_files))
    code = {p.name: h for p, h in zip(code_files, code_hashes)}
    return {"files": {str(p.relative_to(root)): h for p, h in zip(sorted_files, file_hashes)},
            "code": code, "toolchain": audit_toolchain(compiler), "solver_state": solver_state()}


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


def solver_state():
    """The actual compiler cwd holds Micromega's persistent certificate caches."""
    result = {}
    for name in SOLVER_CACHES:
        path = Path.cwd() / name
        if path.is_dir() and not path.is_symlink() and not any(path.iterdir()):
            result[name] = "blocked-directory"
        elif not path.exists() and not path.is_symlink():
            result[name] = "absent"
        elif path.is_file() and not path.is_symlink():
            result[name] = digest(path)
        else:
            raise Uncacheable("unsupported persistent solver state: " + name)
    return result
