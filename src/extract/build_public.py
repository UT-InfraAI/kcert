#!/usr/bin/env python3
"""Package the supported API without exporting generated candidate constructors."""
from pathlib import Path
import argparse
import concurrent.futures
import fcntl
import hashlib
import json
import os
import resource
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
PRIVATE = ROOT / "outputs" / "private"
PUBLIC = ROOT / "outputs" / "public"
NATIVE_CACHE_SCHEMA = "kcert.native-core-cache/v1"

def raise_stack_limit():
    """Packing the extracted core recurses deeply: ocamlc overflows the default 8 MiB stack."""
    _, hard = resource.getrlimit(resource.RLIMIT_STACK)
    resource.setrlimit(resource.RLIMIT_STACK, (hard, hard))

def run(*args):
    subprocess.run(args, cwd=ROOT, check=True, preexec_fn=raise_stack_limit)

def _sha256_file(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()

def build_source_identity():
    """Bind erased contracts and proof definitions as well as executable data."""
    files = []
    for directory in ("src/spec", "src/analyses", "src/framework", "src/domains", "src/forms", "src/core", "src/numerics", "src/emit", "src/policies", "src/extract"):
        files.extend((ROOT / directory).rglob("*.v"))
    files.extend((ROOT / "src/extract/public").glob("*.ml"))
    files.extend((ROOT / "src/extract/public").glob("*.mli"))
    ordered = sorted(set(files))
    with concurrent.futures.ThreadPoolExecutor(max_workers=16) as pool:
        hashes = list(pool.map(lambda p: hashlib.sha256(p.read_bytes()).digest(), ordered))
    digest = hashlib.sha256()
    for source, h in zip(ordered, hashes):
        digest.update(str(source.relative_to(ROOT)).encode() + b"\0")
        digest.update(h)
    return digest.hexdigest()

def _restore_cached_core(cache_dir, key, core_objects):
    entry = Path(cache_dir) / key[:2] / key
    manifest_path = entry / "manifest.json"
    try:
        manifest = json.loads(manifest_path.read_text())
        if manifest.get("schema") != NATIVE_CACHE_SCHEMA or manifest.get("key") != key:
            return False
        expected = manifest.get("outputs", {})
        if set(expected) != {p.name for p in core_objects}:
            return False
        for dest in core_objects:
            src = entry / dest.name
            if src.is_symlink() or _sha256_file(src) != expected[dest.name]:
                return False
        for dest in core_objects:
            if dest.is_file() and not dest.is_symlink() and _sha256_file(dest) == expected[dest.name]:
                continue
            fd, tmp = tempfile.mkstemp(dir=dest.parent, prefix=".restore-")
            os.close(fd)
            try:
                shutil.copyfile(entry / dest.name, tmp)
                if _sha256_file(tmp) != expected[dest.name]:
                    return False
                os.replace(tmp, dest)
            finally:
                if os.path.exists(tmp):
                    os.unlink(tmp)
        return True
    except (OSError, ValueError, KeyError, TypeError):
        return False

def _publish_cached_core(cache_dir, key, core_objects):
    entry = Path(cache_dir) / key[:2] / key
    entry.parent.mkdir(parents=True, exist_ok=True)
    tmp_dir = Path(tempfile.mkdtemp(dir=entry.parent, prefix=".publish-"))
    try:
        outputs = {}
        for src in core_objects:
            dst = tmp_dir / src.name
            shutil.copyfile(src, dst)
            outputs[src.name] = _sha256_file(dst)
        (tmp_dir / "manifest.json").write_text(
            json.dumps({"schema": NATIVE_CACHE_SCHEMA, "key": key, "outputs": outputs}, sort_keys=True) + "\n"
        )
        try:
            os.rename(tmp_dir, entry)
        except OSError:
            pass
    finally:
        if tmp_dir.exists():
            shutil.rmtree(tmp_dir)

def main(backend="bytecode", destination=None, cache_dir=None):
    """Use the same sealed interface with either pinned OCaml code generator."""
    if backend not in ("bytecode", "native"):
        raise ValueError("unknown OCaml backend")
    compiler = "ocamlc" if backend == "bytecode" else "ocamlopt"
    object_suffix = ".cmo" if backend == "bytecode" else ".cmx"
    pack_flags = [] if backend == "bytecode" else ["-for-pack", "Kcert_verified"]
    # Keep both artifacts available. Existing receipts retain their executable.
    private = PRIVATE if backend == "bytecode" else ROOT / "outputs" / "private-native"
    public = PUBLIC if backend == "bytecode" else ROOT / "outputs" / "public-native"
    if destination is not None:
        private = Path(destination).resolve() / ("private-" + backend)
        public = Path(destination).resolve() / ("public-" + backend)
    private.mkdir(parents=True, exist_ok=True)
    public.mkdir(parents=True, exist_ok=True)
    with (private / ".build.lock").open("w") as _lock:
        fcntl.flock(_lock, fcntl.LOCK_EX)
        _build_locked(backend, compiler, object_suffix, pack_flags, private, public, cache_dir)


def _build_locked(backend, compiler, object_suffix, pack_flags, private, public, cache_dir):
    version = subprocess.run([compiler, "-config"], check=True, stdout=subprocess.PIPE, text=True).stdout
    core_digest = hashlib.sha256(" ".join([compiler, version.strip(), *pack_flags]).encode())
    core_sources = {}
    for name in ("kcert_core.ml", "kcert_core.mli"):
        source = ROOT / "src" / "extract" / name
        if not source.exists():
            raise SystemExit("Extraction is missing; run make proof with the pinned toolchain first.")
        raw = source.read_bytes()
        core_sources[name] = raw
        core_digest.update(name.encode() + b"\0" + hashlib.sha256(raw).digest())
    # Compiling the extracted core takes minutes; reuse its objects when the
    # extraction, compiler and flags are unchanged since the last build here or in cache_dir.
    core_key = core_digest.hexdigest()
    core_stamp = private / "kcert_core.stamp"
    core_objects = [private / "kcert_core.cmi", private / ("kcert_core" + object_suffix)] + ([private / "kcert_core.o"] if backend == "native" else [])
    reuse_core = core_stamp.exists() and core_stamp.read_text() == core_key and all(path.exists() for path in core_objects)
    effective_cache = cache_dir or os.environ.get("KCERT_NATIVE_CACHE")
    if not reuse_core and effective_cache:
        if _restore_cached_core(effective_cache, core_key, core_objects):
            core_stamp.write_text(core_key)
            reuse_core = True
    if not reuse_core:
        core_stamp.unlink(missing_ok=True)
        for name, raw in core_sources.items():
            (private / name).write_bytes(raw)
    for name in ("coq_conv.ml", "public_source.ml", "public_source.mli",
                 "cache.ml", "labels.ml", "program.ml", "rewrites.ml", "subgraphs.ml", "worker.mli", "worker.ml"):
        shutil.copyfile(ROOT / "src" / "extract" / "public" / name, private / name)
    source_api = private / "public_source.ml"
    source_api.write_text(source_api.read_text().replace("SOURCE_BUILD_SOURCE_IDENTITY", build_source_identity()))
    for stem in ("kcert_core", "coq_conv", "public_source", "cache", "labels", "program", "rewrites", "subgraphs", "worker"):
        if stem == "kcert_core" and reuse_core:
            continue
        for suffix in ("mli", "ml"):
            if (private / f"{stem}.{suffix}").exists():
                run(compiler, *pack_flags, "-I", str(private), "-c", str(private / f"{stem}.{suffix}"))
        if stem == "kcert_core":
            core_stamp.write_text(core_key)
            if effective_cache:
                _publish_cached_core(effective_cache, core_key, core_objects)
    source_interface = (ROOT / "src" / "extract" / "public" / "public_source.mli").read_text()
    worker_interface = (ROOT / "src" / "extract" / "public" / "worker.mli").read_text()
    (public / "kcert_verified.mli").write_text(
        "module Public_source : sig\n" + source_interface + "\nend\n"
        + "module Worker : sig\n" + worker_interface + "\nend\n"
    )
    run(compiler, "-c", str(public / "kcert_verified.mli"))
    pack_objs = [str(private / (stem + object_suffix))
                 for stem in ("kcert_core", "coq_conv", "public_source", "cache", "labels", "program", "rewrites", "subgraphs", "worker")]
    run(compiler, "-I", str(private), "-I", str(public), "-pack", "-o",
        str(public / ("kcert_verified" + object_suffix)), *pack_objs)
    run(compiler, "-I", str(public), "-c", "-o", str(private / ("source_cli" + object_suffix)),
        str(ROOT / "src/extract/public/source_cli.ml"))
    run(compiler, "-I", str(public), "-o", str(public / "source_core"),
        str(public / ("kcert_verified" + object_suffix)), str(private / ("source_cli" + object_suffix)))
    print(f"Built the sealed source API ({backend}) in {public}")

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", choices=("bytecode", "native"), default="bytecode")
    parser.add_argument("--destination", type=Path, help="isolated build directory; keeps existing compilers unchanged")
    parser.add_argument("--cache-dir", type=Path, help="content-addressed cache directory for compiled kcert_core objects")
    arguments = parser.parse_args()
    main(arguments.backend, arguments.destination, arguments.cache_dir)
