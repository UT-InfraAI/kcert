"""Rank-safe atomic file & artifact caching helpers for KCert.

Provides ``fcntl.flock`` + unique temp file + atomic ``os.replace`` publication
with optional sidecar stamp verification, safe under concurrent multi-rank
``torchrun`` / multiprocessing startup across single-GPU and multi-GPU builds.
"""
from __future__ import annotations

try:
    import fcntl
except ImportError:  # pragma: no cover - POSIX-only
    fcntl = None  # type: ignore[assignment]
import hashlib
import os
from pathlib import Path
from typing import Callable
import uuid


def sha256_digest(*parts: bytes | str) -> str:
    """Compute a SHA-256 hex digest over a sequence of ``bytes`` or UTF-8 ``str`` parts."""
    h = hashlib.sha256()
    for part in parts:
        if isinstance(part, str):
            h.update(part.encode("utf-8"))
        else:
            h.update(part)
    return h.hexdigest()


def atomic_write_bytes(
    path: Path | str,
    data: bytes | bytearray | memoryview,
    *,
    temp_prefix: str = ".",
) -> Path:
    """Atomically write ``data`` to ``path`` via a unique sibling temp file + ``os.replace``."""
    target = Path(path)
    target.parent.mkdir(parents=True, exist_ok=True)
    tmp_path = target.parent / (
        f"{temp_prefix}{target.name}.{os.getpid()}.{uuid.uuid4().hex[:8]}.tmp"
    )
    try:
        tmp_path.write_bytes(data)
        os.replace(tmp_path, target)
    finally:
        if tmp_path.exists():
            try:
                tmp_path.unlink()
            except OSError:
                pass
    return target


def atomic_write_text(
    path: Path | str,
    text: str,
    *,
    encoding: str = "utf-8",
    temp_prefix: str = ".",
) -> Path:
    """Atomically write ``text`` to ``path`` via ``atomic_write_bytes``."""
    return atomic_write_bytes(path, text.encode(encoding), temp_prefix=temp_prefix)


def file_stamp_matches(
    out_path: Path,
    stamp_path: Path | None,
    expected_stamp: str | None,
) -> bool:
    """Return True iff ``out_path`` exists and its optional sidecar stamp matches."""
    if not out_path.is_file():
        return False
    if stamp_path is None or expected_stamp is None:
        return True
    if not stamp_path.is_file():
        return False
    try:
        return stamp_path.read_text(encoding="ascii").strip() == expected_stamp
    except OSError:
        return False


def atomic_file_build(
    out_path: Path | str,
    stamp_path: Path | str | None,
    expected_stamp: str | None,
    build_fn: Callable[[Path], None],
    *,
    lock_path: Path | str | None = None,
    tmp_suffix: str | None = None,
) -> Path:
    """Race-free content-stamped build using ``fcntl.flock`` + atomic ``os.replace``.

    Parameters
    ----------
    out_path:
        Final destination file path to publish atomically.
    stamp_path:
        Optional sidecar file storing ``expected_stamp``. Pass ``None`` when
        ``out_path`` itself is content-addressed by filename.
    expected_stamp:
        Expected stamp string (must be ASCII) when ``stamp_path`` is provided.
    build_fn:
        Callback receiving the unique temporary output ``Path`` to populate.
    lock_path:
        Optional explicit lock file path (defaults to ``.<out_path.name>.lock``).
    tmp_suffix:
        Optional suffix appended after ``.tmp`` (defaults to ``out_path.suffix``).
    """
    target = Path(out_path)
    stamp = Path(stamp_path) if stamp_path is not None else None
    target.parent.mkdir(parents=True, exist_ok=True)

    if file_stamp_matches(target, stamp, expected_stamp):
        return target

    lock = Path(lock_path) if lock_path is not None else (target.parent / f".{target.name}.lock")
    suffix = target.suffix if tmp_suffix is None else tmp_suffix

    with open(lock, "a+b") as lock_file:
        if fcntl is not None:
            fcntl.flock(lock_file.fileno(), fcntl.LOCK_EX)
        try:
            if file_stamp_matches(target, stamp, expected_stamp):
                return target

            # Unlink any stale/mismatched sidecar stamp BEFORE rebuilding and
            # replacing target so lock-free readers on the fast path can never
            # observe a torn (new target + old stamp) cache hit.
            if stamp is not None and expected_stamp is not None and stamp.exists():
                try:
                    stamp.unlink()
                except FileNotFoundError:
                    pass

            tmp_out = target.parent / (
                f".{target.name}.{os.getpid()}.{uuid.uuid4().hex[:8]}.tmp{suffix}"
            )
            try:
                build_fn(tmp_out)
                if not tmp_out.is_file():
                    raise RuntimeError(f"atomic_file_build: build did not produce {tmp_out}")
                os.replace(tmp_out, target)
                if stamp is not None and expected_stamp is not None:
                    atomic_write_text(stamp, expected_stamp + "\n", encoding="ascii")
            finally:
                if tmp_out.exists():
                    try:
                        tmp_out.unlink()
                    except OSError:
                        pass
        finally:
            if fcntl is not None:
                fcntl.flock(lock_file.fileno(), fcntl.LOCK_UN)

    return target


class AtomicArtifactCache:
    """Directory-scoped rank-safe artifact cache backed by ``atomic_file_build``."""

    def __init__(self, root: Path | str) -> None:
        self.root = Path(root).expanduser().resolve()

    def ensure_dir(self) -> Path:
        self.root.mkdir(parents=True, exist_ok=True)
        return self.root

    def path_for(self, filename: str) -> Path:
        return self.root / filename

    def stamp_for(self, filename: str, *, suffix: str = ".sha256") -> Path:
        return self.root / f".{filename}{suffix}"

    def is_fresh(
        self,
        filename: str,
        expected_stamp: str | None = None,
        *,
        stamp_name: str | None = None,
    ) -> bool:
        out_path = self.path_for(filename)
        stamp_path = (
            self.root / stamp_name
            if stamp_name is not None
            else (self.stamp_for(filename) if expected_stamp is not None else None)
        )
        return file_stamp_matches(out_path, stamp_path, expected_stamp)

    def get_or_build(
        self,
        filename: str,
        build_fn: Callable[[Path], None],
        *,
        expected_stamp: str | None = None,
        stamp_name: str | None = None,
        lock_name: str | None = None,
        tmp_suffix: str | None = None,
    ) -> Path:
        """Return path to cached ``filename``, building atomically under ``flock`` on miss."""
        self.ensure_dir()
        out_path = self.path_for(filename)
        stamp_path = (
            self.root / stamp_name
            if stamp_name is not None
            else (self.stamp_for(filename) if expected_stamp is not None else None)
        )
        lock_path = self.root / lock_name if lock_name is not None else None
        return atomic_file_build(
            out_path,
            stamp_path,
            expected_stamp,
            build_fn,
            lock_path=lock_path,
            tmp_suffix=tmp_suffix,
        )

    def get_or_build_bytes(
        self,
        filename: str,
        build_bytes_fn: Callable[[], bytes],
        *,
        expected_stamp: str | None = None,
        stamp_name: str | None = None,
    ) -> tuple[bytes, bool]:
        """Return ``(artifact_bytes, cache_hit)``, building atomically on miss."""
        built = False

        def _write(tmp_out: Path) -> None:
            nonlocal built
            data = build_bytes_fn()
            tmp_out.write_bytes(data)
            built = True

        out_path = self.get_or_build(
            filename,
            _write,
            expected_stamp=expected_stamp,
            stamp_name=stamp_name,
        )
        return out_path.read_bytes(), (not built)

    def write_bytes(
        self,
        filename: str,
        data: bytes | bytearray | memoryview,
        *,
        expected_stamp: str | None = None,
        stamp_name: str | None = None,
    ) -> Path:
        """Atomically publish raw bytes (and optional stamp) into this cache directory."""
        self.ensure_dir()
        out_path = atomic_write_bytes(self.path_for(filename), data)
        if expected_stamp is not None:
            stamp_path = self.root / stamp_name if stamp_name is not None else self.stamp_for(filename)
            atomic_write_text(stamp_path, expected_stamp + "\n", encoding="ascii")
        return out_path


__all__ = [
    "AtomicArtifactCache",
    "atomic_file_build",
    "atomic_write_bytes",
    "atomic_write_text",
    "file_stamp_matches",
    "sha256_digest",
]
