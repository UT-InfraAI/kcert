"""SHA-256 of large, stable files (the compiler executable and the pinned backend tools), cached per process.

The runtime re-checks these binaries on every session, request and build, so that a replaced compiler or tool
is refused. They are hundreds of megabytes on network storage, and re-reading them dominated the cost of a
compiler session (a 299 MB `mlir-opt` for every source normalization, the 25 MB compiler for every request).

A digest is reused only while the file's identity is unchanged: its resolved path, device, inode, size,
modification time and status-change time (`st_ctime_ns`, which every write and every `utime` updates and no
caller can set). Replacing, rewriting or touching the file changes the key, and the next call hashes it again.
A digest is cached only when the file's identity is the same before and after the read.
"""
from __future__ import annotations

import hashlib
import os
import threading
from typing import Callable, TypeVar

T = TypeVar("T")

_lock = threading.Lock()
_digests: dict[tuple, str] = {}
_values: dict[tuple, object] = {}


def file_identity(path: os.PathLike | str) -> tuple:
    """The (resolved path, device, inode, size, mtime, ctime) identity of the file that `path` names now."""
    resolved = os.path.realpath(os.fspath(path))
    status = os.stat(resolved)
    return (resolved, status.st_dev, status.st_ino, status.st_size, status.st_mtime_ns, status.st_ctime_ns)


def file_sha256(path: os.PathLike | str) -> str:
    """The SHA-256 hex digest of the file's current bytes."""
    key = file_identity(path)
    with _lock:
        cached = _digests.get(key)
    if cached is not None:
        return cached
    with open(key[0], "rb") as handle:
        data = handle.read()
    digest = hashlib.sha256(data).hexdigest()
    if len(data) == key[3] and file_identity(key[0]) == key:
        with _lock:
            _digests[key] = digest
    return digest


def file_memo(path: os.PathLike | str, name: str, compute: Callable[[], T]) -> T:
    """`compute()` for the file's current identity, reused until the file changes (for example, a tool's version)."""
    key = (name, *file_identity(path))
    with _lock:
        if key in _values:
            return _values[key]  # type: ignore[return-value]
    value = compute()
    if file_identity(path) == key[1:]:
        with _lock:
            _values[key] = value
    return value
