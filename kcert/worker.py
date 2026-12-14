"""Stateless LRU-cached subprocess client for `source_core --worker` with auto-respawn."""
from __future__ import annotations

import json
import os
from pathlib import Path
import selectors
import subprocess
import tempfile
import threading
import time
from typing import Any

from kcert.diagnostics import InternalError, Rejected


def encode_request(payload: dict[str, Any]) -> bytes:
    return json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("ascii") + b"\n"


# The extracted printers recurse deeply: the proved stage-0 ordered-tile emission (#1649) of a 2048^3 GEMM
# overflows the default 8 MiB stack. The worker runs with the hard stack limit. A shell raises it and then
# becomes the worker (same pid); preexec_fn would be unsafe in a threaded client.
_WORKER_LAUNCH = ("/bin/sh", "-c", 'ulimit -S -s "$(ulimit -H -s)" && exec "$0" --worker')


class WorkerClient:
    """Thread-safe stateless worker process wrapper with transparent crash respawn."""

    def __init__(
        self,
        executable: Path,
        *,
        timeout: float = 60.0,
        cache_capacity: int | None = None,
    ) -> None:
        self.executable = Path(executable).resolve()
        self.timeout = float(timeout)
        self.cache_capacity = cache_capacity
        self._lock = threading.Lock()
        self._proc: subprocess.Popen[bytes] | None = None
        self._stderr: Any = None
        self.respawn_count = 0

    def _spawn(self) -> None:
        self._close_locked()
        env = os.environ.copy()
        if self.cache_capacity is not None:
            env["KCERT_WORKER_CACHE_CAPACITY"] = str(self.cache_capacity)
        elif "KCERT_WORKER_CACHE_CAPACITY" not in env:
            env["KCERT_WORKER_CACHE_CAPACITY"] = "4096"
        self._stderr = tempfile.TemporaryFile()
        self._proc = subprocess.Popen(
            [*_WORKER_LAUNCH, str(self.executable)],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=self._stderr,
            bufsize=0,
            env=env,
        )
        assert self._proc.stdin is not None and self._proc.stdout is not None
        os.set_blocking(self._proc.stdin.fileno(), False)
        os.set_blocking(self._proc.stdout.fileno(), False)

    def _ensure_alive_locked(self) -> None:
        if self._proc is None or self._proc.poll() is not None:
            if self._proc is not None:
                self.respawn_count += 1
            self._spawn()

    def _exchange_once_locked(self, data: bytes, timeout: float) -> bytes:
        assert self._proc is not None and self._proc.stdin is not None and self._proc.stdout is not None
        deadline = time.monotonic() + timeout
        sent = 0
        output = bytearray()
        with selectors.DefaultSelector() as ready:
            ready.register(self._proc.stdin, selectors.EVENT_WRITE)
            ready.register(self._proc.stdout, selectors.EVENT_READ)
            while True:
                remaining = deadline - time.monotonic()
                if remaining <= 0:
                    self._close_locked()
                    raise subprocess.TimeoutExpired([str(self.executable), "--worker"], timeout)
                for key, _ in ready.select(remaining):
                    if key.fileobj is self._proc.stdin:
                        n = os.write(key.fd, data[sent : sent + 65536])
                        sent += n
                        if sent == len(data):
                            ready.unregister(self._proc.stdin)
                    else:
                        chunk = os.read(key.fd, 65536)
                        if not chunk:
                            raise BrokenPipeError("worker process closed stdout before responding")
                        output.extend(chunk)
                        if b"\n" in chunk:
                            line, _, extra = output.partition(b"\n")
                            if extra or sent != len(data):
                                raise RuntimeError("invalid worker framing boundary")
                            return bytes(line)

    def request(self, payload: dict[str, Any], *, timeout: float | None = None) -> dict[str, Any]:
        """Send one stateless request; transparently respawns and retries once if worker crashed."""
        eff_timeout = self.timeout if timeout is None else float(timeout)
        data = encode_request(payload)
        with self._lock:
            raw: bytes | None = None
            last_exc: Exception | None = None
            for attempt in range(2):
                self._ensure_alive_locked()
                try:
                    raw = self._exchange_once_locked(data, eff_timeout)
                    break
                except subprocess.TimeoutExpired as exc:
                    raise InternalError(
                        f"worker request timed out after {eff_timeout}s",
                        exception="timeout",
                    ) from exc
                except (BrokenPipeError, OSError, RuntimeError) as exc:
                    last_exc = exc
                    self._close_locked()
                    if attempt == 0:
                        self.respawn_count += 1
                        continue
                    raise InternalError(f"worker process failed after respawn: {exc}") from exc
            if raw is None:
                raise InternalError(f"worker produced no response: {last_exc}")

        try:
            answer = json.loads(raw.decode("utf-8"))
        except (UnicodeDecodeError, json.JSONDecodeError) as exc:
            raise InternalError(
                f"malformed worker JSON response: {exc}",
                exception="invalid-json",
            ) from exc
        if answer.get("ok") is not True:
            if answer.get("reason") == "internal-error":
                raise InternalError(
                    f"internal-error: {answer.get('exception', 'unknown')}",
                    exception=answer.get("exception"),
                )
            diag = answer.get("diagnostic")
            code = diag.get("code") if isinstance(diag, dict) else None
            raise Rejected(
                answer.get("reason", "request rejected"),
                code=code,
                diagnostic=diag,
            )
        return answer

    @property
    def pid(self) -> int | None:
        with self._lock:
            return None if self._proc is None else self._proc.pid

    def _close_locked(self) -> None:
        if self._proc is not None:
            if self._proc.poll() is None:
                self._proc.kill()
            try:
                self._proc.wait(timeout=5)
            except subprocess.TimeoutExpired:
                pass
            for pipe in (self._proc.stdin, self._proc.stdout):
                if pipe is not None:
                    try:
                        pipe.close()
                    except Exception:
                        pass
            self._proc = None
        if self._stderr is not None and not self._stderr.closed:
            try:
                self._stderr.close()
            except Exception:
                pass
            self._stderr = None

    def close(self) -> None:
        with self._lock:
            self._close_locked()

    def __del__(self) -> None:
        try:
            self.close()
        except Exception:
            pass


_WORKER_POOL: dict[tuple[str, int | None], WorkerClient] = {}
_POOL_LOCK = threading.Lock()


def shared_worker(executable: Path, *, timeout: float = 60.0, cache_capacity: int | None = None) -> WorkerClient:
    key = (str(Path(executable).resolve()), cache_capacity)
    with _POOL_LOCK:
        client = _WORKER_POOL.get(key)
        if client is None:
            client = WorkerClient(executable, timeout=timeout, cache_capacity=cache_capacity)
            _WORKER_POOL[key] = client
        return client
