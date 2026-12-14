"""Bounded native transfers for data-only caller buffer representations."""
from __future__ import annotations

from contextlib import contextmanager
import copy
from pathlib import Path
import tempfile
from typing import Any, Iterator

CHUNK_BYTES = 1 << 20


def buffer_bytes(buffer: dict[str, Any], size: int, start: int, count: int) -> bytes:
    """Read a bounded interval after the extracted caller checker accepts it."""
    if not 0 <= start <= size or not 0 <= count <= size - start:
        raise ValueError("buffer interval outside allocation")
    kind = buffer["kind"]
    if kind == "holes":
        return bytes(count)
    if kind == "pattern":
        pattern = bytes(buffer["bytes"])
        if not pattern:
            raise ValueError("empty byte pattern")
        offset = start % len(pattern)
        return (pattern * ((offset + count + len(pattern) - 1) // len(pattern)))[offset:offset + count]
    if kind == "file":
        with Path(buffer["path"]).open("rb") as stream:
            stream.seek(buffer.get("offset", 0) + start)
            contents = stream.read(count)
        if len(contents) != count:
            raise ValueError("short binary buffer")
        return contents
    if kind == "segments":
        result = bytearray()
        offset = 0
        for segment in buffer["segments"]:
            lower, upper = max(start, offset), min(start + count, offset + segment["size"])
            if lower < upper:
                result.extend(buffer_bytes(segment["buffer"], segment["size"], lower - offset, upper - lower))
            offset += segment["size"]
        if offset != size or len(result) != count:
            raise ValueError("invalid segment coverage")
        return bytes(result)
    raise ValueError("unknown buffer representation")


def allocation_chunks(entry: dict[str, Any]) -> Iterator[tuple[int, bytes]]:
    for start in range(0, entry["size"], CHUNK_BYTES):
        count = min(CHUNK_BYTES, entry["size"] - start)
        if "bytes" in entry:
            contents = bytes(0 if byte is None else byte for byte in entry["bytes"][start:start + count])
        else:
            contents = buffer_bytes(entry["buffer"], entry["size"], start, count)
        yield start, contents


@contextmanager
def snapshot_caller(caller: dict[str, Any]) -> Iterator[dict[str, Any]]:
    """Use the same private binary snapshot for model and device reads."""
    result = copy.deepcopy(caller)
    with tempfile.TemporaryDirectory(prefix="kdsl-caller-") as directory:
        serial = 0

        def freeze(buffer: dict[str, Any], size: int) -> None:
            nonlocal serial
            if buffer["kind"] == "segments":
                for segment in buffer["segments"]:
                    freeze(segment["buffer"], segment["size"])
            elif buffer["kind"] == "file":
                destination = Path(directory) / f"buffer-{serial}.bin"
                serial += 1
                with Path(buffer["path"]).open("rb") as source, destination.open("wb") as output:
                    source.seek(buffer.get("offset", 0))
                    remaining = size
                    while remaining:
                        data = source.read(min(CHUNK_BYTES, remaining))
                        if not data:
                            raise ValueError("short binary buffer")
                        output.write(data)
                        remaining -= len(data)
                buffer["path"], buffer["offset"] = str(destination), 0

        for entry in result["allocations"]:
            if "buffer" in entry:
                freeze(entry["buffer"], entry["size"])
        yield result
