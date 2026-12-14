#!/usr/bin/env python3
"""Parse and round-trip actual extracted nested-loop rewrite fixtures."""
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from runtime.toolchain import PINS, tool_path
pins = json.loads(PINS.read_text())
tool = tool_path("mlir_opt", pins)
if not tool.is_file():
    raise SystemExit("Pinned mlir-opt is missing; prototypes were not parsed")
directory = ROOT / "outputs/nested-mapping/formal-regression"
for kind in ("integer", "floating"):
    source = directory / f"{kind}-unaccepted.mlir"
    text = source.read_text()
    counts = Counter(re.findall(r'"([a-z]+\.[a-z_]+)"\(', text))
    for operation in ("gpu.block_id", "gpu.thread_id", "gpu.block_dim", "gpu.grid_dim"):
        assert counts[operation] == 1, (source, operation, counts)
    assert counts["scf.for"] == 2, (source, counts)
    assert counts["memref.load"] == 2 and counts["memref.store"] == 1, (source, counts)
    assert "known_grid_size = array<i32: 2, 1, 1>" in text
    assert "known_block_size = array<i32: 2, 1, 1>" in text
    with tempfile.TemporaryDirectory(prefix="kdsl-rectangular-parse-") as temporary:
        first, second = Path(temporary) / "first.mlir", Path(temporary) / "second.mlir"
        subprocess.run([str(tool), "--verify-each", "--mlir-print-op-generic", str(source), "-o", str(first)], check=True)
        subprocess.run([str(tool), "--verify-each", "--mlir-print-op-generic", str(first), "-o", str(second)], check=True)
        assert first.read_bytes() == second.read_bytes(), source
        assert Counter(re.findall(r'"([a-z]+\.[a-z_]+)"\(', first.read_text())) == counts
print("Two extracted nested-loop fixtures passed MLIR verification and exact round-trip checks")
