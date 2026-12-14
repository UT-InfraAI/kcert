#!/usr/bin/env python3
"""Live H100/GH200 check of the blockwise-scaled E4M3 GEMM (#1549) against the source oracle.

Run on a Hopper host with ``KCERT_PROFILE=h100@v0``. Without a matching device the launch
tests skip; the sm_90a build check still runs when the pinned toolchain is present.
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
for path in (ROOT, ROOT / "test/differential"):
    if str(path) not in sys.path:
        sys.path.insert(0, str(path))

from fp8_block_gemm import COLUMNS, FAMILIES, PASS, POLICY, ROWS, SITE, STAGE, contract, family_caller, source
from kcert import Session
from kcert.launch import CompiledPipeline
from runtime import profiles, toolchain
from runtime.launch.numerical_observation import matches, prepare_stage
import test_gpu_conformance as gpu

CORE = Path(os.environ.get("KCERT_SOURCE_CORE", ROOT / "outputs/public-native/source_core"))
TARGET = "h100@v0"


def open_session(witness, blocks, pins=None):
    extra = {} if pins is None else {"pins": pins}
    return Session(source(blocks), contract(), witness=witness, target=TARGET, device=f"cuda-arch:{TARGET}",
                   executable=CORE, allowed_policies=("exact", POLICY), **extra)


def _pinned_toolchain() -> tuple[Path | None, str]:
    pins = gpu._resolve_toolchain_pins()
    if not pins.is_file():
        return None, f"Toolchain pins file not found: {pins}"
    try:
        resolved = profiles.resolve_pins(json.loads(pins.read_text(encoding="utf-8")), TARGET)
    except Exception as exc:
        return None, f"Cannot resolve pins for {TARGET}: {exc}"
    for tool in ("mlir_opt", "ptxas"):
        try:
            toolchain.tool_path(tool, resolved)
        except toolchain.ToolchainError as exc:
            return None, f"Missing {tool}: {exc}"
    return pins, ""


class Fp8BlockGemmBuildTests(unittest.TestCase):
    def test_builds_sm90a_cubin(self):
        pins, reason = _pinned_toolchain()
        if pins is None or not CORE.is_file():
            self.skipTest(reason or f"source core unavailable: {CORE}")
        witness = family_caller("uniform", 4, active_rows=ROWS)
        lowered = open_session(witness, 4, pins).lower(STAGE, PASS, at=SITE, policy=POLICY)
        with tempfile.TemporaryDirectory() as tmp:
            receipt = lowered.build(Path(tmp) / "build")
            pipeline = CompiledPipeline.from_build(receipt.manifest_path, pins_path=pins, compile_cubins=True)
            try:
                cubins = list(Path(tmp).rglob("*.cubin"))
                self.assertTrue(cubins, "no cubin produced")
                self.assertTrue(all(path.stat().st_size > 0 for path in cubins))
            finally:
                pipeline.close()


class Fp8BlockGemmGpuTests(gpu.GpuConformanceTests):
    """Every output word of every family must match the checked receipt."""

    def test_fp8_block_gemm_matches_oracle(self):
        for blocks in (1, 2, 4):
            for family in FAMILIES:
                for active_rows in ((ROWS, 37) if blocks == 4 else (ROWS,)):
                    with self.subTest(blocks=blocks, family=family, active_rows=active_rows):
                        witness = family_caller(family, blocks, active_rows=active_rows)
                        reference = open_session(witness, blocks, self._pins_path)
                        lowered = reference.lower(STAGE, PASS, at=SITE, policy=POLICY)
                        cells = prepare_stage(lowered, STAGE, witness)
                        self.assertEqual(len(cells), 4 * active_rows * COLUMNS)
                        expected = reference.execute(witness, original=True)["allocations"]
                        observed = self._run_session_on_gpu(lowered, witness)
                        for original, actual in zip(expected, observed, strict=True):
                            self.assertTrue(matches(lowered, witness, original, actual["bytes"], cells))


# The inherited A100 tests are not part of this file.
for _name in [name for name in vars(gpu.GpuConformanceTests) if name.startswith("test_")]:
    setattr(Fp8BlockGemmGpuTests, _name, None)


if __name__ == "__main__":
    unittest.main()
