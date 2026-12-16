"""End-to-end Phase 2 tests: 4-pair FP8 WGMMA block GEMM & deterministic replay on h100@v0.

Verifies that `contraction.fp8_block_mma_gemm` under policy `fp8-block-gemm-native/v1`
admits, transforms, emits proved native Hopper WGMMA MLIR (`async-sync-proved`),
replays deterministically, and assembles cleanly via `mlir-opt` +
`ptxas -arch=sm_90a -O3 --fmad=false` (0 C7515 warnings) for all four FP8 format pairs:
  - f8E4M3FN x f8E4M3FN  -> A [<e4m3>, ...], B [<e4m3>, ...]
  - f8E5M2   x f8E5M2    -> A [<e5m2>, ...], B [<e5m2>, ...]
  - f8E4M3FN x f8E5M2    -> A [<e4m3>, ...], B [<e5m2>, ...]
  - f8E5M2   x f8E4M3FN  -> A [<e5m2>, ...], B [<e4m3>, ...]
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from kcert import Session
from kcert.session import DEFAULT_CORE

POLICY = "fp8-block-gemm-native/v1"
PASS = "contraction.fp8_block_mma_gemm"
STAGE = "fp8_block_gemm"
SITE = [7]
ROWS = 64
COLUMNS = 8
TERMS = 32


def _core_exe() -> Path:
    env = os.environ.get("KCERT_SOURCE_CORE")
    return Path(env) if env else DEFAULT_CORE


def _fp8_block_source(a_fmt: str, b_fmt: str, blocks: int = 2) -> bytes:
    k = blocks * TERMS
    a_ty = f"memref<{ROWS * k}x{a_fmt}>"
    b_ty = f"memref<{COLUMNS * k}x{b_fmt}>"
    s_ty = f"memref<{blocks}xf32>"
    o_ty = f"memref<{ROWS * COLUMNS}xf32>"
    body = [
        "%k0 = arith.muli %blk, %c32 : index",
        "%ka0 = arith.addi %a_base, %k0 : index",
        "%kb0 = arith.addi %b_base, %k0 : index",
        f"%sv = memref.load %s[%blk] : {s_ty}",
    ]
    for j in range(TERMS):
        if j:
            body += [
                f"%ka{j} = arith.addi %ka{j - 1}, %one : index",
                f"%kb{j} = arith.addi %kb{j - 1}, %one : index",
            ]
        carry = "%initial" if j == 0 else f"%p{j - 1}"
        body += [
            f"%av{j} = memref.load %a[%ka{j}] : {a_ty}",
            f"%bv{j} = memref.load %b[%kb{j}] : {b_ty}",
            f"%x{j} = arith.extf %av{j} : {a_fmt} to f32",
            f"%y{j} = arith.extf %bv{j} : {b_fmt} to f32",
            f"%pr{j} = arith.mulf %x{j}, %y{j} : f32",
            f"%p{j} = arith.addf {carry}, %pr{j} : f32",
        ]
    body += [
        f"%scaled = arith.mulf %p{TERMS - 1}, %sv : f32",
        "%next = arith.addf %acc, %scaled : f32",
        "scf.yield %next : f32",
    ]
    inner = "\n".join(" " * 12 + line for line in body)
    return f"""
module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @{STAGE}(%a: {a_ty}, %b: {b_ty}, %s: {s_ty}, %out: {o_ty}, %rows: index) kernel
      attributes {{known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>}} {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %eight = arith.constant {COLUMNS} : index
      %kdim = arith.constant {k} : index
      %c32 = arith.constant 32 : index
      %nb = arith.constant {blocks} : index
      %initial = arith.constant 0.0 : f32
      scf.for %row = %zero to %rows step %one {{
        %a_base = arith.muli %row, %kdim : index
        %out_base = arith.muli %row, %eight : index
        scf.for %col = %zero to %eight step %one {{
          %b_base = arith.muli %col, %kdim : index
          %sum = scf.for %blk = %zero to %nb step %one iter_args(%acc = %initial) -> (f32) {{
{inner}
          }}
          %offset = arith.addi %out_base, %col : index
          memref.store %sum, %out[%offset] : {o_ty}
        }}
      }}
      gpu.return
    }}
  }}
}}
""".encode()


def _fp8_block_contract() -> dict:
    return {
        "schema": "kcert.program-contract/v1",
        "buffers": [
            {"argument": i, "role": role, "alignment": 16}
            for i, role in enumerate(("input", "input", "input", "output"))
        ],
        "scalars": [{"argument": 4, "lower": 0, "upper": ROWS}],
        "separations": [[0, 3], [1, 3], [2, 3]],
    }


def _assemble_sm90a_check_warnings(mlir_bytes: bytes) -> tuple[str, str]:
    """Lower emitted Hopper MLIR via mlir-opt + ptxas -arch=sm_90a -O3 --fmad=false."""
    from runtime import profiles, toolchain
    from runtime.backend import mlir_nvvm
    from runtime.toolchain import PINS

    pins = json.loads(PINS.read_text(encoding="utf-8"))
    resolved = profiles.resolve_pins(pins, pins.get("profile", "a100@v0"))
    tools, _, _ = toolchain.backend_toolchain(
        resolved,
        lambda name: profiles.expected_tool_sha256(resolved, name),
        lambda tool: subprocess.run([str(tool), "--version"], check=True, capture_output=True, text=True).stdout,
        tools=("mlir_opt", "ptxas"),
    )
    mlir_opt, ptxas = tools["mlir_opt"], tools["ptxas"]
    pipeline = mlir_nvvm.lowering_pipeline("baseline", "h100@v0")
    env = dict(os.environ)
    env["PATH"] = str(ptxas.parent) + os.pathsep + env.get("PATH", "")

    with tempfile.TemporaryDirectory() as tmp:
        dest = Path(tmp)
        in_path = dest / "stage.mlir"
        nvvm_path = dest / "stage.nvvm.mlir"
        asm_path = dest / "stage.asm.mlir"
        ptx_path = dest / "stage.ptx"
        cubin_path = dest / "stage.cubin"
        in_path.write_bytes(mlir_bytes)

        subprocess.run(
            [str(mlir_opt), str(in_path), f"--pass-pipeline={pipeline}", "-o", str(nvvm_path)],
            check=True,
            capture_output=True,
            env=env,
        )
        subprocess.run(
            [
                str(mlir_opt),
                str(nvvm_path),
                f"--gpu-module-to-binary=format=assembly toolkit={ptxas.parent.parent}",
                "-o",
                str(asm_path),
            ],
            check=True,
            capture_output=True,
            env=env,
        )
        ptx = mlir_nvvm.extract_ptx(asm_path.read_text(encoding="utf-8"))
        ptx_path.write_bytes(ptx)
        proc = subprocess.run(
            [str(ptxas), "-arch=sm_90a", "-O3", "--fmad=false", "-o", str(cubin_path), str(ptx_path)],
            capture_output=True,
            text=True,
            check=True,
            env=env,
        )
        return ptx.decode("utf-8", errors="replace"), proc.stderr


@unittest.skipUnless(
    os.environ.get("KCERT_SOURCE_CORE") or DEFAULT_CORE.is_file(),
    "requires extracted public compiler",
)
class Phase2Fp8FourPairTests(unittest.TestCase):
    PAIRS = (
        ("f8E4M3FN", "f8E4M3FN", "e4m3", "e4m3"),
        ("f8E5M2", "f8E5M2", "e5m2", "e5m2"),
        ("f8E4M3FN", "f8E5M2", "e4m3", "e5m2"),
        ("f8E5M2", "f8E4M3FN", "e5m2", "e4m3"),
    )

    def test_all_four_fp8_pairs_admit_emit_replay_and_assemble_sm90a(self) -> None:
        contract = _fp8_block_contract()
        core = _core_exe()
        for a_fmt, b_fmt, ptx_a, ptx_b in self.PAIRS:
            with self.subTest(pair=f"{a_fmt}x{b_fmt}"):
                src = _fp8_block_source(a_fmt, b_fmt, blocks=2)
                ref = Session(
                    src,
                    contract,
                    target="h100@v0",
                    device="cuda-arch:h100@v0",
                    executable=core,
                    allowed_policies=("exact", POLICY),
                )
                lowered = ref.lower(STAGE, PASS, at=SITE, policy=POLICY)
                self.assertEqual(lowered.stages()[0].launch.block, (128, 1, 1))
                emitted = lowered.emit_one(STAGE, argument_metadata="contract-facts")
                self.assertIn(b"nvvm.wgmma.mma_async", emitted)
                self.assertIn(f"A [<{ptx_a}>".encode(), emitted)
                self.assertIn(f"B [<{ptx_b}>".encode(), emitted)

                assurance = lowered.emission_assurance(STAGE)
                self.assertEqual(assurance["label"], "async-sync-proved")
                self.assertIn("fp8_emit_proved", assurance["theorem"])

                replay = Session.replay(src, contract, lowered.recipe(), executable=core)
                self.assertEqual(replay.emit_one(STAGE, argument_metadata="contract-facts"), emitted)

                ptx_text, stderr = _assemble_sm90a_check_warnings(emitted)
                self.assertIn(f"wgmma.mma_async.sync.aligned.m64n8k32.f32.{ptx_a}.{ptx_b}", ptx_text)
                self.assertNotIn("C7515", stderr)
                self.assertEqual(stderr.strip(), "")


if __name__ == "__main__":
    unittest.main()
