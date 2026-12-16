"""End-to-end Phase 2 tests: 4-pair FP8 WGMMA block GEMM & Ping-Pong WGMMA printer on h100@v0.

Verifies:
1. `contraction.fp8_block_mma_gemm` under policy `fp8-block-gemm-native/v1` across ALL four
   FP8 format pairs (`f8E4M3FN x f8E4M3FN`, `f8E5M2 x f8E5M2`, `f8E4M3FN x f8E5M2`,
   `f8E5M2 x f8E4M3FN`):
   - admission, transformation, `async-sync-proved` MLIR emission, deterministic replay,
     and clean `mlir-opt` + `ptxas -arch=sm_90a -O3 --fmad=false` assembly (0 warnings);
   - `validate_caller(witness)` returns True on valid finite inputs (including E5M2 max
     finite `0x7b` = 57344 and subnormal `0x01`);
   - `output_budgets(STAGE, witness)` returns a valid `kcert.checked-output-budgets/v1`
     receipt matching `execute(witness, original=True)` via `matches(...)`;
   - `E5M2` +/-Inf (`0x7c`, `0xfc`) and NaN (`0x7d`..`0x7f`, `0xfd`..`0xff`), `E4M3FN` NaN
     (`0x7f`, `0xff`), and non-finite FP32 scales are cleanly refused.
2. `PingPongWgmmaKernel.pp_example_128x128_4stage` printed via `ppk_print_kernel` /
   `ppk_print_body` satisfies all structural invariants and assembles cleanly via `mlir-opt`
   + `ptxas -arch=sm_90a -O3 --fmad=false` with 0 warnings and 0 spills.
"""
from __future__ import annotations

from copy import deepcopy
import json
import os
from pathlib import Path
import random
import re
import shutil
import struct
import subprocess
import tempfile
import unittest

from kcert import Rejected, Session
from kcert.session import DEFAULT_CORE
from runtime.launch.numerical_observation import matches, prepare_stage

ROOT = Path(__file__).resolve().parents[2]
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


def _finite_fp8_code(fmt: str, rng: random.Random) -> int:
    sign = rng.randrange(2)
    if fmt == "f8E4M3FN":
        exp = rng.randint(4, 11)
        mant = rng.randrange(8)
        return (sign << 7) | (exp << 3) | mant
    # f8E5M2: 5-bit exponent (0..30 finite, 31 is Inf/NaN), 2-bit mantissa
    exp = rng.randint(10, 20)
    mant = rng.randrange(4)
    return (sign << 7) | (exp << 2) | mant


def _fp8_witness(
    a_fmt: str,
    b_fmt: str,
    blocks: int = 2,
    active_rows: int = 3,
    seed: int = 0,
    include_e5m2_extremes: bool = False,
) -> dict:
    rng = random.Random(f"{a_fmt}/{b_fmt}/{blocks}/{seed}")
    k = blocks * TERMS
    a = [_finite_fp8_code(a_fmt, rng) for _ in range(ROWS * k)]
    b = [_finite_fp8_code(b_fmt, rng) for _ in range(COLUMNS * k)]
    if include_e5m2_extremes:
        # Exercise E5M2 max finite (0x7b = 57344, 0xfb = -57344) and min subnormal (0x01, 0x81)
        if a_fmt == "f8E5M2":
            a[0] = 0x7B
            a[1] = 0x01
            a[2] = 0xFB
            a[3] = 0x81
        if b_fmt == "f8E5M2":
            b[0] = 0x7B
            b[1] = 0x01
            b[2] = 0xFB
            b[3] = 0x81
    scales = [0.5, 0.25][:blocks]
    data = (
        bytes(a),
        bytes(b),
        struct.pack(f"<{blocks}f", *scales),
        bytes([0xA5]) * (ROWS * COLUMNS * 4),
    )
    return {
        "arguments": [{"allocation": i} for i in range(4)] + [{"integer": active_rows}],
        "allocations": [
            {
                "identity": i,
                "base": 4096 * (i + 1) * 4,
                "virtual_base": 4096 * (i + 1) * 4,
                "size": len(raw),
                "live": True,
                "readable": i != 3,
                "writable": i == 3,
                "bytes": list(raw),
            }
            for i, raw in enumerate(data)
        ],
    }


def _with_bytes(original: dict, allocation: int, offset: int, raw: bytes) -> dict:
    changed = deepcopy(original)
    data = changed["allocations"][allocation]["bytes"]
    data[offset : offset + len(raw)] = list(raw)
    return changed


def _assemble_sm90a_check_warnings(mlir_bytes: bytes, verbose: bool = False) -> tuple[str, str, str]:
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
        verbose_stderr = ""
        if verbose:
            vproc = subprocess.run(
                [str(ptxas), "-arch=sm_90a", "-O3", "--fmad=false", "-v", "-o", str(cubin_path), str(ptx_path)],
                capture_output=True,
                text=True,
                check=True,
                env=env,
            )
            verbose_stderr = vproc.stderr
        return ptx.decode("utf-8", errors="replace"), proc.stderr, verbose_stderr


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
                witness = _fp8_witness(a_fmt, b_fmt, blocks=2, active_rows=3, include_e5m2_extremes=True)
                ref = Session(
                    src,
                    contract,
                    witness=witness,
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

                # Caller validation, checked output budgets, and oracle reference match
                self.assertTrue(lowered.validate_caller(witness))
                receipt = lowered.output_budgets(STAGE, witness)
                self.assertEqual(receipt["schema"], "kcert.checked-output-budgets/v1")
                self.assertEqual(len(receipt["slots"]), 3 * COLUMNS)
                self.assertTrue(all(int(slot["contribution_units"]) >= 0 for slot in receipt["slots"]))

                expected = ref.execute(witness, original=True)["allocations"]
                cells = prepare_stage(lowered, STAGE, witness)
                self.assertEqual(len(cells), 4 * 3 * COLUMNS)
                self.assertTrue(matches(lowered, witness, expected[3], expected[3]["bytes"], cells))
                overflow = list(struct.pack("<f", 2.0**100)) + expected[3]["bytes"][4:]
                self.assertFalse(matches(lowered, witness, expected[3], overflow, cells))

                # Deterministic replay
                replay = Session.replay(src, contract, lowered.recipe(), witness=witness, executable=core)
                self.assertEqual(replay.emit_one(STAGE, argument_metadata="contract-facts"), emitted)

                # Assemble cleanly via mlir-opt + ptxas -arch=sm_90a -O3 --fmad=false
                ptx_text, stderr, _ = _assemble_sm90a_check_warnings(emitted)
                self.assertIn(f"wgmma.mma_async.sync.aligned.m64n8k32.f32.{ptx_a}.{ptx_b}", ptx_text)
                self.assertNotIn("C7515", stderr)
                self.assertEqual(stderr.strip(), "")

    def test_all_four_fp8_pairs_refuse_nonfinite_operands(self) -> None:
        contract = _fp8_block_contract()
        core = _core_exe()
        e5m2_nonfinite = (0x7C, 0xFC, 0x7D, 0x7E, 0x7F, 0xFD, 0xFE, 0xFF)
        e4m3_nonfinite = (0x7F, 0xFF)
        for a_fmt, b_fmt, _, _ in self.PAIRS:
            src = _fp8_block_source(a_fmt, b_fmt, blocks=2)
            witness = _fp8_witness(a_fmt, b_fmt, blocks=2, active_rows=2)
            ref = Session(
                src,
                contract,
                witness=witness,
                target="h100@v0",
                device="cuda-arch:h100@v0",
                executable=core,
                allowed_policies=("exact", POLICY),
            )
            lowered = ref.lower(STAGE, PASS, at=SITE, policy=POLICY)
            for alloc, fmt in ((0, a_fmt), (1, b_fmt)):
                bad_bytes = e5m2_nonfinite if fmt == "f8E5M2" else e4m3_nonfinite
                for code in bad_bytes:
                    with self.subTest(pair=f"{a_fmt}x{b_fmt}", alloc=alloc, code=hex(code)):
                        bad = _with_bytes(witness, alloc, 0, bytes([code]))
                        self.assertFalse(lowered.validate_caller(bad))
                        with self.assertRaises(Rejected):
                            lowered.output_budgets(STAGE, bad)
                        with self.assertRaises(Rejected):
                            prepare_stage(lowered, STAGE, bad)
            # Non-finite FP32 scale also refused
            for scale_val in (float("inf"), float("-inf"), float("nan")):
                with self.subTest(pair=f"{a_fmt}x{b_fmt}", scale=scale_val):
                    bad = _with_bytes(witness, 2, 0, struct.pack("<f", scale_val))
                    self.assertFalse(lowered.validate_caller(bad))
                    with self.assertRaises(Rejected):
                        lowered.output_budgets(STAGE, bad)


class Phase2PingPongWgmmaPrinterTests(unittest.TestCase):
    @unittest.skipUnless(shutil.which("rocq") is not None, "requires rocq compiler")
    def test_pingpong_example_128x128_4stage_assembles_sm90a_cleanly(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            v_path = Path(tmp) / "extract_pp.v"
            v_path.write_text(
                "\n".join(
                    [
                        "From Stdlib Require Import Strings.String.",
                        "From Kcert.Analyses.staged Require Import PingPongWgmmaKernel.",
                        "Set Printing Width 100000.",
                        "Goal True.",
                        "  let s := eval vm_compute in",
                        "    (ppk_print_kernel pp_ex_rs pp_ex_R true (fun _ => None) (fun _ => None)",
                        '      "pp_128x128_4stage"%string pp_ex_sig pp_ex_plan pp_example_128x128_4stage) in',
                        '  idtac "===BEGIN_MLIR==="; idtac s; idtac "===END_MLIR===".',
                        "  exact I.",
                        "Qed.",
                    ]
                )
                + "\n",
                encoding="utf-8",
            )
            proc = subprocess.run(
                [
                    "rocq",
                    "compile",
                    "-Q",
                    str(ROOT / "src/spec"),
                    "Kcert.Spec",
                    "-Q",
                    str(ROOT / "src/analyses"),
                    "Kcert.Analyses",
                    "-Q",
                    str(ROOT / "src/emit"),
                    "Kcert.Emit",
                    "-Q",
                    str(ROOT / "src/numerics"),
                    "Kcert.Numerics",
                    "-Q",
                    str(ROOT / "src/core"),
                    "Kcert.Core",
                    "-Q",
                    str(ROOT / "test"),
                    "Kcert.Test",
                    str(v_path),
                ],
                capture_output=True,
                text=True,
                check=True,
            )
        match = re.search(r'===BEGIN_MLIR===\n"(.*)"%string\n===END_MLIR===', proc.stdout, re.S)
        self.assertIsNotNone(match, "failed to extract printed MLIR from rocq output")
        mlir = match.group(1).replace('""', '"')

        # Structural invariants matching pingpong_trace
        self.assertNotIn("%mbar_8_pp_ctg", mlir)
        self.assertNotIn("%mbar_9_pp_ctg", mlir)
        self.assertIn("nvvm.mbarrier.try_wait.parity %mbar_8,", mlir)
        self.assertIn("nvvm.mbarrier.try_wait.parity %mbar_9,", mlir)
        self.assertIn("nvvm.mbarrier.arrive %mbar_8 :", mlir)
        self.assertIn("nvvm.mbarrier.arrive %mbar_9 :", mlir)
        self.assertIn("%pp_c_init = arith.select %pp_is_cons0, %c0, %chunks : index", mlir)
        self.assertIn("%pp_ctg_next = arith.addi %pp_cg_out, %chunks : index", mlir)
        self.assertIn("%pp_rpar_next = arith.xori %pp_rpar, %pp_rpar_one : i32", mlir)
        self.assertIn("%pp_acc0_10 = llvm.mlir.zero", mlir)
        self.assertIn("%pp_acc0_11 = llvm.mlir.zero", mlir)
        self.assertIn("%pp_ptiv = %ptlo to %ptup step %ptst", mlir)
        self.assertIn("%pp_ctiv = %ctlo to %ctup step %ctst", mlir)

        # Full mlir-opt + ptxas -arch=sm_90a -O3 --fmad=false verification (0 warnings, 0 spills)
        ptx_text, stderr, verbose_stderr = _assemble_sm90a_check_warnings(mlir.encode("utf-8"), verbose=True)
        self.assertIn("wgmma.mma_async", ptx_text)
        self.assertIn("setmaxnreg.inc", ptx_text)
        self.assertIn("setmaxnreg.dec", ptx_text)
        self.assertIn("cp.async.bulk.tensor", ptx_text)
        self.assertNotIn("C7515", stderr)
        self.assertEqual(stderr.strip(), "")
        self.assertIn("0 bytes spill stores, 0 bytes spill loads", verbose_stderr)


if __name__ == "__main__":
    unittest.main()
