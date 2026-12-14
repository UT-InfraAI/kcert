"""Unit and worker tests for Coq_conv integer overflow and negative-natural checks (C2)."""
from __future__ import annotations

import copy
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from kcert.contract import normalize_program_contract
from kcert.program import parse_program_mlir
from kcert.session import _wire_program_payload

NATIVE_CORE = ROOT / "outputs/public-native/source_core"
BYTECODE_CORE = ROOT / "outputs/public/source_core"
CORE = Path(os.environ.get("KCERT_SOURCE_CORE", NATIVE_CORE if NATIVE_CORE.exists() else BYTECODE_CORE))

SIMPLE_MLIR = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<4xi32>, %out: memref<4xi32>) {
    %c4 = arith.constant 4 : index
    func.call @inc(%x, %out, %c4) {kcert.stage = "inc"} : (memref<4xi32>, memref<4xi32>, index) -> ()
    return
  }

  func.func @inc(%a: memref<4xi32>, %b: memref<4xi32>, %n: index) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %k1 = arith.constant 1 : i32
    scf.for %i = %c0 to %n step %c1 {
      %v = memref.load %a[%i] : memref<4xi32>
      %r = arith.addi %v, %k1 : i32
      memref.store %r, %b[%i] : memref<4xi32>
    } {kcert.id = "outer"}
    return
  }
}
"""

SIMPLE_CONTRACT = {
    "schema": "kcert.program-contract/v1",
    "buffers": [
        {"argument": 0, "role": "input", "alignment": 16},
        {"argument": 1, "role": "output", "alignment": 16},
    ],
    "scalars": [],
    "separations": [[0, 1]],
}

SCALAR_MLIR = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<4xi32>, %out: memref<4xi32>, %s: index) {
    %c4 = arith.constant 4 : index
    func.call @copy(%x, %out, %c4) {kcert.stage = "copy"} : (memref<4xi32>, memref<4xi32>, index) -> ()
    return
  }

  func.func @copy(%a: memref<4xi32>, %b: memref<4xi32>, %n: index) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    scf.for %i = %c0 to %n step %c1 {
      %v = memref.load %a[%i] : memref<4xi32>
      memref.store %v, %b[%i] : memref<4xi32>
    } {kcert.id = "outer"}
    return
  }
}
"""


def _worker_call(req: dict, core: Path = CORE) -> dict:
    proc = subprocess.run(
        [str(core), "--worker"],
        input=json.dumps(req) + "\n",
        text=True,
        capture_output=True,
        check=True,
        timeout=60,
    )
    lines = [line for line in proc.stdout.splitlines() if line.strip()]
    assert len(lines) == 1, f"unexpected worker output: stdout={proc.stdout!r}, stderr={proc.stderr!r}"
    return json.loads(lines[0])


def _set_first_site(node, value: int) -> bool:
    if isinstance(node, dict):
        if "site" in node and isinstance(node["site"], int):
            node["site"] = value
            return True
        for v in node.values():
            if _set_first_site(v, value):
                return True
    elif isinstance(node, list):
        for item in node:
            if _set_first_site(item, value):
                return True
    return False


class CoqConvWorkerTests(unittest.TestCase):
    def _build_payload(self, mlir: str, contract: dict) -> dict:
        program_ir, _ = parse_program_mlir(mlir)
        norm_contract = normalize_program_contract(contract, program_ir["public_params"])
        return _wire_program_payload(program_ir, norm_contract)

    def test_negative_site_rejected_by_worker(self):
        """Negative primitive site (-1) must fail with 'negative natural', not wrap to 2^64 - 1."""
        payload = self._build_payload(SIMPLE_MLIR, SIMPLE_CONTRACT)
        base_req = {
            "operation": "admit-program",
            "profile": "h100@v0",
            "device": "pipeline-model",
            "allowed_policies": ["exact"],
            "program": payload,
        }
        ok_resp = _worker_call(base_req)
        self.assertTrue(ok_resp.get("ok"), f"baseline request unexpectedly failed: {ok_resp}")

        bad_req = copy.deepcopy(base_req)
        self.assertTrue(_set_first_site(bad_req["program"]["symbols"], -1))
        bad_resp = _worker_call(bad_req)
        self.assertFalse(bad_resp.get("ok"), f"negative site was unexpectedly accepted: {bad_resp}")
        self.assertNotEqual(bad_resp.get("reason"), "internal-error")
        self.assertIn("malformed", json.dumps(bad_resp))

    def test_negative_site_rejected_by_public_source(self):
        """Direct source_core stdin path (public_source.ml) must also reject negative site cleanly."""
        payload = self._build_payload(SIMPLE_MLIR, SIMPLE_CONTRACT)
        sym = copy.deepcopy(next(iter(payload["symbols"].values())))
        self.assertTrue(_set_first_site(sym, -1))
        req = {
            "operation": "intake",
            "profile": "h100@v0",
            "normalized_source": sym,
            "contract": {
                "buffers": [
                    {"argument": 0, "alignment": 16, "readable": True, "writable": False, "initialized": []},
                    {"argument": 1, "alignment": 16, "readable": False, "writable": True, "initialized": []},
                ],
                "scalars": [],
                "separations": [[0, 1]],
            },
        }
        proc = subprocess.run(
            [str(CORE)],
            input=json.dumps(req),
            text=True,
            capture_output=True,
            check=True,
            timeout=60,
        )
        resp = json.loads(proc.stdout)
        self.assertFalse(resp.get("ok"), f"negative site was unexpectedly accepted by public_source: {resp}")
        self.assertNotEqual(resp.get("reason"), "internal-error")

    def test_int64_min_and_max_contract_bounds_handled_cleanly(self):
        """Int64.min_int (-2^63) and Int64.max_int (2^63 - 1) in scalar bounds must not hang or crash."""
        contract = {
            "schema": "kcert.program-contract/v1",
            "buffers": [
                {"argument": 0, "role": "input", "alignment": 16},
                {"argument": 1, "role": "output", "alignment": 16},
            ],
            "scalars": [
                {"argument": 2, "lower": -(1 << 63), "upper": (1 << 63) - 1},
            ],
            "separations": [[0, 1]],
        }
        req = {
            "operation": "admit-program",
            "profile": "h100@v0",
            "device": "pipeline-model",
            "allowed_policies": ["exact"],
            "program": self._build_payload(SCALAR_MLIR, contract),
        }
        resp = _worker_call(req)
        self.assertNotEqual(resp.get("reason"), "internal-error", f"Int64 boundary caused internal error: {resp}")
        self.assertTrue(resp.get("ok"), f"Int64.min_int/max_int scalar bounds failed: {resp}")

    def test_ocaml_coq_conv_boundaries_and_overflow(self):
        """Directly verify Coq_conv.coq_n, positive, z_of_int64, int64_of_positive, and int64_of_z."""
        ocamlc = shutil.which("ocamlc")
        private_dir = ROOT / "outputs/private"
        if not ocamlc or not (private_dir / "coq_conv.cmo").exists():
            self.skipTest("ocamlc or outputs/private/coq_conv.cmo not available")

        harness = r"""
module K = Kcert_core

let expect_invalid_arg expected f =
  match f () with
  | _ -> failwith ("expected Invalid_argument " ^ expected)
  | exception Invalid_argument msg ->
    if msg <> expected then
      failwith ("wrong Invalid_argument: got " ^ msg ^ ", expected " ^ expected)

let rec pow2_pos n =
  if n = 0 then K.XH else K.XO (pow2_pos (n - 1))

let rec succ_pos = function
  | K.XH -> K.XO K.XH
  | K.XO p -> K.XI p
  | K.XI p -> K.XO (succ_pos p)

let () =
  (* coq_n negative rejection and non-negative acceptance *)
  expect_invalid_arg "negative natural" (fun () -> ignore (Coq_conv.coq_n (-1)));
  expect_invalid_arg "negative natural" (fun () -> ignore (Coq_conv.coq_n min_int));
  assert (Coq_conv.coq_n 0 = K.N0);
  assert (Coq_conv.coq_n 1 = K.Npos K.XH);
  assert (Coq_conv.coq_n 6 = K.Npos (K.XO (K.XI K.XH)));

  (* positive non-positive rejection *)
  expect_invalid_arg "non-positive integer" (fun () -> ignore (Coq_conv.positive 0L));
  expect_invalid_arg "non-positive integer" (fun () -> ignore (Coq_conv.positive (-1L)));
  expect_invalid_arg "non-positive integer" (fun () -> ignore (Coq_conv.positive Int64.min_int));
  assert (Coq_conv.int64_of_positive (Coq_conv.positive Int64.max_int) = Int64.max_int);

  (* z_of_int64 <-> int64_of_z exact round-trip including Int64.min_int and Int64.max_int *)
  let samples = [
    0L; 1L; -1L; 2L; -2L; 42L; -42L;
    Int64.div Int64.max_int 2L;
    Int64.div Int64.min_int 2L;
    Int64.pred Int64.max_int;
    Int64.max_int;
    Int64.succ Int64.min_int;
    Int64.min_int;
  ] in
  List.iter (fun x ->
    let z = Coq_conv.z_of_int64 x in
    let y = Coq_conv.int64_of_z z in
    assert (x = y)
  ) samples;

  (* Explicit representation of Int64.min_int = -2^63 *)
  let p_2_63 = pow2_pos 63 in
  assert (Coq_conv.z_of_int64 Int64.min_int = K.Zneg p_2_63);
  assert (Coq_conv.int64_of_z (K.Zneg p_2_63) = Int64.min_int);

  (* Signed 64-bit overflow must raise Invalid_argument "integer overflow", never wrap *)
  let p_2_63_plus_1 = succ_pos p_2_63 in
  let p_2_63_plus_2 = succ_pos p_2_63_plus_1 in
  let p_2_64 = pow2_pos 64 in
  expect_invalid_arg "integer overflow" (fun () -> ignore (Coq_conv.int64_of_positive p_2_63));
  expect_invalid_arg "integer overflow" (fun () -> ignore (Coq_conv.int64_of_positive p_2_63_plus_1));
  expect_invalid_arg "integer overflow" (fun () -> ignore (Coq_conv.int64_of_positive p_2_64));
  expect_invalid_arg "integer overflow" (fun () -> ignore (Coq_conv.int64_of_z (K.Zpos p_2_63)));
  expect_invalid_arg "integer overflow" (fun () -> ignore (Coq_conv.int64_of_z (K.Zpos p_2_63_plus_1)));
  expect_invalid_arg "integer overflow" (fun () -> ignore (Coq_conv.int64_of_z (K.Zpos p_2_64)));
  expect_invalid_arg "integer overflow" (fun () -> ignore (Coq_conv.int64_of_z (K.Zneg p_2_63_plus_1)));
  expect_invalid_arg "integer overflow" (fun () -> ignore (Coq_conv.int64_of_z (K.Zneg p_2_63_plus_2)));
  expect_invalid_arg "integer overflow" (fun () -> ignore (Coq_conv.int64_of_z (K.Zneg p_2_64)));
  print_endline "OK"
"""
        with tempfile.TemporaryDirectory() as tmp:
            ml = Path(tmp) / "test_coq_conv.ml"
            exe = Path(tmp) / "test_coq_conv"
            ml.write_text(harness)
            subprocess.run(
                [
                    ocamlc,
                    "-I", str(private_dir),
                    str(private_dir / "kcert_core.cmo"),
                    str(private_dir / "coq_conv.cmo"),
                    str(ml),
                    "-o", str(exe),
                ],
                check=True,
                capture_output=True,
                text=True,
            )
            res = subprocess.run([str(exe)], check=True, capture_output=True, text=True)
            self.assertEqual(res.stdout.strip(), "OK")


if __name__ == "__main__":
    unittest.main()
