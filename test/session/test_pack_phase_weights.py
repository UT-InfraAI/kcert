"""`Session.expand(conv, via="pack_phase_weights")`: the exact block-tap weight permutation.

Contract: study/compiler_requests/tf32-phase-opt/CONTRACT_blocktap.md ("Lane A"). Checker and proofs:
core/ProgramExpandPhasePack.v (`program_expand_phase_pack_check`, `phase_pack_bijection`,
`phase_pack_view_inverse`, `phase_pack_premise_transfer`, `phase_pack_stage_words`).

- `test_permutation_matches_tb_pack`: the gather index of `pack_weights` inverts `tb_pack` (Python model of
  the spec definitions) on the L2_3 and L2_34 shapes.
- `test_expand_l2_3` / `test_expand_l2_34`: the expansion of the KernelBench L2_3 and L2_34 phase convolutions
  is accepted (policy `exact`, relation `bitwise-outside/v1`), with a fresh internal buffer of `IC*OC*TAPS`
  words between the two stages; `packed_conv` is the source with exactly the contract's IR changes.
- `test_perturbed_candidates_rejected`: a pack stage with a wrong lane decomposition and a packed convolution with
  a wrong address operand are refused by the Coq checker.
- `test_tiny_execution_bitwise`: on a small eligible shape the expanded pipeline is bitwise equal to the original
  (serial interpreter, one output row).
- `test_premise_forwarding`: the packed convolution's weight argument carries exactly the clauses of `w`; the
  other internal buffers (the conv output read by `bias`) carry none, and an internal buffer written by a plain
  copy stage (not the canonical pack) gets nothing.
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import random
import struct
import sys
import unittest

from kcert import Rejected, Session

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
NATIVE_CORE = Path(os.environ.get("KCERT_SOURCE_CORE", ROOT / "outputs/public-native/source_core"))
PIPELINES = Path(os.environ.get("KCERT_TF32_PHASE_PIPELINES", str(ROOT / "outputs/tf32-phase-opt/pipelines")))
POLICIES = ("exact",)
PREMISES = [
    {"argument": 1, "kind": "finite-magnitude", "format": "f32", "magnitude_below_power": 55},
    {"argument": 1, "kind": "no-subnormal", "format": "f32"},
]


def tb_pack(ic, oc, u, IC, OC):
    """spec/machine/Tf32PhaseBlockTapContraction.v, `tb_pack`."""
    kc, nt = IC // 8, OC // 8
    return ((((u * kc + ic // 8) * nt + oc // 8) * 32 + 4 * (oc % 8) + ic % 4) * 2 + (ic % 8) // 4)


def pk_unpack(j, IC, OC, T):
    """core/ProgramExpandPhasePack.v, `pk_unpack` (the gather index of `pack_weights`)."""
    kc, nt = IC // 8, OC // 8
    e, q = j % 2, j // 2
    lane, r = q % 32, q // 32
    n, r2 = r % nt, r // nt
    k, u = r2 % kc, r2 // kc
    return ((k * 8 + lane % 4 + e * 4) * OC + (n * 8 + lane // 4)) * T + u


def _load(name, values=None):
    d = PIPELINES / name
    con = json.loads((d / "pipeline_contract.json").read_text())
    if values is not None:
        con["values"] = values
    return (d / "pipeline.mlir").read_text(), con


def _session(mlir, con):
    return Session(mlir, con, target="a100@v0", allowed_policies=POLICIES, executable=NATIVE_CORE,
                   request_timeout=900.0)


def _wstage(s, sid):
    return next(w for w in s._worker_stages if w["id"] == sid)


def _term_body(norm):
    loop = next(o for o in norm["body"]["operations"] if o["name"] == "scf.for")
    for _ in range(2):
        loop = next(o for o in loop["regions"][0]["operations"] if o["name"] == "scf.for")
    return loop["regions"][0]["operations"]


def _f32(vals):
    return [b for v in vals for b in struct.pack("<f", float(v))]


def _unf32(raw):
    b = bytes(raw)
    return [struct.unpack("<f", b[i:i + 4])[0] for i in range(0, len(b), 4)]


def _caller(buffers, scalars):
    step = 1 << 36
    allocs, args = [], []
    for idx, (data, extent) in enumerate(buffers):
        base = (idx + 1) * step
        sz = max(32, len(data))
        allocs.append({"identity": idx, "base": base, "virtual_base": base, "size": sz, "live": True,
                       "readable": True, "writable": True, "bytes": list(data) + [0] * (sz - len(data))})
        args.append({"allocation": idx, "offset": 0, "extent": extent, "stride": 1})
    for v in scalars:
        args.append({"integer": int(v)})
    return {"arguments": args, "allocations": allocs}


class PermutationTest(unittest.TestCase):
    def test_permutation_matches_tb_pack(self):
        for IC, OC, T in ((32, 64, 27), (32, 64, 64), (8, 128, 27)):
            n = IC * OC * T
            seen = set()
            for j in range(n):
                i = pk_unpack(j, IC, OC, T)
                self.assertLess(i, n)
                u, r = i % T, i // T
                self.assertEqual(tb_pack(r // OC, r % OC, u, IC, OC), j)
                seen.add(i)
            self.assertEqual(len(seen), n)


@unittest.skipUnless(NATIVE_CORE.exists() and PIPELINES.exists(), "native public core or phase pipelines missing")
class PackPhaseWeightsTest(unittest.TestCase):
    def _expand(self, name, taps):
        mlir, con = _load(name)
        s0 = _session(mlir, con)
        s1 = s0.expand("conv", via="pack_phase_weights")
        ids = [st.id for st in s1.stages()]
        self.assertEqual(ids[:2], ["conv_pack_weights", "conv_packed"])
        pack = next(st for st in s1._program["stages"] if st["id"] == "conv_pack_weights")
        conv = next(st for st in s1._program["stages"] if st["id"] == "conv_packed")
        wp = pack["args"][1]["buf"]
        buf = s1._program["buffers"][wp]
        self.assertEqual((buf["kind"], buf["extent"]), ("internal", 32 * 64 * taps))
        self.assertEqual(conv["args"][1], {"kind": "buffer", "buf": wp})
        self.assertEqual(pack["args"][0], {"kind": "buffer", "buf": 1})
        self.assertEqual(_wstage(s1, "conv_packed")["policy"], "exact")
        # packed_conv: the source plus 6 root constants; the term loop loses 3 and gains 16 instructions.
        orig = s0._program["symbols"]["conv_transpose3d"]
        new = s1._program["symbols"]["conv_packed"]
        self.assertEqual(len(new["body"]["operations"]), len(orig["body"]["operations"]) + 6)
        self.assertEqual(len(_term_body(new)), len(_term_body(orig)) + 13)
        return s0, s1

    def test_expand_l2_3(self):
        self._expand("L2_3", 27)

    def test_expand_l2_34(self):
        self._expand("L2_34", 64)

    def test_perturbed_candidates_rejected(self):
        from kcert.synthesize import EXPANDERS
        real = EXPANDERS["pack_phase_weights"]
        mlir, con = _load("L2_3")
        s0 = _session(mlir, con)

        def wrong_lane(*a, **k):
            nb, cands, params, pol = real(*a, **k)
            ops = cands[0]["candidate"]["body"]["operations"]
            c32 = next(o for o in ops if o["name"] == "arith.constant" and o["attributes"]["value"]["value"] == 32)
            c32["attributes"]["value"]["value"] = 16
            return nb, cands, params, pol

        m = _max_source_id(s0)

        def wrong_address(*a, **k):
            nb, cands, params, pol = real(*a, **k)
            body = _term_body(cands[1]["candidate"])
            # %pk_lane_lo = remui %pk_ic8, 4 becomes divui: still in bounds, but not tb_pack.
            lane_lo = next(o for o in body if o["results"] and o["results"][0][0] == m + 11)
            self.assertEqual(lane_lo["name"], "arith.remui")
            lane_lo["name"] = "arith.divui"
            return nb, cands, params, pol

        for bad in (wrong_lane, wrong_address):
            with self.subTest(bad=bad.__name__):
                EXPANDERS["pack_phase_weights"] = bad
                try:
                    with self.assertRaises(Rejected) as ctx:
                        s0.expand("conv", via="pack_phase_weights")
                    self.assertEqual(ctx.exception.code, "template_refused")
                finally:
                    EXPANDERS["pack_phase_weights"] = real

    def test_tiny_execution_bitwise(self):
        mlir, con, g = _tiny_program()
        s1 = _session(mlir, con).expand("conv", via="pack_phase_weights")
        rng = random.Random(3)
        x = [rng.uniform(-2, 2) for _ in range(g.inputs)]
        w = [rng.uniform(-1, 1) for _ in range(g.weights)]
        # One output row (batch 0, channel 0): the serial interpreter runs it in about two minutes for both
        # pipelines; the pack stage still permutes every weight word.
        caller = _caller([(_f32(x), g.inputs), (_f32(w), g.weights), (_f32([0.0] * g.outputs), g.outputs)], [1])
        orig = s1.execute(caller, original=True)["allocations"][2]["bytes"][: 4 * g.outputs]
        got = s1.execute(caller, original=False)["allocations"][2]["bytes"][: 4 * g.outputs]
        self.assertEqual(got, orig)
        self.assertTrue(any(v != 0.0 for v in _unf32(got)))

    def test_premise_forwarding(self):
        mlir, con = _load("L2_3", PREMISES)
        s1 = _session(mlir, con).expand("conv", via="pack_phase_weights")
        want = [dict(c) for c in PREMISES]
        packed = _wstage(s1, "conv_packed")["derived_contract"].get("values", [])
        self.assertEqual(sorted(json.dumps(c, sort_keys=True) for c in packed),
                         sorted(json.dumps(c, sort_keys=True) for c in want))
        pack = _wstage(s1, "conv_pack_weights")["derived_contract"].get("values", [])
        self.assertEqual(sorted(json.dumps(c, sort_keys=True) for c in pack),
                         sorted(json.dumps(dict(c, argument=0), sort_keys=True) for c in want))
        # Negative: the conv output y (internal) read by `bias` gets no premise.
        self.assertEqual(_wstage(s1, "bias")["derived_contract"].get("values", []), [])

    def test_no_forwarding_through_a_plain_copy(self):
        def copy_fn(name):
            return (f"  func.func @{name}(%a: memref<64xf32>, %b: memref<64xf32>) {{\n"
                    "    %zero = arith.constant 0 : index\n    %one = arith.constant 1 : index\n"
                    "    %n = arith.constant 64 : index\n"
                    "    scf.for %i = %zero to %n step %one {\n"
                    "      %v = memref.load %a[%i] : memref<64xf32>\n"
                    "      memref.store %v, %b[%i] : memref<64xf32>\n"
                    "    }\n    return\n  }\n")
        ty = "(memref<64xf32>, memref<64xf32>) -> ()"
        mlir = ('module attributes {kcert.schema = "kcert.program/v1"} {\n'
                "  func.func @pipeline(%w: memref<64xf32>, %out: memref<64xf32>) {\n"
                "    %t = memref.alloc() : memref<64xf32>\n"
                f'    func.call @copy(%w, %t) {{kcert.stage = "copy"}} : {ty}\n'
                f'    func.call @use(%t, %out) {{kcert.stage = "use"}} : {ty}\n'
                "    return\n  }\n" + copy_fn("copy") + copy_fn("use") + "}\n")
        con = {"schema": "kcert.program-contract/v1", "separations": [[0, 1]], "scalars": [],
               "buffers": [{"alignment": 4, "argument": 0, "role": "input"}, {"alignment": 4, "argument": 1, "role": "output"}],
               "values": [dict(c, argument=0) for c in PREMISES]}
        s = _session(mlir, con)
        self.assertEqual(len(_wstage(s, "copy")["derived_contract"].get("values", [])), 2)
        self.assertEqual(_wstage(s, "use")["derived_contract"].get("values", []), [])


def _tiny_program():
    """A small eligible phase convolution (IC 8, OC 64, 1x1x16 -> 2x2x32, K 2) as a one-stage program."""
    import re
    from bench.kernelbench.l1.conv.conv_transpose_common import workload as ctw
    g = ctw.ConvTranspose(64, 64, 8, (1, 1, 16), (2, 2, 2), stride=(2, 2, 2))
    text = ctw.source(g, rounded=True).decode()
    m = re.search(r"gpu\.func @(\w+)\((.*?)\) kernel \{\n(.*)\n      gpu\.return\n    \}", text, re.S)
    name, args, body = m.groups()
    types = f"memref<{g.inputs}xf32>, memref<{g.weights}xf32>, memref<{g.outputs}xf32>, index"
    mlir = (
        'module attributes {kcert.schema = "kcert.program/v1"} {\n'
        f"  func.func @pipeline(%a0: memref<{g.inputs}xf32>, %a1: memref<{g.weights}xf32>, "
        f"%a2: memref<{g.outputs}xf32>, %a3: index) {{\n"
        f'    func.call @{name}(%a0, %a1, %a2, %a3) {{kcert.stage = "conv"}} : ({types}) -> ()\n'
        "    return\n  }\n"
        f"  func.func @{name}({args}) {{\n{body}\n      return\n  }}\n}}\n"
    )
    con = {"schema": "kcert.program-contract/v1", "separations": [[0, 2], [1, 2]],
           "buffers": [{"alignment": 4, "argument": 0, "role": "input"}, {"alignment": 4, "argument": 1, "role": "input"},
                       {"alignment": 4, "argument": 2, "role": "output"}],
           "scalars": [{"argument": 3, "lower": 0, "upper": g.rows}]}
    return mlir, con, g


def _max_source_id(s):
    norm = s._program["symbols"]["conv_transpose3d"]
    from kcert.synthesize.expand import _norm_max_ids
    return _norm_max_ids(norm)[0]


if __name__ == "__main__":
    unittest.main()
