"""`expand(via="collapse_conv_transpose_mean")` (#1636): ConvTranspose3d -> mean(dim=D) as depth
planes, weights and a 2-D transposed convolution.

The original pipeline is a direct gather-form ConvTranspose3d stage followed by a depth-mean stage.
Both the uncropped form (depth padding 0: summed planes and summed weights) and the cropped form
(depth padding 1: one plane per depth tap) are expanded, executed against the original pipeline and
an fp64 reference, and replayed from the recipe.  Refusals: a mean stage that is not adjacent, a
shape that does not match the buffers, and a policy that is not allowed.
"""
from __future__ import annotations

import itertools
import os
from pathlib import Path
import random
import struct
import unittest

from kcert import Rejected, Session

ROOT = Path(__file__).resolve().parents[2]
NATIVE_CORE = Path(os.environ.get("KCERT_SOURCE_CORE", ROOT / "outputs/public-native/source_core"))
POLICIES = ("exact", "fp32-reassociated-conv/v1")


def _f32_bytes(vals):
    out = []
    for v in vals:
        out.extend(struct.pack("<f", float(v)))
    return out


def _bytes_to_f32(raw):
    b = bytes(raw)
    return [struct.unpack("<f", b[i : i + 4])[0] for i in range(0, len(b), 4)]


def _make_caller(buffers):
    step = 1 << 36
    allocs, args = [], []
    for idx, (data, extent) in enumerate(buffers):
        base = (idx + 1) * step
        sz = max(32, len(data))
        allocs.append({
            "identity": idx, "base": base, "virtual_base": base, "size": sz, "live": True,
            "readable": True, "writable": True, "bytes": list(data) + [0] * (sz - len(data)),
        })
        args.append({"allocation": idx, "offset": 0, "extent": extent, "stride": 1})
    return {"arguments": args, "allocations": allocs}


def _out(n, k, s, p, dl, op):
    return (n - 1) * s + dl * (k - 1) + op + 1 - 2 * p


class Shape:
    def __init__(self, *, b=1, ic=2, oc=2, d=3, h=2, w=3, kd=2, kh=2, kw=2,
                 s=(1, 2, 1), p=(0, 0, 1), dl=(1, 1, 1), op=(0, 1, 0)):
        self.b, self.ic, self.oc, self.d, self.h, self.w = b, ic, oc, d, h, w
        self.kd, self.kh, self.kw, self.s, self.p, self.dl, self.op = kd, kh, kw, s, p, dl, op
        self.od = _out(d, kd, s[0], p[0], dl[0], op[0])
        self.oh = _out(h, kh, s[1], p[1], dl[1], op[1])
        self.ow = _out(w, kw, s[2], p[2], dl[2], op[2])
        self.ext_x = b * ic * d * h * w
        self.ext_w = ic * oc * kd * kh * kw
        self.ext_t = b * oc * self.od * self.oh * self.ow
        self.ext_y = b * oc * self.oh * self.ow

    def params(self):
        (sd, sh, sw), (pd, ph, pw), (dd, dh, dw), (opd, oph, opw) = self.s, self.p, self.dl, self.op
        return dict(b=self.b, ic=self.ic, oc=self.oc, d=self.d, h=self.h, w=self.w, kd=self.kd, kh=self.kh,
                    kw=self.kw, sd=sd, sh=sh, sw=sw, pd=pd, ph=ph, pw=pw, dd=dd, dh=dh, dw=dw,
                    opd=opd, oph=oph, opw=opw)


def _gather_lines(name, o, k, pre):
    """MLIR lines computing %{pre}i (input coordinate shifted by M/s) and %{pre}v (it exists) for
    i*s + k*dl = o + p.  %pm{name} holds p + M with M = s*ceil((K-1)*dl/s), so the subtraction never wraps."""
    return [
        f"%{pre}t = arith.addi {o}, %pm{name} : index",
        f"%{pre}kd = arith.muli {k}, %dl{name} : index",
        f"%{pre}df = arith.subi %{pre}t, %{pre}kd : index",
        f"%{pre}i = arith.divui %{pre}df, %s{name} : index",
        f"%{pre}rm = arith.remui %{pre}df, %s{name} : index",
        f"%{pre}ex = arith.cmpi eq, %{pre}rm, %c0 : index",
        f"%{pre}lo = arith.cmpi uge, %{pre}i, %q{name} : index",
        f"%{pre}hi = arith.cmpi ult, %{pre}i, %qn{name} : index",
        f"%{pre}a = arith.andi %{pre}ex, %{pre}lo : i1",
        f"%{pre}v = arith.andi %{pre}a, %{pre}hi : i1",
    ]


def pipeline_mlir(sh: Shape) -> str:
    x, wt, bias, t, y = (f"memref<{e}xf32>" for e in (sh.ext_x, sh.ext_w, sh.oc, sh.ext_t, sh.ext_y))
    consts = {sh.ext_t, sh.ext_y, sh.ow, sh.oh, sh.od, sh.oc, sh.ic, sh.kd, sh.kh, sh.kw, sh.d, sh.h, sh.w,
              sh.ext_x, 0, 1}
    axes = {"d": (sh.s[0], sh.p[0], sh.dl[0], sh.d), "h": (sh.s[1], sh.p[1], sh.dl[1], sh.h),
            "w": (sh.s[2], sh.p[2], sh.dl[2], sh.w)}
    conv = [f"func.func @conv(%x: {x}, %wt: {wt}, %bias: {bias}, %t: {t}) {{"]
    conv += [f"  %c{c} = arith.constant {c} : index" for c in sorted(consts)]
    kern = {"d": sh.kd, "h": sh.kh, "w": sh.kw}
    q = {}
    for a, (s, p, dl, n) in axes.items():
        q[a] = -(-(kern[a] - 1) * dl // s)
        conv += [f"  %s{a} = arith.constant {s} : index", f"  %pm{a} = arith.constant {p + s * q[a]} : index",
                 f"  %dl{a} = arith.constant {dl} : index", f"  %q{a} = arith.constant {q[a]} : index",
                 f"  %qn{a} = arith.constant {n + q[a]} : index"]
    shift = (q["d"] * sh.h + q["h"]) * sh.w + q["w"]
    conv += [f"  %unshift = arith.constant {(shift // sh.ext_x + 1) * sh.ext_x - shift} : index"]
    conv += [
        "  %f0 = arith.constant 0.0 : f32",
        f"  scf.for %i = %c0 to %c{sh.ext_t} step %c1 {{",
        f"    %ow = arith.remui %i, %c{sh.ow} : index", f"    %r1 = arith.divui %i, %c{sh.ow} : index",
        f"    %oh = arith.remui %r1, %c{sh.oh} : index", f"    %r2 = arith.divui %r1, %c{sh.oh} : index",
        f"    %od = arith.remui %r2, %c{sh.od} : index", f"    %r3 = arith.divui %r2, %c{sh.od} : index",
        f"    %oc = arith.remui %r3, %c{sh.oc} : index", f"    %bb = arith.divui %r3, %c{sh.oc} : index",
        f"    %acc = scf.for %ci = %c0 to %c{sh.ic} step %c1 iter_args(%a0 = %f0) -> (f32) {{",
        f"      %r4 = scf.for %kd = %c0 to %c{sh.kd} step %c1 iter_args(%a1 = %a0) -> (f32) {{",
    ]
    conv += ["        " + ln for ln in _gather_lines("d", "%od", "%kd", "gd")]
    conv += [f"        %r5 = scf.for %kh = %c0 to %c{sh.kh} step %c1 iter_args(%a2 = %a1) -> (f32) {{"]
    conv += ["          " + ln for ln in _gather_lines("h", "%oh", "%kh", "gh")]
    conv += [f"          %r6 = scf.for %kw = %c0 to %c{sh.kw} step %c1 iter_args(%a3 = %a2) -> (f32) {{"]
    conv += ["            " + ln for ln in _gather_lines("w", "%ow", "%kw", "gw")]
    conv += [
        "            %v0 = arith.andi %gdv, %ghv : i1",
        "            %v1 = arith.andi %v0, %gwv : i1",
        f"            %x0 = arith.muli %bb, %c{sh.ic} : index", "            %x1 = arith.addi %x0, %ci : index",
        f"            %x2 = arith.muli %x1, %c{sh.d} : index", "            %x3 = arith.addi %x2, %gdi : index",
        f"            %x4 = arith.muli %x3, %c{sh.h} : index", "            %x5 = arith.addi %x4, %ghi : index",
        f"            %x6 = arith.muli %x5, %c{sh.w} : index", "            %x7 = arith.addi %x6, %gwi : index",
        "            %xs = arith.addi %x7, %unshift : index",
        f"            %xm = arith.remui %xs, %c{sh.ext_x} : index",
        f"            %xl = memref.load %x[%xm] : {x}",
        "            %xv = arith.select %v1, %xl, %f0 : f32",
        f"            %w0 = arith.muli %ci, %c{sh.oc} : index", "            %w1 = arith.addi %w0, %oc : index",
        f"            %w2 = arith.muli %w1, %c{sh.kd} : index", "            %w3 = arith.addi %w2, %kd : index",
        f"            %w4 = arith.muli %w3, %c{sh.kh} : index", "            %w5 = arith.addi %w4, %kh : index",
        f"            %w6 = arith.muli %w5, %c{sh.kw} : index", "            %w7 = arith.addi %w6, %kw : index",
        f"            %wv = memref.load %wt[%w7] : {wt}",
        "            %nx = math.fma %xv, %wv, %a3 : f32",
        "            scf.yield %nx : f32",
        "          }", "          scf.yield %r6 : f32", "        }", "        scf.yield %r5 : f32",
        "      }", "      scf.yield %r4 : f32", "    }",
        f"    %bv = memref.load %bias[%oc] : {bias}",
        "    %tv = arith.addf %acc, %bv : f32",
        f"    memref.store %tv, %t[%i] : {t}",
        "  }", "  return", "}",
    ]
    mean = [
        f"func.func @mean(%t: {t}, %y: {y}) {{",
        "  %c0 = arith.constant 0 : index", "  %c1 = arith.constant 1 : index",
        f"  %cy = arith.constant {sh.ext_y} : index", f"  %chw = arith.constant {sh.oh * sh.ow} : index",
        f"  %cod = arith.constant {sh.od} : index",
        "  %f0 = arith.constant 0.0 : f32", f"  %fod = arith.constant {float(sh.od)} : f32",
        "  scf.for %i = %c0 to %cy step %c1 {",
        "    %pix = arith.remui %i, %chw : index", "    %row = arith.divui %i, %chw : index",
        "    %base = arith.muli %row, %cod : index",
        "    %s = scf.for %dd = %c0 to %cod step %c1 iter_args(%a = %f0) -> (f32) {",
        "      %r = arith.addi %base, %dd : index", "      %q = arith.muli %r, %chw : index",
        "      %k = arith.addi %q, %pix : index",
        f"      %v = memref.load %t[%k] : {t}",
        "      %n = arith.addf %a, %v : f32", "      scf.yield %n : f32", "    }",
        "    %m = arith.divf %s, %fod : f32",
        f"    memref.store %m, %y[%i] : {y}",
        "  }", "  return", "}",
    ]
    pipe = [
        'module attributes {kcert.schema = "kcert.program/v1"} {',
        f"  func.func @pipeline(%x: {x}, %wt: {wt}, %bias: {bias}, %y: {y}) {{",
        f"    %t = memref.alloc() : {t}",
        f'    func.call @conv(%x, %wt, %bias, %t) {{kcert.stage = "conv"}} : ({x}, {wt}, {bias}, {t}) -> ()',
        f'    func.call @mean(%t, %y) {{kcert.stage = "mean"}} : ({t}, {y}) -> ()',
        "    return", "  }",
    ]
    return "\n".join(pipe + ["  " + ln for ln in conv] + ["  " + ln for ln in mean] + ["}"]) + "\n"


def contract(sh: Shape) -> dict:
    return {
        "schema": "kcert.program-contract/v1",
        "buffers": [
            {"argument": 0, "element": "f32", "extent": sh.ext_x, "writable": False},
            {"argument": 1, "element": "f32", "extent": sh.ext_w, "writable": False},
            {"argument": 2, "element": "f32", "extent": sh.oc, "writable": False},
            {"argument": 3, "element": "f32", "extent": sh.ext_y, "writable": True},
        ],
        "scalars": [],
        "separations": [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]],
    }


def reference(sh: Shape, x, wt, bias):
    """fp64 depth mean of PyTorch's ConvTranspose3d (groups = 1)."""
    out = [0.0] * sh.ext_y
    for bb, o, oh, ow in itertools.product(range(sh.b), range(sh.oc), range(sh.oh), range(sh.ow)):
        total = 0.0
        for od in range(sh.od):
            acc = bias[o]
            for c, kd, kh, kw in itertools.product(range(sh.ic), range(sh.kd), range(sh.kh), range(sh.kw)):
                coords = []
                for oo, kk, n, a in ((od, kd, sh.d, 0), (oh, kh, sh.h, 1), (ow, kw, sh.w, 2)):
                    num = oo + sh.p[a] - kk * sh.dl[a]
                    if num < 0 or num % sh.s[a] or num // sh.s[a] >= n:
                        break
                    coords.append(num // sh.s[a])
                else:
                    di, hi, wi = coords
                    xv = x[(((bb * sh.ic + c) * sh.d + di) * sh.h + hi) * sh.w + wi]
                    wv = wt[(((c * sh.oc + o) * sh.kd + kd) * sh.kh + kh) * sh.kw + kw]
                    acc += xv * wv
            total += acc
        out[((bb * sh.oc + o) * sh.oh + oh) * sh.ow + ow] = total / sh.od
    return out


@unittest.skipUnless(NATIVE_CORE.exists(), "native public core not built")
class CollapseConvTransposeMeanTest(unittest.TestCase):
    def _run(self, sh: Shape, planes: int):
        mlir, con = pipeline_mlir(sh), contract(sh)
        s0 = Session(mlir, con, allowed_policies=POLICIES, executable=NATIVE_CORE)
        s1 = s0.expand("conv", via="collapse_conv_transpose_mean", through="mean", **sh.params())
        ids = [st["id"] if isinstance(st, dict) else st for st in s1.stages()]
        self.assertEqual(len(ids), 3, ids)
        rng = random.Random(1636 + planes)
        x = [rng.uniform(-1, 1) for _ in range(sh.ext_x)]
        wt = [rng.uniform(-1, 1) for _ in range(sh.ext_w)]
        bias = [rng.uniform(-1, 1) for _ in range(sh.oc)]
        caller = _make_caller([(_f32_bytes(x), sh.ext_x), (_f32_bytes(wt), sh.ext_w),
                               (_f32_bytes(bias), sh.oc), (_f32_bytes([0.0] * sh.ext_y), sh.ext_y)])
        orig = _bytes_to_f32(s1.execute(caller, original=True)["allocations"][3]["bytes"])[: sh.ext_y]
        got = _bytes_to_f32(s1.execute(caller, original=False)["allocations"][3]["bytes"])[: sh.ext_y]
        ref = reference(sh, x, wt, bias)
        for a, b_, r in zip(orig, got, ref):
            self.assertLess(abs(a - r), 1e-5)
            self.assertLess(abs(b_ - r), 1e-5)
        rep = Session.replay(mlir, con, s1.recipe(), executable=NATIVE_CORE)
        self.assertEqual(rep.candidate_identity, s1.candidate_identity)
        return s0

    def test_uncropped(self):
        sh = Shape(p=(0, 0, 1))
        self.assertTrue(sh.p[0] == 0 and (sh.d - 1) * sh.s[0] + (sh.kd - 1) * sh.dl[0] < sh.od)
        self._run(sh, 1)

    def test_cropped(self):
        sh = Shape(p=(1, 0, 1), kd=3)
        s0 = self._run(sh, sh.kd)
        # Refusals on the same session.
        with self.assertRaises(Rejected):
            s0.expand("conv", via="collapse_conv_transpose_mean", **sh.params())
        bad = sh.params() | {"d": sh.d + 1}
        with self.assertRaises(Rejected):
            s0.expand("conv", via="collapse_conv_transpose_mean", through="mean", **bad)
        strict = Session(pipeline_mlir(sh), contract(sh), allowed_policies=("exact",), executable=NATIVE_CORE)
        with self.assertRaises(Rejected):
            strict.expand("conv", via="collapse_conv_transpose_mean", through="mean", **sh.params())


if __name__ == "__main__":
    unittest.main()
