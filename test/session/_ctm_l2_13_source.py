"""KernelBench L2 #13 as its PyTorch graph: ConvTranspose3d -> mean(dim=2) -> + bias -> softmax(channels) ->
tanh -> * 2, as a `kcert.program/v1` source for `expand(via="collapse_conv_transpose_mean")` (#1636).

Unlike `bench/kernelbench/l2/l2_13`, which hand-regroups the depth mean into precomputed planes, this source keeps
the transposed convolution (`convt`, the strict FP32 gather form with the conv bias) and the depth mean (`mean`) as
separate stages; the collapse expansion replaces them. The tail (`tail`) is `reductions.channel_softmax` with the
single prologue `+ bias`, so after the expansion its words are those of today's L2 #13 tail given the same `y`:
fl(fl(acc / D) + conv_bias) in the collapse epilogue, then + bias.

`program(...)` returns (mlir, contract, info); `expand_kwargs(...)` the expand parameters; `schedule(...)` the GPU
pass schedule after the FP32 GPU-form expansion and `schedule_tf32(...)` after the `form="tf32"` one
(`fp32-collapse-tf32-conv/v1`, conv lowered by `contraction.tf32_mma` under `a100-tf32-mma/v1`).
"""
from __future__ import annotations

from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[3]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from bench.kernelbench.l2.common import reductions  # noqa: E402

TANH = ('zero', 'one', 'two', 'minus_two', 'minus_one')
FULL = dict(b=16, ic=16, oc=64, d=32, h=128, w=128)


def _gpu_to_func(text: str) -> str:
    """The single gpu.func of a `gpu.module` text as a func.func."""
    m = re.search(r"gpu\.func @(\w+)\((.*?)\) kernel \{\n(.*)\n      gpu\.return\n    \}", text, re.S)
    if m is None:
        raise ValueError("unexpected gpu.module text")
    name, args, body = m.groups()
    return f"  func.func @{name}({args}) {{\n{body}\n      return\n  }}\n"


def _gather(axis: str, o: str, k: str, pre: str) -> list[str]:
    """%{pre}i: the input coordinate shifted by M = ceil((K-1)*dil/s) and %{pre}v: it exists, for
    i*s + k*dil = o + p (the shift keeps every index subtraction non-wrapping)."""
    return [
        f"%{pre}t = arith.addi {o}, %pm{axis} : index",
        f"%{pre}kd = arith.muli {k}, %dl{axis} : index",
        f"%{pre}df = arith.subi %{pre}t, %{pre}kd : index",
        f"%{pre}i = arith.divui %{pre}df, %s{axis} : index",
        f"%{pre}rm = arith.remui %{pre}df, %s{axis} : index",
        f"%{pre}ex = arith.cmpi eq, %{pre}rm, %c0 : index",
        f"%{pre}lo = arith.cmpi uge, %{pre}i, %q{axis} : index",
        f"%{pre}hi = arith.cmpi ult, %{pre}i, %qn{axis} : index",
        f"%{pre}a = arith.andi %{pre}ex, %{pre}lo : i1",
        f"%{pre}v = arith.andi %{pre}a, %{pre}hi : i1",
    ]


def _out(n, k, s, p, dl, op):
    return (n - 1) * s + dl * (k - 1) + op + 1 - 2 * p


def convt_func(b, ic, oc, d, h, w, kernel=(3, 3, 3), stride=(1, 1, 1), padding=(1, 1, 1), dilation=(1, 1, 1),
               output_padding=(0, 0, 0)) -> tuple[str, dict]:
    """ConvTranspose3d (groups 1, with bias) in the strict FP32 gather form: FMA chain from +0 over
    (ic, kd, kh, kw), then + bias. Arguments x, w, conv_bias, t."""
    od, oh, ow = (_out(n, k, s, p, dl, op) for n, k, s, p, dl, op in
                  zip((d, h, w), kernel, stride, padding, dilation, output_padding))
    kd, kh, kw = kernel
    ext_x, ext_w, ext_t = b * ic * d * h * w, ic * oc * kd * kh * kw, b * oc * od * oh * ow
    x, wt, bias, t = (f"memref<{e}xf32>" for e in (ext_x, ext_w, oc, ext_t))
    consts = sorted({ext_t, ow, oh, od, oc, ic, kd, kh, kw, d, h, w, ext_x, 0, 1})
    lines = [f"  func.func @convt(%x: {x}, %wt: {wt}, %bias: {bias}, %t: {t}) {{"]
    lines += [f"    %c{c} = arith.constant {c} : index" for c in consts]
    q = {}
    for a, n, k, s, p, dl in zip("dhw", (d, h, w), kernel, stride, padding, dilation):
        q[a] = -(-(k - 1) * dl // s)
        lines += [f"    %s{a} = arith.constant {s} : index", f"    %pm{a} = arith.constant {p + s * q[a]} : index",
                  f"    %dl{a} = arith.constant {dl} : index", f"    %q{a} = arith.constant {q[a]} : index",
                  f"    %qn{a} = arith.constant {n + q[a]} : index"]
    shift = (q["d"] * h + q["h"]) * w + q["w"]
    lines += [f"    %unshift = arith.constant {(shift // ext_x + 1) * ext_x - shift} : index",
              "    %f0 = arith.constant 0.0 : f32",
              f"    scf.for %i = %c0 to %c{ext_t} step %c1 {{",
              f"      %ow = arith.remui %i, %c{ow} : index", f"      %r1 = arith.divui %i, %c{ow} : index",
              f"      %oh = arith.remui %r1, %c{oh} : index", f"      %r2 = arith.divui %r1, %c{oh} : index",
              f"      %od = arith.remui %r2, %c{od} : index", f"      %r3 = arith.divui %r2, %c{od} : index",
              f"      %oc = arith.remui %r3, %c{oc} : index", f"      %bb = arith.divui %r3, %c{oc} : index",
              f"      %acc = scf.for %ci = %c0 to %c{ic} step %c1 iter_args(%a0 = %f0) -> (f32) {{",
              f"        %r4 = scf.for %kd = %c0 to %c{kd} step %c1 iter_args(%a1 = %a0) -> (f32) {{"]
    lines += ["          " + ln for ln in _gather("d", "%od", "%kd", "gd")]
    lines += [f"          %r5 = scf.for %kh = %c0 to %c{kh} step %c1 iter_args(%a2 = %a1) -> (f32) {{"]
    lines += ["            " + ln for ln in _gather("h", "%oh", "%kh", "gh")]
    lines += [f"            %r6 = scf.for %kw = %c0 to %c{kw} step %c1 iter_args(%a3 = %a2) -> (f32) {{"]
    lines += ["              " + ln for ln in _gather("w", "%ow", "%kw", "gw")]
    lines += [
        "              %v0 = arith.andi %gdv, %ghv : i1", "              %v1 = arith.andi %v0, %gwv : i1",
        f"              %x0 = arith.muli %bb, %c{ic} : index", "              %x1 = arith.addi %x0, %ci : index",
        f"              %x2 = arith.muli %x1, %c{d} : index", "              %x3 = arith.addi %x2, %gdi : index",
        f"              %x4 = arith.muli %x3, %c{h} : index", "              %x5 = arith.addi %x4, %ghi : index",
        f"              %x6 = arith.muli %x5, %c{w} : index", "              %x7 = arith.addi %x6, %gwi : index",
        "              %xs = arith.addi %x7, %unshift : index",
        f"              %xm = arith.remui %xs, %c{ext_x} : index",
        f"              %xl = memref.load %x[%xm] : {x}",
        "              %xv = arith.select %v1, %xl, %f0 : f32",
        f"              %w0 = arith.muli %ci, %c{oc} : index", "              %w1 = arith.addi %w0, %oc : index",
        f"              %w2 = arith.muli %w1, %c{kd} : index", "              %w3 = arith.addi %w2, %kd : index",
        f"              %w4 = arith.muli %w3, %c{kh} : index", "              %w5 = arith.addi %w4, %kh : index",
        f"              %w6 = arith.muli %w5, %c{kw} : index", "              %w7 = arith.addi %w6, %kw : index",
        f"              %wv = memref.load %wt[%w7] : {wt}",
        "              %nx = math.fma %xv, %wv, %a3 : f32", "              scf.yield %nx : f32",
        "            }", "            scf.yield %r6 : f32", "          }", "          scf.yield %r5 : f32",
        "        }", "        scf.yield %r4 : f32", "      }",
        f"      %bv = memref.load %bias[%oc] : {bias}", "      %tv = arith.addf %acc, %bv : f32",
        f"      memref.store %tv, %t[%i] : {t}", "    }", "    return", "  }",
    ]
    return "\n".join(lines) + "\n", dict(od=od, oh=oh, ow=ow, ext_x=ext_x, ext_w=ext_w, ext_t=ext_t)


def mean_func(rows, od, plane) -> str:
    """y[r, p] = fl(FP32 sum from +0 over depth of t[r, d, p] / OD). Arguments t, y."""
    ext_t, ext_y = rows * od * plane, rows * plane
    t, y = f"memref<{ext_t}xf32>", f"memref<{ext_y}xf32>"
    return "\n".join([
        f"  func.func @mean(%t: {t}, %y: {y}) {{",
        "    %c0 = arith.constant 0 : index", "    %c1 = arith.constant 1 : index",
        f"    %cy = arith.constant {ext_y} : index", f"    %chw = arith.constant {plane} : index",
        f"    %cod = arith.constant {od} : index",
        "    %f0 = arith.constant 0.0 : f32", f"    %fod = arith.constant {float(od)!r} : f32",
        "    scf.for %i = %c0 to %cy step %c1 {",
        "      %pix = arith.remui %i, %chw : index", "      %row = arith.divui %i, %chw : index",
        "      %base = arith.muli %row, %cod : index",
        "      %s = scf.for %dd = %c0 to %cod step %c1 iter_args(%a = %f0) -> (f32) {",
        "        %r = arith.addi %base, %dd : index", "        %q = arith.muli %r, %chw : index",
        "        %k = arith.addi %q, %pix : index",
        f"        %v = memref.load %t[%k] : {t}",
        "        %n = arith.addf %a, %v : f32", "        scf.yield %n : f32", "      }",
        "      %m = arith.divf %s, %fod : f32",
        f"      memref.store %m, %y[%i] : {y}",
        "    }", "    return", "  }",
    ]) + "\n"


def tail_func(b, oc, plane) -> tuple[str, int]:
    """softmax over the OC channels of fl(y + bias), tanh, * 2 (`reductions.channel_softmax`). Arguments y, bias,
    out, batches. Returns the text and the map site of the per-position loop."""
    text, _views, sm = reductions.channel_softmax(
        'tail', rows=b, width=oc, columns=plane, channel_views=('bias',),
        constants=[('zero', 0.0), ('one', 1.0), ('two', 2.0), ('minus_two', -2.0), ('minus_one', -1.0)],
        prologue=[('addf', 'bias')], epilogue=[('tanh', TANH), ('mulf', 'two')])
    return _gpu_to_func(text.decode() if isinstance(text, bytes) else text), sm['map_site']


def program(b, ic, oc, d, h, w, padding=(1, 1, 1)):
    conv, g = convt_func(b, ic, oc, d, h, w, padding=tuple(padding))
    plane = g['oh'] * g['ow']
    ext_y = b * oc * plane
    tail, tail_site = tail_func(b, oc, plane)
    x, wt, cb, bias, out = (f"memref<{e}xf32>" for e in (g['ext_x'], g['ext_w'], oc, oc, ext_y))
    t, y = f"memref<{g['ext_t']}xf32>", f"memref<{ext_y}xf32>"
    pipe = [
        'module attributes {kcert.schema = "kcert.program/v1"} {',
        f"  func.func @pipeline(%x: {x}, %w: {wt}, %conv_bias: {cb}, %bias: {bias}, %out: {out}, "
        "%rows: index, %batches: index) {",
        f"    %t = memref.alloc() : {t}",
        f"    %y = memref.alloc() : {y}",
        f'    func.call @convt(%x, %w, %conv_bias, %t) {{kcert.stage = "convt"}} : ({x}, {wt}, {cb}, {t}) -> ()',
        f'    func.call @mean(%t, %y) {{kcert.stage = "mean"}} : ({t}, {y}) -> ()',
        f'    func.call @tail(%y, %bias, %out, %batches) {{kcert.stage = "tail"}} : ({y}, {bias}, {out}, index) -> ()',
        "    return", "  }",
    ]
    mlir = "\n".join(pipe) + "\n" + conv + mean_func(b * oc, g['od'], plane) + tail + "}\n"
    contract = {
        "schema": "kcert.program-contract/v1",
        "buffers": [{"argument": i, "alignment": 4, "role": "input"} for i in range(4)]
        + [{"argument": 4, "alignment": 4, "role": "output"}],
        "scalars": [{"argument": 5, "lower": 0, "upper": b * oc}, {"argument": 6, "lower": 0, "upper": b}],
        "separations": [[0, 4], [1, 4], [2, 4], [3, 4]],
    }
    info = dict(g, plane=plane, ext_y=ext_y, tail_site=tail_site, rows=b * oc, batches=b)
    return mlir, contract, info


def expand_kwargs(b, ic, oc, d, h, w, padding=(1, 1, 1), form="gpu"):
    pd, ph, pw = padding
    return dict(b=b, ic=ic, oc=oc, d=d, h=h, w=w, kd=3, kh=3, kw=3, pd=pd, ph=ph, pw=pw, batches="batches", form=form)


CONV_TILE = [64, 128, 4, 32, 64, 2, 1]
TF32_POLICIES = ("exact", "fp32-collapse-tf32-conv/v1", "a100-tf32-mma/v1")


def planes_per_channel(padding=(1, 1, 1)):
    """Planes per input channel of L2 #13's kernel 3, stride 1: one depth sum without depth padding, else one per
    depth tap."""
    return 1 if padding[0] == 0 else 3


def schedule(session, info, *, planes=(65535, 128), elementwise_block=256, conv_tile=None, vectorize=True,
             tail_block=128):
    """The GPU schedule after the collapse expansion (stage ids `convt_ctm_*`)."""
    s = session
    s = s.lower("convt_ctm_planes", "loop.map_output_folds", at=s.labels("convt_ctm_planes")["row"],
                integers=list(planes))
    for stage, count in (("convt_ctm_weights", info["ext_w"]), ("convt_ctm_epilogue", info["ext_y"])):
        grid = min(65535, -(-count // elementwise_block))
        s = s.lower(stage, "loop.parallelize", at=s.labels(stage)["elem"], integers=[grid, elementwise_block])
        if vectorize:
            s = s.lower(stage, "loop.vectorize", at=s.labels(stage)["elem"], integers=[4])
    s = s.lower("convt_ctm_conv2d", "contraction.ordered_fp32_conv", at=[], integers=list(conv_tile or CONV_TILE))
    s = s.lower("tail", "loop.map_output_folds_tiled", at=info["tail_site"],
                integers=[info["batches"], tail_block, -(-info["plane"] // tail_block)], strings=["static_launch"])
    return s


def schedule_tf32(session, info, *, ic, padding=(1, 1, 1), planes_block=128, elementwise_block=256, conv_grid=216,
                  vectorize=True, tail_block=128):
    """The GPU schedule after `expand(..., form="tf32")` (stage ids `convt_ctm_planes`, `_weights`, `_conv2d`)."""
    s = session
    rows = info["batches"] * ic * planes_per_channel(padding)
    s = s.lower("convt_ctm_planes", "loop.map_output_folds_tiled", at=s.labels("convt_ctm_planes")["row"],
                integers=[rows, planes_block, -(-info["plane"] // planes_block)], strings=["static_launch"])
    grid = min(65535, -(-info["ext_w"] // elementwise_block))
    s = s.lower("convt_ctm_weights", "loop.parallelize", at=s.labels("convt_ctm_weights")["elem"],
                integers=[grid, elementwise_block])
    if vectorize:
        s = s.lower("convt_ctm_weights", "loop.vectorize", at=s.labels("convt_ctm_weights")["elem"], integers=[4])
    s = s.lower("convt_ctm_conv2d", "contraction.tf32_mma", at=[], integers=[conv_grid], policy="a100-tf32-mma/v1")
    s = s.lower("tail", "loop.map_output_folds_tiled", at=info["tail_site"],
                integers=[info["batches"], tail_block, -(-info["plane"] // tail_block)], strings=["static_launch"])
    return s
