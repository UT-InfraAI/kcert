"""Whole-graph NHWC layout propagation for TF32 L3 models: WGMMA on Hopper, mixed-layout mma.sync on A100.

Propagates NHWC layout across connected islands of:
  - 2D convolutions admitted by the certified NHWC-output WGMMA emitter (`wci_nhwc` in
    `analyses/tf32conv/WgmmaPhaseStoreRecipe.v` / `emit/WgmmaPhaseStorePrinter.v`),
  - BatchNorm (`family_bn` with `info['nhwc'] = True`),
  - Flat elementwise ops (`relu`, `relu_`, `add`, `add_`, etc.),

inserting at most one `nchw_to_nhwc` at island entry and one `nhwc_to_nchw` at island exit.
"""
from __future__ import annotations

import math
from typing import Any

from bench.kernelbench.l1.conv.conv_standard import nhwc as conv_nhwc
from bench.kernelbench.l1.conv.conv_standard import wgmma_conv as l1_wgmma_conv
from bench.kernelbench.l1.conv.conv_standard import workload as conv_workload


def nhwc_conv_ok(g: Any, *, premised_only: bool = False) -> bool:
    """Whether a 2D conv geometry `g` (family_conv.Geometry) is admitted by `wci_nhwc`
    (`contraction.tf32_wgmma` / OC-tiled `conv_nhwc_splitk`, NHWC in -> NHWC out).
    Any `4 <= oc <= 4096` with `oc % 4 == 0` is supported via tiny weight-column padding
    to `_pad_oc_splitk(oc)` followed by coalesced slice+bias+tail."""
    if len(g.spatial) != 2 or g.groups != 1:
        return False
    if g.dilation[1] != 1 or min(g.stride) <= 0:
        return False
    stride_ok = 1 <= g.stride[0] <= 8 and 1 <= g.stride[1] <= 8
    oc_ok_base = g.oc in (32, 64, 128, 256)
    oc_ok_tiled = (stride_ok and g.oc >= 256 and g.oc % 128 == 0 and g.oc <= 4096)
    oc_ok_padded = (stride_ok and 4 <= g.oc <= 4096 and g.oc % 4 == 0)
    ic_ok = g.ic > 0 and (g.ic % 32 == 0 or (g.ic % 16 == 0 and stride_ok))
    if not ic_ok or not (oc_ok_base or oc_ok_tiled or oc_ok_padded):
        return False
    if premised_only and not (stride_ok and (g.oc in (32, 64, 128) or oc_ok_tiled or oc_ok_padded)):
        return False
    kh, kw = g.kernel
    ph, pw = g.padding
    if kw - 1 > 15 or (kh - 1) * g.dilation[0] > 15 or ph > 15 or pw > 15:
        return False
    if not all(0 <= p < s for p, s in zip(g.padding, g.spatial)):
        return False
    if tuple(g.stride) != (1, 1) and g.spatial[1] % g.stride[1] != 0:
        return False
    if g.terms > 18432:
        return False
    return True


def nhwc_stem_conv_ok(g: Any) -> bool:
    """Whether a stem conv (e.g. 7x7 s=2 IC=3 OC=64 or OC=96) can run via NCHW->pad32 im2col + guard-free 1x1 WGMMA."""
    if len(g.spatial) != 2 or g.groups != 1:
        return False
    if g.ic >= 32 or g.ic <= 0:
        return False
    if g.oc < 4 or g.oc % 4 != 0 or _pad_oc_splitk(int(g.oc)) is None:
        return False
    k_pad = ((g.terms + 31) // 32) * 32
    return k_pad <= 18432 and all(0 <= p < s for p, s in zip(g.padding, g.spatial))


def nhwc_stem_conv_kernels(
    g: Any,
    info: dict[str, Any],
    x_nchw: tuple[str, int],
    out_nhwc: tuple[str, int],
    tail: list[Any] | None = None,
) -> tuple[list[Any], dict[str, int]]:
    """Lower an NCHW stem conv (e.g. 7x7 s=2 IC=3 OC=64) directly to NHWC via pad32 im2col + guard-free WGMMA."""
    import family_conv as fc  # type: ignore

    b, ic, oc = int(g.batch), int(g.ic), int(g.oc)
    oc_eff = _pad_oc_splitk(oc) or oc
    oc_padded = (oc_eff != oc)
    h, w = int(g.spatial[0]), int(g.spatial[1])
    oh, ow = int(g.out[0]), int(g.out[1])
    kh, kw = int(g.kernel[0]), int(g.kernel[1])
    sh, sw = int(g.stride[0]), int(g.stride[1])
    ph, pw = int(g.padding[0]), int(g.padding[1])
    dh, dw = int(g.dilation[0]), int(g.dilation[1])
    k_raw = ic * kh * kw
    k_pad = ((k_raw + 31) // 32) * 32
    m = b * oh * ow
    in_total = b * ic * h * w
    col_total = m * k_pad
    w_in_total = oc * k_raw
    w_pad_total = oc_eff * k_pad
    hw = h * w
    chw = ic * hw
    kk = kh * kw

    # 1) NCHW -> [B*OH*OW, k_pad] im2col (zero-padded to multiple of 32)
    body = fc.Body()
    lines = [
        f"%k = arith.remui %i, {body.index(k_pad)} : index",
        f"%pix = arith.divui %i, {body.index(k_pad)} : index",
        f"%k_ok = arith.cmpi ult, %k, {body.index(k_raw)} : index",
        f"%kc = arith.remui %k, {body.index(k_raw)} : index",
        f"%c_idx = arith.divui %kc, {body.index(kk)} : index",
        f"%rem_k = arith.remui %kc, {body.index(kk)} : index",
        f"%kh_i = arith.divui %rem_k, {body.index(kw)} : index",
        f"%kw_i = arith.remui %rem_k, {body.index(kw)} : index",
        f"%ox = arith.remui %pix, {body.index(ow)} : index",
        f"%r1 = arith.divui %pix, {body.index(ow)} : index",
        f"%oy = arith.remui %r1, {body.index(oh)} : index",
        f"%nb = arith.divui %r1, {body.index(oh)} : index",
        f"%y0 = arith.muli %oy, {body.index(sh)} : index",
        f"%yd = arith.muli %kh_i, {body.index(dh)} : index",
        "%py = arith.addi %y0, %yd : index",
        f"%x0 = arith.muli %ox, {body.index(sw)} : index",
        f"%xd = arith.muli %kw_i, {body.index(dw)} : index",
        "%px = arith.addi %x0, %xd : index",
        f"%loy = arith.cmpi uge, %py, {body.index(ph)} : index",
        f"%hiy = arith.cmpi ult, %py, {body.index(h + ph)} : index",
        "%iny = arith.andi %loy, %hiy : i1",
        f"%sy = arith.addi %py, {body.index(h - ph)} : index",
        f"%iy = arith.remui %sy, {body.index(h)} : index",
        f"%lox = arith.cmpi uge, %px, {body.index(pw)} : index",
        f"%hix = arith.cmpi ult, %px, {body.index(w + pw)} : index",
        "%inx = arith.andi %lox, %hix : i1",
        f"%sx = arith.addi %px, {body.index(w - pw)} : index",
        f"%ix = arith.remui %sx, {body.index(w)} : index",
        "%in_xy = arith.andi %iny, %inx : i1",
        "%in_b = arith.andi %k_ok, %in_xy : i1",
        f"%b_off = arith.muli %nb, {body.index(chw)} : index",
        f"%c_off = arith.muli %c_idx, {body.index(hw)} : index",
        "%bc = arith.addi %b_off, %c_off : index",
        f"%y_off = arith.muli %iy, {body.index(w)} : index",
        "%yx = arith.addi %y_off, %ix : index",
        "%addr = arith.addi %bc, %yx : index",
        f"%ld = memref.load %x[%addr] : memref<{in_total}xf32>",
        f"%v = arith.select %in_b, %ld, {body.f32(0)} : f32",
        f"memref.store %v, %col[%i] : memref<{col_total}xf32>",
    ]
    root = body.root()
    im2col_src = (
        fc.HEADER
        + f"    gpu.func @nchw_im2col_pad32(%x: memref<{in_total}xf32>, %col: memref<{col_total}xf32>, %count: index) kernel {{\n"
        + fc.indent(root, 6)
        + "      scf.for %i = %zero to %count step %one {\n"
        + fc.indent(lines, 8)
        + "      }\n"
        + fc.FOOTER
    ).encode()
    col_ws = f"ws:stem-im2col:{col_total}"
    use_cta_stem = (dh == 1 and dw == 1 and k_pad <= 1024 and k_pad % 32 == 0)
    im2col_steps = [] if use_cta_stem else [
        ("loop.parallelize", [len(root)], [min(65535, math.ceil(col_total / 256)), 256], [])
    ]
    im2col_notes: dict[str, Any] = {"stem_im2col": True}
    if use_cta_stem:
        im2col_notes["stem_im2col_cta"] = {
            "variant": "stem_im2col",
            "b": b, "ic": ic, "h": h, "w": w,
            "oh": oh, "ow": ow, "kh": kh, "kw": kw,
            "sh": sh, "sw": sw, "ph": ph, "pw": pw, "kpad": k_pad,
        }
    im2col_k = fc.kernel(
        "nchw_im2col_pad32",
        im2col_src,
        fc.flat_contract([(in_total, "in"), (col_total, "out")], col_total),
        fc.flat_witness([(in_total, "in"), (col_total, "out")]),
        im2col_steps,
        [("buffer", *x_nchw), ("buffer", col_ws, 0), ("integer", col_total)],
        im2col_notes,
    )

    # 2) Pad OIHW [OC, k_raw] -> [oc_eff, k_pad]
    wb = fc.Body()
    wlines = [
        f"%k = arith.remui %i, {wb.index(k_pad)} : index",
        f"%o = arith.divui %i, {wb.index(k_pad)} : index",
        f"%k_ok = arith.cmpi ult, %k, {wb.index(k_raw)} : index",
        f"%kc = arith.remui %k, {wb.index(k_raw)} : index",
    ]
    if oc_padded:
        wlines += [
            f"%o_ok = arith.cmpi ult, %o, {wb.index(oc)} : index",
            "%ok = arith.andi %k_ok, %o_ok : i1",
            f"%oo = arith.remui %o, {wb.index(oc)} : index",
            f"%ob = arith.muli %oo, {wb.index(k_raw)} : index",
        ]
    else:
        wlines += [
            f"%ob = arith.muli %o, {wb.index(k_raw)} : index",
        ]
    ok_ssa = "%ok" if oc_padded else "%k_ok"
    wlines += [
        "%addr = arith.addi %ob, %kc : index",
        f"%ld = memref.load %w[%addr] : memref<{w_in_total}xf32>",
        f"%v = arith.select {ok_ssa}, %ld, {wb.f32(0)} : f32",
        f"memref.store %v, %wp[%i] : memref<{w_pad_total}xf32>",
    ]
    wroot = wb.root()
    wpad_src = (
        fc.HEADER
        + f"    gpu.func @weight_pad32(%w: memref<{w_in_total}xf32>, %wp: memref<{w_pad_total}xf32>, %count: index) kernel {{\n"
        + fc.indent(wroot, 6)
        + "      scf.for %i = %zero to %count step %one {\n"
        + fc.indent(wlines, 8)
        + "      }\n"
        + fc.FOOTER
    ).encode()
    w_ws = f"ws:stem-wpad:{w_pad_total}"
    wpad_k = fc.kernel(
        "weight_pad32",
        wpad_src,
        fc.flat_contract([(w_in_total, "in"), (w_pad_total, "out")], w_pad_total),
        fc.flat_witness([(w_in_total, "in"), (w_pad_total, "out")]),
        [("loop.parallelize", [len(wroot)], [min(65535, math.ceil(w_pad_total / 256)), 256], [])],
        [("buffer", *info["b"]), ("buffer", w_ws, 0), ("integer", w_pad_total)],
        {"stem_wpad": True},
    )

    # 3) Guard-free 1x1 WGMMA Split-K (splits=1 for stem since stiles >= 98)
    eq_1x1 = conv_workload.Conv(
        b * oc_eff, oc_eff, k_pad, (oh, ow), (1, 1),
        stride=(1, 1), padding=(0, 0), dilation=(1, 1), bias=False,
    )
    src = nhwc_out_conv_source(eq_1x1, with_bias=False, tail=None)
    flat = conv_nhwc.flattened(eq_1x1)
    sig = conv_workload.Conv(
        flat.rows, flat.oc, flat.ic, flat.spatial, flat.kernel, flat.stride, flat.padding, flat.dilation, False
    )
    stiles = math.ceil(math.ceil(m / 128) / 2)
    n_oc = (oc_eff // 128) if (oc_eff >= 128 and oc_eff % 128 == 0) else 1
    tot_tiles = stiles * n_oc
    contract = dict(conv_workload.contract(sig))
    contract["schema"] = "kcert.source-contract/v2"
    contract["values"] = [
        {"argument": a, "kind": "finite-magnitude", "format": "f32", "magnitude_below_power": 56}
        for a in (0, 1)
    ]
    has_post = bool(oc_padded or g.bias or tail)
    if has_post:
        prebias_ws = f"ws:stem-prebias:{m * oc_eff}"
        conv_out = (prebias_ws, 0)
    else:
        prebias_ws = None
        conv_out = out_nhwc
    conv_k = fc.kernel(
        "conv_wgmma_nhwc_out",
        src,
        contract,
        conv_workload.witness(sig),
        [],
        [("buffer", col_ws, 0), ("buffer", w_ws, 0), ("buffer", *conv_out), ("integer", eq_1x1.rows)],
        {**g.notes(), "variant": "conv-premised", "nhwc_out": True,
         "conv_nhwc_splitk": {"variant": "conv_nhwc_splitk", "grid": min(tot_tiles, 132), "split_k": 1}},
        policy=fc.TF32_POLICY,
        premise_in_contract=False,
        emission_requires=fc.WGMMA_CONV_EMISSION,
    )
    out_ks = [im2col_k, wpad_k, conv_k]
    out_ws = {col_ws: col_total, w_ws: w_pad_total}
    if has_post and prebias_ws is not None:
        out_ws[prebias_ws] = m * oc_eff
        if oc_padded:
            out_ks.append(
                a100_nhwc_reduce_kernel(
                    g, m, oc_eff, 1, conv_out,
                    info["bias"] if g.bias else None, out_nhwc, list(tail or []),
                )
            )
        else:
            out_ks.append(
                nhwc_bias_tail_kernel(
                    conv_out,
                    info["bias"] if g.bias else None,
                    out_nhwc,
                    m,
                    oc,
                    tail=tail,
                )
            )
    return out_ks, out_ws


def _pad_oc_splitk(oc: int) -> int | None:
    """Smallest OC admitted by guard-free `conv_nhwc_splitk` (32, 64, 128, or 256..4096 multiple of 128)."""
    if oc <= 0 or oc > 4096:
        return None
    if oc <= 32:
        return 32
    if oc <= 64:
        return 64
    if oc <= 128:
        return 128
    return ((oc + 127) // 128) * 128


def nhwc_gemm_conv_ok(g: Any) -> bool:
    """Whether a 2D conv geometry `g` can run natively in NHWC via Hopper WGMMA TN GEMM
    (`conv_nhwc_splitk` with optional OC padding, or `contraction.tf32_wgmma` `"wide-pair"` / `"wide-n128-store"` / `"tma"`),
    with optional coalesced NHWC im2col + KRSC pack and fused bias/tail epilogue."""
    if len(g.spatial) != 2 or g.groups != 1:
        return False
    if min(g.stride) <= 0 or min(g.dilation) <= 0:
        return False
    if g.ic <= 0 or g.ic % 4 != 0 or g.oc < 4 or g.oc % 4 != 0:
        return False
    if g.terms <= 0 or g.terms > 16384 or g.terms % 4 != 0:
        return False
    if not all(0 <= p < s for p, s in zip(g.padding, g.spatial)):
        return False
    return True


def nhwc_out_conv_source(g: conv_workload.Conv, with_bias: bool = False, tail: list[Any] | None = None) -> bytes:
    """Emit the exact `wci_check_nhwc_recipe` MLIR source: NHWC input + KRSC weight -> NHWC output,
    with optional bias and scalar activation tail (e.g. `['relu']`)."""
    flat = conv_nhwc.flattened(g)
    if flat.bias:
        raise ValueError("bias must be passed via with_bias=True, not on g")
    text = conv_workload.source(flat).decode()
    anchor = "      %zero_float = arith.constant 0.0 : f32\n"
    old_store = f"          memref.store %sum, %output[%out_index] : memref<{flat.outputs}xf32>\n"
    dense = "          %out_index = arith.addi %out_base, %position : index\n"
    if text.count(anchor) != 1 or text.count(dense + old_store) != 1:
        raise ValueError("unexpected WGMMA convolution source template")

    views: list[tuple[str, int]] = []
    ep_consts = ""
    ep = ""
    val = "%sum"
    if with_bias:
        views.append(("conv_bias", g.oc))
        ep += f"          %bv = memref.load %conv_bias[%channel] : memref<{g.oc}xf32>\n"
        ep += "          %biased = arith.addf %sum, %bv : f32\n"
        val = "%biased"
    for op in (tail or []):
        if op == "relu":
            ep_consts += "      %ep_zero = arith.constant 0.0 : f32\n"
            ep += f"          %ep_pos = arith.cmpf ogt, {val}, %ep_zero : f32\n"
            ep += f"          %ep_relu = arith.select %ep_pos, {val}, %ep_zero : f32\n"
            val = "%ep_relu"
        else:
            raise ValueError(f"unsupported NHWC conv tail op: {op!r}")
    if not ep:
        # `wci_check_nhwc_recipe` requires a non-empty scalar epilogue before %out_index.
        ep = (
            "          %same = arith.cmpf ogt, %sum, %sum : f32\n"
            "          %stored = arith.select %same, %sum, %sum : f32\n"
        )
        val = "%stored"

    literals = (
        f"      %store_channels = arith.constant {g.oc} : index\n"
        f"      %store_capacity = arith.constant {flat.outputs} : index\n"
    )
    body = [
        "%store_column = arith.remui %out_index, %out_length : index",
        "%height_index = arith.remui %out_index, %one : index",
        "%store_row = arith.divui %out_index, %out_length : index",
        "%image = arith.divui %store_row, %store_channels : index",
        "%store_channel = arith.remui %store_row, %store_channels : index",
        "%image_base = arith.muli %image, %out_length : index",
        "%pixel = arith.addi %image_base, %store_column : index",
        "%pixel_base = arith.muli %pixel, %store_channels : index",
        "%address_raw = arith.addi %pixel_base, %store_channel : index",
        "%store_address = arith.remui %address_raw, %store_capacity : index",
        "%height_ok = arith.cmpi ult, %height_index, %one : index",
        "%column_ok = arith.cmpi ult, %store_column, %out_length : index",
        "%live = arith.andi %height_ok, %column_ok : i1",
        "scf.if %live {",
        f"  memref.store {val}, %output[%store_address] : memref<{flat.outputs}xf32>",
        "  scf.yield",
        "} else {",
        "  scf.yield",
        "}",
    ]
    sig_old = f"%weight: memref<{flat.weights}xf32>, %output:"
    sig_new = (
        f"%weight: memref<{flat.weights}xf32>, "
        + "".join(f"%{nm}: memref<{sz}xf32>, " for nm, sz in views)
        + "%output:"
    )
    text = text.replace(sig_old, sig_new)
    return (
        text.replace(anchor, anchor + ep_consts + literals)
        .replace(dense + old_store, ep + dense + "".join("          " + line + "\n" for line in body))
        .encode()
    )


def round_tf32_rna_kernel(src: tuple[str, int], dst: tuple[str, int], total: int) -> Any:
    """Round FP32 tensor to TF32-RNA so guarded `conv` never trips the scalar fallback."""
    import family_conv as fc  # type: ignore

    block = 256
    grid = min(65535, math.ceil(total / block))
    source = f"""module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @round_tf32_rna(%src: memref<{total}xf32>, %dst: memref<{total}xf32>, %count: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %magnitude = arith.constant 2147483647 : i32
      %infinity = arith.constant 2139095040 : i32
      %half = arith.constant 4096 : i32
      %keep = arith.constant -8192 : i32
      %canonical = arith.constant 2143289344 : i32
      scf.for %i = %zero to %count step %one {{
        %x = memref.load %src[%i] : memref<{total}xf32>
        %xb = arith.bitcast %x : f32 to i32
        %xm = arith.andi %xb, %magnitude : i32
        %xn = arith.cmpi ugt, %xm, %infinity : i32
        %xa = arith.addi %xb, %half : i32
        %xk = arith.andi %xa, %keep : i32
        %xs = arith.select %xn, %canonical, %xk : i32
        %xr = arith.bitcast %xs : i32 to f32
        memref.store %xr, %dst[%i] : memref<{total}xf32>
      }}
      gpu.return
    }}
  }}
}}
""".encode()
    sizes = [(total, "in"), (total, "out")]
    steps = [("loop.parallelize", [7], [grid, block], [])]
    if total % 4 == 0:
        steps = [("loop.vectorize", [7], [4], []), ("loop.parallelize", [7], [min(65535, math.ceil((total // 4) / block)), block], [])]
    return fc.kernel(
        "round_tf32_rna",
        source,
        fc.flat_contract(sizes, total),
        fc.flat_witness(sizes),
        steps,
        [("buffer", *src), ("buffer", *dst), ("integer", total)],
        {"round_tf32_rna": True},
    )


def _choose_split_k(
    stiles: int,
    nst: int,
    max_ctas: int = 132,
    min_chunks_per_cta: int = 4,
    min_tiles: int = 64,
) -> int:
    """Choose K-split factor dividing `nst` to saturate GH200's 132 SMs when spatial super-tiles are few."""
    if stiles <= 0 or stiles >= min_tiles:
        return 1
    max_s = min(1024, max_ctas // stiles)
    best = 1
    for s in range(2, max_s + 1):
        if nst % s == 0 and (nst // s) >= min_chunks_per_cta:
            best = s
    return best


def _select_splitk_tile(
    out_pixels: int,
    oc: int,
    nst: int,
    *,
    force_tile_m64: bool = False,
) -> tuple[int, int, int, int, int]:
    """Choose `(tile_m, tile_oc, tot_tiles, sk_grid, splits)` for guard-free NHWC WGMMA Split-K."""
    stiles_256 = math.ceil(math.ceil(out_pixels / 128) / 2)
    n_oc_128 = (oc // 128) if (oc >= 128 and oc % 128 == 0) else 1
    tot_256 = stiles_256 * n_oc_128
    if force_tile_m64 or tot_256 < 96:
        tile_m = 64
        stiles_64 = math.ceil(out_pixels / 64)
        if oc >= 128 and oc % 64 == 0 and stiles_64 * (oc // 128) < 120:
            tile_oc = 64
        elif oc >= 128 and oc % 128 == 0:
            tile_oc = 128
        else:
            tile_oc = oc
        tot_tiles = stiles_64 * (oc // tile_oc)
        splits = _choose_split_k(tot_tiles, nst, max_ctas=264, min_chunks_per_cta=4, min_tiles=96)
        sk_grid = min(tot_tiles, 264)
        return tile_m, tile_oc, tot_tiles, sk_grid, splits
    tile_m = 256
    tile_oc = 128 if (oc >= 128 and oc % 128 == 0) else oc
    splits = _choose_split_k(tot_256, nst, max_ctas=132, min_chunks_per_cta=4, min_tiles=64)
    sk_grid = min(tot_256, 132)
    return tile_m, tile_oc, tot_256, sk_grid, splits


def _align16_contract(contract: dict[str, Any], buffers: list[tuple[str, int]]) -> dict[str, Any]:
    """Upgrade contract alignment to 16 bytes for every buffer whose element offset is a multiple of 4."""
    out = dict(contract)
    out["buffers"] = [
        {**b, "alignment": 16} if (int(b["argument"]) < len(buffers) and int(buffers[int(b["argument"])][1]) % 4 == 0) else b
        for b in contract.get("buffers", [])
    ]
    return out


def _par_vec4_steps(site: int, total: int, block: int = 256) -> list[tuple[str, list[int], list[int], list[str]]]:
    """Parallelize over 4-element packets then apply width-4 loop.vectorize (emits LDG.128 / STG.128)."""
    grid = max(1, min(65535, math.ceil((total // 4) / block)))
    return [
        ("loop.parallelize", [site], [grid, block], []),
        ("loop.vectorize", [site + 7], [4], []),
    ]


def nhwc_bias_tail_kernel(
    src: tuple[str, int],
    bias: tuple[str, int] | None,
    dst: tuple[str, int],
    pixels: int,
    oc: int,
    tail: list[Any] | None = None,
) -> Any:
    """Apply NHWC per-channel bias and/or ReLU tail after a bias-free Split-K WGMMA conv."""
    import family_conv as fc  # type: ignore

    total = int(pixels) * int(oc)
    block = 256
    grid = min(65535, math.ceil(total / block))
    has_relu = bool(tail and "relu" in tail)
    vec4 = (
        total % 4 == 0 and int(oc) % 4 == 0
        and int(src[1]) % 4 == 0 and int(dst[1]) % 4 == 0
        and (bias is None or int(bias[1]) % 4 == 0)
    )
    if bias is not None:
        sig_args = f"%src: memref<{total}xf32>, %bias: memref<{oc}xf32>, %dst: memref<{total}xf32>, %count: index"
        sizes = [(total, "in"), (oc, "in"), (total, "out")]
        bufs = [src, bias, dst]
        args = [("buffer", *src), ("buffer", *bias), ("buffer", *dst), ("integer", total)]
        if vec4:
            consts = [
                "      %zero = arith.constant 0 : index",
                "      %one = arith.constant 1 : index",
                "      %c4 = arith.constant 4 : index",
                f"      %cOC4 = arith.constant {int(oc) // 4} : index",
            ]
            body_lines = [
                "        %g4 = arith.divui %i, %c4 : index",
                "        %l4 = arith.remui %i, %c4 : index",
                "        %cp = arith.remui %g4, %cOC4 : index",
                "        %cbase = arith.muli %cp, %c4 : index",
                "        %c = arith.addi %cbase, %l4 : index",
                f"        %x = memref.load %src[%i] : memref<{total}xf32>",
                f"        %b = memref.load %bias[%c] : memref<{oc}xf32>",
                "        %v0 = arith.addf %x, %b : f32",
            ]
            loop_site = 4
        else:
            body_lines = [
                f"        %c = arith.remui %i, %cOC : index",
                f"        %x = memref.load %src[%i] : memref<{total}xf32>",
                f"        %b = memref.load %bias[%c] : memref<{oc}xf32>",
                f"        %v0 = arith.addf %x, %b : f32",
            ]
            consts = [
                "      %zero = arith.constant 0 : index",
                "      %one = arith.constant 1 : index",
                f"      %cOC = arith.constant {oc} : index",
            ]
            loop_site = 3
    else:
        sig_args = f"%src: memref<{total}xf32>, %dst: memref<{total}xf32>, %count: index"
        sizes = [(total, "in"), (total, "out")]
        bufs = [src, dst]
        args = [("buffer", *src), ("buffer", *dst), ("integer", total)]
        body_lines = [
            f"        %v0 = memref.load %src[%i] : memref<{total}xf32>",
        ]
        consts = [
            "      %zero = arith.constant 0 : index",
            "      %one = arith.constant 1 : index",
        ]
        loop_site = 2
    if has_relu:
        consts.append("      %zf = arith.constant 0x00000000 : f32")
        loop_site += 1
        body_lines.append("        %pos = arith.cmpf ogt, %v0, %zf : f32")
        body_lines.append("        %v1 = arith.select %pos, %v0, %zf : f32")
        out_ssa = "%v1"
    else:
        out_ssa = "%v0"
    body_lines.append(f"        memref.store {out_ssa}, %dst[%i] : memref<{total}xf32>")
    source = (
        "module attributes {gpu.container_module} {\n"
        "  gpu.module @device {\n"
        f"    gpu.func @nhwc_bias_tail({sig_args}) kernel {{\n"
        + "\n".join(consts) + "\n"
        "      scf.for %i = %zero to %count step %one {\n"
        + "\n".join(body_lines) + "\n"
        "      }\n"
        "      gpu.return\n"
        "    }\n"
        "  }\n"
        "}\n"
    ).encode()
    contract = fc.flat_contract(sizes, total)
    if vec4:
        contract = _align16_contract(contract, bufs)
        if bias is None:
            steps = [("loop.vectorize", [loop_site], [4], []), ("loop.parallelize", [loop_site], [max(1, min(65535, math.ceil((total // 4) / block))), block], [])]
        else:
            steps = _par_vec4_steps(loop_site, total, block)
    else:
        steps = [("loop.parallelize", [loop_site], [grid, block], [])]
    return fc.kernel(
        "nhwc_bias_tail",
        source,
        contract,
        fc.flat_witness(sizes),
        steps,
        args,
        {"nhwc_bias_tail": True, "oc": int(oc), "relu": has_relu},
    )


def nhwc_conv_kernels(
    g: Any,
    info: dict[str, Any],
    x_nhwc: tuple[str, int],
    out_nhwc: tuple[str, int],
    tail: list[Any] | None = None,
    grid: int = 132,
    variant: str | None = None,
    x_is_rounded: bool = False,
) -> tuple[list[Any], dict[str, int]]:
    """Build [optional round_tf32_rna, pack_krsc, conv_wgmma_nhwc_out] operating natively on NHWC activations."""
    import family_conv as fc  # type: ignore

    stride_ok = 1 <= g.stride[0] <= 8 and 1 <= g.stride[1] <= 8
    oc_eff = _pad_oc_splitk(int(g.oc)) if stride_ok else int(g.oc)
    if oc_eff is None:
        oc_eff = int(g.oc)
    oc_padded = (oc_eff != int(g.oc))
    if variant is None:
        is_tiled_oc = (stride_ok and oc_eff >= 256 and oc_eff % 128 == 0 and oc_eff <= 4096)
        variant = "conv-premised" if (stride_ok and (oc_eff in (32, 64, 128) or is_tiled_oc)) else "conv"

    full = conv_workload.Conv(
        g.batch * oc_eff,
        oc_eff,
        g.ic,
        g.spatial,
        g.kernel,
        stride=g.stride,
        padding=g.padding,
        dilation=g.dilation,
        bias=False,
    )
    pre_ks: list[Any] = []
    extra_ws: dict[str, int] = {}
    conv_x = x_nhwc
    if variant == "conv" and not x_is_rounded and not x_nhwc[0].startswith("ws:nhwc:"):
        rna_ws = f"ws:conv-nhwc-rna:{g.inputs}"
        pre_ks.append(round_tf32_rna_kernel(x_nhwc, (rna_ws, 0), g.inputs))
        extra_ws[rna_ws] = g.inputs
        conv_x = (rna_ws, 0)
    if tuple(g.kernel) == (1, 1) and not oc_padded:
        # For 1x1 convs, OIHW [OC, IC, 1, 1] is already identical to KRSC [OC, 1, 1, IC].
        w_buf = info["b"]
    elif oc_padded:
        w_ws = f"ws:conv-nhwc-krsc:{oc_eff * g.terms}"
        pre_ks.append(a100_krsc_kernel(g, oc_eff, info["b"], (w_ws, 0)))
        extra_ws[w_ws] = int(oc_eff * g.terms)
        w_buf = (w_ws, 0)
    else:
        w_ws = f"ws:conv-nhwc-krsc:{g.weights}"
        use_plain_krsc = (variant == "conv-premised")
        krsc_src = conv_nhwc.weight_source(full) if use_plain_krsc else l1_wgmma_conv.krsc_source(full)
        krsc_loop_site = 5 if use_plain_krsc else l1_wgmma_conv.krsc_site()
        use_smem_krsc = (
            use_plain_krsc and g.ic >= 32 and g.ic % 32 == 0
            and 2 <= full.taps <= 16 and (g.oc * (g.ic // 32)) % 4 == 0
        )
        krsc_steps = [] if use_smem_krsc else [
            ("loop.parallelize", [krsc_loop_site], [l1_wgmma_conv.parallel_grid(full.weights), l1_wgmma_conv.BLOCK], [])
        ]
        krsc_notes = (
            {"krsc_pack_smem": {"variant": "krsc_pack", "oc": int(g.oc), "ic": int(g.ic), "taps": int(full.taps)}}
            if use_smem_krsc else {}
        )
        pack = fc.kernel(
            "conv_wgmma_krsc",
            krsc_src,
            conv_nhwc.copy_contract(full.weights),
            conv_nhwc.copy_witness(full.weights),
            krsc_steps,
            [("buffer", *info["b"]), ("buffer", w_ws, 0)],
            krsc_notes,
        )
        pre_ks.append(pack)
        extra_ws[w_ws] = g.weights
        w_buf = (w_ws, 0)
    out_pixels = int(g.batch * g.out[0] * g.out[1])
    ch = 32 if g.ic % 32 == 0 else 16
    nst = g.kernel[0] * g.kernel[1] * (g.ic // ch)
    is_strided = tuple(g.stride) != (1, 1)
    ic_mod16 = (g.ic % 32 != 0)
    tile_m, tile_oc, tot_tiles, sk_grid, splits = _select_splitk_tile(out_pixels, oc_eff, nst, force_tile_m64=is_strided)
    n_oc = oc_eff // tile_oc
    want_splitk = (variant == "conv-premised" and (oc_padded or splits >= 2 or n_oc >= 2 or tile_m == 64 or is_strided or ic_mod16))
    split_bias_tail = bool(oc_padded or (want_splitk and (g.bias or tail)))
    conv_has_bias = bool(g.bias) and not split_bias_tail
    conv_tail = None if split_bias_tail else tail
    if split_bias_tail:
        prebias_ws = f"ws:conv-nhwc-prebias:{out_pixels * oc_eff}"
        extra_ws[prebias_ws] = out_pixels * oc_eff
        conv_out = (prebias_ws, 0)
    else:
        conv_out = out_nhwc
    src = nhwc_out_conv_source(full, with_bias=conv_has_bias, tail=conv_tail)
    flat = conv_nhwc.flattened(full)
    sig = conv_workload.Conv(
        flat.rows, flat.oc, flat.ic, flat.spatial, flat.kernel, flat.stride, flat.padding, flat.dilation, conv_has_bias
    )
    args: list[tuple[Any, ...]] = [("buffer", *conv_x), ("buffer", *w_buf)]
    if conv_has_bias:
        args.append(("buffer", *info["bias"]))
    args += [("buffer", *conv_out), ("integer", full.rows)]
    if not (variant == "conv-premised" and not conv_has_bias and not conv_tail):
        splits = 1
    use_splitk_emitter = (variant == "conv-premised" and not conv_has_bias and not conv_tail and (oc_padded or splits >= 2 or n_oc >= 2 or tile_m == 64 or is_strided or ic_mod16))
    contract = conv_workload.contract(sig)
    notes: dict[str, Any] = {**g.notes(), "variant": variant, "grid": grid, "nhwc_out": True, "tail": list(conv_tail or [])}
    steps: list[tuple[Any, ...]] = [(l1_wgmma_conv.PASS, [], [grid], [variant])]
    if use_splitk_emitter:
        contract = dict(contract)
        contract["schema"] = "kcert.source-contract/v2"
        contract["values"] = [
            {"argument": a, "kind": "finite-magnitude", "format": "f32", "magnitude_below_power": 56}
            for a in (0, 1)
        ]
        sk_note: dict[str, Any] = {
            "variant": "conv_nhwc_splitk",
            "grid": sk_grid,
            "split_k": splits,
            "tile_m": tile_m,
            "tile_oc": tile_oc,
        }
        if g.stride[1] > 1:
            sk_note["stride_w"] = int(g.stride[1])
        if splits >= 2:
            sk_note["workspace_name"] = f"conv_nhwc_splitk_{splits * out_pixels * oc_eff}"
            sk_note["workspace_words"] = splits * out_pixels * oc_eff
        notes["conv_nhwc_splitk"] = sk_note
        steps = []
    conv = fc.kernel(
        "conv_wgmma_nhwc_out",
        src,
        contract,
        conv_workload.witness(sig),
        steps,
        args,
        notes,
        policy=fc.TF32_POLICY,
        premise_in_contract=False,
        emission_requires=fc.WGMMA_CONV_EMISSION,
    )
    post_ks: list[Any] = []
    if split_bias_tail:
        if oc_padded:
            post_ks.append(
                a100_nhwc_reduce_kernel(
                    g, out_pixels, oc_eff, 1, conv_out,
                    info["bias"] if g.bias else None, out_nhwc, list(tail or []),
                )
            )
        else:
            post_ks.append(
                nhwc_bias_tail_kernel(
                    conv_out,
                    info["bias"] if g.bias else None,
                    out_nhwc,
                    out_pixels,
                    g.oc,
                    tail=tail,
                )
            )
    return pre_ks + [conv] + post_ks, extra_ws


def nhwc_im2col_kernel(
    g: Any,
    x_nhwc: tuple[str, int],
    col_nhwc: tuple[str, int],
    *,
    narrow: bool = False,
    rows: int | None = None,
) -> Any:
    """Coalesced NHWC im2col: [B, H, W, IC] -> [rows, KH*KW*IC] (or [rows, IC] subsample for 1x1 strided).
    Rows past B*OH*OW wrap batch modulo B (matching `a100_nhwc_im2col_kernel`) so no extra pad launch is needed."""
    import family_conv as fc  # type: ignore

    b = int(g.batch)
    ic = int(g.ic)
    h, w = int(g.spatial[0]), int(g.spatial[1])
    oh, ow = int(g.out[0]), int(g.out[1])
    kh, kw = int(g.kernel[0]), int(g.kernel[1])
    sh, sw = int(g.stride[0]), int(g.stride[1])
    ph, pw = int(g.padding[0]), int(g.padding[1])
    dh, dw = int(g.dilation[0]), int(g.dilation[1])
    m_rows = int(rows) if rows is not None else b * oh * ow
    in_total = b * h * w * ic
    out_total = m_rows * kh * kw * ic
    block = 256
    grid = min(65535, math.ceil(out_total / block))

    body = fc.Body()
    vec4 = (
        ic % 4 == 0 and out_total % 4 == 0
        and int(x_nhwc[1]) % 4 == 0 and int(col_nhwc[1]) % 4 == 0
    )
    if vec4:
        lines = [
            f"%g4 = arith.divui %i, {body.index(4)} : index",
            f"%l4 = arith.remui %i, {body.index(4)} : index",
            f"%cp = arith.remui %g4, {body.index(ic // 4)} : index",
            f"%cbase = arith.muli %cp, {body.index(4)} : index",
            f"%r0 = arith.divui %g4, {body.index(ic // 4)} : index",
        ]
    else:
        cast, i = _narrow_index(narrow)
        lines = cast + [
            f"%ic = arith.remui {i}, {body.index(ic)} : index",
            f"%r0 = arith.divui {i}, {body.index(ic)} : index",
        ]
    if kh == 1 and kw == 1:
        lines += [
            f"%ox = arith.remui %r0, {body.index(ow)} : index",
            f"%r1 = arith.divui %r0, {body.index(ow)} : index",
            f"%oy = arith.remui %r1, {body.index(oh)} : index",
            f"%nb_raw = arith.divui %r1, {body.index(oh)} : index",
            f"%nb = arith.remui %nb_raw, {body.index(b)} : index",
            f"%py = arith.muli %oy, {body.index(sh)} : index",
            f"%px = arith.muli %ox, {body.index(sw)} : index",
        ]
    else:
        lines += [
            f"%kw_i = arith.remui %r0, {body.index(kw)} : index",
            f"%r1 = arith.divui %r0, {body.index(kw)} : index",
            f"%kh_i = arith.remui %r1, {body.index(kh)} : index",
            f"%r2 = arith.divui %r1, {body.index(kh)} : index",
            f"%ox = arith.remui %r2, {body.index(ow)} : index",
            f"%r3 = arith.divui %r2, {body.index(ow)} : index",
            f"%oy = arith.remui %r3, {body.index(oh)} : index",
            f"%nb_raw = arith.divui %r3, {body.index(oh)} : index",
            f"%nb = arith.remui %nb_raw, {body.index(b)} : index",
            f"%y0 = arith.muli %oy, {body.index(sh)} : index",
            f"%yd = arith.muli %kh_i, {body.index(dh)} : index",
            "%py = arith.addi %y0, %yd : index",
            f"%x0 = arith.muli %ox, {body.index(sw)} : index",
            f"%xd = arith.muli %kw_i, {body.index(dw)} : index",
            "%px = arith.addi %x0, %xd : index",
        ]
    if ph > 0:
        lines += [
            f"%loy = arith.cmpi uge, %py, {body.index(ph)} : index",
            f"%hiy = arith.cmpi ult, %py, {body.index(h + ph)} : index",
            "%iny = arith.andi %loy, %hiy : i1",
            f"%sy = arith.addi %py, {body.index(h - ph)} : index",
            f"%iy = arith.remui %sy, {body.index(h)} : index",
        ]
    else:
        lines += [
            f"%iny = arith.cmpi ult, %py, {body.index(h)} : index",
            f"%iy = arith.remui %py, {body.index(h)} : index",
        ]
    if pw > 0:
        lines += [
            f"%lox = arith.cmpi uge, %px, {body.index(pw)} : index",
            f"%hix = arith.cmpi ult, %px, {body.index(w + pw)} : index",
            "%inx = arith.andi %lox, %hix : i1",
            f"%sx = arith.addi %px, {body.index(w - pw)} : index",
            f"%ix = arith.remui %sx, {body.index(w)} : index",
        ]
    else:
        lines += [
            f"%inx = arith.cmpi ult, %px, {body.index(w)} : index",
            f"%ix = arith.remui %px, {body.index(w)} : index",
        ]
    lines += [
        "%in_b = arith.andi %iny, %inx : i1",
        f"%bh = arith.muli %nb, {body.index(h)} : index",
        "%bhi = arith.addi %bh, %iy : index",
        f"%bhw = arith.muli %bhi, {body.index(w)} : index",
        "%pix = arith.addi %bhw, %ix : index",
        f"%pc = arith.muli %pix, {body.index(ic)} : index",
        *(
            ["%pbase = arith.addi %pc, %cbase : index", "%addr = arith.addi %pbase, %l4 : index"]
            if vec4 else
            ["%addr = arith.addi %pc, %ic : index"]
        ),
        f"%ld = memref.load %x[%addr] : memref<{in_total}xf32>",
        f"%v = arith.select %in_b, %ld, {body.f32(0)} : f32",
        f"memref.store %v, %col[%i] : memref<{out_total}xf32>",
    ]
    root = body.root()
    source = (
        fc.HEADER
        + f"    gpu.func @nhwc_im2col(%x: memref<{in_total}xf32>, %col: memref<{out_total}xf32>, %count: index) kernel {{\n"
        + fc.indent(root, 6)
        + "      scf.for %i = %zero to %count step %one {\n"
        + fc.indent(lines, 8)
        + "      }\n"
        + fc.FOOTER
    )
    sizes = [(in_total, "in"), (out_total, "out")]
    contract = fc.flat_contract(sizes, out_total)
    if vec4:
        contract = _align16_contract(contract, [x_nhwc, col_nhwc])
        steps = _par_vec4_steps(len(root), out_total, block)
    else:
        steps = [("loop.parallelize", [len(root)], [grid, block], [])]
    return fc.kernel(
        "nhwc_im2col",
        source.encode(),
        contract,
        fc.flat_witness(sizes),
        steps,
        [("buffer", *x_nhwc), ("buffer", *col_nhwc), ("integer", out_total)],
        {"nhwc_im2col": True},
    )


def nhwc_im2col_pad32_kernel(
    g: Any,
    k_pad: int,
    x_nhwc: tuple[str, int],
    col_nhwc: tuple[str, int],
) -> Any:
    """Coalesced NHWC im2col with K zero-padded to `k_pad` (multiple of 32):
    [B, H, W, IC] -> [B*OH*OW, k_pad]. Avoids slow 1-warpgroup TMA GEMM when terms % 32 != 0."""
    import family_conv as fc  # type: ignore

    b, ic = int(g.batch), int(g.ic)
    h, w = int(g.spatial[0]), int(g.spatial[1])
    oh, ow = int(g.out[0]), int(g.out[1])
    kh, kw = int(g.kernel[0]), int(g.kernel[1])
    sh, sw = int(g.stride[0]), int(g.stride[1])
    ph, pw = int(g.padding[0]), int(g.padding[1])
    dh, dw = int(g.dilation[0]), int(g.dilation[1])
    k_raw = int(g.terms)
    in_total = b * h * w * ic
    out_total = b * oh * ow * k_pad
    block = 256
    grid = min(65535, math.ceil(out_total / block))

    body = fc.Body()
    vec4 = (
        ic % 4 == 0 and k_pad % 4 == 0 and k_raw % 4 == 0 and out_total % 4 == 0
        and int(x_nhwc[1]) % 4 == 0 and int(col_nhwc[1]) % 4 == 0
    )
    if vec4:
        lines = [
            f"%g4 = arith.divui %i, {body.index(4)} : index",
            f"%l4 = arith.remui %i, {body.index(4)} : index",
            f"%k4 = arith.remui %g4, {body.index(k_pad // 4)} : index",
            f"%pix = arith.divui %g4, {body.index(k_pad // 4)} : index",
            f"%k_ok = arith.cmpi ult, %k4, {body.index(k_raw // 4)} : index",
            f"%kc4 = arith.remui %k4, {body.index(k_raw // 4)} : index",
            f"%cp = arith.remui %kc4, {body.index(ic // 4)} : index",
            f"%cbase = arith.muli %cp, {body.index(4)} : index",
            f"%r0 = arith.divui %kc4, {body.index(ic // 4)} : index",
        ]
    else:
        cast, i = _narrow_index(True)
        lines = cast + [
            f"%k = arith.remui {i}, {body.index(k_pad)} : index",
            f"%pix = arith.divui {i}, {body.index(k_pad)} : index",
            f"%k_ok = arith.cmpi ult, %k, {body.index(k_raw)} : index",
            f"%kc = arith.remui %k, {body.index(k_raw)} : index",
            f"%ic = arith.remui %kc, {body.index(ic)} : index",
            f"%r0 = arith.divui %kc, {body.index(ic)} : index",
        ]
    if kh == 1 and kw == 1 and sh == 1 and sw == 1 and ph == 0 and pw == 0:
        lines += [
            f"%pc = arith.muli %pix, {body.index(ic)} : index",
            *(
                ["%pbase = arith.addi %pc, %cbase : index", "%addr = arith.addi %pbase, %l4 : index"]
                if vec4 else
                ["%addr = arith.addi %pc, %ic : index"]
            ),
            f"%ld = memref.load %x[%addr] : memref<{in_total}xf32>",
            f"%v = arith.select %k_ok, %ld, {body.f32(0)} : f32",
            f"memref.store %v, %col[%i] : memref<{out_total}xf32>",
        ]
    else:
        lines += [
            f"%kw_i = arith.remui %r0, {body.index(kw)} : index",
            f"%kh_i = arith.divui %r0, {body.index(kw)} : index",
            f"%ox = arith.remui %pix, {body.index(ow)} : index",
            f"%r1 = arith.divui %pix, {body.index(ow)} : index",
            f"%oy = arith.remui %r1, {body.index(oh)} : index",
            f"%nb = arith.divui %r1, {body.index(oh)} : index",
            f"%y0 = arith.muli %oy, {body.index(sh)} : index",
            f"%yd = arith.muli %kh_i, {body.index(dh)} : index",
            "%py = arith.addi %y0, %yd : index",
            f"%x0 = arith.muli %ox, {body.index(sw)} : index",
            f"%xd = arith.muli %kw_i, {body.index(dw)} : index",
            "%px = arith.addi %x0, %xd : index",
        ]
        if ph > 0:
            lines += [
                f"%loy = arith.cmpi uge, %py, {body.index(ph)} : index",
                f"%hiy = arith.cmpi ult, %py, {body.index(h + ph)} : index",
                "%iny = arith.andi %loy, %hiy : i1",
                f"%sy = arith.addi %py, {body.index(h - ph)} : index",
                f"%iy = arith.remui %sy, {body.index(h)} : index",
            ]
        else:
            lines += [
                f"%iny = arith.cmpi ult, %py, {body.index(h)} : index",
                f"%iy = arith.remui %py, {body.index(h)} : index",
            ]
        if pw > 0:
            lines += [
                f"%lox = arith.cmpi uge, %px, {body.index(pw)} : index",
                f"%hix = arith.cmpi ult, %px, {body.index(w + pw)} : index",
                "%inx = arith.andi %lox, %hix : i1",
                f"%sx = arith.addi %px, {body.index(w - pw)} : index",
                f"%ix = arith.remui %sx, {body.index(w)} : index",
            ]
        else:
            lines += [
                f"%inx = arith.cmpi ult, %px, {body.index(w)} : index",
                f"%ix = arith.remui %px, {body.index(w)} : index",
            ]
        lines += [
            "%in_xy = arith.andi %iny, %inx : i1",
            "%in_b = arith.andi %k_ok, %in_xy : i1",
            f"%bh = arith.muli %nb, {body.index(h)} : index",
            "%bhi = arith.addi %bh, %iy : index",
            f"%bhw = arith.muli %bhi, {body.index(w)} : index",
            "%in_pix = arith.addi %bhw, %ix : index",
            f"%pc = arith.muli %in_pix, {body.index(ic)} : index",
            *(
                ["%pbase = arith.addi %pc, %cbase : index", "%addr = arith.addi %pbase, %l4 : index"]
                if vec4 else
                ["%addr = arith.addi %pc, %ic : index"]
            ),
            f"%ld = memref.load %x[%addr] : memref<{in_total}xf32>",
            f"%v = arith.select %in_b, %ld, {body.f32(0)} : f32",
            f"memref.store %v, %col[%i] : memref<{out_total}xf32>",
        ]
    root = body.root()
    source = (
        fc.HEADER
        + f"    gpu.func @nhwc_im2col_pad32(%x: memref<{in_total}xf32>, %col: memref<{out_total}xf32>, %count: index) kernel {{\n"
        + fc.indent(root, 6)
        + "      scf.for %i = %zero to %count step %one {\n"
        + fc.indent(lines, 8)
        + "      }\n"
        + fc.FOOTER
    )
    sizes = [(in_total, "in"), (out_total, "out")]
    contract = fc.flat_contract(sizes, out_total)
    if vec4:
        contract = _align16_contract(contract, [x_nhwc, col_nhwc])
        steps = _par_vec4_steps(len(root), out_total, block)
    else:
        steps = [("loop.parallelize", [len(root)], [grid, block], [])]
    return fc.kernel(
        "nhwc_im2col_pad32",
        source.encode(),
        contract,
        fc.flat_witness(sizes),
        steps,
        [("buffer", *x_nhwc), ("buffer", *col_nhwc), ("integer", out_total)],
        {"nhwc_im2col": True, "k_pad": k_pad},
    )


def krsc_pad32_kernel(
    g: Any,
    n_pad: int,
    k_pad: int,
    w: tuple[str, int],
    out: tuple[str, int],
) -> Any:
    """Pack OIHW [OC, IC, taps] -> KRSC [n_pad, k_pad] with zeros for oc >= OC or k >= terms."""
    import family_conv as fc  # type: ignore

    body = fc.Body()
    n_w = int(g.weights)
    k_raw = int(g.terms)
    taps = int(g.taps)
    total = int(n_pad * k_pad)
    cast, i = _narrow_index(True)
    lines = cast + [
        f"%k = arith.remui {i}, {body.index(k_pad)} : index",
        f"%o = arith.divui {i}, {body.index(k_pad)} : index",
        f"%k_ok = arith.cmpi ult, %k, {body.index(k_raw)} : index",
        f"%kc = arith.remui %k, {body.index(k_raw)} : index",
        f"%c = arith.remui %kc, {body.index(g.ic)} : index",
        f"%tap = arith.divui %kc, {body.index(g.ic)} : index",
    ]
    if n_pad != g.oc:
        lines += [
            f"%o_ok = arith.cmpi ult, %o, {body.index(g.oc)} : index",
            "%live = arith.andi %k_ok, %o_ok : i1",
            f"%oo = arith.remui %o, {body.index(g.oc)} : index",
        ]
        channel = "%oo"
        live = "%live"
    else:
        channel = "%o"
        live = "%k_ok"
    lines += [
        f"%oi = arith.muli {channel}, {body.index(g.ic)} : index",
        "%oc = arith.addi %oi, %c : index",
        f"%ot = arith.muli %oc, {body.index(taps)} : index",
        "%addr = arith.addi %ot, %tap : index",
        f"%wl = memref.load %w[%addr] : memref<{n_w}xf32>",
        f"%ws = arith.select {live}, %wl, {body.f32(0)} : f32",
        f"memref.store %ws, %out[%i] : memref<{total}xf32>",
    ]
    return _flat_kernel("conv_krsc_pad32", body, lines, [("w", n_w, "in"), ("out", total, "out")], [w, out], total, {"n": n_pad, "k": k_pad})


def nhwc_gemm_conv_kernels(
    g: Any,
    info: dict[str, Any],
    x_nhwc: tuple[str, int],
    out_nhwc: tuple[str, int],
    tail: list[Any] | None = None,
) -> tuple[list[Any], dict[str, int]]:
    """Lower a general NHWC 2D conv via [nhwc_im2col(_pad32), optional pack_krsc(_pad32), guard-free OC-tiled 1x1 WGMMA Split-K]
    plus optional fused bias/tail/slice epilogue."""
    import family_conv as fc  # type: ignore
    from bench.kernelbench.l1.gemm.tf32_wgmma.workload import Tf32Shape

    tail_list = list(tail or [])
    m = int(g.batch * g.out[0] * g.out[1])
    n = int(g.oc)
    k = int(g.terms)
    pre_ks: list[Any] = []
    extra_ws: dict[str, int] = {}

    is_unit_1x1 = tuple(g.kernel) == (1, 1) and tuple(g.stride) == (1, 1) and tuple(g.padding) == (0, 0)
    k_pad = ((k + 31) // 32) * 32
    n_splitk = _pad_oc_splitk(n) if k_pad <= 18432 else None
    if n_splitk is not None:
        if k_pad == k:
            if is_unit_1x1:
                a_buf = x_nhwc
            else:
                col_ws = f"ws:conv-nhwc-im2col:{m * k}"
                pre_ks.append(nhwc_im2col_kernel(g, x_nhwc, (col_ws, 0), narrow=True))
                extra_ws[col_ws] = m * k
                a_buf = (col_ws, 0)
            if tuple(g.kernel) == (1, 1) and n_splitk == n:
                b_buf = info["b"]
            elif n_splitk != n:
                w_ws = f"ws:conv-nhwc-krsc:{n_splitk * k}"
                pre_ks.append(a100_krsc_kernel(g, n_splitk, info["b"], (w_ws, 0)))
                extra_ws[w_ws] = n_splitk * k
                b_buf = (w_ws, 0)
            else:
                full = conv_workload.Conv(
                    g.batch * g.oc, g.oc, g.ic, g.spatial, g.kernel,
                    stride=g.stride, padding=g.padding, dilation=g.dilation, bias=False,
                )
                w_ws = f"ws:conv-nhwc-krsc:{g.weights}"
                pre_ks.append(
                    fc.kernel(
                        "conv_wgmma_krsc",
                        l1_wgmma_conv.krsc_source(full),
                        conv_nhwc.copy_contract(full.weights),
                        conv_nhwc.copy_witness(full.weights),
                        [("loop.parallelize", [l1_wgmma_conv.krsc_site()], [l1_wgmma_conv.parallel_grid(full.weights), l1_wgmma_conv.BLOCK], [])],
                        [("buffer", *info["b"]), ("buffer", w_ws, 0)],
                        {},
                    )
                )
                extra_ws[w_ws] = g.weights
                b_buf = (w_ws, 0)
        else:
            col_ws = f"ws:conv-nhwc-im2col-p32:{m * k_pad}"
            pre_ks.append(nhwc_im2col_pad32_kernel(g, k_pad, x_nhwc, (col_ws, 0)))
            extra_ws[col_ws] = m * k_pad
            a_buf = (col_ws, 0)
            w_ws = f"ws:conv-nhwc-krsc-p32:{n_splitk * k_pad}"
            pre_ks.append(krsc_pad32_kernel(g, n_splitk, k_pad, info["b"], (w_ws, 0)))
            extra_ws[w_ws] = n_splitk * k_pad
            b_buf = (w_ws, 0)

        eq_1x1 = conv_workload.Conv(
            g.batch * n_splitk, n_splitk, k_pad, (int(g.out[0]), int(g.out[1])), (1, 1),
            stride=(1, 1), padding=(0, 0), dilation=(1, 1), bias=False,
        )
        src = nhwc_out_conv_source(eq_1x1, with_bias=False, tail=None)
        flat = conv_nhwc.flattened(eq_1x1)
        sig = conv_workload.Conv(
            flat.rows, flat.oc, flat.ic, flat.spatial, flat.kernel, flat.stride, flat.padding, flat.dilation, False
        )
        nst = k_pad // 32
        tile_m, tile_oc, tot_tiles, sk_grid, splits = _select_splitk_tile(m, n_splitk, nst)
        contract = dict(conv_workload.contract(sig))
        contract["schema"] = "kcert.source-contract/v2"
        contract["values"] = [
            {"argument": a, "kind": "finite-magnitude", "format": "f32", "magnitude_below_power": 56}
            for a in (0, 1)
        ]
        need_post = bool(n_splitk != n or g.bias or tail_list)
        if need_post:
            out_ws = f"ws:conv-nhwc-gemm-out:{m * n_splitk}"
            extra_ws[out_ws] = m * n_splitk
            conv_out = (out_ws, 0)
        else:
            conv_out = out_nhwc
        sk_note: dict[str, Any] = {
            "variant": "conv_nhwc_splitk",
            "grid": sk_grid,
            "split_k": splits,
            "tile_m": tile_m,
            "tile_oc": tile_oc,
        }
        if splits >= 2:
            sk_note["workspace_name"] = f"conv_nhwc_splitk_{splits * m * n_splitk}"
            sk_note["workspace_words"] = splits * m * n_splitk
        conv = fc.kernel(
            "conv_wgmma_nhwc_out",
            src,
            contract,
            conv_workload.witness(sig),
            [],
            [("buffer", *a_buf), ("buffer", *b_buf), ("buffer", *conv_out), ("integer", eq_1x1.rows)],
            {**g.notes(), "variant": "conv-premised", "nhwc_out": True, "conv_nhwc_splitk": sk_note},
            policy=fc.TF32_POLICY,
            premise_in_contract=False,
            emission_requires=fc.WGMMA_CONV_EMISSION,
        )
        post_ks: list[Any] = []
        if need_post:
            if n_splitk == n and tail_list in ([], ["relu"]):
                post_ks.append(nhwc_bias_tail_kernel(conv_out, info["bias"] if g.bias else None, out_nhwc, m, n, tail=tail_list))
            else:
                post_ks.append(a100_nhwc_reduce_kernel(g, m, n_splitk, 1, conv_out, info["bias"] if g.bias else None, out_nhwc, tail_list))
        return pre_ks + [conv] + post_ks, extra_ws

    n_gemm = max(n, 32)
    if tuple(g.kernel) == (1, 1) and n_gemm == n:
        b_buf = info["b"]
    elif n_gemm != n:
        w_ws = f"ws:conv-nhwc-krsc:{n_gemm * k}"
        pre_ks.append(a100_krsc_kernel(g, n_gemm, info["b"], (w_ws, 0)))
        extra_ws[w_ws] = n_gemm * k
        b_buf = (w_ws, 0)
    else:
        full = conv_workload.Conv(
            g.batch * g.oc, g.oc, g.ic, g.spatial, g.kernel,
            stride=g.stride, padding=g.padding, dilation=g.dilation, bias=False,
        )
        w_ws = f"ws:conv-nhwc-krsc:{g.weights}"
        pre_ks.append(
            fc.kernel(
                "conv_wgmma_krsc",
                l1_wgmma_conv.krsc_source(full),
                conv_nhwc.copy_contract(full.weights),
                conv_nhwc.copy_witness(full.weights),
                [("loop.parallelize", [l1_wgmma_conv.krsc_site()], [l1_wgmma_conv.parallel_grid(full.weights), l1_wgmma_conv.BLOCK], [])],
                [("buffer", *info["b"]), ("buffer", w_ws, 0)],
                {},
            )
        )
        extra_ws[w_ws] = g.weights
        b_buf = (w_ws, 0)

    tiles_128x256 = math.ceil(m / 128) * math.ceil(n_gemm / 256)
    tiles_128x128 = math.ceil(m / 128) * math.ceil(n_gemm / 128)
    tiles_64x128 = math.ceil(m / 64) * math.ceil(n_gemm / 128)
    if n_gemm >= 256 and tiles_128x256 >= 96:
        variant = "wide-pair"
        grid = min(132, tiles_128x256)
    elif n_gemm % 128 == 0 and tiles_128x128 >= 64:
        variant = "wide-n128-store"
        grid = min(132, tiles_128x128)
    else:
        variant = "tma"
        grid = min(264, tiles_64x128)

    need_post = bool(n_gemm != n or g.bias or tail_list)
    if need_post:
        out_ws = f"ws:conv-nhwc-gemm-out:{m * n_gemm}"
        extra_ws[out_ws] = m * n_gemm
        conv_out = (out_ws, 0)
    else:
        conv_out = out_nhwc

    shape = Tf32Shape(m=m, n=n_gemm, k=k, name="conv_nhwc_wgmma_gemm", b_transposed=True)
    gemm = fc.kernel(
        "conv_nhwc_wgmma_gemm",
        shape.source(),
        shape.contract(),
        shape.caller(),
        [("contraction.tf32_wgmma", [], [grid], [variant])],
        [("buffer", *a_buf), ("buffer", *b_buf), ("buffer", *conv_out), ("integer", m), ("integer", n_gemm), ("integer", k)],
        {**g.notes(), "variant": variant, "grid": grid, "nhwc_gemm_conv": True},
        policy=fc.TF32_POLICY,
        premise_in_contract=False,
    )
    post_ks = []
    if need_post:
        if n_gemm == n and tail_list in ([], ["relu"]):
            post_ks.append(nhwc_bias_tail_kernel(conv_out, info["bias"] if g.bias else None, out_nhwc, m, n, tail=tail_list))
        else:
            post_ks.append(a100_nhwc_reduce_kernel(g, m, n_gemm, 1, conv_out, info["bias"] if g.bias else None, out_nhwc, tail_list))
    return pre_ks + [gemm] + post_ks, extra_ws


def nchw_to_nhwc_kernel(src: tuple[str, int], dst: tuple[str, int], shape: tuple[int, int, int, int]) -> Any:
    """Convert contiguous NCHW [B, C, H, W] -> NHWC [B, H, W, C] using the tiled rounded transpose."""
    import family_conv as fc  # type: ignore

    b, c, h, w = shape
    full = conv_workload.Conv(b * c, c, c, (h, w), (1, 1))
    tile = l1_wgmma_conv.transpose_tile(full)
    source = conv_nhwc.transpose_source(full, rounded=True)
    if full.plane % tile == 0 and tile * c % 1024 == 0 and 4 * c * (tile + 1) <= l1_wgmma_conv.TRANSPOSE_STATIC_BYTES:
        steps = [(conv_nhwc.TRANSPOSE_PASS, [], [tile, l1_wgmma_conv.transpose_grid(full, tile)], [])]
    else:
        site = source.split(b"scf.for %r =", 1)[0].count(b" = arith.constant ")
        steps = [("loop.map_output_folds", [site], [l1_wgmma_conv.parallel_grid(full.inputs), 256], [])]
    return fc.kernel(
        "layout_nchw_to_nhwc",
        source,
        conv_nhwc.transpose_contract(full),
        conv_nhwc.transpose_witness(full),
        steps,
        [("buffer", *src), ("buffer", *dst), ("integer", conv_nhwc.transpose_rows(full))],
        {"layout": "nchw_to_nhwc", "shape": list(shape)},
    )


def nhwc_to_nchw_kernel(src: tuple[str, int], dst: tuple[str, int], shape: tuple[int, int, int, int]) -> Any:
    """Convert contiguous NHWC [B, H, W, C] -> NCHW [B, C, H, W] via a flat parallel kernel."""
    import family_conv as fc  # type: ignore

    b, c, h, w = shape
    plane = h * w
    total = b * c * plane
    block = 256
    grid = min(65535, math.ceil(total / block))
    source = f"""module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @nhwc_to_nchw(%src: memref<{total}xf32>, %dst: memref<{total}xf32>, %count: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %plane = arith.constant {plane} : index
      %channels = arith.constant {c} : index
      scf.for %i = %zero to %count step %one {{
        %pix = arith.remui %i, %plane : index
        %r1 = arith.divui %i, %plane : index
        %ch = arith.remui %r1, %channels : index
        %batch = arith.divui %r1, %channels : index
        %bp = arith.muli %batch, %plane : index
        %p_all = arith.addi %bp, %pix : index
        %pc = arith.muli %p_all, %channels : index
        %s_idx = arith.addi %pc, %ch : index
        %v = memref.load %src[%s_idx] : memref<{total}xf32>
        memref.store %v, %dst[%i] : memref<{total}xf32>
      }}
      gpu.return
    }}
  }}
}}
""".encode()
    sizes = [(total, "in"), (total, "out")]
    return fc.kernel(
        "layout_nhwc_to_nchw",
        source,
        fc.flat_contract(sizes, total),
        fc.flat_witness(sizes),
        [("loop.parallelize", [4], [grid, block], [])],
        [("buffer", *src), ("buffer", *dst), ("integer", total)],
        {"layout": "nhwc_to_nchw", "shape": list(shape)},
    )


def copy_flat_kernel(src: tuple[str, int], dst: tuple[str, int], total: int) -> Any:
    """Copy `total` f32 elements from `src` to `dst` via a flat parallel kernel."""
    import family_conv as fc  # type: ignore

    block = 256
    grid = min(65535, math.ceil(total / block))
    source = f"""module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @copy_flat(%src: memref<{total}xf32>, %dst: memref<{total}xf32>, %count: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      scf.for %i = %zero to %count step %one {{
        %v = memref.load %src[%i] : memref<{total}xf32>
        memref.store %v, %dst[%i] : memref<{total}xf32>
      }}
      gpu.return
    }}
  }}
}}
""".encode()
    sizes = [(total, "in"), (total, "out")]
    steps = [("loop.parallelize", [2], [grid, block], [])]
    if total % 4 == 0:
        steps = [("loop.vectorize", [2], [4], []), ("loop.parallelize", [2], [min(65535, math.ceil((total // 4) / block)), block], [])]
    return fc.kernel(
        "layout_copy_flat",
        source,
        fc.flat_contract(sizes, total),
        fc.flat_witness(sizes),
        steps,
        [("buffer", *src), ("buffer", *dst), ("integer", total)],
        {"layout": "copy_flat", "total": total},
    )


def nhwc_depthwise_ok(g: Any) -> bool:
    """Whether a depthwise 2D conv can run natively in NHWC via `conv.depthwise_nhwc`."""
    import depthwise_nhwc as _dw  # type: ignore

    return bool(_dw.admissible(g))


def nhwc_depthwise_kernels(
    g: Any,
    info: dict[str, Any],
    x_nhwc: tuple[str, int],
    out_nhwc: tuple[str, int],
    tail: list[Any] | None = None,
    block: int = 128,
) -> tuple[list[Any], dict[str, int]]:
    """Run paired 4-channel-vectorized `conv.depthwise_nhwc` natively on NHWC activations -> NHWC output."""
    import depthwise_nhwc as _dw  # type: ignore
    import family_conv as fc  # type: ignore

    code, site, count = _dw.pair_source(g, list(tail or []), fc)
    even = (f"ws:dw-nhwc-even:{count}", 0)
    odd = (f"ws:dw-nhwc-odd:{count}", 0)
    sizes = [(g.inputs, "in"), (g.weights, "in")] + ([(g.oc, "in")] if g.bias else [])
    sizes += [(count, "out"), (count, "out")]
    bufs = [x_nhwc, info["b"]] + ([info["bias"]] if g.bias else []) + [even, odd]
    args = [("buffer", *buf) for buf in bufs] + [("integer", count)]
    steps = [("conv.depthwise_nhwc", [site], [min(65535, math.ceil(count / block)), block], [])]
    contract = fc.flat_contract(sizes, count)
    if g.ic % 4 == 0:
        for index in (0, len(sizes) - 2, len(sizes) - 1):
            contract["buffers"][index]["alignment"] = 16
    stage = fc.kernel(
        "depthwise_nhwc",
        code,
        contract,
        fc.flat_witness(sizes),
        steps,
        args,
        {**g.notes(), "tail": list(tail or []), "required_schedule": True},
    )
    # Coalesced NHWC unpack from (even, odd) pairs -> out_nhwc [B*OH*OW, C]
    b = fc.Body()
    oh, ow = g.out
    width = b.index(ow)
    pairs = b.index((ow + 1) // 2)
    channels = b.index(g.oc)
    two = b.index(2)
    u_vec4 = (g.oc % 4 == 0 and g.outputs % 4 == 0 and int(out_nhwc[1]) % 4 == 0)
    if u_vec4:
        body = [
            f"%g4 = arith.divui %i, {b.index(4)} : index",
            f"%l4 = arith.remui %i, {b.index(4)} : index",
            f"%cp = arith.remui %g4, {b.index(g.oc // 4)} : index",
            f"%cbase = arith.muli %cp, {b.index(4)} : index",
            f"%pix = arith.divui %g4, {b.index(g.oc // 4)} : index",
            f"%x = arith.remui %pix, {width} : index",
            f"%row = arith.divui %pix, {width} : index",
            f"%rowbase = arith.muli %row, {pairs} : index",
            f"%pair = arith.divui %x, {two} : index",
            "%site = arith.addi %rowbase, %pair : index",
            f"%base = arith.muli %site, {channels} : index",
            "%pbase = arith.addi %base, %cbase : index",
            "%addr = arith.addi %pbase, %l4 : index",
            f"%side = arith.remui %x, {two} : index",
            "%left = arith.cmpi eq, %side, %zero : index",
            f"%a = memref.load %even[%addr] : memref<{count}xf32>",
            f"%b = memref.load %odd[%addr] : memref<{count}xf32>",
            "%value = arith.select %left, %a, %b : f32",
            f"memref.store %value, %out[%i] : memref<{g.outputs}xf32>",
        ]
    else:
        body = [
            f"%chan = arith.remui %i, {channels} : index",
            f"%pix = arith.divui %i, {channels} : index",
            f"%x = arith.remui %pix, {width} : index",
            f"%row = arith.divui %pix, {width} : index",
            f"%rowbase = arith.muli %row, {pairs} : index",
            f"%pair = arith.divui %x, {two} : index",
            "%site = arith.addi %rowbase, %pair : index",
            f"%base = arith.muli %site, {channels} : index",
            "%addr = arith.addi %base, %chan : index",
            f"%side = arith.remui %x, {two} : index",
            "%left = arith.cmpi eq, %side, %zero : index",
            f"%a = memref.load %even[%addr] : memref<{count}xf32>",
            f"%b = memref.load %odd[%addr] : memref<{count}xf32>",
            "%value = arith.select %left, %a, %b : f32",
            f"memref.store %value, %out[%i] : memref<{g.outputs}xf32>",
        ]
    usrc = (
        fc.HEADER
        + f"    gpu.func @unpack_pairs_nhwc(%even: memref<{count}xf32>, %odd: memref<{count}xf32>, "
        + f"%out: memref<{g.outputs}xf32>, %total: index) kernel {{\n"
        + fc.indent(b.root(), 6)
        + "      scf.for %i = %zero to %total step %one {\n"
        + fc.indent(body, 8)
        + "      }\n"
        + fc.FOOTER
    )
    usizes = [(count, "in"), (count, "in"), (g.outputs, "out")]
    ubufs = [even, odd, out_nhwc]
    uargs = [("buffer", *buf) for buf in ubufs] + [("integer", g.outputs)]
    ucontract = fc.flat_contract(usizes, g.outputs)
    if u_vec4:
        ucontract = _align16_contract(ucontract, ubufs)
        usteps = _par_vec4_steps(len(b.root()), g.outputs, 256)
    else:
        usteps = [("loop.parallelize", [len(b.root())], [min(65535, math.ceil(g.outputs / 256)), 256], [])]
    unpack = fc.kernel(
        "depthwise_unpack_nhwc",
        usrc.encode(),
        ucontract,
        fc.flat_witness(usizes),
        usteps,
        uargs,
        {"nhwc_out": True},
    )
    return [stage, unpack], {even[0]: count, odd[0]: count}


def _narrow_index(narrow: bool) -> tuple[list[str], str]:
    """%j = zext(trunc %i), equal to %i below 2^32, lets LLVM divide in 32 bits instead of 64."""
    if not narrow:
        return [], "%i"
    return ["%i32 = arith.index_castui %i : index to i32", "%j = arith.index_castui %i32 : i32 to index"], "%j"


def nhwc_max_pool_kernel(info: dict[str, Any], x_nhwc: tuple[str, int], out_nhwc: tuple[str, int], *,
                         narrow: bool = False) -> Any:
    """NHWC 2D max pooling (dilation=(1,1), no indices output): 100% coalesced along C."""
    import family_conv as fc  # type: ignore

    n, c, h, w = int(info["n"]), int(info["c"]), int(info["h"]), int(info["w"])
    oh, ow = int(info["oh"]), int(info["ow"])
    kh, kw = int(info["window"][0]), int(info["window"][1])
    sh, sw = int(info["stride"][0]), int(info["stride"][1])
    ph, pw = int(info["padding"][0]), int(info["padding"][1])
    in_total = n * h * w * c
    out_total = n * oh * ow * c
    block = 256
    grid = min(65535, math.ceil(out_total / block))

    body = fc.Body()
    vec4 = (c % 4 == 0 and out_total % 4 == 0 and int(x_nhwc[1]) % 4 == 0 and int(out_nhwc[1]) % 4 == 0)
    if vec4:
        lines = [
            f"%g4 = arith.divui %i, {body.index(4)} : index",
            f"%l4 = arith.remui %i, {body.index(4)} : index",
            f"%cp = arith.remui %g4, {body.index(c // 4)} : index",
            f"%cbase = arith.muli %cp, {body.index(4)} : index",
            f"%pix = arith.divui %g4, {body.index(c // 4)} : index",
            f"%ox = arith.remui %pix, {body.index(ow)} : index",
            f"%r1 = arith.divui %pix, {body.index(ow)} : index",
            f"%oy = arith.remui %r1, {body.index(oh)} : index",
            f"%b = arith.divui %r1, {body.index(oh)} : index",
            f"%b_h = arith.muli %b, {body.index(h)} : index",
            f"%h0 = arith.muli %oy, {body.index(sh)} : index",
            f"%w0 = arith.muli %ox, {body.index(sw)} : index",
        ]
    else:
        cast, i = _narrow_index(narrow)
        lines = cast + [
            f"%ch = arith.remui {i}, {body.index(c)} : index",
            f"%pix = arith.divui {i}, {body.index(c)} : index",
            f"%ox = arith.remui %pix, {body.index(ow)} : index",
            f"%r1 = arith.divui %pix, {body.index(ow)} : index",
            f"%oy = arith.remui %r1, {body.index(oh)} : index",
            f"%b = arith.divui %r1, {body.index(oh)} : index",
            f"%b_h = arith.muli %b, {body.index(h)} : index",
            f"%h0 = arith.muli %oy, {body.index(sh)} : index",
            f"%w0 = arith.muli %ox, {body.index(sw)} : index",
        ]
    neg_inf = "%neg_inf"
    cur = neg_inf
    for dy in range(kh):
        py = f"%py_{dy}"
        lines.append(f"{py} = arith.addi %h0, {body.index(dy)} : index" if dy else f"{py} = arith.addi %h0, %zero : index")
        if ph > 0:
            lines += [
                f"%loy_{dy} = arith.cmpi uge, {py}, {body.index(ph)} : index",
                f"%hiy_{dy} = arith.cmpi ult, {py}, {body.index(h + ph)} : index",
                f"%iny_{dy} = arith.andi %loy_{dy}, %hiy_{dy} : i1",
                f"%sy_{dy} = arith.addi {py}, {body.index(h - ph)} : index",
                f"%cy_{dy} = arith.remui %sy_{dy}, {body.index(h)} : index",
            ]
        else:
            lines += [
                f"%iny_{dy} = arith.cmpi ult, {py}, {body.index(h)} : index",
                f"%cy_{dy} = arith.remui {py}, {body.index(h)} : index",
            ]
        lines += [
            f"%bh_{dy} = arith.addi %b_h, %cy_{dy} : index",
            f"%bhw_{dy} = arith.muli %bh_{dy}, {body.index(w)} : index",
        ]
        for dx in range(kw):
            px = f"%px_{dy}_{dx}"
            lines.append(f"{px} = arith.addi %w0, {body.index(dx)} : index" if dx else f"{px} = arith.addi %w0, %zero : index")
            if pw > 0:
                lines += [
                    f"%lox_{dy}_{dx} = arith.cmpi uge, {px}, {body.index(pw)} : index",
                    f"%hix_{dy}_{dx} = arith.cmpi ult, {px}, {body.index(w + pw)} : index",
                    f"%inx_{dy}_{dx} = arith.andi %lox_{dy}_{dx}, %hix_{dy}_{dx} : i1",
                    f"%sx_{dy}_{dx} = arith.addi {px}, {body.index(w - pw)} : index",
                    f"%cx_{dy}_{dx} = arith.remui %sx_{dy}_{dx}, {body.index(w)} : index",
                ]
            else:
                lines += [
                    f"%inx_{dy}_{dx} = arith.cmpi ult, {px}, {body.index(w)} : index",
                    f"%cx_{dy}_{dx} = arith.remui {px}, {body.index(w)} : index",
                ]
            tag = f"{dy}_{dx}"
            lines += [
                f"%in_{tag} = arith.andi %iny_{dy}, %inx_{tag} : i1",
                f"%p_{tag} = arith.addi %bhw_{dy}, %cx_{tag} : index",
                f"%pc_{tag} = arith.muli %p_{tag}, {body.index(c)} : index",
                *(
                    [f"%pb_{tag} = arith.addi %pc_{tag}, %cbase : index",
                     f"%addr_{tag} = arith.addi %pb_{tag}, %l4 : index"]
                    if vec4 else
                    [f"%addr_{tag} = arith.addi %pc_{tag}, %ch : index"]
                ),
                f"%ld_{tag} = memref.load %x[%addr_{tag}] : memref<{in_total}xf32>",
                f"%v_{tag} = arith.select %in_{tag}, %ld_{tag}, {neg_inf} : f32",
            ]
            if dy == 0 and dx == 0:
                cur = f"%v_{tag}"
            else:
                lines += [
                    f"%gt_{tag} = arith.cmpf ogt, %v_{tag}, {cur} : f32",
                    f"%m_{tag} = arith.select %gt_{tag}, %v_{tag}, {cur} : f32",
                ]
                cur = f"%m_{tag}"
    lines.append(f"memref.store {cur}, %out[%i] : memref<{out_total}xf32>")
    root = body.root() + ["%neg_inf = arith.constant 0xFF800000 : f32"]
    source = (
        fc.HEADER
        + f"    gpu.func @nhwc_max_pool(%x: memref<{in_total}xf32>, %out: memref<{out_total}xf32>, %count: index) kernel {{\n"
        + fc.indent(root, 6)
        + "      scf.for %i = %zero to %count step %one {\n"
        + fc.indent(lines, 8)
        + "      }\n"
        + fc.FOOTER
    )
    sizes = [(in_total, "in"), (out_total, "out")]
    contract = fc.flat_contract(sizes, out_total)
    if vec4:
        contract = _align16_contract(contract, [x_nhwc, out_nhwc])
        steps = _par_vec4_steps(len(root), out_total, block)
    else:
        steps = [("loop.parallelize", [len(root)], [grid, block], [])]
    return fc.kernel(
        "nhwc_max_pool",
        source.encode(),
        contract,
        fc.flat_witness(sizes),
        steps,
        [("buffer", *x_nhwc), ("buffer", *out_nhwc), ("integer", out_total)],
        {"nhwc_pool": True},
    )


def nhwc_cat_kernels(
    info: dict[str, Any],
    nhwc_inputs: list[tuple[str, int]],
    out_nhwc: tuple[str, int],
    *,
    narrow: bool = False,
) -> list[Any]:
    """NHWC channel-dim concat: single coalesced parallel gather kernel writing %dst[%i]."""
    import family_conv as fc  # type: ignore

    outer = int(info["outer"])
    inner = int(info["inner"])
    widths = [int(w) for w in info["widths"]]
    c_tot = sum(widths)
    out_total = outer * inner * c_tot
    block = 256
    grid = min(65535, math.ceil(out_total / block))

    body = fc.Body()
    vec4 = (
        out_total % 4 == 0 and all(cw % 4 == 0 for cw in widths)
        and all(int(b[1]) % 4 == 0 for b in nhwc_inputs) and int(out_nhwc[1]) % 4 == 0
    )
    if vec4:
        lines = [
            f"%g4 = arith.divui %i, {body.index(4)} : index",
            f"%l4 = arith.remui %i, {body.index(4)} : index",
            f"%ch4 = arith.remui %g4, {body.index(c_tot // 4)} : index",
            f"%pix = arith.divui %g4, {body.index(c_tot // 4)} : index",
        ]
    else:
        cast, i = _narrow_index(narrow)
        lines = cast + [
            f"%ch = arith.remui {i}, {body.index(c_tot)} : index",
            f"%pix = arith.divui {i}, {body.index(c_tot)} : index",
        ]
    c_off = 0
    cur = body.f32(0)
    params = []
    sizes = []
    args = []
    for idx, (in_buf, cw) in enumerate(zip(nhwc_inputs, widths)):
        in_total = outer * inner * cw
        params.append(f"%in_{idx}: memref<{in_total}xf32>")
        sizes.append((in_total, "in"))
        args.append(("buffer", *in_buf))
        if vec4:
            lo4 = body.index(c_off // 4)
            hi4 = body.index((c_off + cw) // 4)
            cw4 = body.index(cw // 4)
            if c_off == 0:
                lines += [
                    f"%in_b_{idx} = arith.cmpi ult, %ch4, {hi4} : index",
                    f"%lc4_{idx} = arith.remui %ch4, {cw4} : index",
                ]
            else:
                shift4 = ((cw // 4) - ((c_off // 4) % (cw // 4))) % (cw // 4)
                lines += [
                    f"%ge_{idx} = arith.cmpi uge, %ch4, {lo4} : index",
                    f"%lt_{idx} = arith.cmpi ult, %ch4, {hi4} : index",
                    f"%in_b_{idx} = arith.andi %ge_{idx}, %lt_{idx} : i1",
                    f"%sh4_{idx} = arith.addi %ch4, {body.index(shift4)} : index",
                    f"%lc4_{idx} = arith.remui %sh4_{idx}, {cw4} : index",
                ]
            lines += [
                f"%pb_{idx} = arith.muli %pix, {body.index(cw)} : index",
                f"%lcb_{idx} = arith.muli %lc4_{idx}, {body.index(4)} : index",
                f"%base_{idx} = arith.addi %pb_{idx}, %lcb_{idx} : index",
                f"%addr_{idx} = arith.addi %base_{idx}, %l4 : index",
                f"%v_{idx} = memref.load %in_{idx}[%addr_{idx}] : memref<{in_total}xf32>",
                f"%cur_{idx} = arith.select %in_b_{idx}, %v_{idx}, {cur} : f32",
            ]
        else:
            lo_c = body.index(c_off)
            hi_c = body.index(c_off + cw)
            cw_c = body.index(cw)
            if c_off == 0:
                lines += [
                    f"%in_b_{idx} = arith.cmpi ult, %ch, {hi_c} : index",
                    f"%lc_{idx} = arith.remui %ch, {cw_c} : index",
                ]
            else:
                # Unsigned rotation keeps index non-negative without subtraction underflow:
                # when c_off <= ch < c_off + cw, (ch + cw - c_off % cw) % cw == ch - c_off
                shift = (cw - (c_off % cw)) % cw
                lines += [
                    f"%ge_{idx} = arith.cmpi uge, %ch, {lo_c} : index",
                    f"%lt_{idx} = arith.cmpi ult, %ch, {hi_c} : index",
                    f"%in_b_{idx} = arith.andi %ge_{idx}, %lt_{idx} : i1",
                    f"%sh_{idx} = arith.addi %ch, {body.index(shift)} : index",
                    f"%lc_{idx} = arith.remui %sh_{idx}, {cw_c} : index",
                ]
            lines += [
                f"%pb_{idx} = arith.muli %pix, {cw_c} : index",
                f"%addr_{idx} = arith.addi %pb_{idx}, %lc_{idx} : index",
                f"%v_{idx} = memref.load %in_{idx}[%addr_{idx}] : memref<{in_total}xf32>",
                f"%cur_{idx} = arith.select %in_b_{idx}, %v_{idx}, {cur} : f32",
            ]
        cur = f"%cur_{idx}"
        c_off += cw
    lines.append(f"memref.store {cur}, %dst[%i] : memref<{out_total}xf32>")
    params.append(f"%dst: memref<{out_total}xf32>")
    sizes.append((out_total, "out"))
    args.append(("buffer", *out_nhwc))
    root = body.root()
    source = (
        fc.HEADER
        + f"    gpu.func @nhwc_cat({', '.join(params)}, %count: index) kernel {{\n"
        + fc.indent(root, 6)
        + "      scf.for %i = %zero to %count step %one {\n"
        + fc.indent(lines, 8)
        + "      }\n"
        + fc.FOOTER
    )
    contract = fc.flat_contract(sizes, out_total)
    if vec4:
        contract = _align16_contract(contract, list(nhwc_inputs) + [out_nhwc])
        steps = _par_vec4_steps(len(root), out_total, block)
    else:
        steps = [("loop.parallelize", [len(root)], [grid, block], [])]
    return [
        fc.kernel(
            "nhwc_cat",
            source.encode(),
            contract,
            fc.flat_witness(sizes),
            steps,
            args + [("integer", out_total)],
            {"nhwc_cat": True},
        )
    ]


class NHWCTracker:
    """Tracks live NHWC vs NCHW layout per storage during L3 pipeline lowering."""

    def __init__(self, values: dict[str, Any], model_outputs: set[str]):
        self.model_outputs = set(model_outputs)
        self.storage_shapes: dict[str, tuple[int, int, int, int]] = {}
        for v in values.values():
            sh = v.get("shape")
            st = v.get("storage")
            if st and isinstance(sh, list) and len(sh) == 4 and v.get("storage_offset", 0) == 0:
                if st not in self.storage_shapes:
                    self.storage_shapes[st] = (int(sh[0]), int(sh[1]), int(sh[2]), int(sh[3]))
        self.nhwc_storages: dict[str, tuple[int, int, int, int]] = {}
        self.rounded_storages: set[str] = set()
        self.nhwc_copy: dict[str, str] = {}
        self.nchw_copy: dict[str, str] = {}
        self._ver = 0

    def _fresh(self, prefix: str, storage: str) -> str:
        self._ver += 1
        return f"ws:{prefix}:{storage}__v{self._ver}"

    def ensure_nhwc(
        self,
        buf: tuple[str, int],
        shape: tuple[int, int, int, int],
        pre_ks: list[Any],
        pre_ws: dict[str, int],
    ) -> tuple[str, int]:
        st, off = buf
        if st in self.nhwc_storages:
            return buf
        if off == 0 and st in self.nhwc_copy:
            return (self.nhwc_copy[st], 0)
        ws_name = self._fresh("nhwc", st)
        pre_ks.append(nchw_to_nhwc_kernel(buf, (ws_name, 0), shape))
        pre_ws[ws_name] = int(shape[0] * shape[1] * shape[2] * shape[3])
        if off == 0:
            self.nhwc_copy[st] = ws_name
        return (ws_name, 0)

    def ensure_nchw(
        self,
        buf: tuple[str, int],
        pre_ks: list[Any],
        pre_ws: dict[str, int],
    ) -> tuple[str, int]:
        st, off = buf
        if st not in self.nhwc_storages:
            return buf
        if st in self.nchw_copy:
            return (self.nchw_copy[st], off)
        shape = self.nhwc_storages[st]
        ws_name = self._fresh("nchw", st)
        pre_ks.append(nhwc_to_nchw_kernel((st, 0), (ws_name, 0), shape))
        pre_ws[ws_name] = int(shape[0] * shape[1] * shape[2] * shape[3])
        self.nchw_copy[st] = ws_name
        return (ws_name, off)

    def mark_nhwc(self, storage: str, shape: tuple[int, int, int, int], rounded: bool = False) -> None:
        self.nhwc_storages[storage] = shape
        if rounded:
            self.rounded_storages.add(storage)
        else:
            self.rounded_storages.discard(storage)
        self.nhwc_copy.pop(storage, None)
        self.nchw_copy.pop(storage, None)

    def mark_nchw(self, storage: str) -> None:
        self.nhwc_storages.pop(storage, None)
        self.rounded_storages.discard(storage)
        self.nhwc_copy.pop(storage, None)
        self.nchw_copy.pop(storage, None)



# ---------------------------------------------------------------- a100@v0: NHWC-resident TF32 mma.sync lowering

A100_CONVERT_WORDS = 1 << 22
A100_DIRECT_PIXELS = 6000
A100_MIN_TILE = 64          # contraction.tf32_mma_gemm takes at least 64 output columns


def a100_nhwc_conv_ok(g: Any) -> bool:
    """Whether a 2D conv runs NHWC -> NHWC as a TN `contraction.tf32_mma_gemm` (A = NHWC pixels or their im2col
    windows, B = the KRSC weight)."""
    if len(g.spatial) != 2 or g.groups != 1 or min(g.stride) <= 0 or g.dilation[0] <= 0 or g.dilation[1] != 1:
        return False
    if not all(0 <= p < s for p, s in zip(g.padding, g.spatial)):
        return False
    m = g.batch * g.out_plane
    return m >= 128 and 0 < g.terms <= 65536 and m * g.terms < 1 << 31


def a100_fused_epilogue_ok(g: Any) -> bool:
    """contraction.tf32_mma_gemm_epilogue stores tail(acc + bias) itself; it takes M, N >= 128."""
    return bool(g.bias) and g.oc >= 128


def a100_conv_route(
    g: Any,
    *,
    resident: bool,
    recorded: dict[str, Any] | None = None,
    force_nhwc: bool = False,
) -> dict[str, Any] | None:
    """The A100 lowering of a 2D conv, from the guarded per-geometry timings of issue #1746: {'layout': 'nhwc', ...}
    for the TN GEMM, {'layout': 'nchw', ...} for the direct window kernel (which reads and writes NCHW), or None to
    keep the `recorded` plan. `resident`: the input is already NHWC; otherwise only inputs of
    at most A100_CONVERT_WORDS enter NHWC, because converting a larger one costs more than the GEMM saves."""
    import family_conv as fc  # type: ignore

    if len(g.spatial) != 2 or g.groups != 1:
        return None
    m = int(g.batch * g.out_plane)
    direct = g.terms <= 4608 and fc.tf32_admitted(g.oc) and (g.oc % 16 == 0 or (g.oc % 8 == 0 and g.oc <= 64))
    if g.ic < 16 and tuple(g.stride) != (1, 1) and max(g.kernel) > 1:
        return {"layout": "nchw", "pass": "contraction.tf32_mma", "grid": 864} if direct and g.oc >= 32 else None
    if not a100_nhwc_conv_ok(g):
        return None
    pointwise = max(g.kernel) == 1
    compute_bound_nhwc = (not pointwise and max(g.kernel) <= 3 and g.oc >= 256 and g.terms >= 2000 and m * g.terms < (1 << 31))
    if not force_nhwc and not pointwise and g.unit and m >= A100_DIRECT_PIXELS and not compute_bound_nhwc:
        # im2col writes TAPS times the input: past small images the direct window kernel wins. A recorded plan that
        # already runs it in one launch was tuned per stage and stays.
        if not direct or (recorded and recorded["kind"] == "conv_tf32" and recorded.get("chunk", g.oc) == g.oc):
            return None
        pad = any(g.padding)
        return {"layout": "nchw", "pass": fc.NARROW_PASS if pad else "contraction.tf32_mma",
                "grid": 432 if m >= 24000 or g.oc > 128 else 216}
    if not force_nhwc and not resident and g.inputs > A100_CONVERT_WORDS and not compute_bound_nhwc:
        return None
    n = max(int(g.oc), A100_MIN_TILE)
    tiles = math.ceil(m / 128) * math.ceil(n / 128)
    slices = 1
    if not (pointwise and a100_fused_epilogue_ok(g) and tiles >= 48):
        for s in (2, 3, 4, 6, 8):
            # fill the 108 SMs; past that only slices long enough to repay the extra partials
            if g.terms % (16 * s) == 0 and (s * tiles <= 108 and g.terms // s >= 64
                                            or s * tiles <= 384 and g.terms // s >= 500):
                slices = s
    return {"layout": "nhwc", "slices": slices}


def a100_direct_conv_kernels(g: Any, info: dict[str, Any], x: tuple[str, int], out: tuple[str, int], tail: list[Any],
                             route: dict[str, Any]) -> tuple[list[Any], dict[str, int]]:
    """One direct TF32 window launch, NCHW in and out, then the bias and tail epilogue."""
    import family_conv as fc  # type: ignore

    t = fc.Conv(g.batch * g.oc, g.oc, g.ic, g.spatial, g.kernel, stride=g.stride, padding=g.padding, dilation=g.dilation)
    ks = [fc.tf32_direct_kernel(g, t, {**info, "a": x}, route, out)]
    ks[0].notes["required_schedule"] = True
    if g.bias or tail:
        ks.append(fc.epilogue_kernel(g, info, out, tail, 256))
    return ks, {}


def _flat_kernel(name: str, body: Any, lines: list[str], sizes: list[tuple[str, int, str]], buffers: list[Any],
                 total: int, notes: dict[str, Any], *, vector: bool = False, par_vec4: bool = False, block: int = 256) -> Any:
    """One exact `scf.for %i` gather over `total` outputs, mapped by loop.parallelize (optionally four lanes wide)."""
    import family_conv as fc  # type: ignore

    root = body.root()
    params = ", ".join(f"%{n}: memref<{s}xf32>" for n, s, _ in sizes)
    source = (
        fc.HEADER
        + f"    gpu.func @{name}({params}, %count: index) kernel {{\n"
        + fc.indent(root, 6)
        + "      scf.for %i = %zero to %count step %one {\n"
        + fc.indent(lines, 8)
        + "      }\n"
        + fc.FOOTER
    )
    roles = [(s, r) for _, s, r in sizes]
    site = [len(root)]
    contract = fc.flat_contract(roles, total)
    if par_vec4:
        contract = _align16_contract(contract, buffers)
        steps = _par_vec4_steps(len(root), total, block)
    elif vector:
        contract = _align16_contract(contract, buffers)
        grid = max(1, min(65535, math.ceil((total // 4) / block)))
        steps = [("loop.vectorize", site, [4], []), ("loop.parallelize", site, [grid, block], [])]
    else:
        grid = max(1, min(65535, math.ceil(total / block)))
        steps = [("loop.parallelize", site, [grid, block], [])]
    return fc.kernel(name, source.encode(), contract, fc.flat_witness(roles), steps,
                     [("buffer", *b) for b in buffers] + [("integer", total)], notes)


def a100_nhwc_reduce_kernel(g: Any, rows: int, n: int, slices: int, ws: tuple[str, int], bias: Any,
                            out: tuple[str, int], tail: list[Any]) -> Any:
    """out[pix, c] = tail(((+0 + W[0, pix, c]) + ... + W[S-1, pix, c]) + bias[c]) from S slices of [rows, n] partials."""
    import family_conv as fc  # type: ignore

    body = fc.Body()
    total, oc = int(g.outputs), int(g.oc)
    n_ws = slices * rows * n
    buffers = [ws] + ([bias] if bias is not None else [])
    vec4 = (
        total % 4 == 0 and oc % 4 == 0 and n % 4 == 0 and (rows * n) % 4 == 0
        and all(int(b[1]) % 4 == 0 for b in buffers + [out])
    )
    lines: list[str] = []
    if vec4 and (n != oc or bias is not None):
        lines += [
            f"%g4 = arith.divui %i, {body.index(4)} : index",
            f"%l4 = arith.remui %i, {body.index(4)} : index",
            f"%cp = arith.remui %g4, {body.index(oc // 4)} : index",
            f"%cbase = arith.muli %cp, {body.index(4)} : index",
            "%c = arith.addi %cbase, %l4 : index",
        ]
        if n == oc:
            src = "%i"
        else:
            lines += [
                f"%pix = arith.divui %g4, {body.index(oc // 4)} : index",
                f"%pn = arith.muli %pix, {body.index(n)} : index",
                "%pbase = arith.addi %pn, %cbase : index",
                "%src = arith.addi %pbase, %l4 : index",
            ]
            src = "%src"
    else:
        if n != oc or bias is not None:
            lines.append(f"%c = arith.remui %i, {body.index(oc)} : index")
        if n == oc:
            src = "%i"
        else:
            lines += [f"%pix = arith.divui %i, {body.index(oc)} : index",
                      f"%pn = arith.muli %pix, {body.index(n)} : index", "%src = arith.addi %pn, %c : index"]
            src = "%src"
    lines.append(f"%v0 = memref.load %w[{src}] : memref<{n_ws}xf32>")
    value = "%v0"
    for s in range(1, slices):
        lines += [f"%q{s} = arith.addi {src}, {body.index(s * rows * n)} : index",
                  f"%v{s} = memref.load %w[%q{s}] : memref<{n_ws}xf32>", f"%s{s} = arith.addf {value}, %v{s} : f32"]
        value = f"%s{s}"
    sizes = [("w", n_ws, "in")]
    if bias is not None:
        sizes.append(("bias", oc, "in"))
        lines += [f"%bv = memref.load %bias[%c] : memref<{oc}xf32>", f"%biased = arith.addf {value}, %bv : f32"]
        value = "%biased"
    more, value = fc.tail_lines(body, value, tail)
    lines += more + [f"memref.store {value}, %out[%i] : memref<{total}xf32>"]
    sizes.append(("out", total, "out"))
    return _flat_kernel("conv_nhwc_reduce", body, lines, sizes, buffers + [out], total,
                        {**g.notes(), "slices": slices, "tail": list(tail)}, par_vec4=vec4)


def a100_nhwc_pad_kernel(g: Any, x: tuple[str, int], out: tuple[str, int]) -> Any:
    """The NHWC input with +0 borders, [B, H + 2 PH, W + 2 PW, IC]."""
    import family_conv as fc  # type: ignore

    body = fc.Body()
    (h, w), (hp, wp), (ph, pw) = g.spatial, g.padded_spatial, g.padding
    n_in, total = int(g.inputs), int(g.batch * hp * wp * g.ic)
    cast, i = _narrow_index(True)
    lines = cast + [
        f"%c = arith.remui {i}, {body.index(g.ic)} : index", f"%r0 = arith.divui {i}, {body.index(g.ic)} : index",
        f"%px = arith.remui %r0, {body.index(wp)} : index", f"%r1 = arith.divui %r0, {body.index(wp)} : index",
        f"%py = arith.remui %r1, {body.index(hp)} : index", f"%r2 = arith.divui %r1, {body.index(hp)} : index",
        f"%n = arith.remui %r2, {body.index(g.batch)} : index",
    ]
    for a, size, pad in (("y", h, ph), ("x", w, pw)):
        lines += [f"%lo{a} = arith.cmpi uge, %p{a}, {body.index(pad)} : index",
                  f"%hi{a} = arith.cmpi ult, %p{a}, {body.index(size + pad)} : index",
                  f"%in{a} = arith.andi %lo{a}, %hi{a} : i1",
                  f"%s{a} = arith.addi %p{a}, {body.index(size - pad)} : index",
                  f"%c{a} = arith.remui %s{a}, {body.index(size)} : index"]
    lines += [
        "%inside = arith.andi %iny, %inx : i1",
        f"%nh = arith.muli %n, {body.index(h)} : index", "%ny = arith.addi %nh, %cy : index",
        f"%yw = arith.muli %ny, {body.index(w)} : index", "%yx = arith.addi %yw, %cx : index",
        f"%yc = arith.muli %yx, {body.index(g.ic)} : index", "%address = arith.addi %yc, %c : index",
        f"%xl = memref.load %x[%address] : memref<{n_in}xf32>",
        f"%xs = arith.select %inside, %xl, {body.f32(0)} : f32", f"memref.store %xs, %out[%i] : memref<{total}xf32>",
    ]
    return _flat_kernel("conv_nhwc_pad", body, lines, [("x", n_in, "in"), ("out", total, "out")], [x, out], total,
                        {"padding": list(g.padding)})


def a100_nhwc_im2col_kernel(g: Any, rows: int, x: tuple[str, int], col: tuple[str, int], block: int = 256) -> Any:
    """col[pix, kh, kw, ic] from the padded NHWC input. The KW*IC words of one (pix, kh) row are contiguous on both
    sides (dilation 1 along W), so each word costs an add, a load and a store. Rows past B*OH*OW repeat image words
    that no reduce reads."""
    import family_conv as fc  # type: ignore

    body = fc.Body()
    (hp, wp), (oh, ow), kh = g.padded_spatial, g.out, g.kernel[0]
    run = int(g.kernel[1] * g.ic)
    n_in, total = int(g.batch * hp * wp * g.ic), int(rows * g.terms)
    cast, r = _narrow_index(True)
    row = [line.replace("%i ", "%r ") for line in cast] + [
        f"%th = arith.remui {r}, {body.index(kh)} : index", f"%pix = arith.divui {r}, {body.index(kh)} : index",
        f"%ox = arith.remui %pix, {body.index(ow)} : index", f"%r2 = arith.divui %pix, {body.index(ow)} : index",
        f"%oy = arith.remui %r2, {body.index(oh)} : index", f"%r3 = arith.divui %r2, {body.index(oh)} : index",
        f"%n = arith.remui %r3, {body.index(g.batch)} : index",
        f"%y0 = arith.muli %oy, {body.index(g.stride[0])} : index", f"%yd = arith.muli %th, {body.index(g.dilation[0])} : index",
        "%py = arith.addi %y0, %yd : index", f"%px = arith.muli %ox, {body.index(g.stride[1])} : index",
        f"%nh = arith.muli %n, {body.index(hp)} : index", "%ny = arith.addi %nh, %py : index",
        f"%yw = arith.muli %ny, {body.index(wp)} : index", "%yx = arith.addi %yw, %px : index",
        f"%base = arith.muli %yx, {body.index(g.ic)} : index", f"%obase = arith.muli %r, {body.index(run)} : index",
    ]
    word = ["%address = arith.addi %base, %c : index", f"%xl = memref.load %x[%address] : memref<{n_in}xf32>",
            "%oaddress = arith.addi %obase, %c : index", f"memref.store %xl, %col[%oaddress] : memref<{total}xf32>"]
    columns = body.index(run)
    root = body.root()
    source = (
        fc.HEADER
        + f"    gpu.func @conv_nhwc_im2col(%x: memref<{n_in}xf32>, %col: memref<{total}xf32>, %rows: index) kernel {{\n"
        + fc.indent(root, 6) + "      scf.for %r = %zero to %rows step %one {\n" + fc.indent(row, 8)
        + f"        scf.for %c = %zero to {columns} step %one {{\n" + fc.indent(word, 10)
        + "        }\n      }\n" + fc.FOOTER
    )
    count = total // run
    sizes = [(n_in, "in"), (total, "out")]
    return fc.kernel("conv_nhwc_im2col", source.encode(), fc.flat_contract(sizes, count), fc.flat_witness(sizes),
                     [("loop.map_output_folds", [len(root)], [min(65535, count), block], [])],
                     [("buffer", *x), ("buffer", *col), ("integer", count)], {**g.notes(), "rows": rows})


def a100_krsc_kernel(g: Any, n: int, w: tuple[str, int], out: tuple[str, int]) -> Any:
    """krsc[oc, tap, ic] = w[oc, ic, tap], with +0 rows for the channels past OC when N > OC."""
    import family_conv as fc  # type: ignore

    body = fc.Body()
    n_w, total, taps = int(g.weights), int(n * g.terms), int(g.taps)
    vec4 = (int(g.ic) % 4 == 0 and total % 4 == 0 and int(w[1]) % 4 == 0 and int(out[1]) % 4 == 0)
    if vec4:
        lines = [
            f"%g4 = arith.divui %i, {body.index(4)} : index",
            f"%l4 = arith.remui %i, {body.index(4)} : index",
            f"%cp = arith.remui %g4, {body.index(int(g.ic) // 4)} : index",
            f"%cbase = arith.muli %cp, {body.index(4)} : index",
            "%c = arith.addi %cbase, %l4 : index",
            f"%r = arith.divui %g4, {body.index(int(g.ic) // 4)} : index",
            f"%tap = arith.remui %r, {body.index(taps)} : index",
            f"%o = arith.divui %r, {body.index(taps)} : index",
        ]
    else:
        cast, i = _narrow_index(True)
        lines = cast + [
            f"%c = arith.remui {i}, {body.index(g.ic)} : index", f"%r = arith.divui {i}, {body.index(g.ic)} : index",
            f"%tap = arith.remui %r, {body.index(taps)} : index", f"%o = arith.divui %r, {body.index(taps)} : index",
        ]
    channel = "%o"
    if n != g.oc:
        lines += [f"%live = arith.cmpi ult, %o, {body.index(g.oc)} : index",
                  f"%oo = arith.remui %o, {body.index(g.oc)} : index"]
        channel = "%oo"
    lines += [
        f"%oi = arith.muli {channel}, {body.index(g.ic)} : index", "%oc = arith.addi %oi, %c : index",
        f"%ot = arith.muli %oc, {body.index(taps)} : index", "%address = arith.addi %ot, %tap : index",
        f"%wl = memref.load %w[%address] : memref<{n_w}xf32>",
    ]
    value = "%wl"
    if n != g.oc:
        lines.append(f"%ws = arith.select %live, %wl, {body.f32(0)} : f32")
        value = "%ws"
    lines.append(f"memref.store {value}, %out[%i] : memref<{total}xf32>")
    return _flat_kernel("conv_krsc", body, lines, [("w", n_w, "in"), ("out", total, "out")], [w, out], total, {"n": n}, par_vec4=vec4)


def a100_nhwc_conv_kernels(g: Any, info: dict[str, Any], x_nhwc: tuple[str, int], out_nhwc: tuple[str, int],
                           tail: list[Any] | None = None, *, slices: int = 1, variant: str | None = None,
                           grid: int | None = None) -> tuple[list[Any], dict[str, int]]:
    """[im2col] -> [KRSC pack] -> TN `contraction.tf32_mma_gemm` (split over K when slices > 1) -> [NHWC reduce with
    bias and tail]. A plain 1x1 conv with at least 64 channels and no epilogue is the GEMM alone."""
    import family_conv as fc  # type: ignore
    import lower  # type: ignore
    from bench.kernelbench.l1.gemm.tf32_mma_gemm import epilogue_workload
    from bench.kernelbench.l1.gemm.tf32_mma_gemm.splitk_workload import Tf32SplitK
    from bench.kernelbench.l1.gemm.tf32_wgmma.workload import Tf32Shape

    tail = list(tail or [])
    m, k, n = int(g.batch * g.out_plane), int(g.terms), max(int(g.oc), A100_MIN_TILE)
    pointwise = tuple(g.kernel) == (1, 1) and tuple(g.stride) == (1, 1) and not g.padded
    ks: list[Any] = []
    ws: dict[str, int] = {}
    rows = m
    a, b = x_nhwc, info["b"]
    if not pointwise:
        rows = m if slices == 1 else -(-m // 128) * 128
        a = (f"ws:conv-nhwc-col:{rows * k}", 0)
        ws[a[0]] = rows * k
        # Fused pad+im2col: 100% coalesced (and vec4 LDG.128/STG.128 when IC%4==0), eliminating separate pad launch.
        ks.append(nhwc_im2col_kernel(g, x_nhwc, a, narrow=(int(g.ic) % 4 != 0), rows=rows))
    if tuple(g.kernel) != (1, 1) or n != g.oc:
        b = (f"ws:conv-nhwc-krsc:{n * k}", 0)
        ws[b[0]] = n * k
        ks.append(a100_krsc_kernel(g, n, info["b"], b))
    if slices == 1 and a100_fused_epilogue_ok(g) and tail in ([], ["relu"]):
        shape = epilogue_workload.linear(m, n, k, len(tail), name="conv_nhwc_gemm", leading_zero=False)
        grid = grid or min(432, math.ceil(m / 128) * math.ceil(n / 128))
        ks.append(fc.kernel(
            "conv_nhwc_gemm", shape.source(), shape.contract(),
            lower.witness([(size, i == 2) for i, size in enumerate(shape.sizes)], [0, n, 0]),
            [(epilogue_workload.PASS, [], [grid], [])],
            [("buffer", *a), ("buffer", *b), ("buffer", *out_nhwc), ("buffer", *info["bias"]), ("integer", m),
             ("integer", n), ("integer", k)],
            {**g.notes(), "slices": 1, "grid": grid, "tail": tail, "required_schedule": True}, policy=fc.TF32_POLICY))
        return ks, ws
    direct = slices == 1 and n == g.oc and not g.bias and not tail
    c = out_nhwc if direct else (f"ws:conv-nhwc-part:{slices * rows * n}", 0)
    if not direct:
        ws[c[0]] = slices * rows * n
    shape = Tf32Shape(rows, n, k, "conv_nhwc_gemm", b_transposed=True) if slices == 1 else Tf32SplitK(rows, n, k, slices)
    bm = 64 if variant == "small-64x64w2" else 128
    bn = 64 if n < 128 or bm == 64 else 128
    grid = grid or min(432, slices * math.ceil(rows / bm) * math.ceil(n / bn))
    ks.append(fc.kernel(
        "conv_nhwc_gemm", shape.source(), shape.contract(),
        lower.witness([(4 * rows * k, False), (4 * n * k, False), (4 * slices * rows * n, True)], [0, n, 0]),
        [("contraction.tf32_mma_gemm", [], [grid], [variant] if variant else [])],
        [("buffer", *a), ("buffer", *b), ("buffer", *c), ("integer", slices * rows), ("integer", n),
         ("integer", k // slices)],
        {**g.notes(), "slices": slices, "grid": grid, "required_schedule": True}, policy=fc.TF32_POLICY))
    if not direct:
        ks.append(a100_nhwc_reduce_kernel(g, rows, n, slices, c, info["bias"] if g.bias else None, out_nhwc, tail))
    return ks, ws


def a100_nhwc_tconv_ok(info: dict[str, Any]) -> bool:
    """A family_tconv transposed conv (stride == kernel, groups 1) as one TN GEMM over the NHWC pixels."""
    return (info["batch"] * info["h"] * info["w"] >= 128 and info["oc"] * info["kh"] * info["kw"] >= A100_MIN_TILE
            and info["ic"] <= 16384)


def a100_nhwc_tconv_kernels(info: dict[str, Any], x_nhwc: tuple[str, int],
                            out_nhwc: tuple[str, int]) -> tuple[list[Any], dict[str, int]]:
    """C[pix, (a, b, oc)] = sum_ic X[pix, ic] W[ic, oc, a, b], then out[n, y KH + a, x KW + b, oc] = C + bias[oc]."""
    import family_conv as fc  # type: ignore
    import lower  # type: ignore
    from bench.kernelbench.l1.gemm.tf32_wgmma.workload import Tf32Shape

    batch, ic, oc, h, w, kh, kw = (int(info[k]) for k in ("batch", "ic", "oc", "h", "w", "kh", "kw"))
    m, n, taps = batch * h * w, oc * kh * kw, kh * kw
    b, c = (f"ws:tconv-nhwc-w:{n * ic}", 0), (f"ws:tconv-nhwc-c:{m * n}", 0)
    # W[ic, oc, tap] -> [tap, oc, ic]
    body = fc.Body()
    lines = [
        f"%c = arith.remui %i, {body.index(ic)} : index", f"%r = arith.divui %i, {body.index(ic)} : index",
        f"%o = arith.remui %r, {body.index(oc)} : index", f"%t = arith.divui %r, {body.index(oc)} : index",
        f"%co = arith.muli %c, {body.index(oc)} : index", "%coo = arith.addi %co, %o : index",
        f"%ct = arith.muli %coo, {body.index(taps)} : index", "%address = arith.addi %ct, %t : index",
        f"%v = memref.load %w[%address] : memref<{n * ic}xf32>", f"memref.store %v, %out[%i] : memref<{n * ic}xf32>",
    ]
    weight = _flat_kernel("tconv_nhwc_weight", body, lines, [("w", n * ic, "in"), ("out", n * ic, "out")],
                          [info["b"], b], n * ic, {"n": n * ic})
    shape = Tf32Shape(m, n, ic, "tconv_nhwc_gemm", b_transposed=True)
    grid = min(432, math.ceil(m / 128) * math.ceil(n / 128))
    gemm = fc.kernel(
        "tconv_nhwc_gemm", shape.source(), shape.contract(),
        lower.witness([(4 * m * ic, False), (4 * n * ic, False), (4 * m * n, True)], [0, n, 0]),
        [("contraction.tf32_mma_gemm", [], [grid], [])],
        [("buffer", *x_nhwc), ("buffer", *b), ("buffer", *c), ("integer", m), ("integer", n), ("integer", ic)],
        {"m": m, "n": n, "k": ic, "grid": grid, "required_schedule": True}, policy=fc.TF32_POLICY)
    body = fc.Body()
    g_vec4 = (
        oc % 4 == 0 and (m * n) % 4 == 0 and int(out_nhwc[1]) % 4 == 0
        and (not info["has_bias"] or int(info["bias"][1]) % 4 == 0)
    )
    if g_vec4:
        lines = [
            f"%g4 = arith.divui %i, {body.index(4)} : index",
            f"%l4 = arith.remui %i, {body.index(4)} : index",
            f"%cp = arith.remui %g4, {body.index(oc // 4)} : index",
            f"%cbase = arith.muli %cp, {body.index(4)} : index",
            "%o = arith.addi %cbase, %l4 : index",
            f"%r0 = arith.divui %g4, {body.index(oc // 4)} : index",
            f"%ox = arith.remui %r0, {body.index(w * kw)} : index", f"%r1 = arith.divui %r0, {body.index(w * kw)} : index",
            f"%oy = arith.remui %r1, {body.index(h * kh)} : index", f"%r2 = arith.divui %r1, {body.index(h * kh)} : index",
            f"%b = arith.remui %r2, {body.index(batch)} : index",
            f"%x = arith.divui %ox, {body.index(kw)} : index", f"%tx = arith.remui %ox, {body.index(kw)} : index",
            f"%y = arith.divui %oy, {body.index(kh)} : index", f"%ty = arith.remui %oy, {body.index(kh)} : index",
            f"%bh = arith.muli %b, {body.index(h)} : index", "%by = arith.addi %bh, %y : index",
            f"%yw = arith.muli %by, {body.index(w)} : index", "%pix = arith.addi %yw, %x : index",
            f"%pt = arith.muli %pix, {body.index(kh)} : index", "%pty = arith.addi %pt, %ty : index",
            f"%pk = arith.muli %pty, {body.index(kw)} : index", "%ptx = arith.addi %pk, %tx : index",
            f"%po = arith.muli %ptx, {body.index(oc)} : index",
            "%pbase = arith.addi %po, %cbase : index",
            "%address = arith.addi %pbase, %l4 : index",
            f"%v = memref.load %c[%address] : memref<{m * n}xf32>",
        ]
    else:
        cast, i = _narrow_index(True)
        lines = cast + [
            f"%o = arith.remui {i}, {body.index(oc)} : index", f"%r0 = arith.divui {i}, {body.index(oc)} : index",
            f"%ox = arith.remui %r0, {body.index(w * kw)} : index", f"%r1 = arith.divui %r0, {body.index(w * kw)} : index",
            f"%oy = arith.remui %r1, {body.index(h * kh)} : index", f"%r2 = arith.divui %r1, {body.index(h * kh)} : index",
            f"%b = arith.remui %r2, {body.index(batch)} : index",
            f"%x = arith.divui %ox, {body.index(kw)} : index", f"%tx = arith.remui %ox, {body.index(kw)} : index",
            f"%y = arith.divui %oy, {body.index(kh)} : index", f"%ty = arith.remui %oy, {body.index(kh)} : index",
            f"%bh = arith.muli %b, {body.index(h)} : index", "%by = arith.addi %bh, %y : index",
            f"%yw = arith.muli %by, {body.index(w)} : index", "%pix = arith.addi %yw, %x : index",
            f"%pt = arith.muli %pix, {body.index(kh)} : index", "%pty = arith.addi %pt, %ty : index",
            f"%pk = arith.muli %pty, {body.index(kw)} : index", "%ptx = arith.addi %pk, %tx : index",
            f"%po = arith.muli %ptx, {body.index(oc)} : index", "%address = arith.addi %po, %o : index",
            f"%v = memref.load %c[%address] : memref<{m * n}xf32>",
        ]
    value, sizes, buffers = "%v", [("c", m * n, "in")], [c]
    if info["has_bias"]:
        lines += [f"%bv = memref.load %bias[%o] : memref<{oc}xf32>", "%biased = arith.addf %v, %bv : f32"]
        value = "%biased"
        sizes.append(("bias", oc, "in"))
        buffers.append(info["bias"])
    lines.append(f"memref.store {value}, %out[%i] : memref<{m * n}xf32>")
    gather = _flat_kernel("tconv_nhwc_gather", body, lines, sizes + [("out", m * n, "out")], buffers + [out_nhwc], m * n,
                          {"n": m * n}, par_vec4=g_vec4)
    return [weight, gemm, gather], {b[0]: n * ic, c[0]: m * n}


def padded_m16_bmm_kernels(
    info: dict[str, Any],
    out: tuple[str, int],
    tail: list[Any] | None = None,
    *,
    premised: bool = True,
) -> tuple[list[Any], dict[str, int]]:
    """Pad narrow-M GEMM (1 <= M < 16, B^T) to M=16, run `contraction.tf32_mma_bmm`, then slice+bias+tail."""
    import family_bmm as _fbmm  # type: ignore
    import family_conv as fc  # type: ignore

    m, n, k = int(info["m"]), int(info["n"]), int(info["k"])
    m_pad = 16
    a_in, b_in = info["a"], info["b"]
    bias = info.get("bias")
    tail_list = list(tail or [])
    a_ws = (f"ws:pad16-a:{m_pad * k}", 0)
    c_ws = (f"ws:pad16-c:{m_pad * n}", 0)
    in_total, pad_total = m * k, m_pad * k

    # 1) Zero-pad A[m, k] -> Ap[16, k]
    body = fc.Body()
    a_vec4 = (k % 4 == 0 and int(a_in[1]) % 4 == 0)
    if a_vec4:
        lines = [
            f"%g4 = arith.divui %i, {body.index(4)} : index",
            f"%l4 = arith.remui %i, {body.index(4)} : index",
            f"%row = arith.divui %g4, {body.index(k // 4)} : index",
            f"%col4 = arith.remui %g4, {body.index(k // 4)} : index",
            f"%cbase = arith.muli %col4, {body.index(4)} : index",
            f"%live = arith.cmpi ult, %row, {body.index(m)} : index",
            f"%r_cl = arith.remui %row, {body.index(m)} : index",
            f"%rk = arith.muli %r_cl, {body.index(k)} : index",
            "%pbase = arith.addi %rk, %cbase : index",
            "%addr = arith.addi %pbase, %l4 : index",
            f"%v = memref.load %a[%addr] : memref<{in_total}xf32>",
            f"%s = arith.select %live, %v, {body.f32(0)} : f32",
            f"memref.store %s, %ap[%i] : memref<{pad_total}xf32>",
        ]
    else:
        lines = [
            f"%row = arith.divui %i, {body.index(k)} : index",
            f"%col = arith.remui %i, {body.index(k)} : index",
            f"%live = arith.cmpi ult, %row, {body.index(m)} : index",
            f"%r_cl = arith.remui %row, {body.index(m)} : index",
            f"%rk = arith.muli %r_cl, {body.index(k)} : index",
            "%addr = arith.addi %rk, %col : index",
            f"%v = memref.load %a[%addr] : memref<{in_total}xf32>",
            f"%s = arith.select %live, %v, {body.f32(0)} : f32",
            f"memref.store %s, %ap[%i] : memref<{pad_total}xf32>",
        ]
    pad_k = _flat_kernel("gemm_pad16_a", body, lines, [("a", in_total, "in"), ("ap", pad_total, "out")],
                         [a_in, a_ws], pad_total, {"m": m, "k": k}, par_vec4=a_vec4)

    # 2) TF32 MMA BMM: [16, k] @ [n, k]^T -> [16, n]
    binfo = {
        "family": "bmm", "batches": 1, "m": m_pad, "batch_rows": 0, "n": n, "k": k,
        "b_transposed": True, "a": a_ws, "b": b_in, "out": c_ws,
    }
    var = "premised" if premised else "guarded"
    gemm_k = _fbmm.tf32_mma_bmm_kernel(binfo, {"variant": var, "schedule": "auto"}, c_ws)

    # 3) Slice + optional bias + tail: Cp[0:m, 0:n] -> out[m, n]
    body2 = fc.Body()
    out_total = m * n
    c_bufs = [c_ws] + ([bias] if bias is not None else []) + [out]
    c_vec4 = (n % 4 == 0 and out_total % 4 == 0 and all(int(b[1]) % 4 == 0 for b in c_bufs))
    lines2: list[str] = [f"%v0 = memref.load %cp[%i] : memref<{m_pad * n}xf32>"]
    val = "%v0"
    c_sizes = [("cp", m_pad * n, "in")]
    if bias is not None:
        c_sizes.append(("bias", n, "in"))
        if c_vec4:
            lines2 += [
                f"%g4 = arith.divui %i, {body2.index(4)} : index",
                f"%l4 = arith.remui %i, {body2.index(4)} : index",
                f"%col4 = arith.remui %g4, {body2.index(n // 4)} : index",
                f"%cbase = arith.muli %col4, {body2.index(4)} : index",
                "%c = arith.addi %cbase, %l4 : index",
                f"%bv = memref.load %bias[%c] : memref<{n}xf32>",
                f"%biased = arith.addf {val}, %bv : f32",
            ]
        else:
            lines2 += [
                f"%c = arith.remui %i, {body2.index(n)} : index",
                f"%bv = memref.load %bias[%c] : memref<{n}xf32>",
                f"%biased = arith.addf {val}, %bv : f32",
            ]
        val = "%biased"
    more, val = fc.tail_lines(body2, val, tail_list)
    lines2 += more + [f"memref.store {val}, %out[%i] : memref<{out_total}xf32>"]
    c_sizes.append(("out", out_total, "out"))
    slice_k = _flat_kernel("gemm_pad16_slice", body2, lines2, c_sizes, c_bufs, out_total,
                           {"m": m, "n": n, "tail": tail_list}, par_vec4=c_vec4)
    return [pad_k, gemm_k, slice_k], {a_ws[0]: pad_total, c_ws[0]: m_pad * n}


def grouped_1x1_bmm_kernels(
    g: Any,
    info: dict[str, Any],
    out: tuple[str, int],
    tail: list[Any] | None = None,
    *,
    premised: bool = True,
) -> tuple[list[Any], dict[str, int]]:
    """Lower grouped 1x1 conv (`[B, G*IC_g, P] @ [G*OC_g, IC_g]`) via `contraction.tf32_mma_bmm`
    with zero weight duplication: pack `X -> [G, B*P, IC_g]`, BMM, unpack+bias+tail `-> [B, G*OC_g, P]`."""
    import family_bmm as _fbmm  # type: ignore
    import family_conv as fc  # type: ignore

    b, grp = int(g.batch), int(g.groups)
    ic_g, oc_g = int(g.ic) // grp, int(g.oc) // grp
    p = int(g.out_plane)
    x_in, w_in = info["a"], info["b"]
    bias = info["bias"] if g.bias else None
    tail_list = list(tail or [])
    x_total = int(g.inputs)
    y_total = int(g.outputs)
    xt_ws = (f"ws:g1x1-xt:{x_total}", 0)
    yt_ws = (f"ws:g1x1-yt:{y_total}", 0)

    # 1) Transpose X[B, G, IC_g, P] -> Xt[G, B, P, IC_g]
    bx = fc.Body()
    cast, i = _narrow_index(True)
    xlines = cast + [
        f"%ic = arith.remui {i}, {bx.index(ic_g)} : index",
        f"%r0 = arith.divui {i}, {bx.index(ic_g)} : index",
        f"%p = arith.remui %r0, {bx.index(p)} : index",
        f"%r1 = arith.divui %r0, {bx.index(p)} : index",
        f"%bi = arith.remui %r1, {bx.index(b)} : index",
        f"%gi = arith.divui %r1, {bx.index(b)} : index",
        f"%bg = arith.muli %bi, {bx.index(grp)} : index",
        "%bg1 = arith.addi %bg, %gi : index",
        f"%bgi = arith.muli %bg1, {bx.index(ic_g)} : index",
        "%bgic = arith.addi %bgi, %ic : index",
        f"%bgicp = arith.muli %bgic, {bx.index(p)} : index",
        "%addr = arith.addi %bgicp, %p : index",
        f"%v = memref.load %x[%addr] : memref<{x_total}xf32>",
        f"memref.store %v, %xt[%i] : memref<{x_total}xf32>",
    ]
    pack_k = _flat_kernel("g1x1_pack_x", bx, xlines, [("x", x_total, "in"), ("xt", x_total, "out")],
                          [x_in, xt_ws], x_total, {"groups": grp})

    # 2) Batched TF32 MMA: Xt[G, B*P, IC_g] @ W[G, OC_g, IC_g]^T -> Yt[G, B*P, OC_g]
    binfo = {
        "family": "bmm", "batches": grp, "m": grp * b * p, "batch_rows": b * p,
        "n": oc_g, "k": ic_g, "b_transposed": True, "a": xt_ws, "b": w_in, "out": yt_ws,
    }
    var = "premised" if premised else "guarded"
    gemm_k = _fbmm.tf32_mma_bmm_kernel(binfo, {"variant": var, "schedule": "auto"}, yt_ws)

    # 3) Unpack + optional bias + tail: Yt[G, B, P, OC_g] -> out[B, G, OC_g, P]
    by = fc.Body()
    cast2, i2 = _narrow_index(True)
    ylines = cast2 + [
        f"%p = arith.remui {i2}, {by.index(p)} : index",
        f"%r0 = arith.divui {i2}, {by.index(p)} : index",
        f"%oc = arith.remui %r0, {by.index(oc_g)} : index",
        f"%r1 = arith.divui %r0, {by.index(oc_g)} : index",
        f"%gi = arith.remui %r1, {by.index(grp)} : index",
        f"%bi = arith.divui %r1, {by.index(grp)} : index",
        f"%gb = arith.muli %gi, {by.index(b)} : index",
        "%gb1 = arith.addi %gb, %bi : index",
        f"%gbp = arith.muli %gb1, {by.index(p)} : index",
        "%gbp1 = arith.addi %gbp, %p : index",
        f"%gbpo = arith.muli %gbp1, {by.index(oc_g)} : index",
        "%addr = arith.addi %gbpo, %oc : index",
        f"%v0 = memref.load %yt[%addr] : memref<{y_total}xf32>",
    ]
    val = "%v0"
    ysizes = [("yt", y_total, "in")]
    ybufs = [yt_ws]
    if bias is not None:
        ysizes.append(("bias", int(g.oc), "in"))
        ybufs.append(bias)
        ylines += [
            f"%goc = arith.muli %gi, {by.index(oc_g)} : index",
            "%ch = arith.addi %goc, %oc : index",
            f"%bv = memref.load %bias[%ch] : memref<{int(g.oc)}xf32>",
            f"%biased = arith.addf {val}, %bv : f32",
        ]
        val = "%biased"
    more, val = fc.tail_lines(by, val, tail_list)
    ylines += more + [f"memref.store {val}, %out[%i] : memref<{y_total}xf32>"]
    ysizes.append(("out", y_total, "out"))
    ybufs.append(out)
    unpack_k = _flat_kernel("g1x1_unpack_y", by, ylines, ysizes, ybufs, y_total,
                            {"groups": grp, "tail": tail_list})
    return [pack_k, gemm_k, unpack_k], {xt_ws[0]: x_total, yt_ws[0]: y_total}
