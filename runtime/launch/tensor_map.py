"""Host-side tensor maps of the TF32 wgmma GEMM kernel with TMA staging (#585, part of #560).

Trusted runtime code (docs/TRUST_BOUNDARY.md). A compiler description whose
``argument_abi`` ends in ``"tensormap"`` entries carries ``tensor_maps``
(``kcert.tensor-maps/v1``, printed by extract/public/public_source.ml from the
Rocq plan ``wg_tma_maps``, emit/WgmmaTf32GemmPrinter.v). Each kernel
argument of that kind is the global address of a 128-byte ``CUtensorMap``
that this module derives from the caller and encodes with the driver's
``cuTensorMapEncodeTiled``:

- a rank-2 FP32 tile-mode map over the view argument's allocation (offset 0),
  inner and outer extents from caller integer arguments or constants, the
  outer stride in bytes, element strides 1, no interleave, the described
  swizzle (below), L2 promotion 128B and out-of-bounds fill ``NONE`` (out-of-bounds elements
  read +0, which the kernel relies on for the K front padding and the rows
  and columns beyond the matrix);
- the box of the printed staging area (A ``[20, 64]``, B ``[128, 16]`` or
  ``[20, 128]``; #597: a K-inner box is 20 positions wide to start aligned).
  The wide kernels of #598: single A ``[36, 128]``, B ``[36, 256]`` or ``[256, 32]``; split A ``[20, 128]``,
  B ``[20, 192]`` or ``[192, 16]``.

Swizzle (#798). Each map may carry ``"swizzle"``: ``"none"`` (the default when
absent, and what every printed map so far says), ``"64B"`` or ``"128B"``, encoded
as ``CU_TENSOR_MAP_SWIZZLE_64B`` (2) or ``CU_TENSOR_MAP_SWIZZLE_128B`` (3). A
swizzled map's box inner extent in bytes must equal the swizzle span (16 or 32
FP32 words) and its shared staging offset must be aligned to the swizzle
pattern's repeat (512 or 1024 bytes). The field is the one the extracted
description already prints (extract/public/public_source.ml ``tensor_maps_json``
writes ``"swizzle": "none"``), so a printer of swizzled layouts only changes its
value. Swizzled layouts are admitted from ``PRINTED_SWIZZLED`` (keyed by operand,
box and swizzle), which is empty until the printer of the pre-split GEMM lands;
its entries are added with that printer, as ``PRINTED`` was.

Rank 3 (#798). The pre-split kernel (emit/WgmmaPresplitGemmPrinter.v ``wp_tma_maps``) reads each two-plane
workspace through one rank-3 map: the extents are ``[inner, outer, 2]``, ``plane_stride_bytes`` is the byte
distance of the second plane (a 16-byte multiple at least the extent of one plane), and the box ``[32, rows, 2]``
spans both planes, with the 128-byte swizzle. Element strides are ``[1, 1, 1]``.

Rank 4 (L1 #3). The B map of a batched pre-split kernel has a batch dimension before the planes: the extents are
``[inner, outer, batches, 2]`` (``batches`` a constant), ``batch_stride_bytes`` is the byte distance of two batches
(a 16-byte multiple at least the extent of one batch's rows) and ``plane_stride_bytes`` that of the planes (at least
the extent of all the batches), the box ``[32, 192, 1, 2]`` reads one batch, so the rows (columns of C) past a
batch's last are zero-filled rather than read from the next batch. Element strides are ``[1, 1, 1, 1]``. The rank
(at most 5 for a tiled map) and every stride below ``2^40`` are checked as for rank 3.

Raw maps of the in-kernel pre-split form (emit/WgmmaPresplitGemmPrinter.v ``wpi_tma_maps``). The kernel loads the
caller's FP32 A and B through swizzled maps without planes: rank 2 ``[inner, outer]`` (A ``[32, 128]`` into the A hi
tile, a transposed A ``[32, 32]`` blocks into the A lo tile, a TN B ``[32, 160]`` into the B hi tile, an NN B
``[32, 32]`` blocks into the B lo tile), or, for a batched B, rank 3 with ``"layout": "batched"``: extents
``[inner, outer, batches]`` (``batches`` a constant), ``batch_stride_bytes`` the byte distance of two batches (a
16-byte multiple at least the extent of one batch), box ``[32, rows, 1]``. Their (operand, box, swizzle, shared
offset) must be one of ``PRINTED_SWIZZLED``.

General maps (the direct wgmma convolution, emit/WgmmaConvPrinter.v ``wc_tma_maps``). A map with
``"layout": "general"`` has rank 3 or 4, constant ``extents`` (innermost first) and ``strides_bytes`` for the
dimensions after the first; each stride is a 16-byte multiple below ``2^40`` covering the dimension before it. The
input map is ``[IC, W, H, images]`` with box ``[CH, TW, TH, 1]``; the weight map is ``[IC, taps, OC]`` with box
``[CH, 1, OC]``. With the TMA store epilogue (#63) the output map is ``[plane, OC, batches]`` with box
``[64, OC, 1]`` and no swizzle, stored from shared memory, not loaded. Their (operand, box, swizzle, shared offset)
must be one of ``PRINTED_GENERAL``.

Im2col maps (the im2col form of the direct wgmma convolution, WgmmaConvPlan.wc_im2colb; h100@v0 TMA im2col premise,
spec/target/TmaIm2col.v). A general map with ``"mode": "im2col"`` is encoded with ``cuTensorMapEncodeIm2col``: rank 4
``[IC, W, H, images]``, or rank 5 ``[IC, W, H, D, volumes]`` for the volumetric form (WgmmaConvPrinter.wc3_volumeb;
h100@v0 rank-5 TMA im2col premise, spec/target/TmaIm2col5.v), ``box`` is ``[channels per pixel, pixels per column]``
(``[32, 256]``, 128-byte swizzle, at stage byte 0), and ``lower_corner`` / ``upper_corner`` are the pixel box corners
in ``(W, H)`` (rank 4) or ``(W, H, D)`` (rank 5), each in ``[-16, 15]`` (the premise's range). The weight map of that
form lands after the 256 A rows (byte 32768).

``tensor_map_parameters`` validates, before any encoding, that every element
the map can address in bounds lies inside the view's allocation, that the
global address and the stride are 16-byte multiples, that the extents are
in ``[1, 2^32]`` (any inner extent: #597 starts the K boxes at a 16-byte
aligned coordinate, the condition the H100 probe of #588 found), the stride below ``2^40``, the box at most 256 per
dimension with a 16-byte multiple inner extent, and that the description
names exactly the printed layout. The encoding itself needs a device with
TMA (compute capability 9.0); on an A100 the driver refuses it
(``CUDA_ERROR_NOT_SUPPORTED``), so on non-Hopper hosts only the parameters are checked
(test/wgmma/check_wgmma_tma_maps.py).
"""
from __future__ import annotations

import ctypes
from typing import Any

from kcert.diagnostics import Rejected

SCHEMA = "kcert.tensor-maps/v1"
FLOAT32 = 7            # CU_TENSOR_MAP_DATA_TYPE_FLOAT32
BFLOAT16 = 9           # CU_TENSOR_MAP_DATA_TYPE_BFLOAT16
TFLOAT32 = 11          # CU_TENSOR_MAP_DATA_TYPE_TFLOAT32 (non-FTZ)
INTERLEAVE_NONE = 0    # CU_TENSOR_MAP_INTERLEAVE_NONE
SWIZZLE_NONE = 0       # CU_TENSOR_MAP_SWIZZLE_NONE
SWIZZLE_32B = 1        # CU_TENSOR_MAP_SWIZZLE_32B (not admitted)
SWIZZLE_64B = 2        # CU_TENSOR_MAP_SWIZZLE_64B
SWIZZLE_128B = 3       # CU_TENSOR_MAP_SWIZZLE_128B
# Admitted swizzles: driver constant, required box inner extent in bytes, shared staging alignment in bytes.
SWIZZLES = {"none": (SWIZZLE_NONE, None, None), "64B": (SWIZZLE_64B, 64, 512), "128B": (SWIZZLE_128B, 128, 1024)}
L2_PROMOTION_128B = 2  # CU_TENSOR_MAP_L2_PROMOTION_L2_128B
L2_PROMOTION_256B = 3  # CU_TENSOR_MAP_L2_PROMOTION_L2_256B
L2_PROMOTIONS = {"128B": L2_PROMOTION_128B, "256B": L2_PROMOTION_256B}
# 256-byte L2 promotion: the in-kernel pre-split TN B map only (a cache hint; the words are unchanged)
L2_256B_ADMITTED = {("B", (32, 160), "128B")}
OOB_FILL_NONE = 0      # CU_TENSOR_MAP_FLOAT_OOB_FILL_NONE: out-of-bounds elements are +0
TENSOR_MAP_BYTES = 128
# The printed layouts (analyses/wgmma/WgmmaTmaStaging.v): operand, box and shared staging offset.
# #597: the K-inner boxes are 20 positions wide (16 plus the start shift) and B starts at word 7424.
PRINTED = {("A", (20, 64)): 24576, ("B", (128, 16)): 29696, ("B", (20, 128)): 29696}
# The wide kernels (#598, emit/WgmmaWideGemmPrinter.v [ww_tma_maps]): raw stage 0 of the raw ring, after the
# operand ring (2 stages single, 3 split); their K-inner boxes are CH + 4 positions wide (#597): single A [36, 128],
# B [36, 256] or [256, 32]; split A [20, 128], B [20, 192] or [192, 16].
PRINTED.update({("A", (36, 128)): 98304, ("B", (36, 256)): 116736, ("B", (256, 32)): 116736,
                ("B", (36, 128)): 83968, ("A", (20, 128)): 122880, ("B", (20, 192)): 133120, ("B", (192, 16)): 133120})
# Width 128 uses the same A box at the start of a smaller operand ring.
PRINTED_ALTERNATE = {("A", (36, 128)): (65536,)}
# Swizzled printed layouts (#798): (operand, box, swizzle) -> shared staging offset. Empty until the printer of
# the pre-split GEMM lands; its swizzled maps get their entries here with it.
PRINTED_SWIZZLED: dict[tuple[str, tuple[int, ...], str], int] = {}
# The pre-split kernel (#798, emit/WgmmaPresplitGemmPrinter.v [wp_tma_maps]): rank-3 boxes of 32 terms x the tile
# rows x the two planes into operand stage 0, A at byte 0 and B at byte 32768 (analyses/wgmma/WgmmaPresplitPlan.v).
# The B box has the block tile's 160 columns; 192 is the box of the earlier 128 x 192 printer, kept so that a
# compiler built before the 160-column tile (the window control) still launches through this runtime.
PRINTED_SWIZZLED.update({("A", (32, 128, 2), "128B"): 0, ("B", (32, 160, 2), "128B"): 32768,
                         ("B", (32, 192, 2), "128B"): 32768})
# The batched pre-split kernel (L1 #3): the B box of one batch, rank 4, into the same staging area.
PRINTED_SWIZZLED.update({("B", (32, 160, 1, 2), "128B"): 32768, ("B", (32, 192, 1, 2), "128B"): 32768})
# The in-kernel pre-split form (emit/WgmmaPresplitGemmPrinter.v [wpi_tma_maps]): raw FP32 boxes without planes into
# operand stage 0. K-major operands land in their hi tile (A at byte 0, B at 32768); N-major operands (an NN B, a
# transposed A) as 32 x 32 blocks in their lo tile (A at 16384, B at 53248). A batched B is rank 3 (layout "batched").
PRINTED_SWIZZLED.update({("A", (32, 128), "128B"): 0, ("A", (32, 32), "128B"): 16384,
                         ("B", (32, 160), "128B"): 32768, ("B", (32, 32), "128B"): 53248,
                         ("B", (32, 160, 1), "128B"): 32768, ("B", (32, 32, 1), "128B"): 53248})
# The direct wgmma convolution (emit/WgmmaConvPrinter.v [wc_tma_maps]): the input box of a 128-pixel tile
# (TW x TH = 128) at stage byte 0, the weight box of OC = 256, 128, 64 or 32 channels after the 128 A rows of CH words
# (WgmmaConvPrinter.wc_oc_printedb: OC*CH a multiple of 1024, so no [16, 1, 32] box).
PRINTED_GENERAL: dict[tuple[str, tuple[int, ...], str], int] = {}
for _tw in (128, 64, 32):
    PRINTED_GENERAL[("X", (32, _tw, 128 // _tw, 1), "128B")] = 0
    PRINTED_GENERAL[("X", (16, _tw, 128 // _tw, 1), "64B")] = 0
for _oc in (256, 128, 64, 32):
    PRINTED_GENERAL[("W", (32, 1, _oc), "128B")] = 16384
PRINTED_GENERAL[("W", (16, 1, 128), "64B")] = 8192
PRINTED_GENERAL[("W", (16, 1, 64), "64B")] = 8192
# The output map of the TMA store epilogue (#63, one block per SM, 8 x 16 KB ring): the box (64, OC, 1) of the
# packed (plane, OC, batches) output, stored from the consumers' buffers after the ring (h100@v0 bulk-store premise).
PRINTED_GENERAL[("O", (64, 128, 1), "none")] = 8 * 16384
# The width-folded cropped convolution's eight-channel output box (WgmmaFoldedTmaPrinter.v).
PRINTED_GENERAL[("O", (256, 8, 1), "none")] = 196864

# Width-128 GEMM: each CTA multicasts half of the raw B box. C uses two independent output buffers.
PRINTED_GENERAL[("B", (32, 1, 64), "128B")] = 83968
PRINTED_GENERAL[("O", (128, 64, 1), "none")] = 139264
# Direct RNA ring: packed K-major maps load descriptor-ready A and B words.
# Only this output map may clip to the caller's active row count.
DIRECT_RNA_GENERAL = {("A", (32, 1, 128), "128B"): 0,
                      ("B", (32, 1, 64), "128B"): 16384,
                      ("O", (128, 64, 1), "none"): 131072}


DIRECT_TFLOAT32 = {("A", 0): 0, ("B", 1): 16384}
DIRECT_OUTPUT_OFFSETS = (131072, 147456)
DIRECT_FUSED_REGISTER_ENTRY = "wide_pointwise_tma_rne_register"
DIRECT_TN_SPLIT_ENTRY = "wide_tma_rne_tn_split"
DIRECT_SMALL_TN = "wide_tma_rne_small_tn"
DIRECT_RNE_ENTRIES = ("wide_pointwise_tma_rne", "wide_strided_reduction", "wide_tma_rne_gemm",
                      DIRECT_FUSED_REGISTER_ENTRY, DIRECT_TN_SPLIT_ENTRY, DIRECT_SMALL_TN)
DIRECT_RNE_MAX_CHUNKS = 512
DIRECT_RNE_DEEP_CHUNKS = 1024
# WgmmaRnaDirect.v: six 32 KiB operand stages and six barrier pairs,
# plus room to align the shared arena. Register publication omits the output tile.
DIRECT_RNE_SIX_STAGE_REGISTER_BYTES = 6 * (32 * 1024 + 16) + 1024
DIRECT_RNE_FOUR_STAGE_REGISTER_BYTES = 4 * (32 * 1024 + 16) + 1024
DIRECT_RNE_SIX_STAGE_CLUSTER_BYTES = 6 * (32 * 1024 + 24) + 1024
DIRECT_RNE_FOUR_STAGE_CLUSTER_BYTES = 4 * (32 * 1024 + 24) + 1024


def _direct_tfloat32_map(entry: dict[str, Any]) -> bool:
    offset = DIRECT_TFLOAT32.get((entry.get("operand"), entry.get("view")))
    return (offset is not None and entry.get("rank") == 3
            and entry.get("box") in ([32, 1, 128], [32, 1, 64])
            and entry.get("layout") == "general" and entry.get("mode", "tiled") == "tiled"
            and entry.get("swizzle") == "128B" and entry.get("shared_offset_bytes") == offset)


# The opt-in register-A direct RNE GEMM (#1384, WgmmaDirectRneGemmRs.v): an FP32 map of the MN-major operand X
# ([32, P/32, K], 32 x 32 SW128 boxes at the A slot) and the packed TFLOAT32 B map of the direct route. The streaming
# 1x1 (#1517, drg_bind_stream) reads the caller's X [B, K, N] through the rank-4 form [32, P/32, K, B] (box
# [32, 1, 32, 1]), its K extent the caller's K so the kernel's K residue rows read +0.
DIRECT_RS_ENTRY = "wide_tma_rne_gemm_rs"
# The register-A route with a fused epilogue (WgmmaDirectRneGemmRs.drer_native) prints the same register-A body
# behind drg_rs_caller_check, so it reads the same checked X and packed B maps.
DIRECT_RS_EPILOGUE_ENTRY = "wide_tma_rne_gemm_rs_epilogue"
DIRECT_RS_ENTRIES = (DIRECT_RS_ENTRY, DIRECT_RS_EPILOGUE_ENTRY)


def _direct_rs_x_map(entry: dict[str, Any]) -> bool:
    return (entry.get("operand") == "X" and entry.get("view") == 0
            and (entry.get("rank"), entry.get("box")) in ((3, [32, 1, 32]), (4, [32, 1, 32, 1]))
            and entry.get("layout") == "general"
            and entry.get("mode", "tiled") == "tiled" and entry.get("swizzle") == "128B"
            and entry.get("shared_offset_bytes") == 0 and entry.get("element") == "f32")


def _direct_rs_layout(maps: list[dict[str, Any]]) -> None:
    if (len(maps) != 2 or any(not isinstance(entry, dict) for entry in maps) or not _direct_rs_x_map(maps[0])
            or maps[1].get("view") != 1 or not _direct_tfloat32_map(maps[1])):
        raise TensorMapRejected("register-A direct TFloat32 maps differ from the checked X and packed B layout")


def _direct_rna_output(entry: dict[str, Any]) -> bool:
    return (entry.get("operand") == "O" and entry.get("box") == [128, 64, 1]
            and entry.get("shared_offset_bytes") in DIRECT_OUTPUT_OFFSETS)


def _small_tn_map(entry: dict[str, Any], operand: str, view: int, depth: int, offset: int) -> bool:
    return (entry.get("operand") == operand and entry.get("view") == view and entry.get("rank") == 3
            and entry.get("layout") == "general" and entry.get("mode", "tiled") == "tiled"
            and entry.get("box") == [32, 1, depth] and entry.get("swizzle") == "128B"
            and entry.get("shared_offset_bytes") == offset)


def _small_tn_layout(description, maps):
    if len(maps) == 2 and all(isinstance(m, dict) for m in maps):
        for rows, columns in ((64, 64), (64, 128), (128, 64)):
            if (_small_tn_map(maps[0], "A", 0, rows, 0) and
                    _small_tn_map(maps[1], "B", 1, columns, 128*rows) and
                    description.get("block_dim") == [128 + 2*rows, 1, 1] and
                    description.get("dynamic_smem_bytes") == 4*(rows+columns)*128+1120):
                return
    raise TensorMapRejected("Small TN requires the checked pair of packed operand boxes, block and shared arena")


def _direct_rne_layout(maps: list[dict[str, Any]], entry_point: str) -> None:
    if len(maps) not in (2, 3) or any(not isinstance(entry, dict) for entry in maps):
        raise TensorMapRejected("direct TFloat32 needs two operand maps and an optional FP32 output map")
    a, b = maps[:2]
    if any(entry.get("view") != view or not _direct_tfloat32_map(entry)
           for view, entry in enumerate((a, b))):
        raise TensorMapRejected("direct TFloat32 map differs from its checked packed operand layout")
    if len(maps) == 2:
        # The strided reduction and earlier receipts use only the original operand maps.
        return
    elif entry_point not in ("wide_strided_reduction", DIRECT_FUSED_REGISTER_ENTRY):
        output = maps[2]
        extents = output.get("extents")
        if (_direct_rna_output(output) and output.get("view") == 2 and output.get("rank") == 3
                and output.get("layout") == "general" and output.get("mode", "tiled") == "tiled"
                and output.get("swizzle") == "none" and isinstance(extents, list) and len(extents) == 3
                and extents[1:] == [{"argument": 3}, {"constant": 1}]):
            return
    raise TensorMapRejected("direct TFloat32 maps differ from the checked load and store layout")
# The tap-reuse form (WgmmaConvPlan.wc_tapreuseb, #65 and #78; h100@v0 shifted-descriptor premise): an input region
# of TH x RW pixels per filter row (TW = 128: 1 x 144; TW = 64: 2 x 72; 144 rows, 18432 bytes, for filters of 2 to 7
# columns) at the A ring's stages, and the weight tiles after the two A stages of CPT regions (CPT = 1 at OC = 32,
# 1 or 2 at OC = 64).
TAPREUSE_GENERAL: dict[tuple[str, tuple[int, ...], str], tuple[int, ...]] = {
    ("X", (32, 144, 1, 1), "128B"): (0,), ("X", (32, 72, 2, 1), "128B"): (0,),
    ("W", (32, 1, 32), "128B"): (2 * 18432,), ("W", (32, 1, 64), "128B"): (2 * 18432, 4 * 18432)}
# The im2col form: the input map is an im2col map (box [32, 256]/[32, 64] for 128B swizzle or [16, 256]/[16, 64] for
# 64B swizzle) at stage byte 0; the weight tiles of OC = 128, 64, or 32 channels follow the A rows (32768/8192 bytes for
# 128B swizzle, 16384/4096 bytes for 64B swizzle).
IM2COL_GENERAL: dict[tuple[str, tuple[int, ...], str], tuple[int, ...]] = {
    ("X", (32, 256), "128B"): (0,), ("X", (32, 64), "128B"): (0,),
    ("W", (32, 1, 128), "128B"): (32768, 8192),
    ("W", (32, 1, 64), "128B"): (32768, 8192),
    ("W", (32, 1, 32), "128B"): (32768, 8192),
    ("X", (16, 256), "64B"): (0,), ("X", (16, 64), "64B"): (0,),
    ("W", (16, 1, 128), "64B"): (16384, 4096),
    ("W", (16, 1, 64), "64B"): (16384, 4096),
    ("W", (16, 1, 32), "64B"): (16384, 4096)}
IM2COL_CORNER = (-16, 15)
FIXED = {"element": "f32", "interleave": "none", "oob_fill": "zero"}
ELEMENTS = {"f32": (FLOAT32, 4), "tf32-rne": (TFLOAT32, 4), "bf16": (BFLOAT16, 2)}


def swizzle_of(entry: dict[str, Any]) -> str:
    """The described swizzle of one map, validated against its box and shared staging offset."""
    swizzle = entry.get("swizzle", "none")
    if not isinstance(swizzle, str) or swizzle not in SWIZZLES:
        raise TensorMapRejected("a tensor map swizzle is not none, 64B or 128B")
    _, span, alignment = SWIZZLES[swizzle]
    if span is not None:
        box, offset = entry.get("box"), entry.get("shared_offset_bytes")
        format_name = entry.get("element", "f32")
        element = ELEMENTS.get(format_name) if isinstance(format_name, str) else None
        if (element is None or not isinstance(box, list) or len(box) not in (2, 3, 4)
                or type(box[0]) is not int or element[1] * box[0] != span):
            raise TensorMapRejected("a swizzled tensor map box inner extent differs from the swizzle span")
        if type(offset) is not int or offset % alignment:
            raise TensorMapRejected("a swizzled tensor map shared staging offset is not swizzle-aligned")
    return swizzle


class TensorMapRejected(Rejected):
    pass


def described_maps(description: dict[str, Any]) -> list[dict[str, Any]]:
    """The described maps, checked against the argument ABI: one per trailing ``tensormap`` entry."""
    abi = description.get("argument_abi")
    if not isinstance(abi, list):
        raise TensorMapRejected("the description has no argument ABI")
    count = sum(1 for item in abi if item == "tensormap")
    block = description.get("tensor_maps")
    if count == 0:
        if block is not None:
            raise TensorMapRejected("tensor maps are described without tensormap arguments")
        return []
    if abi[-count:] != ["tensormap"] * count:
        raise TensorMapRejected("tensormap arguments must follow the source arguments")
    if not isinstance(block, dict) or block.get("schema") != SCHEMA or not isinstance(block.get("maps"), list):
        raise TensorMapRejected("tensormap arguments require kcert.tensor-maps/v1")
    maps = block["maps"]
    if len(maps) != count:
        raise TensorMapRejected("the tensor maps differ from the tensormap arguments")
    first = len(abi) - count
    entry_point = description.get("entry_point")
    bf16_wgmma = entry_point == "bf16_wgmma_gemm"
    if bf16_wgmma and count != 2:
        raise TensorMapRejected("BF16 WGMMA requires two operand maps")
    rne = entry_point in DIRECT_RNE_ENTRIES
    rs = entry_point in DIRECT_RS_ENTRIES
    if entry_point == DIRECT_SMALL_TN:
        _small_tn_layout(description, maps)
    elif rne:
        _direct_rne_layout(maps, entry_point)
    if rs:
        _direct_rs_layout(maps)
    for index, entry in enumerate(maps):
        if not isinstance(entry, dict) or entry.get("argument") != first + index:
            raise TensorMapRejected("a tensor map names another argument")
        fixed = FIXED
        if bf16_wgmma:
            fixed = {**FIXED, "element": "bf16"}
        elif (rne and index < 2) or (rs and index == 1):
            fixed = {**FIXED, "element": "tf32-rne"}
        if any(entry.get(key) != value for key, value in fixed.items()):
            raise TensorMapRejected("a tensor map differs from the printed encoding")
        promotion = entry.get("l2_promotion")
        if promotion not in L2_PROMOTIONS or (promotion == "256B" and
                (entry.get("operand"), tuple(entry.get("box", ())), entry.get("swizzle", "none")) not in L2_256B_ADMITTED):
            raise TensorMapRejected("a tensor map differs from the printed encoding")
        rank = entry.get("rank")
        if rank not in (2, 3, 4, 5):
            raise TensorMapRejected("a tensor map differs from the printed encoding")
        estrides = entry.get("element_strides")
        im2col_strided = (
            entry.get("mode") == "im2col" and isinstance(estrides, list) and len(estrides) == rank
            and all(type(v) is int and 1 <= v <= 8 for v in estrides)
            and estrides[0] == 1 and estrides[-1] == 1
        )
        if estrides != [1] * rank and not im2col_strided:
            raise TensorMapRejected("a tensor map differs from the printed encoding")
        swizzle = swizzle_of(entry)
        if bf16_wgmma:
            rows = 64 if index == 0 else 8
            operand = {
                "operand": "A" if index == 0 else "B", "view": index, "rank": 2,
                "layout": "general", "box": [64, rows], "shared_offset_bytes": 8192 * index,
                "extents": [{"constant": 16}, {"constant": rows}], "strides_bytes": [32],
            }
            if (any(entry.get(key) != value for key, value in operand.items())
                    or entry.get("mode", "tiled") != "tiled" or swizzle != "128B"
                    or first <= index or abi[index] != "pointer"
                    or any(key in entry for key in ("lower_corner", "upper_corner"))):
                raise TensorMapRejected("BF16 WGMMA tensor map differs from the checked K-major tile")
            continue
        if entry.get("layout") == "general":
            box = entry.get("box")
            im2col = entry.get("mode", "tiled")
            if im2col not in ("tiled", "im2col"):
                raise TensorMapRejected("a tensor map mode is not tiled or im2col")
            im2col = im2col == "im2col"
            # only the output map of the TMA store epilogue is unswizzled; an im2col box is [channels, pixels];
            # rank 5 only for an im2col map (the volumetric form)
            if rank not in ((3, 4, 5) if im2col else (3, 4)) or (swizzle == "none") != (entry.get("operand") == "O") \
                    or not isinstance(box, list) or len(box) != (2 if im2col else rank) \
                    or (im2col and (rank not in (4, 5) or entry.get("operand") != "X")):
                raise TensorMapRejected("a tensor map box differs from the printed staging area")
            if im2col:
                for corner in ("lower_corner", "upper_corner"):
                    values = entry.get(corner)
                    if not isinstance(values, list) or len(values) != rank - 2 or any(
                            type(v) is not int or not IM2COL_CORNER[0] <= v <= IM2COL_CORNER[1] for v in values):
                        raise TensorMapRejected("an im2col tensor map corner is outside the premise's range")
            elif "lower_corner" in entry or "upper_corner" in entry:
                raise TensorMapRejected("only an im2col tensor map has corners")
            key = (entry.get("operand"), tuple(box), swizzle)
            printed, offset = (None if im2col else PRINTED_GENERAL.get(key)), entry.get("shared_offset_bytes")
            if type(offset) is not int or not ((printed is not None and printed == offset) or
                                               (not im2col and offset == DIRECT_RNA_GENERAL.get(key)) or
                                               (rne and (_direct_tfloat32_map(entry) or _direct_rna_output(entry))) or
                                               entry_point == DIRECT_SMALL_TN or
                                               (rs and (_direct_rs_x_map(entry) or _direct_tfloat32_map(entry))) or
                                               offset in TAPREUSE_GENERAL.get(key, ()) or
                                               offset in IM2COL_GENERAL.get(key, ())):
                raise TensorMapRejected("a tensor map box differs from the printed staging area")
            view = entry.get("view")
            if type(view) is not int or not 0 <= view < first or abi[view] != "pointer":
                raise TensorMapRejected("a tensor map view is not a pointer argument")
            continue
        if entry.get("layout") == "batched":
            # the in-kernel pre-split form's batched B: rank 3 [inner, outer, batches], box [32, rows, 1], swizzled
            box = entry.get("box")
            if rank != 3 or swizzle == "none" or not isinstance(box, list) or len(box) != 3 or box[2] != 1:
                raise TensorMapRejected("a tensor map box differs from the printed staging area")
            printed = PRINTED_SWIZZLED.get((entry.get("operand"), tuple(box), swizzle))
            if printed is None or printed != entry.get("shared_offset_bytes"):
                raise TensorMapRejected("a tensor map box differs from the printed staging area")
            view = entry.get("view")
            if type(view) is not int or not 0 <= view < first or abi[view] != "pointer":
                raise TensorMapRejected("a tensor map view is not a pointer argument")
            continue
        if "layout" in entry:
            raise TensorMapRejected("a tensor map differs from the printed encoding")
        box = entry.get("box")
        if not isinstance(box, list) or len(box) != rank:
            raise TensorMapRejected("a tensor map box differs from the printed staging area")
        if rank >= 3 and (box[-1] != 2 or swizzle == "none"):
            raise TensorMapRejected("a tensor map box differs from the printed staging area")
        if rank == 4 and box[2] != 1:
            raise TensorMapRejected("a tensor map box differs from the printed staging area")
        key = (entry.get("operand"), tuple(box))
        printed = PRINTED.get(key) if swizzle == "none" else PRINTED_SWIZZLED.get((*key, swizzle))
        offset = entry.get("shared_offset_bytes")
        if type(offset) is not int or (offset != printed and not (
                swizzle == "none" and offset in PRINTED_ALTERNATE.get(key, ()))):
            raise TensorMapRejected("a tensor map box differs from the printed staging area")
        view = entry.get("view")
        if type(view) is not int or not 0 <= view < first or abi[view] != "pointer":
            raise TensorMapRejected("a tensor map view is not a pointer argument")
    return maps


def _extent(extent: Any, arguments: list[dict[str, Any]], abi: list[str]) -> int:
    if isinstance(extent, dict) and set(extent) == {"constant"} and type(extent["constant"]) is int:
        return extent["constant"]
    if isinstance(extent, dict) and set(extent) == {"argument"} and type(extent["argument"]) is int:
        position = extent["argument"]
        if not 0 <= position < len(arguments) or abi[position] != "index64" or type(arguments[position].get("integer")) is not int:
            raise TensorMapRejected("a tensor map extent names no integer argument")
        return arguments[position]["integer"]
    raise TensorMapRejected("a tensor map extent is malformed")


def tensor_map_parameters(description: dict[str, Any], caller: dict[str, Any],
                          addresses: dict[int, int] | None = None) -> list[dict[str, Any]]:
    """The cuTensorMapEncodeTiled arguments of every described map for this caller, validated.

    ``addresses`` maps allocation identities to device addresses; without it the
    address checks are skipped (the CPU check) and ``global_address`` is ``None``.
    """
    maps = described_maps(description)
    abi = description["argument_abi"]
    arguments = caller.get("arguments")
    if not isinstance(arguments, list) or len(arguments) != len(abi) - len(maps):
        raise TensorMapRejected("the caller arguments differ from the source ABI")
    sizes = {entry["identity"]: entry["size"] for entry in caller.get("allocations", [])}
    result = []
    for entry in maps:
        view = arguments[entry["view"]]
        if view.get("offset", 0) != 0 or view.get("stride", 1) != 1 or view.get("allocation") not in sizes:
            raise TensorMapRejected("a tensor map view requires an identity descriptor of a caller allocation")
        rank = entry["rank"]
        extents = entry.get("extents")
        if not isinstance(extents, list) or len(extents) != rank:
            raise TensorMapRejected("a tensor map extent is malformed")
        if entry.get("layout") == "general":
            result.append(_general_parameters(entry, extents, sizes[view["allocation"]], addresses,
                                              view, arguments, abi))
            continue
        if entry.get("layout") == "batched":
            result.append(_batched_parameters(entry, extents, arguments, abi, sizes[view["allocation"]], addresses, view))
            continue
        if rank >= 3 and extents[-1] != {"constant": 2}:
            raise TensorMapRejected("a rank-3 or rank-4 tensor map must have two planes")
        batches = 1
        if rank == 4:
            if not isinstance(extents[2], dict) or set(extents[2]) != {"constant"} or type(extents[2]["constant"]) is not int:
                raise TensorMapRejected("a rank-4 tensor map batch extent must be a constant")
            batches = extents[2]["constant"]
            if not 1 <= batches <= 2**32:
                raise TensorMapRejected("tensor map extents must lie in [1, 2^32]")
        inner, outer = (_extent(extent, arguments, abi) for extent in extents[:2])
        stride = entry["outer_stride_bytes"]
        box = entry["box"]
        if not (1 <= inner <= 2**32 and 1 <= outer <= 2**32):
            raise TensorMapRejected("tensor map extents must lie in [1, 2^32]")
        # #588 found that an H100 faults on a tile-mode copy whose inner box *start* is not a 16-byte multiple;
        # #597 starts every K-inner box at a 16-byte aligned coordinate (analyses/wgmma/WgmmaTmaStaging.v,
        # wgt_shift_aligned), so the inner extent itself (61-63 probed fine) is no longer refused.
        if type(stride) is not int or stride % 16 or not 0 < stride < 2**40 or stride < 4 * inner:
            raise TensorMapRejected("the tensor map stride must be a 16-byte multiple below 2^40 covering a row")
        if any(not 1 <= value <= 256 for value in box) or (4 * box[0]) % 16:
            raise TensorMapRejected("the tensor map box is outside the encodable range")
        plane = (outer - 1) * stride + 4 * inner
        strides = [stride]
        if rank == 4:
            batch_stride = entry.get("batch_stride_bytes")
            if type(batch_stride) is not int or batch_stride % 16 or not 0 < batch_stride < 2**40 or batch_stride < plane:
                raise TensorMapRejected("the tensor map batch stride must be a 16-byte multiple below 2^40 covering a batch")
            strides.append(batch_stride)
            plane = (batches - 1) * batch_stride + plane
        elif "batch_stride_bytes" in entry:
            raise TensorMapRejected("only a rank-4 tensor map has a batch stride")
        last = plane
        if rank >= 3:
            planes = entry.get("plane_stride_bytes")
            if type(planes) is not int or planes % 16 or not 0 < planes < 2**40 or planes < plane:
                raise TensorMapRejected("the tensor map plane stride must be a 16-byte multiple below 2^40 covering a plane")
            strides.append(planes)
            last = planes + plane
        if last > sizes[view["allocation"]]:
            raise TensorMapRejected("the tensor map addresses bytes outside its view's allocation")
        address = None
        if addresses is not None:
            address = addresses[view["allocation"]]
            if address % 16:
                raise TensorMapRejected("the tensor map global address must be 16-byte aligned")
        result.append({"operand": entry["operand"], "argument": entry["argument"], "data_type": FLOAT32, "rank": rank,
                       "global_address": address,
                       "global_dim": [inner, outer] + ([batches] if rank == 4 else []) + ([2] if rank >= 3 else []),
                       "global_strides": strides,
                       "box_dim": list(box), "element_strides": [1] * rank, "interleave": INTERLEAVE_NONE,
                       "swizzle": SWIZZLES[swizzle_of(entry)][0], "l2_promotion": L2_PROMOTIONS[entry["l2_promotion"]],
                       "oob_fill": OOB_FILL_NONE})
    if result and description.get("entry_point") in DIRECT_RNE_ENTRIES:
        a, b = (params["global_dim"] for params in result[:2])
        fused_register = description["entry_point"] == DIRECT_FUSED_REGISTER_ENTRY
        if description["entry_point"] == DIRECT_TN_SPLIT_ENTRY:
            grid = description.get("grid_dim", [])
            if (len(result) != 2 or len(grid) != 3 or type(grid[2]) is not int
                    or not 2 <= grid[2] <= a[1] <= DIRECT_RNE_DEEP_CHUNKS or a[1] != b[1]
                    or a[1] % grid[2] or a[1] // grid[2] > DIRECT_RNE_MAX_CHUNKS):
                raise TensorMapRejected("TN split-K requires two packed operands and whole K chunks in every slice")
        elif description["entry_point"] == DIRECT_SMALL_TN:
            if a[1] != b[1] or a[1] > DIRECT_RNE_MAX_CHUNKS:
                raise TensorMapRejected("Small TN requires matching packed K extents of up to 512 chunks")
        elif fused_register or max(a[1], b[1]) > DIRECT_RNE_MAX_CHUNKS:
            arena_bytes = description.get("dynamic_smem_bytes")
            six_stage = arena_bytes in (DIRECT_RNE_SIX_STAGE_REGISTER_BYTES, DIRECT_RNE_SIX_STAGE_CLUSTER_BYTES)
            if six_stage or fused_register:
                if (len(result) != 2 or (not fused_register and description["entry_point"] != "wide_tma_rne_gemm")
                        or (fused_register and arena_bytes not in (DIRECT_RNE_FOUR_STAGE_REGISTER_BYTES,
                                                                  DIRECT_RNE_FOUR_STAGE_CLUSTER_BYTES,
                                                                  DIRECT_RNE_SIX_STAGE_REGISTER_BYTES,
                                                                  DIRECT_RNE_SIX_STAGE_CLUSTER_BYTES))
                        or b[2] != 32768
                        or description.get("tensor_map_passing") != "grid-constant"
                        or description.get("smem_optin") is not True):
                    raise TensorMapRejected("direct TFloat32 register-ring maps require the checked deep layout")
            block = [384, 1, 1] if len(result) == 3 or six_stage or fused_register else [256, 1, 1]
            if (description["entry_point"] == "wide_strided_reduction" or a != [32, DIRECT_RNE_DEEP_CHUNKS, 128]
                    or b[1] != DIRECT_RNE_DEEP_CHUNKS or b[2] % 256 or description.get("block_dim") != block
                    or (len(result) == 3 and result[2]["global_dim"][0] != b[2])):
                raise TensorMapRejected("deep direct TFloat32 maps require the checked 128-row cluster layout")
    return result


def _batched_parameters(entry: dict[str, Any], extents: list[Any], arguments: list[dict[str, Any]], abi: list[str],
                        size: int, addresses: dict[int, int] | None, view: dict[str, Any]) -> dict[str, Any]:
    """The encoding arguments of a raw batched map: [inner, outer, batches], the batches at batch_stride_bytes."""
    if not isinstance(extents[2], dict) or set(extents[2]) != {"constant"} or type(extents[2]["constant"]) is not int:
        raise TensorMapRejected("a batched tensor map batch extent must be a constant")
    inner, outer = (_extent(extent, arguments, abi) for extent in extents[:2])
    batches = extents[2]["constant"]
    if not (1 <= inner <= 2**32 and 1 <= outer <= 2**32 and 1 <= batches <= 2**32):
        raise TensorMapRejected("tensor map extents must lie in [1, 2^32]")
    stride, batch_stride, box = entry.get("outer_stride_bytes"), entry.get("batch_stride_bytes"), entry["box"]
    if type(stride) is not int or stride % 16 or not 0 < stride < 2**40 or stride < 4 * inner:
        raise TensorMapRejected("the tensor map stride must be a 16-byte multiple below 2^40 covering a row")
    one = (outer - 1) * stride + 4 * inner
    if type(batch_stride) is not int or batch_stride % 16 or not 0 < batch_stride < 2**40 or batch_stride < one:
        raise TensorMapRejected("the tensor map batch stride must be a 16-byte multiple below 2^40 covering a batch")
    if (batches - 1) * batch_stride + one > size:
        raise TensorMapRejected("the tensor map addresses bytes outside its view's allocation")
    if any(not 1 <= value <= 256 for value in box) or (4 * box[0]) % 16:
        raise TensorMapRejected("the tensor map box is outside the encodable range")
    address = None
    if addresses is not None:
        address = addresses[view["allocation"]]
        if address % 16:
            raise TensorMapRejected("the tensor map global address must be 16-byte aligned")
    return {"operand": entry["operand"], "argument": entry["argument"], "data_type": FLOAT32, "rank": 3,
            "global_address": address, "global_dim": [inner, outer, batches], "global_strides": [stride, batch_stride],
            "box_dim": list(box), "element_strides": [1, 1, 1], "interleave": INTERLEAVE_NONE,
            "swizzle": SWIZZLES[swizzle_of(entry)][0], "l2_promotion": L2_PROMOTION_128B, "oob_fill": OOB_FILL_NONE}


def _general_parameters(entry: dict[str, Any], extents: list[Any], size: int, addresses: dict[int, int] | None,
                        view: dict[str, Any], arguments: list[dict[str, Any]], abi: list[str]) -> dict[str, Any]:
    """Encode constant general maps and the direct output's clipped row extent."""
    rank = entry["rank"]
    data_type, element_bytes = ELEMENTS[entry["element"]]
    dynamic_axis = 1 if _direct_rna_output(entry) else None
    dims = []
    for axis, extent in enumerate(extents):
        if axis == dynamic_axis:
            if not isinstance(extent, dict) or set(extent) != {"argument"}:
                raise TensorMapRejected("the direct RNA output row extent must name a caller argument")
            active = _extent(extent, arguments, abi)
            if active < 0:
                raise TensorMapRejected("the direct RNA output row extent cannot be negative")
            dims.append(max(1, active))  # CUDA requires a nonempty map. Zero rows launch no stores.
        else:
            if not isinstance(extent, dict) or set(extent) != {"constant"} or type(extent["constant"]) is not int:
                raise TensorMapRejected("a general tensor map has constant extents")
            dims.append(extent["constant"])
    if any(not 1 <= d <= 2**32 for d in dims):
        raise TensorMapRejected("tensor map extents must lie in [1, 2^32]")
    strides = entry.get("strides_bytes")
    if not isinstance(strides, list) or len(strides) != rank - 1 or any(type(v) is not int for v in strides):
        raise TensorMapRejected("a general tensor map has one stride per dimension after the first")
    if entry["operand"] == "O" and entry["box"] == [256, 8, 1]:
        if dims[:2] != [65536, 64] or not 1 <= dims[2] <= 128 or strides != [262144, 16777216]:
            raise TensorMapRejected("the cropped folded output map must describe packed NCHW 64x256x256 batches")
    if dynamic_axis is not None and strides[0] != 4 * dims[0]:
        raise TensorMapRejected("the direct GEMM output requires a packed row stride")
    span = element_bytes * dims[0]
    for d, stride in zip(dims[1:], strides):
        if stride % 16 or not 0 < stride < 2**40 or stride < span:
            raise TensorMapRejected("the tensor map stride must be a 16-byte multiple below 2^40 covering a row")
        span = (d - 1) * stride + span
    if span > size:
        raise TensorMapRejected("the tensor map addresses bytes outside its view's allocation")
    box = entry["box"]
    if any(not 1 <= value <= 256 for value in box) or (element_bytes * box[0]) % 16:
        raise TensorMapRejected("the tensor map box is outside the encodable range")
    address = None
    if addresses is not None:
        address = addresses[view["allocation"]]
        if address % 16:
            raise TensorMapRejected("the tensor map global address must be 16-byte aligned")
    tfloat32 = entry["element"] == "tf32-rne"
    if tfloat32 and (dims[0] != 32 or strides != [128, 128 * dims[1]]):
        raise TensorMapRejected("direct TFloat32 maps require a packed K-major allocation")
    result = {"operand": entry["operand"], "argument": entry["argument"],
              "data_type": data_type, "rank": rank,
              "global_address": address, "global_dim": dims, "global_strides": list(strides),
              "box_dim": list(box), "element_strides": [1] * rank, "interleave": INTERLEAVE_NONE,
              "swizzle": SWIZZLES[swizzle_of(entry)][0], "l2_promotion": L2_PROMOTION_128B, "oob_fill": OOB_FILL_NONE}
    if entry.get("mode") == "im2col":
        # cuTensorMapEncodeIm2col: channels per pixel and pixels per column instead of a box
        if box[0] not in (16, 32) or dims[0] % box[0]:
            raise TensorMapRejected("an im2col tensor map reads 16 or 32 of a matching multiple of channels")
        estrides = entry.get("element_strides", [1] * rank)
        if (not isinstance(estrides, list) or len(estrides) != rank or any(type(v) is not int for v in estrides)
                or estrides[0] != 1 or estrides[-1] != 1 or any(not 1 <= v <= 8 for v in estrides)):
            raise TensorMapRejected("im2col element_strides must be [1, sw, sh, ..., 1] in [1, 8]")
        result.update({"mode": "im2col", "box_dim": None, "channels_per_pixel": box[0], "pixels_per_column": box[1],
                       "element_strides": list(estrides),
                       "lower_corner": list(entry["lower_corner"]), "upper_corner": list(entry["upper_corner"])})
    return result


def encode_im2col(cuda: Any, parameters: dict[str, Any]) -> bytes:
    """Encode one im2col map with cuTensorMapEncodeIm2col; returns the 128 bytes to copy to device memory."""
    storage = (ctypes.c_uint8 * (TENSOR_MAP_BYTES + 64))()
    address = (ctypes.addressof(storage) + 63) // 64 * 64
    function = cuda.cuTensorMapEncodeIm2col
    function.restype = ctypes.c_int
    function.argtypes = [ctypes.c_void_p, ctypes.c_int, ctypes.c_uint32, ctypes.c_void_p, ctypes.c_void_p,
                         ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint32, ctypes.c_uint32,
                         ctypes.c_void_p, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int]
    rank = parameters["rank"]
    dims = (ctypes.c_uint64 * rank)(*parameters["global_dim"])
    strides = (ctypes.c_uint64 * (rank - 1))(*parameters["global_strides"])
    lower = (ctypes.c_int * (rank - 2))(*parameters["lower_corner"])
    upper = (ctypes.c_int * (rank - 2))(*parameters["upper_corner"])
    element = (ctypes.c_uint32 * rank)(*parameters["element_strides"])
    status = function(address, parameters["data_type"], rank, ctypes.c_void_p(parameters["global_address"]), dims,
                      strides, lower, upper, parameters["channels_per_pixel"], parameters["pixels_per_column"], element,
                      parameters["interleave"], parameters["swizzle"], parameters["l2_promotion"], parameters["oob_fill"])
    if status:
        raise TensorMapRejected(f"cuTensorMapEncodeIm2col failed with CUDA error {status}")
    return bytes((ctypes.c_uint8 * TENSOR_MAP_BYTES).from_address(address))


def encode(cuda: Any, parameters: dict[str, Any]) -> bytes:
    """Encode one map with the driver; returns the 128 bytes to copy to device memory."""
    if parameters.get("mode") == "im2col":
        return encode_im2col(cuda, parameters)
    storage = (ctypes.c_uint8 * (TENSOR_MAP_BYTES + 64))()
    address = (ctypes.addressof(storage) + 63) // 64 * 64
    function = cuda.cuTensorMapEncodeTiled
    function.restype = ctypes.c_int
    function.argtypes = [ctypes.c_void_p, ctypes.c_int, ctypes.c_uint32, ctypes.c_void_p, ctypes.c_void_p,
                         ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_int, ctypes.c_int,
                         ctypes.c_int, ctypes.c_int]
    rank = parameters["rank"]
    dims = (ctypes.c_uint64 * rank)(*parameters["global_dim"])
    strides = (ctypes.c_uint64 * (rank - 1))(*parameters["global_strides"])
    box = (ctypes.c_uint32 * rank)(*parameters["box_dim"])
    element = (ctypes.c_uint32 * rank)(*parameters["element_strides"])
    status = function(address, parameters["data_type"], parameters["rank"], ctypes.c_void_p(parameters["global_address"]),
                      dims, strides, box, element, parameters["interleave"], parameters["swizzle"],
                      parameters["l2_promotion"], parameters["oob_fill"])
    if status:
        raise TensorMapRejected(f"cuTensorMapEncodeTiled failed with CUDA error {status}")
    return bytes((ctypes.c_uint8 * TENSOR_MAP_BYTES).from_address(address))
