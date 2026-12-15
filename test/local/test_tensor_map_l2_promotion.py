"""L2 promotion hint on cuTensorMapEncodeTiled: the 256-byte L2
promotion of the in-kernel TN B map in runtime/launch/tensor_map.py, and its description in
extract/public/public_source.ml. CPU only.

- A described "256B" promotion is accepted only for the admitted map (operand B, box [32, 160], 128-byte swizzle) and
  encoded as CU_TENSOR_MAP_L2_PROMOTION_L2_256B (3); every other map keeps "128B" (2). A "256B" on any other map, an
  unknown promotion or a missing one is refused.
- The driver call receives the described promotion.
- public_source.ml prints "256B" exactly for a map without planes or batches, 128B-swizzled, operand B, box
  [32; 160], and appends the approved suffix to the four encoding strings of `tensor_maps_json` (not to the
  convolution's).
"""
import ctypes
import copy
from pathlib import Path
import re
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from runtime.launch import tensor_map  # noqa: E402
from runtime.launch.tensor_map import TensorMapRejected, encode, tensor_map_parameters  # noqa: E402

M, N, K = 128, 320, 256
ABI = ['pointer', 'pointer', 'pointer', 'index64', 'index64', 'index64', 'tensormap', 'tensormap']
SUFFIX = '; L2 promotion 256B for the 128-byte-swizzled [32, 160] B map'


def raw_map(operand, argument, view, inner, outer, box, offset, promotion):
    return {'operand': operand, 'argument': argument, 'view': view, 'element': 'f32', 'rank': 2,
            'extents': [{'constant': inner}, {'constant': outer}], 'outer_stride_bytes': 4 * inner, 'box': box,
            'element_strides': [1, 1], 'interleave': 'none', 'swizzle': '128B', 'l2_promotion': promotion,
            'oob_fill': 'zero', 'shared_offset_bytes': offset}


def description(a_promotion='128B', b_promotion='256B', b_box=(32, 160), b_offset=32768):
    """The in-kernel TN form's two raw maps (emit/WgmmaPresplitGemmPrinter.v wpi_tma_maps)."""
    return {'argument_abi': list(ABI), 'tensor_maps': {'schema': 'kcert.tensor-maps/v1', 'maps': [
        raw_map('A', 6, 0, K, M, [32, 128], 0, a_promotion),
        raw_map('B', 7, 1, K, N, list(b_box), b_offset, b_promotion)]}}


def caller():
    return {'arguments': [{'allocation': 0}, {'allocation': 1}, {'allocation': 2},
                          {'integer': M}, {'integer': N}, {'integer': K}],
            'allocations': [{'identity': 0, 'size': 4 * M * K}, {'identity': 1, 'size': 4 * N * K},
                            {'identity': 2, 'size': 4 * M * N}]}


class Promotion(unittest.TestCase):
    def test_constants(self):
        self.assertEqual(tensor_map.L2_PROMOTION_128B, 2)
        self.assertEqual(tensor_map.L2_PROMOTION_256B, 3)
        self.assertEqual(tensor_map.L2_PROMOTIONS, {'128B': 2, '256B': 3})
        self.assertEqual(tensor_map.L2_256B_ADMITTED, {('B', (32, 160), '128B')})
        self.assertNotIn('l2_promotion', tensor_map.FIXED)

    def test_admitted_map_encodes_256(self):
        maps = tensor_map_parameters(description(), caller(), {0: 0x10000, 1: 0x20000, 2: 0x30000})
        self.assertEqual([m['l2_promotion'] for m in maps], [2, 3])
        maps = tensor_map_parameters(description(b_promotion='128B'), caller())
        self.assertEqual([m['l2_promotion'] for m in maps], [2, 2])

    def test_refusals(self):
        cases = {
            '256B on the A map': description(a_promotion='256B'),
            '256B on another B box': description(b_box=(32, 32), b_offset=53248),
            'unknown promotion': description(b_promotion='64B'),
            'missing promotion': description(b_promotion=None),
        }
        for name, d in cases.items():
            if name == 'missing promotion':
                del d['tensor_maps']['maps'][1]['l2_promotion']
            with self.subTest(name), self.assertRaises(TensorMapRejected):
                tensor_map_parameters(d, caller())
        d = description()
        d['tensor_maps']['maps'][1]['swizzle'] = '64B'
        with self.assertRaises(TensorMapRejected):
            tensor_map_parameters(d, caller())

    def test_driver_receives_the_promotion(self):
        seen = []

        class Driver:
            def __init__(self):
                def encode_tiled(address, data_type, rank, global_address, dims, strides, box, element,
                                 interleave, swizzle, l2, oob):
                    seen.append(l2.value if hasattr(l2, 'value') else l2)
                    ctypes.memset(address, 0, tensor_map.TENSOR_MAP_BYTES)
                    return 0
                self.cuTensorMapEncodeTiled = encode_tiled
        maps = tensor_map_parameters(description(), caller(), {0: 0x10000, 1: 0x20000, 2: 0x30000})
        for m in maps:
            encode(Driver(), m)
        self.assertEqual(seen, [2, 3])


class Description(unittest.TestCase):
    def setUp(self):
        self.text = (ROOT / 'src/extract/public/public_source.ml').read_text()

    def test_public_source_prints_256_for_the_admitted_map_only(self):
        start = self.text.index('let wg_tensor_maps_json ')
        body = self.text[start:self.text.index('let tensor_maps_json s h', start)]
        self.assertIn('"l2_promotion",String (if planes m=0 && batches m=0 && swizzle m="128B" && '
                      'native_string m.K.wgm_operand="B" &&\n        native_nat m.K.wgm_box_inner=32 && '
                      'native_nat m.K.wgm_box_outer=160 then "256B" else "128B")', body)
        encodings = re.findall(r'"cuTensorMapEncodeTiled:[^"]*"', body)
        direct, general, *other_encodings = encodings
        self.assertIn("non-FTZ TFLOAT32", direct)
        self.assertNotIn(SUFFIX, direct)
        self.assertIn("rank-3 packed tiles", general)
        self.assertNotIn(SUFFIX, general)
        self.assertEqual(len(other_encodings), 4)
        self.assertTrue(all(e.endswith(SUFFIX + '"') and 'L2 promotion 128B' in e for e in other_encodings))
        conv = self.text[self.text.index('let conv_tensor_maps_fields '):start]
        self.assertNotIn(SUFFIX, conv)
        self.assertIn('"l2_promotion",String "128B"', conv)


class BFloatTensorMap(unittest.TestCase):
    def test_checked_k_major_bfloat_maps(self):
        maps = [
            {"argument": i + 3, "view": i, "operand": operand, "element": "bf16",
             "layout": "general", "rank": 2, "box": [64, rows], "shared_offset_bytes": 8192 * i,
             "extents": [{"constant": 16}, {"constant": rows}], "strides_bytes": [32],
             "element_strides": [1, 1], "interleave": "none", "swizzle": "128B",
             "l2_promotion": "128B", "oob_fill": "zero"}
            for i, (operand, rows) in enumerate((("A", 64), ("B", 8)))
        ]
        description = {
            "argument_abi": ["pointer"] * 3 + ["tensormap"] * 2,
            "entry_point": "bf16_wgmma_gemm",
            "tensor_maps": {"schema": tensor_map.SCHEMA, "maps": maps},
        }
        caller = {"arguments": [{"allocation": i} for i in range(3)],
                  "allocations": [{"identity": i, "size": size} for i, size in enumerate((2048, 256, 2048))]}
        a, b = tensor_map_parameters(description, caller, {0: 4096, 1: 8192})
        self.assertEqual((a["data_type"], b["data_type"]), (tensor_map.BFLOAT16, tensor_map.BFLOAT16))
        self.assertEqual(a["global_strides"], [32])
        self.assertEqual(b["global_dim"], [16, 8])
        self.assertEqual(a["box_dim"], [64, 64])

        short = copy.deepcopy(caller)
        short["allocations"][1]["size"] -= 1
        with self.assertRaises(TensorMapRejected):
            tensor_map_parameters(description, short)
        maps[1]["element"] = "f16"
        with self.assertRaises(TensorMapRejected):
            tensor_map_parameters(description, caller)


class WaveBTensorMaps(unittest.TestCase):
    def test_im2col_64b_swizzle_and_channel_alignment(self):
        maps = [
            {"argument": 3, "view": 0, "operand": "X", "element": "f32",
             "layout": "general", "mode": "im2col", "rank": 4, "box": [16, 64],
             "shared_offset_bytes": 0,
             "extents": [{"constant": 48}, {"constant": 16}, {"constant": 16}, {"constant": 2}],
             "strides_bytes": [192, 3072, 49152], "element_strides": [1, 1, 1, 1],
             "lower_corner": [-1, -1], "upper_corner": [1, 1],
             "interleave": "none", "swizzle": "64B", "l2_promotion": "128B", "oob_fill": "zero"},
            {"argument": 4, "view": 1, "operand": "W", "element": "f32",
             "layout": "general", "mode": "tiled", "rank": 3, "box": [16, 1, 64],
             "shared_offset_bytes": 4096,
             "extents": [{"constant": 48}, {"constant": 9}, {"constant": 64}],
             "strides_bytes": [192, 1728], "element_strides": [1, 1, 1],
             "interleave": "none", "swizzle": "64B", "l2_promotion": "128B", "oob_fill": "zero"},
        ]
        description = {
            "argument_abi": ["pointer", "pointer", "pointer", "tensormap", "tensormap"],
            "entry_point": "wgmma_conv_nhwc_splitk",
            "tensor_maps": {"schema": tensor_map.SCHEMA, "maps": maps},
        }
        caller = {
            "arguments": [{"allocation": i} for i in range(3)],
            "allocations": [{"identity": 0, "size": 98304}, {"identity": 1, "size": 110592}, {"identity": 2, "size": 4096}],
        }
        x, w = tensor_map_parameters(description, caller, {0: 4096, 1: 8192})
        self.assertEqual(x["channels_per_pixel"], 16)
        self.assertEqual(x["pixels_per_column"], 64)
        self.assertEqual(x["swizzle"], tensor_map.SWIZZLE_64B)
        self.assertEqual(w["box_dim"], [16, 1, 64])

        bad_ic = copy.deepcopy(description)
        bad_ic["tensor_maps"]["maps"][0]["extents"][0] = {"constant": 24}
        with self.assertRaises(TensorMapRejected):
            tensor_map_parameters(bad_ic, caller)

        bad_box = copy.deepcopy(description)
        bad_box["tensor_maps"]["maps"][0]["box"] = [32, 64]
        with self.assertRaises(TensorMapRejected):
            tensor_map_parameters(bad_box, caller)

    def test_small_tn_proved_four_stage_arena(self):
        for rows, cols in ((64, 64), (64, 128), (128, 64)):
            maps = [
                {"argument": 5, "view": 0, "operand": "A", "element": "tf32-rne",
                 "layout": "general", "mode": "tiled", "rank": 3, "box": [32, 1, rows],
                 "shared_offset_bytes": 0,
                 "extents": [{"constant": 32}, {"constant": 2}, {"constant": rows}],
                 "strides_bytes": [128, 256], "element_strides": [1, 1, 1],
                 "interleave": "none", "swizzle": "128B", "l2_promotion": "128B", "oob_fill": "zero"},
                {"argument": 6, "view": 1, "operand": "B", "element": "tf32-rne",
                 "layout": "general", "mode": "tiled", "rank": 3, "box": [32, 1, cols],
                 "shared_offset_bytes": 128 * rows,
                 "extents": [{"constant": 32}, {"constant": 2}, {"constant": cols}],
                 "strides_bytes": [128, 256], "element_strides": [1, 1, 1],
                 "interleave": "none", "swizzle": "128B", "l2_promotion": "128B", "oob_fill": "zero"},
            ]
            description = {
                "argument_abi": ["pointer", "pointer", "pointer", "index64", "index64", "tensormap", "tensormap"],
                "entry_point": "wide_tma_rne_small_tn",
                "block_dim": [128 + 2 * rows, 1, 1],
                "dynamic_smem_bytes": 4 * (rows + cols) * 128 + 1120,
                "tensor_maps": {"schema": tensor_map.SCHEMA, "maps": maps},
            }
            caller = {
                "arguments": [{"allocation": 0}, {"allocation": 1}, {"allocation": 2}, {"integer": rows}, {"integer": 64}],
                "allocations": [{"identity": 0, "size": 256 * rows}, {"identity": 1, "size": 256 * cols}, {"identity": 2, "size": 4 * rows * cols}],
            }
            a, b = tensor_map_parameters(description, caller, {0: 4096, 1: 8192})
            self.assertEqual(a["box_dim"], [32, 1, rows])
            self.assertEqual(b["box_dim"], [32, 1, cols])

            bad_smem = copy.deepcopy(description)
            bad_smem["dynamic_smem_bytes"] -= 16
            with self.assertRaises(TensorMapRejected):
                tensor_map_parameters(bad_smem, caller)


if __name__ == '__main__':
    unittest.main()
