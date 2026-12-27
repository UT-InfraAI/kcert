"""Focused CPU-only tests for SUBGRAPH_REGISTRY, discover_subgraphs(), and positive/negative subgraph bindings."""
from __future__ import annotations

import copy
import ctypes
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
SESSION_TEST_DIR = Path(__file__).resolve().parent
for p in (ROOT, SESSION_TEST_DIR):
    if str(p) not in sys.path:
        sys.path.insert(0, str(p))

from kcert import Rejected, Session, SUBGRAPH_REGISTRY, discover_subgraphs
from kcert.launch import CompiledPipeline
from kcert.subgraphs import validate_and_resolve_subgraph
from bench.export.l1 import apply_stage_hints
from bench.export.l2 import export_l2_gemm_problem
from test_passes_and_policies import ONLINE_SOFTMAX_ROW_MLIR, _simple_contract
from test_phase3_subgraphs_and_expand import (
    DIRECT_RNE_CONTRACT,
    DIRECT_RNE_GEMM_MLIR,
    STABLE_ROW_CONTRACT,
    STABLE_ROW_TAIL_MLIR,
    _build_column_batchnorm_program,
)
from test_session_ops import TWO_STAGE_CONTRACT, TWO_STAGE_MLIR

EXE = Path(os.environ.get("KCERT_SOURCE_CORE", ROOT / "outputs/public-native/source_core")).resolve()
if not EXE.is_file():
    EXE = (ROOT / "outputs/public/source_core").resolve()

ONLINE_LSE_MLIR = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<1024xf32>, %out: memref<16xf32>) {
    %mx = memref.alloc() : memref<16xf32>
    func.call @s_max(%x, %mx) {kcert.stage = "s_max"} : (memref<1024xf32>, memref<16xf32>) -> ()
    func.call @s_lse(%x, %mx, %out) {kcert.stage = "s_lse"} : (memref<1024xf32>, memref<16xf32>, memref<16xf32>) -> ()
    return
  }
  func.func @s_max(%x: memref<1024xf32>, %mx: memref<16xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    %c64 = arith.constant 64 : index
    %ninf = arith.constant 0xFF800000 : f32
    scf.for %r = %c0 to %c16 step %c1 {
      %m = scf.for %c = %c0 to %c64 step %c1 iter_args(%acc = %ninf) -> (f32) {
        %r64 = arith.muli %r, %c64 : index
        %idx = arith.addi %r64, %c : index
        %v = memref.load %x[%idx] : memref<1024xf32>
        %gt = arith.cmpf ogt, %v, %acc : f32
        %uno = arith.cmpf uno, %v, %v : f32
        %mx1 = arith.select %gt, %v, %acc : f32
        %mx2 = arith.select %uno, %v, %mx1 : f32
        scf.yield %mx2 : f32
      }
      memref.store %m, %mx[%r] : memref<16xf32>
    }
    return
  }
  func.func @s_lse(%x: memref<1024xf32>, %mx: memref<16xf32>, %out: memref<16xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    %c64 = arith.constant 64 : index
    %z = arith.constant 0.0 : f32
    scf.for %r = %c0 to %c16 step %c1 {
      %m = memref.load %mx[%r] : memref<16xf32>
      %s = scf.for %c = %c0 to %c64 step %c1 iter_args(%acc = %z) -> (f32) {
        %r64 = arith.muli %r, %c64 : index
        %idx = arith.addi %r64, %c : index
        %v = memref.load %x[%idx] : memref<1024xf32>
        %d = arith.subf %v, %m : f32
        %e = math.exp %d {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %na = arith.addf %acc, %e : f32
        scf.yield %na : f32
      }
      %lg = math.log %s {kcert.arithmetic = "fp32-log-approx/v1"} : f32
      %res = arith.addf %m, %lg : f32
      memref.store %res, %out[%r] : memref<16xf32>
    }
    return
  }
}
"""

ONLINE_LOGSM_MLIR = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<1024xf32>, %out: memref<1024xf32>) {
    %mx = memref.alloc() : memref<16xf32>
    %sm = memref.alloc() : memref<16xf32>
    func.call @s_max(%x, %mx) {kcert.stage = "s_max"} : (memref<1024xf32>, memref<16xf32>) -> ()
    func.call @s_sum(%x, %mx, %sm) {kcert.stage = "s_sum"} : (memref<1024xf32>, memref<16xf32>, memref<16xf32>) -> ()
    func.call @s_lsm(%x, %mx, %sm, %out) {kcert.stage = "s_lsm"} : (memref<1024xf32>, memref<16xf32>, memref<16xf32>, memref<1024xf32>) -> ()
    return
  }
  func.func @s_max(%x: memref<1024xf32>, %mx: memref<16xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    %c64 = arith.constant 64 : index
    %ninf = arith.constant 0xFF800000 : f32
    scf.for %r = %c0 to %c16 step %c1 {
      %m = scf.for %c = %c0 to %c64 step %c1 iter_args(%acc = %ninf) -> (f32) {
        %r64 = arith.muli %r, %c64 : index
        %idx = arith.addi %r64, %c : index
        %v = memref.load %x[%idx] : memref<1024xf32>
        %gt = arith.cmpf ogt, %v, %acc : f32
        %uno = arith.cmpf uno, %v, %v : f32
        %mx1 = arith.select %gt, %v, %acc : f32
        %mx2 = arith.select %uno, %v, %mx1 : f32
        scf.yield %mx2 : f32
      }
      memref.store %m, %mx[%r] : memref<16xf32>
    }
    return
  }
  func.func @s_sum(%x: memref<1024xf32>, %mx: memref<16xf32>, %sm: memref<16xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    %c64 = arith.constant 64 : index
    %z = arith.constant 0.0 : f32
    scf.for %r = %c0 to %c16 step %c1 {
      %m = memref.load %mx[%r] : memref<16xf32>
      %s = scf.for %c = %c0 to %c64 step %c1 iter_args(%acc = %z) -> (f32) {
        %r64 = arith.muli %r, %c64 : index
        %idx = arith.addi %r64, %c : index
        %v = memref.load %x[%idx] : memref<1024xf32>
        %d = arith.subf %v, %m : f32
        %e = math.exp %d {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %na = arith.addf %acc, %e : f32
        scf.yield %na : f32
      }
      memref.store %s, %sm[%r] : memref<16xf32>
    }
    return
  }
  func.func @s_lsm(%x: memref<1024xf32>, %mx: memref<16xf32>, %sm: memref<16xf32>, %out: memref<1024xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    %c64 = arith.constant 64 : index
    scf.for %r = %c0 to %c16 step %c1 {
      %m = memref.load %mx[%r] : memref<16xf32>
      %s = memref.load %sm[%r] : memref<16xf32>
      %lg = math.log %s {kcert.arithmetic = "fp32-log-approx/v1"} : f32
      %lse = arith.addf %m, %lg : f32
      scf.for %c = %c0 to %c64 step %c1 {
        %r64 = arith.muli %r, %c64 : index
        %idx = arith.addi %r64, %c : index
        %v = memref.load %x[%idx] : memref<1024xf32>
        %y = arith.subf %v, %lse : f32
        memref.store %y, %out[%idx] : memref<1024xf32>
      }
    }
    return
  }
}
"""


class SubgraphRegistryTests(unittest.TestCase):
    def test_registry_covers_all_families_and_variants(self):
        expected_variants = {
            "cta.stable_row": ("tail", "pipeline", "ordered_tree", "serial_residual", "pooled_max"),
            "cta.norm": (
                "groupnorm512",
                "instance_norm",
                "nhwc_bn_stats",
                "krsc_pack",
                "stem_im2col",
            ),
            "contraction.strided_leaf": (
                "fused_leaf",
                "wide_pointwise",
                "wide_tma_rne",
                "direct_rne",
                "direct_rne_epilogue",
                "weight_stream_rne",
                "compact_volume",
                "conv_nhwc_splitk",
            ),
            "contraction.tf32_mma_bmm": ("guarded", "premised"),
            "attention.online_softmax": ("row", "attention"),
            "attention.fused_online_sdpa": ("strict", "tf32_qk", "tf32_mma", "strict_warp", "tf32_mma_pruned"),
            "reduction.cta_row_reduce": ("single", "fused"),
            "tile.compile": ("default",),
        }
        self.assertEqual(set(SUBGRAPH_REGISTRY), set(expected_variants))

        for family, variants in expected_variants.items():
            self.assertEqual(SUBGRAPH_REGISTRY[family].variants, variants)

        s = Session(TWO_STAGE_MLIR, TWO_STAGE_CONTRACT, target="h100@v0", executable=EXE)
        self.assertEqual(set(s.registry()["subgraph_lowerings"]), set(expected_variants))

        # Verify parameter and default-policy resolution for every registered variant.
        s_sr = Session(STABLE_ROW_TAIL_MLIR, STABLE_ROW_CONTRACT, target="h100@v0", executable=EXE)
        sr_stages = s_sr._program["stages"][2:]
        expected_sr_pols = {
            "tail": "exact",
            "pooled_max": "tf32-rne/v1",
            "pipeline": "tf32-rne/v1",
            "ordered_tree": "tf32-rne/v1",
            "serial_residual": "tf32-rne/v1",
        }
        for v, exp_pol in expected_sr_pols.items():
            var, resolved, pol = validate_and_resolve_subgraph(s_sr._program, sr_stages, "cta.stable_row", {"variant": v})
            self.assertEqual(var, v)
            self.assertEqual(pol, exp_pol)

        cbn_mlir, cbn_ct = _build_column_batchnorm_program()
        s_cn = Session(cbn_mlir, cbn_ct, target="h100@v0", executable=EXE)
        cn_stages = s_cn._program["stages"]
        expected_norm_pols = {
            "groupnorm512": "exact",
            "instance_norm": "exact",
        }
        for v, exp_pol in expected_norm_pols.items():
            var, resolved, pol = validate_and_resolve_subgraph(s_cn._program, cn_stages, "cta.norm", {"variant": v})
            self.assertEqual(var, v)
            self.assertEqual(pol, exp_pol)

        s_rne = Session(
            DIRECT_RNE_GEMM_MLIR,
            DIRECT_RNE_CONTRACT,
            target="h100@v0",
            allowed_policies=("exact", "tf32-rne/v1", "a100-tf32-mma/v1"),
            executable=EXE,
        )
        rne_stages = s_rne._program["stages"]
        expected_leaf_pols = {
            "direct_rne": "tf32-rne/v1",
            "direct_rne_epilogue": "tf32-rne/v1",
            "weight_stream_rne": "tf32-rne/v1",
            "wide_tma_rne": "tf32-rne/v1",
            "fused_leaf": "tf32-rne/v1",
            "wide_pointwise": "a100-tf32-mma/v1",
            "compact_volume": "a100-tf32-mma/v1",
        }
        for v, exp_pol in expected_leaf_pols.items():
            params = {"variant": v}
            if v == "weight_stream_rne":
                params["workspace"] = "weight_scratch"
            var, resolved, pol = validate_and_resolve_subgraph(
                s_rne._program, rne_stages, "contraction.strided_leaf", params
            )
            self.assertEqual(var, v)
            self.assertEqual(pol, exp_pol)
            if v == "weight_stream_rne":
                self.assertEqual(resolved, {"workspace": "weight_scratch", "grid": 132})

        s_osm = Session(
            ONLINE_SOFTMAX_ROW_MLIR,
            _simple_contract(["input", "output"]),
            target="h100@v0",
            allowed_policies=("exact", "fp32-online-softmax/v1"),
            executable=EXE,
        )
        osm_stages = s_osm._program["stages"]
        for v in expected_variants["attention.online_softmax"]:
            var, resolved, pol = validate_and_resolve_subgraph(
                s_osm._program, osm_stages, "attention.online_softmax", {"variant": v}
            )
            self.assertEqual(var, v)
            self.assertEqual(pol, "fp32-online-softmax/v1")


class SubgraphDiscoveryTests(unittest.TestCase):
    def test_discover_subgraphs_positive_and_post_lowering(self):
        # 1. Plain elementwise -> no subgraph matches
        s_plain = Session(TWO_STAGE_MLIR, TWO_STAGE_CONTRACT, target="h100@v0", executable=EXE)
        self.assertEqual(discover_subgraphs(s_plain), [])

        # 2. 5-stage cta.stable_row tail
        s_sr = Session(STABLE_ROW_TAIL_MLIR, STABLE_ROW_CONTRACT, target="h100@v0", executable=EXE)
        matches_sr = [m for m in discover_subgraphs(s_sr) if m.family == "cta.stable_row"]
        self.assertEqual(len(matches_sr), 1)
        self.assertEqual(matches_sr[0].variant, "tail")
        self.assertEqual(len(matches_sr[0].stages), 5)
        s_sr_low = s_sr.lower(list(matches_sr[0].stages), "cta.stable_row", names=["softmax_row"], vector_width=1)
        self.assertEqual(discover_subgraphs(s_sr_low), [])

        # 3. 3-stage and 2-stage attention.online_softmax (softmax, logsumexp, log_softmax)
        ct = _simple_contract(["input", "output"])
        for mlir, expected_kinds in (
            (ONLINE_SOFTMAX_ROW_MLIR, {"softmax"}),
            (ONLINE_LSE_MLIR, {"logsumexp"}),
            (ONLINE_LOGSM_MLIR, {"log_softmax"}),
        ):
            s_o = Session(mlir, ct, target="h100@v0", allowed_policies=("exact", "fp32-online-softmax/v1"), executable=EXE)
            ms = discover_subgraphs(s_o)
            self.assertTrue(all(m.family == "attention.online_softmax" and m.variant == "row" for m in ms))
            self.assertEqual({m.inferred_params["kind"] for m in ms}, expected_kinds)
            s_o_low = s_o.lower(list(ms[0].stages), "attention.online_softmax", **ms[0].inferred_params)
            self.assertEqual(discover_subgraphs(s_o_low), [])

        # 4. 1-stage contraction.strided_leaf direct_rne
        s_rne = Session(
            DIRECT_RNE_GEMM_MLIR,
            DIRECT_RNE_CONTRACT,
            target="h100@v0",
            allowed_policies=("exact", "tf32-rne/v1"),
            executable=EXE,
        )
        ms_rne = discover_subgraphs(s_rne)
        self.assertEqual(len(ms_rne), 1)
        self.assertEqual(ms_rne[0].family, "contraction.strided_leaf")
        self.assertEqual(ms_rne[0].variant, "direct_rne")


class PositiveSubgraphBindingsAndReplayTests(unittest.TestCase):
    def test_cta_stable_row_tail_and_replay(self):
        for vw in (1, 4):
            s = Session(STABLE_ROW_TAIL_MLIR, STABLE_ROW_CONTRACT, target="h100@v0", executable=EXE)
            tail = [st.id for st in s.stages()][2:]
            s_low = s.lower(tail, "cta.stable_row", names=["softmax_row"], vector_width=vw)
            self.assertEqual(s_low.stages()[-1].state, "lowered")
            self.assertEqual(s_low.stages()[-1].policy, "exact")
            sr_assur = s_low.emission_assurance("softmax_row", argument_metadata="none")
            self.assertEqual(sr_assur["label"], "async-sync-proved")
            self.assertEqual(
                sr_assur["theorem"],
                "Kcert.Core.StableRowCompositeEmission.srbc_emit_proved",
            )
            em = s_low.emit_one("softmax_row", argument_metadata="none")
            self.assertIn(b"gpu.func", em)
            rep = Session.replay(STABLE_ROW_TAIL_MLIR, STABLE_ROW_CONTRACT, s_low.recipe(), executable=EXE)
            self.assertEqual(rep.candidate_identity, s_low.candidate_identity)
            self.assertEqual(rep.emit_one("softmax_row", argument_metadata="none"), em)

    def test_cta_norm_variants_and_replay(self):
        # 1. column_batchnorm and groupnorm16 are retired unverified variants.
        cbn_mlir, cbn_ct = _build_column_batchnorm_program()
        s_cbn = Session(cbn_mlir, cbn_ct, target="h100@v0", executable=EXE)
        for retired_var in ("column_batchnorm", "groupnorm16"):
            with self.assertRaises(Rejected) as ctx:
                s_cbn.lower([st.id for st in s_cbn.stages()], "cta.norm", kind=retired_var)
            self.assertEqual(ctx.exception.code, "retired_variant")

        # 2. instance_norm (P[28])
        pols = ("exact", "tf32-rne/v1", "a100-tf32-mma/v1")
        exp28 = export_l2_gemm_problem(28)
        s28 = apply_stage_hints(exp28.open_session(target="h100@v0", allowed_policies=pols, executable=EXE), exp28)
        st28 = [st.id for st in s28.stages()][1:]
        s28_low = s28.lower(st28, "cta.norm", variant="instance_norm")
        self.assertEqual(s28_low.stages()[-1].state, "lowered")
        rn_assur = s28_low.emission_assurance(s28_low.stages()[-1].id, argument_metadata="none")
        self.assertEqual(rn_assur["label"], "async-sync-proved")
        self.assertEqual(
            rn_assur["theorem"],
            "Kcert.Core.RowNormCompositeEmission.rin_bind_emit_proved",
        )
        self.assertIn(b"gpu.func", s28_low.emit_one(s28_low.stages()[-1].id, argument_metadata="none"))
        self.assertEqual(
            Session.replay(exp28.mlir, exp28.contract, s28_low.recipe(), executable=EXE).candidate_identity,
            s28_low.candidate_identity,
        )

        # 3. groupnorm512 (P[30])
        exp30 = export_l2_gemm_problem(30)
        s30 = apply_stage_hints(exp30.open_session(target="h100@v0", allowed_policies=pols, executable=EXE), exp30)
        st30 = [st.id for st in s30.stages()]
        s30_low = s30.lower(st30, "cta.norm", variant="groupnorm512")
        self.assertEqual(s30_low.stages()[-1].state, "lowered")
        gn_assur = s30_low.emission_assurance(s30_low.stages()[-1].id, argument_metadata="none")
        self.assertEqual(gn_assur["label"], "async-sync-proved")
        self.assertEqual(
            gn_assur["theorem"],
            "Kcert.Core.GroupNorm512CompositeEmission.gn512c_bind_emit_proved",
        )
        self.assertIn(b"gpu.func", s30_low.emit_one(s30_low.stages()[-1].id, argument_metadata="none"))
        self.assertEqual(
            Session.replay(exp30.mlir, exp30.contract, s30_low.recipe(), executable=EXE).candidate_identity,
            s30_low.candidate_identity,
        )

    def test_retired_groupnorm_variants_are_refused(self):
        """Retired legacy GroupNorm and unverified norm variants are refused by the registry and by the worker."""
        retired_gn = ("groupnorm_rna", "groupnorm_vector", "groupnorm_packed32")
        retired_all = retired_gn + ("groupnorm16", "column_batchnorm")
        self.assertEqual(tuple(name for name, _ in SUBGRAPH_REGISTRY["cta.norm"].retired_variants), retired_all)
        s_sr = Session(STABLE_ROW_TAIL_MLIR, STABLE_ROW_CONTRACT, target="h100@v0",
                       allowed_policies=("exact", "tf32-rne/v1", "a100-tf32-mma/v1"), executable=EXE)
        sr_ids = [st.id for st in s_sr.stages()][2:]
        for variant, count in zip(retired_gn, (3, 2, 3)):
            with self.subTest(variant=variant):
                # The untrusted registry refuses the name ...
                with self.assertRaises(Rejected) as ctx:
                    validate_and_resolve_subgraph(s_sr._program, s_sr._program["stages"][2:2 + count], "cta.norm",
                                                  {"variant": variant})
                self.assertEqual(ctx.exception.code, "retired_variant")
                # ... and the worker refuses it with the core's [sg_retired_norm] reason when the registry is bypassed.
                with patch("kcert.session.validate_and_resolve_subgraph",
                           lambda *a, **k: (variant, {"kind": variant}, "exact")):
                    with self.assertRaises(Rejected) as ctx:
                        s_sr.lower(sr_ids[:count], "cta.norm", variant=variant)
                self.assertEqual(ctx.exception.code, "retired_variant")
                self.assertIn("retired-variant: " + variant, str(ctx.exception))
                self.assertIn("#1701", str(ctx.exception))
        for variant in ("groupnorm16", "column_batchnorm"):
            with self.subTest(variant=variant):
                with self.assertRaises(Rejected) as ctx:
                    validate_and_resolve_subgraph(s_sr._program, s_sr._program["stages"][2:5], "cta.norm",
                                                  {"variant": variant})
                self.assertEqual(ctx.exception.code, "retired_variant")
                with patch("kcert.session.validate_and_resolve_subgraph",
                           lambda *a, **k: (variant, {"kind": variant}, "exact")):
                    with self.assertRaises(Rejected) as ctx:
                        s_sr.lower(sr_ids[:3], "cta.norm", variant=variant)
                self.assertEqual(ctx.exception.code, "retired_variant")
        # The four bind operations that bound the retired variants are internal to extract/public (the worker
        # protocol has no route to them); public_source.ml refuses them with the same [sg_retired_norm] reason.
        for operation in ("hopper-rna-groupnorm-bind", "hopper-vector-groupnorm-bind",
                          "packed-groupnorm32-bind", "packed-groupnorm32-fp32-bind"):
            with self.subTest(operation=operation):
                with self.assertRaises(Rejected) as ctx:
                    s_sr._worker.request({"operation": operation}, timeout=60)
                self.assertEqual(str(ctx.exception), "unknown-operation")

    def test_contraction_strided_leaf_variants_and_replay(self):
        pols = ("exact", "tf32-rne/v1", "a100-tf32-mma/v1")

        # 1. direct_rne
        s_rne = (
            Session(DIRECT_RNE_GEMM_MLIR, DIRECT_RNE_CONTRACT, target="h100@v0", allowed_policies=pols, executable=EXE)
            .lower("gemm", "contraction.ordered_fp32_tiles", integers=[128, 128, 16, 32, 64, 4, 2])
            .lower("gemm", "contraction.strided_leaf", variant="direct_rne", grid=16)
        )
        self.assertEqual(s_rne.stages()[0].policy, "tf32-rne/v1")
        self.assertIn(b"gpu.func", s_rne.emit_one("gemm", argument_metadata="none"))
        self.assertEqual(
            Session.replay(DIRECT_RNE_GEMM_MLIR, DIRECT_RNE_CONTRACT, s_rne.recipe(), executable=EXE).candidate_identity,
            s_rne.candidate_identity,
        )

        # 2. wide_pointwise
        exp12_w = export_l2_gemm_problem(12, dims=(256, 256, 256), tile=("wide", 16))
        s12_w = apply_stage_hints(exp12_w.open_session(target="h100@v0", allowed_policies=pols, executable=EXE), exp12_w)
        s12_w_low = s12_w.lower(["gemm", "epilogue"], "contraction.strided_leaf", variant="wide_pointwise")
        self.assertEqual(s12_w_low.stages()[-1].policy, "a100-tf32-mma/v1")
        self.assertIn(b"gpu.func", s12_w_low.emit_one(s12_w_low.stages()[-1].id, argument_metadata="none"))
        self.assertEqual(
            Session.replay(exp12_w.mlir, exp12_w.contract, s12_w_low.recipe(), executable=EXE).candidate_identity,
            s12_w_low.candidate_identity,
        )

        # 3. wide_tma_rne
        exp12_r = export_l2_gemm_problem(12, dims=(256, 256, 256))
        ct12_r = copy.deepcopy(exp12_r.contract)
        ct12_r["values"] = [
            {"argument": 0, "kind": "finite-magnitude", "format": "f32", "magnitude_below_power": 54},
            {"argument": 1, "kind": "finite-magnitude", "format": "f32", "magnitude_below_power": 54},
            {"argument": 0, "kind": "no-subnormal", "format": "f32"},
            {"argument": 1, "kind": "no-subnormal", "format": "f32"},
        ]
        s12_r = apply_stage_hints(
            Session(exp12_r.mlir, ct12_r, target="h100@v0", allowed_policies=pols, executable=EXE), exp12_r
        )
        s12_r_low = s12_r.lower(["gemm", "epilogue"], "contraction.strided_leaf", variant="wide_tma_rne", grid=16)
        self.assertEqual(s12_r_low.stages()[-1].policy, "tf32-rne/v1")
        self.assertIn(b"gpu.func", s12_r_low.emit_one(s12_r_low.stages()[-1].id, argument_metadata="none"))
        self.assertEqual(
            Session.replay(exp12_r.mlir, ct12_r, s12_r_low.recipe(), executable=EXE).candidate_identity,
            s12_r_low.candidate_identity,
        )

    def test_prepare_deep_hopper_register_ring_tensor_maps(self):
        program = export_l2_gemm_problem(12, dims=(128, 32768, 32768))
        contract = {**program.contract, "values": DIRECT_RNE_CONTRACT["values"]}
        session = Session(program.mlir, contract, target="h100@v0",
                          allowed_policies=("exact", "tf32-rne/v1", "a100-tf32-mma/v1"), executable=EXE)
        session = apply_stage_hints(session, program).lower(
            ["gemm", "epilogue"], "contraction.strided_leaf", variant="wide_tma_rne", grid=128, operand_stages=6,
        )
        with tempfile.TemporaryDirectory() as directory:
            pipeline = CompiledPipeline.from_build(session.build(directory).manifest_path, compile_cubins=False)
        stage, = pipeline.plan.stages
        self.assertEqual(stage.symbol, "wide_pointwise_tma_rne_register")
        pipeline._loaded = True
        pipeline._functions = {stage.stage_id: ctypes.c_void_p(1)}
        buffers = {p.name: (p.param + 1) << 36 for p in pipeline.plan.public_params if p.extent is not None}
        with (
            patch.object(pipeline, "_require_cuda", return_value=(object(), self.fail, None)),
            patch("runtime.launch.tensor_map.encode", return_value=bytes(128)) as encode,
        ):
            pipeline.prepare(buffers, {"gemm_rows": 128, "gemm_k": 32768})
        self.assertEqual([call.args[1]["global_dim"] for call in encode.call_args_list],
                         [[32, 1024, 128], [32, 1024, 32768]])

    def test_attention_online_softmax_modes_and_replay(self):
        ct = _simple_contract(["input", "output"])
        for mlir, sts in (
            (ONLINE_SOFTMAX_ROW_MLIR, ["s_max", "s_sum", "s_norm"]),
            (ONLINE_LSE_MLIR, ["s_max", "s_lse"]),
            (ONLINE_LOGSM_MLIR, ["s_max", "s_sum", "s_lsm"]),
        ):
            s = Session(mlir, ct, target="h100@v0", allowed_policies=("exact", "fp32-online-softmax/v1"), executable=EXE)
            s_low = s.lower(sts, "attention.online_softmax", mode="row")
            self.assertEqual(s_low.stages()[0].policy, "fp32-online-softmax/v1")
            em = s_low.emit_one(s_low.stages()[0].id, argument_metadata="none")
            self.assertIn(b"gpu.func", em)
            self.assertIn(b"nvvm.shfl.sync bfly", em)
            self.assertIn(b"memref.store" if b"_logsumexp_" in em else b"vector.store", em)
            rep = Session.replay(mlir, ct, s_low.recipe(), executable=EXE)
            self.assertEqual(rep.candidate_identity, s_low.candidate_identity)
            self.assertEqual(rep.emit_one(s_low.stages()[0].id, argument_metadata="none"), em)


class NegativeSubgraphBindingsTests(unittest.TestCase):
    def test_weight_stream_requires_declared_workspace(self):
        session = Session(
            DIRECT_RNE_GEMM_MLIR,
            DIRECT_RNE_CONTRACT,
            target="h100@v0",
            allowed_policies=("exact", "tf32-rne/v1"),
            executable=EXE,
        ).lower("gemm", "contraction.ordered_fp32_tiles", integers=[128, 128, 16, 32, 64, 4, 2])
        with self.assertRaises(Rejected) as ctx:
            session.lower("gemm", "contraction.strided_leaf", variant="weight_stream_rne", workspace="missing")
        self.assertEqual(ctx.exception.code, "invalid_params")
        self.assertIn("requires a declared internal f32 workspace", ctx.exception.diagnostic["detail"])

    def test_negative_subgraph_bindings_and_variant_gates(self):
        pols = ("exact", "tf32-rne/v1", "a100-tf32-mma/v1", "fp32-online-softmax/v1")
        s_sr = Session(STABLE_ROW_TAIL_MLIR, STABLE_ROW_CONTRACT, target="h100@v0", allowed_policies=pols, executable=EXE)
        sr_ids = [st.id for st in s_sr.stages()][2:]

        # 1. Passing at= to a subgraph family
        with self.assertRaises(Rejected) as ctx:
            s_sr.lower(sr_ids, "cta.stable_row", at=[0])
        self.assertEqual(ctx.exception.code, "invalid_params")

        # 2. Unknown subgraph family in registry validator
        with self.assertRaises(Rejected) as ctx:
            validate_and_resolve_subgraph(s_sr._program, s_sr._program["stages"][2:], "cta.unknown", {})
        self.assertEqual(ctx.exception.code, "unknown_subgraph_family")

        # 3. Unknown param & wrong stage arity & bad vector_width
        with self.assertRaises(Rejected) as ctx:
            s_sr.lower(sr_ids, "cta.stable_row", unknown_arg=1)
        self.assertEqual(ctx.exception.code, "invalid_params")
        with self.assertRaises(Rejected) as ctx:
            s_sr.lower(sr_ids[:2], "cta.stable_row")
        self.assertEqual(ctx.exception.code, "invalid_params")
        with self.assertRaises(Rejected) as ctx:
            s_sr.lower(sr_ids, "cta.stable_row", vector_width=2)
        self.assertEqual(ctx.exception.code, "invalid_params")

        # 4. Non-adjacent stages
        with self.assertRaises(Rejected) as ctx:
            s_sr.lower([sr_ids[0], sr_ids[2], sr_ids[4]], "cta.stable_row")
        self.assertEqual(ctx.exception.code, "non_adjacent")

        # 5. Already-lowered native_launch stage in slice
        s_sr_low = s_sr.lower(sr_ids, "cta.stable_row", names=["softmax_row"], vector_width=1)
        with self.assertRaises(Rejected) as ctx:
            s_sr_low.lower(["softmax_row"], "contraction.strided_leaf", variant="direct_rne")
        self.assertEqual(ctx.exception.code, "already_lowered")

        # 6. Gated variant (attention.online_softmax mode="attention")
        s_osm = Session(
            ONLINE_SOFTMAX_ROW_MLIR, _simple_contract(["input", "output"]), target="h100@v0", allowed_policies=pols, executable=EXE
        )
        with self.assertRaises(Rejected) as ctx:
            s_osm.lower(["s_max", "s_sum", "s_norm"], "attention.online_softmax", mode="attention")
        self.assertEqual(ctx.exception.code, "unsupported_variant")

        # 7. policy_not_allowed when required policy omitted from allowed_policies
        with self.assertRaises(Rejected) as ctx:
            Session(
                ONLINE_SOFTMAX_ROW_MLIR, _simple_contract(["input", "output"]), target="h100@v0", executable=EXE
            ).lower(["s_max", "s_sum", "s_norm"], "attention.online_softmax", mode="row")
        self.assertEqual(ctx.exception.code, "policy_not_allowed")

        # 8. Target gating: h100-only subgraphs refused on a100@v0
        with self.assertRaises(Rejected) as ctx:
            Session(STABLE_ROW_TAIL_MLIR, STABLE_ROW_CONTRACT, target="a100@v0", executable=EXE).lower(
                sr_ids, "cta.stable_row", variant="tail"
            )
        self.assertEqual(ctx.exception.code, "template_refused")

        cbn_mlir, cbn_ct = _build_column_batchnorm_program()
        s_cbn_a100 = Session(cbn_mlir, cbn_ct, target="a100@v0", executable=EXE)
        with self.assertRaises(Rejected) as ctx:
            s_cbn_a100.lower([st.id for st in s_cbn_a100.stages()], "cta.norm", kind="instance_norm")
        self.assertEqual(ctx.exception.code, "template_refused")

        # 9. Mutated/mismatched pattern rejected cleanly with template_refused
        bad_sr = STABLE_ROW_TAIL_MLIR.replace("arith.divf", "arith.addf")
        self.assertNotEqual(bad_sr, STABLE_ROW_TAIL_MLIR)
        with self.assertRaises(Rejected) as ctx:
            Session(bad_sr, STABLE_ROW_CONTRACT, target="h100@v0", executable=EXE).lower(
                sr_ids, "cta.stable_row", variant="tail"
            )
        self.assertEqual(ctx.exception.code, "template_refused")

        # 10. All remaining registered variants route cleanly to worker rejection on mismatched source
        for fam, var, sess, sts in (
            ("cta.stable_row", "pipeline", s_sr, sr_ids),
            ("cta.stable_row", "ordered_tree", s_sr, sr_ids[:4]),
            ("cta.stable_row", "serial_residual", s_sr, sr_ids[:3]),
            ("cta.stable_row", "pooled_max", s_sr, sr_ids[:3]),
            ("contraction.strided_leaf", "fused_leaf", s_sr, sr_ids[:2]),
            ("contraction.strided_leaf", "compact_volume", s_sr, sr_ids[:1]),
        ):
            with self.assertRaises(Rejected) as ctx:
                sess.lower(sts, fam, variant=var)
            self.assertIn(ctx.exception.code, ("template_refused", "invalid_params", "policy_not_allowed"))


if __name__ == "__main__":
    unittest.main()
