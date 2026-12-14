"""Phase 1 replay, synthesizer-drift immunity, worker crash/respawn, LRU cache, build, and diagnostics."""
from __future__ import annotations

import copy
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from kcert import InternalError, Rejected, Session
from kcert.session import _wire_program_payload
from kcert.synthesize import SYNTHESIZERS
from kcert.worker import WorkerClient

sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_session_ops import (
    DEAD_AND_INDEP_CONTRACT,
    DEAD_AND_INDEP_MLIR,
    NEST_FUSION_CONTRACT,
    NEST_FUSION_MLIR,
    TWO_STAGE_CONTRACT,
    TWO_STAGE_MLIR,
    make_i32_caller,
)

EXE = Path(os.environ.get("KCERT_SOURCE_CORE", ROOT / "outputs/public/source_core"))


class ReplayAndDiagnosticsTests(unittest.TestCase):
    def test_recipe_roundtrip_and_synthesizer_drift_immunity(self):
        s0 = Session(TWO_STAGE_MLIR, TWO_STAGE_CONTRACT, target="a100@v0", executable=EXE)
        s1 = (
            s0.fuse(["inc", "dbl"], name="fused")
              .lower("fused", "loop.parallelize", grid=1, block=4)
              .lower("fused", "loop.vectorize", at="outer", width=4)
        )
        recipe = s1.recipe()
        self.assertEqual(recipe["schema"], "kcert.recipe/v1")
        self.assertEqual(len(recipe["blobs"]), 1)
        self.assertEqual(len(recipe["steps"]), 3)
        # Authoritative canonical integer sites recorded in recipe
        self.assertIsInstance(recipe["steps"][1]["sites"], list)
        self.assertTrue(len(recipe["steps"][1]["sites"]) > 0)

        # Monkeypatch synthesizer to simulate drift/removal: replay MUST STILL SUCCEED via blobs!
        orig_synth = SYNTHESIZERS["same_index"]
        try:
            def broken_synth(*args, **kwargs):
                raise AssertionError("Replay must never invoke the untrusted synthesizer!")

            SYNTHESIZERS["same_index"] = broken_synth
            replayed = Session.replay(TWO_STAGE_MLIR, TWO_STAGE_CONTRACT, recipe, executable=EXE)
        finally:
            SYNTHESIZERS["same_index"] = orig_synth

        self.assertEqual(replayed.candidate_identity, s1.candidate_identity)
        self.assertEqual(replayed.stages(), s1.stages())
        caller = make_i32_caller(list(range(16)))
        self.assertEqual(replayed.execute(caller)["allocations"], s1.execute(caller)["allocations"])

        # Tampering with a blob is caught by SHA-256 verification
        tampered = copy.deepcopy(recipe)
        digest = next(iter(tampered["blobs"]))
        tampered["blobs"][digest]["kernel_symbol"] = "tampered"
        with self.assertRaises(Rejected) as ctx:
            Session.replay(TWO_STAGE_MLIR, TWO_STAGE_CONTRACT, tampered, executable=EXE)
        self.assertEqual(ctx.exception.code, "blob_digest_mismatch")

        # Tampering with compiler_sha256 is caught by replay_mismatch
        bad_comp = copy.deepcopy(recipe)
        bad_comp["compiler_sha256"] = "0" * 64
        with self.assertRaises(Rejected) as ctx:
            Session.replay(TWO_STAGE_MLIR, TWO_STAGE_CONTRACT, bad_comp, executable=EXE)
        self.assertEqual(ctx.exception.code, "replay_mismatch")

    def test_worker_crash_respawn_and_lru_eviction(self):
        worker = WorkerClient(EXE, cache_capacity=2)
        try:
            s0 = Session(TWO_STAGE_MLIR, TWO_STAGE_CONTRACT, target="a100@v0", executable=EXE, _worker=worker)
            first_pid = worker.pid
            self.assertIsNotNone(first_pid)

            # Force worker crash with SIGKILL
            os.kill(first_pid, signal.SIGKILL)
            # Wait briefly for process exit to be observable
            os.waitpid(first_pid, 0)

            # Next operation transparently respawns the stateless worker and succeeds!
            s1 = s0.fuse(["inc", "dbl"], name="fused").lower("fused", "loop.parallelize", grid=1, block=16)
            self.assertGreaterEqual(worker.respawn_count, 1)
            self.assertNotEqual(worker.pid, first_pid)
            caller = make_i32_caller(list(range(16)))
            self.assertEqual(s1.execute(caller)["allocations"], s0.execute(caller, original=True)["allocations"])

            # Exercise LRU eviction with capacity=2 across >2 distinct stage keys
            _ = Session(DEAD_AND_INDEP_MLIR, DEAD_AND_INDEP_CONTRACT, target="a100@v0", executable=EXE, _worker=worker)
            _ = Session(NEST_FUSION_MLIR, NEST_FUSION_CONTRACT, target="a100@v0", executable=EXE, _worker=worker)
            stats = worker.request({"operation": "cache-stats"})
            self.assertEqual(stats["capacity"], 2)
            self.assertLessEqual(stats["size"], 2)
            self.assertGreater(stats["evictions"], 0)
            # Evicted stage transparently re-admits on subsequent use
            s_re = s0.lower("inc", "loop.parallelize", grid=1, block=16)
            self.assertEqual(s_re.stages()[0].state, "lowered")
        finally:
            worker.close()

    def test_structured_diagnostics_and_incremental_build(self):
        # 1. ambiguous_target: nest producer has 3 loops (row, col, k)
        s_nest = Session(NEST_FUSION_MLIR, NEST_FUSION_CONTRACT, target="a100@v0", executable=EXE)
        with self.assertRaises(Rejected) as ctx:
            s_nest.lower("prod", "loop.parallelize", grid=1, block=4)
        self.assertEqual(ctx.exception.code, "ambiguous_target")
        self.assertEqual(len(ctx.exception.diagnostic["candidates"]), 3)

        # 2. unknown_target: bogus label name
        with self.assertRaises(Rejected) as ctx:
            s_nest.lower("prod", "loop.parallelize", at="nonexistent_label", grid=1, block=4)
        self.assertEqual(ctx.exception.code, "unknown_target")
        self.assertIn("row", ctx.exception.diagnostic["available_ids"])

        # 3. non_adjacent: fuse/reorder on non-adjacent stages
        s_ind = Session(DEAD_AND_INDEP_MLIR, DEAD_AND_INDEP_CONTRACT, target="a100@v0", executable=EXE)
        with self.assertRaises(Rejected) as ctx:
            s_ind.reorder("branch_a", "unused")
        self.assertEqual(ctx.exception.code, "non_adjacent")
        with self.assertRaises(Rejected) as ctx:
            s_ind.fuse(["branch_a", "unused"])
        self.assertEqual(ctx.exception.code, "non_adjacent")

        # 4. live_intermediate: drop on a live internal buffer (or public buffer)
        live_inter_mlir = """
        module attributes {kcert.schema = "kcert.program/v1"} {
          func.func @pipeline(%x: memref<4xi32>, %o1: memref<4xi32>, %o2: memref<4xi32>) {
            %c4 = arith.constant 4 : index
            %t = memref.alloc() : memref<4xi32>
            func.call @inc(%x, %t, %c4) {kcert.stage = "s0"} : (memref<4xi32>, memref<4xi32>, index) -> ()
            func.call @dbl(%t, %o1, %c4) {kcert.stage = "s1"} : (memref<4xi32>, memref<4xi32>, index) -> ()
            func.call @inc(%t, %o2, %c4) {kcert.stage = "s2"} : (memref<4xi32>, memref<4xi32>, index) -> ()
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
            }
            return
          }
          func.func @dbl(%a: memref<4xi32>, %b: memref<4xi32>, %n: index) {
            %c0 = arith.constant 0 : index
            %c1 = arith.constant 1 : index
            %k2 = arith.constant 2 : i32
            scf.for %i = %c0 to %n step %c1 {
              %v = memref.load %a[%i] : memref<4xi32>
              %r = arith.muli %v, %k2 : i32
              memref.store %r, %b[%i] : memref<4xi32>
            }
            return
          }
        }
        """
        live_contract = {
            "schema": "kcert.program-contract/v1",
            "buffers": [
                {"argument": 0, "role": "input", "alignment": 16},
                {"argument": 1, "role": "output", "alignment": 16},
                {"argument": 2, "role": "output", "alignment": 16},
            ],
            "scalars": [],
            "separations": [[0, 1], [0, 2], [1, 2]],
        }
        s_live = Session(live_inter_mlir, live_contract, target="a100@v0", executable=EXE)
        with self.assertRaises(Rejected) as ctx:
            s_live.fuse(["s0", "s1"], mode="drop")
        self.assertEqual(ctx.exception.code, "live_intermediate")
        self.assertEqual(ctx.exception.diagnostic["scope"], "internal")
        self.assertIn("s2", ctx.exception.diagnostic["readers"])

        # 5. unlowered_stages in build(allow_serial=False) + incremental build cache
        s0 = Session(TWO_STAGE_MLIR, TWO_STAGE_CONTRACT, target="a100@v0", executable=EXE)
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            with self.assertRaises(Rejected) as ctx:
                s0.build(tmp_path / "fail_out")
            self.assertEqual(ctx.exception.code, "unlowered_stages")
            self.assertEqual(ctx.exception.diagnostic["stages"], ["inc", "dbl"])

            # Lower both stages and build with cache_dir
            s_low = (
                s0.lower("inc", "loop.parallelize", grid=1, block=16)
                  .lower("dbl", "loop.parallelize", grid=1, block=16)
            )
            cache = tmp_path / "cache"
            r1 = s_low.build(tmp_path / "out1", cache_dir=cache)
            self.assertEqual(r1.cache_hits, 0)
            self.assertEqual(r1.cache_misses, 2)
            self.assertTrue(r1.manifest_path.exists())

            # Modify only dbl; inc hits cache!
            s_low2 = s_low.lower("dbl", "loop.vectorize", width=4)
            r2 = s_low2.build(tmp_path / "out2", cache_dir=cache)
            self.assertEqual(r2.cache_hits, 1)
            self.assertEqual(r2.cache_misses, 1)

        # 6. Dynamic registry read from worker
        reg = s0.registry()
        self.assertIn("same_index", reg["fusion_families"])
        self.assertTrue(any(p["name"] == "loop.parallelize" for p in reg["passes"]))

    def test_subview_forged_footprint_rejected_by_coq_ast(self):
        """Regression #1: SubviewSlice presence must never skip Coq AST load/store checks."""
        from kcert.session import _wire_program_payload

        subview_raw_mlir = """
        module attributes {kcert.schema = "kcert.program/v1"} {
          func.func @pipeline(%x: memref<8xi32>, %y: memref<8xi32>) {
            %c4 = arith.constant 4 : index
            %x0 = memref.subview %x[0][4][1] : memref<8xi32> to memref<4xi32, strided<[1]>>
            %y0 = memref.subview %y[0][4][1] : memref<8xi32> to memref<4xi32, strided<[1]>>
            %t = memref.alloc() : memref<4xi32>
            func.call @inc_in(%x0, %t, %c4) {kcert.stage = "s0"} : (memref<4xi32, strided<[1]>>, memref<4xi32>, index) -> ()
            func.call @inc_out(%t, %y0, %c4) {kcert.stage = "s1"} : (memref<4xi32>, memref<4xi32, strided<[1]>>, index) -> ()
            return
          }
          func.func @inc_in(%a: memref<4xi32, strided<[1]>>, %b: memref<4xi32>, %n: index) {
            %c0 = arith.constant 0 : index
            %c1 = arith.constant 1 : index
            %k1 = arith.constant 1 : i32
            scf.for %i = %c0 to %n step %c1 {
              %v = memref.load %a[%i] : memref<4xi32, strided<[1]>>
              %r = arith.addi %v, %k1 : i32
              memref.store %r, %b[%i] : memref<4xi32>
            }
            return
          }
          func.func @inc_out(%a: memref<4xi32>, %b: memref<4xi32, strided<[1]>>, %n: index) {
            %c0 = arith.constant 0 : index
            %c1 = arith.constant 1 : index
            %k1 = arith.constant 1 : i32
            scf.for %i = %c0 to %n step %c1 {
              %v = memref.load %a[%i] : memref<4xi32>
              %r = arith.addi %v, %k1 : i32
              memref.store %r, %b[%i] : memref<4xi32, strided<[1]>>
            }
            return
          }
        }
        """
        contract = {
            "schema": "kcert.program-contract/v1",
            "buffers": [
                {"argument": 0, "role": "input", "alignment": 16},
                {"argument": 1, "role": "output", "alignment": 16},
            ],
            "scalars": [],
            "separations": [[0, 1]],
        }
        s0 = Session(subview_raw_mlir, contract, target="a100@v0", executable=EXE)
        # Forge JSON reads/writes to [] and call the sealed worker directly:
        # Coq must reject (via stage admission or AST footprint check) even with SubviewSlice present!
        forged = copy.deepcopy(_wire_program_payload(s0._program, s0._contract))
        for st in forged["stages"]:
            st["reads"] = []
            st["writes"] = []
        with self.assertRaises(Rejected) as ctx:
            s0._worker.request(
                {
                    "operation": "check-graph-rewrite",
                    "rewrite": "reorder",
                    "profile": "a100@v0",
                    "device": "cuda:0",
                    "program": forged,
                    "first": "s0",
                    "second": "s1",
                }
            )
        self.assertIn(ctx.exception.code, ("stage_admission_rejected", "aliasing_conflict"))
        with self.assertRaises(Rejected) as ctx:
            s0._worker.request(
                {
                    "operation": "check-graph-rewrite",
                    "rewrite": "prune_dead",
                    "profile": "a100@v0",
                    "device": "cuda:0",
                    "program": forged,
                    "stages": ["s0"],
                }
            )
        self.assertIn(ctx.exception.code, ("stage_admission_rejected", "live_intermediate"))

    def test_caller_scaled_overflow_and_cross_stage_separation(self):
        """Regression #2: Reject Int64.mul wraparound on PScaledArg and cross-stage aliasing."""
        scaled_mlir = """
        module attributes {kcert.schema = "kcert.program/v1"} {
          func.func @pipeline(%x: memref<16xi32>, %y: memref<16xi32>, %b: index) {
            %c8192 = arith.constant 8192 : index
            %scaled = arith.muli %b, %c8192 : index
            %t = memref.alloc() : memref<16xi32>
            func.call @k1(%x, %t, %scaled) {kcert.stage = "s0"} : (memref<16xi32>, memref<16xi32>, index) -> ()
            func.call @k2(%t, %y, %scaled) {kcert.stage = "s1"} : (memref<16xi32>, memref<16xi32>, index) -> ()
            return
          }
          func.func @k1(%a: memref<16xi32>, %o: memref<16xi32>, %n: index) {
            %c0 = arith.constant 0 : index
            %c1 = arith.constant 1 : index
            %c4 = arith.constant 4 : index
            %k1 = arith.constant 1 : i32
            scf.for %i = %c0 to %c4 step %c1 {
              %v = memref.load %a[%i] : memref<16xi32>
              %r = arith.addi %v, %k1 : i32
              memref.store %r, %o[%i] : memref<16xi32>
            }
            return
          }
          func.func @k2(%a: memref<16xi32>, %o: memref<16xi32>, %n: index) {
            %c0 = arith.constant 0 : index
            %c1 = arith.constant 1 : index
            %c4 = arith.constant 4 : index
            %k2 = arith.constant 2 : i32
            scf.for %i = %c0 to %c4 step %c1 {
              %v = memref.load %a[%i] : memref<16xi32>
              %r = arith.muli %v, %k2 : i32
              memref.store %r, %o[%i] : memref<16xi32>
            }
            return
          }
        }
        """
        contract = {
            "schema": "kcert.program-contract/v1",
            "buffers": [
                {"argument": 0, "role": "input", "alignment": 16},
                {"argument": 1, "role": "output", "alignment": 16},
            ],
            "scalars": [{"argument": 2, "lower": 1, "upper": 16}],
            "separations": [[0, 1]],
        }
        s = Session(scaled_mlir, contract, target="a100@v0", executable=EXE)
        valid_caller = {
            "arguments": [
                {"allocation": 0, "offset": 0, "extent": 16, "stride": 1},
                {"allocation": 1, "offset": 0, "extent": 16, "stride": 1},
                {"integer": 2},
            ],
            "allocations": [
                {"identity": 0, "base": 1 << 36, "virtual_base": 1 << 36, "size": 64, "live": True, "readable": True, "writable": False, "bytes": [0] * 64},
                {"identity": 1, "base": 2 << 36, "virtual_base": 2 << 36, "size": 64, "live": True, "readable": False, "writable": True, "bytes": [0] * 64},
            ],
        }
        self.assertTrue(s.validate_caller(valid_caller))
        # Wraparound: (1 << 51) * 8192 wraps to 0 in 64-bit unsigned arithmetic
        wrap_caller = copy.deepcopy(valid_caller)
        wrap_caller["arguments"][2] = {"integer": (1 << 51) + 1}
        self.assertFalse(s.validate_caller(wrap_caller))
        # Cross-stage separation violation: x (only in s0) and y (only in s1) share allocation 0
        alias_caller = copy.deepcopy(valid_caller)
        alias_caller["arguments"][1] = {"allocation": 0, "offset": 0, "extent": 16, "stride": 1}
        self.assertFalse(s.validate_caller(alias_caller))

    def test_lru_cache_hit_preserves_distinct_kdsl_id_labels(self):
        """Regression #3: Identical bodies with distinct {kcert.id} labels must not leak across cache hits."""
        same_body_mlir = """
        module attributes {kcert.schema = "kcert.program/v1"} {
          func.func @pipeline(%x: memref<16xi32>, %y: memref<16xi32>) {
            %c16 = arith.constant 16 : index
            %t = memref.alloc() : memref<16xi32>
            func.call @k1(%x, %t, %c16) {kcert.stage = "s1"} : (memref<16xi32>, memref<16xi32>, index) -> ()
            func.call @k2(%t, %y, %c16) {kcert.stage = "s2"} : (memref<16xi32>, memref<16xi32>, index) -> ()
            return
          }
          func.func @k1(%a: memref<16xi32>, %b: memref<16xi32>, %n: index) {
            %c0 = arith.constant 0 : index
            %c1 = arith.constant 1 : index
            %k1 = arith.constant 1 : i32
            scf.for %i = %c0 to %n step %c1 {
              %v = memref.load %a[%i] : memref<16xi32>
              %r = arith.addi %v, %k1 : i32
              memref.store %r, %b[%i] : memref<16xi32>
            } {kcert.id = "loop_alpha"}
            return
          }
          func.func @k2(%a: memref<16xi32>, %b: memref<16xi32>, %n: index) {
            %c0 = arith.constant 0 : index
            %c1 = arith.constant 1 : index
            %k1 = arith.constant 1 : i32
            scf.for %i = %c0 to %n step %c1 {
              %v = memref.load %a[%i] : memref<16xi32>
              %r = arith.addi %v, %k1 : i32
              memref.store %r, %b[%i] : memref<16xi32>
            } {kcert.id = "loop_beta"}
            return
          }
        }
        """
        s = Session(same_body_mlir, TWO_STAGE_CONTRACT, target="a100@v0", executable=EXE)
        self.assertIn("loop_alpha", s.labels("s1"))
        self.assertNotIn("loop_beta", s.labels("s1"))
        self.assertIn("loop_beta", s.labels("s2"))
        self.assertNotIn("loop_alpha", s.labels("s2"))
        s2 = s.lower("s2", "loop.parallelize", at="loop_beta", grid=1, block=16)
        self.assertEqual(s2.stages()[1].state, "lowered")

    def test_build_cache_key_includes_compiler_pins_device_and_zero_min_blocks(self):
        """PR #1557 review fixes #1, #6, #9: build cache key & atomic writes."""
        s = Session(TWO_STAGE_MLIR, TWO_STAGE_CONTRACT, target="a100@v0", executable=EXE)
        s_low = (
            s.lower("inc", "loop.parallelize", grid=1, block=16)
             .lower("dbl", "loop.parallelize", grid=1, block=16)
        )
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            cache = tmp_path / "cache"
            r1 = s_low.build(tmp_path / "out1", cache_dir=cache)
            self.assertEqual(r1.cache_hits, 0)
            self.assertEqual(r1.cache_misses, 2)
            # No leftover temp files from atomic writes
            self.assertEqual(list(cache.glob("*.tmp")), [])

            # Same session hits cache
            r2 = s_low.build(tmp_path / "out2", cache_dir=cache)
            self.assertEqual(r2.cache_hits, 2)
            self.assertEqual(r2.cache_misses, 0)

            # Different compiler_sha256 invalidates cache (no stale MLIR)
            s_rebuilt = copy.copy(s_low)
            s_rebuilt._compiler_sha256 = "0" * 64
            r3 = s_rebuilt.build(tmp_path / "out3", cache_dir=cache)
            self.assertEqual(r3.cache_hits, 0)
            self.assertEqual(r3.cache_misses, 2)

            # Different pins_sha256 invalidates cache
            s_pins = copy.copy(s_low)
            s_pins._pins_sha256 = "f" * 64
            r4 = s_pins.build(tmp_path / "out4", cache_dir=cache)
            self.assertEqual(r4.cache_hits, 0)
            self.assertEqual(r4.cache_misses, 2)

            # min_blocks_per_sm=0 must NOT alias min_blocks_per_sm=None ('default')
            with self.assertRaises(Rejected):
                s_low.build(tmp_path / "out5", cache_dir=cache, min_blocks_per_sm=0)

    def test_worker_cache_isolates_device_across_sessions(self):
        """PR #1557 review fix #2: shared worker LRU cache must key by device."""
        worker = WorkerClient(EXE, cache_capacity=64)
        try:
            s_a = Session(TWO_STAGE_MLIR, TWO_STAGE_CONTRACT, target="a100@v0", device="dev-alpha", _worker=worker)
            s_b = Session(TWO_STAGE_MLIR, TWO_STAGE_CONTRACT, target="a100@v0", device="dev-beta", _worker=worker)
            self.assertEqual(s_a._worker_stages[0]["description"]["target"]["device"], "dev-alpha")
            self.assertEqual(s_b._worker_stages[0]["description"]["target"]["device"], "dev-beta")
            # Lowering on each session retains its own device in the stage description
            s_a2 = s_a.lower("inc", "loop.parallelize", grid=1, block=16)
            s_b2 = s_b.lower("inc", "loop.parallelize", grid=1, block=16)
            self.assertEqual(s_a2._worker_stages[0]["description"]["target"]["device"], "dev-alpha")
            self.assertEqual(s_b2._worker_stages[0]["description"]["target"]["device"], "dev-beta")
        finally:
            worker.close()

    def test_worker_json_unicode_escapes_and_control_char_responses(self):
        """PR #1557 review fixes #3 and #4: \\uXXXX (incl. surrogate pairs) and control-char escaping."""
        worker = WorkerClient(EXE, cache_capacity=32)
        try:
            # Non-ASCII BMP + astral emoji (Python json.dumps emits \\u00e9 and surrogate pair)
            dev_name = "gpu-caf\u00e9-\U0001f680"
            s = Session(TWO_STAGE_MLIR, TWO_STAGE_CONTRACT, target="a100@v0", device=dev_name, _worker=worker)
            self.assertEqual(s._worker_stages[0]["description"]["target"]["device"], dev_name)

            # Raw control characters echoed back in a diagnostic must be JSON-escaped by OCaml
            # so Python decodes cleanly into Rejected (never json.JSONDecodeError).
            with self.assertRaises(Rejected) as ctx:
                worker.request({"operation": "bad\x01\x07\x08\x0c\x1fop"})
            self.assertEqual(ctx.exception.code, "unknown_operation")
            self.assertIn("\x01\x07\x08\x0c\x1f", ctx.exception.diagnostic["detail"])
        finally:
            worker.close()

    def test_missing_internal_allocation_fails_closed_no_aliasing(self):
        """PR #1557 review fix #5: omitted internal allocations must never alias a public allocation ID."""
        s = Session(TWO_STAGE_MLIR, TWO_STAGE_CONTRACT, target="a100@v0", executable=EXE)
        # Public buffer y uses allocation identity 2 == public_arity (2) + alloc_id (0).
        # Caller omits the internal argument at position 2.
        caller_missing_internal = {
            "arguments": [
                {"allocation": 1, "offset": 0, "extent": 16, "stride": 1},
                {"allocation": 2, "offset": 0, "extent": 16, "stride": 1},
            ],
            "allocations": [
                {"identity": 1, "base": 1 << 36, "virtual_base": 1 << 36, "size": 64, "live": True, "readable": True, "writable": False, "bytes": [0] * 64},
                {"identity": 2, "base": 2 << 36, "virtual_base": 2 << 36, "size": 64, "live": True, "readable": True, "writable": True, "bytes": [0] * 64},
            ],
        }
        prog_wire = _wire_program_payload(s._program, s._contract)
        ans = s._worker.request(
            {
                "operation": "verify-pipeline-caller",
                "profile": "a100@v0",
                "device": "cuda:0",
                "program": prog_wire,
                "caller": caller_missing_internal,
            }
        )
        self.assertFalse(ans["accepted"])
        with self.assertRaises(Rejected) as ctx:
            s._worker.request(
                {
                    "operation": "execute-program",
                    "profile": "a100@v0",
                    "device": "cuda:0",
                    "original": True,
                    "program": prog_wire,
                    "caller": caller_missing_internal,
                }
            )
        self.assertEqual(ctx.exception.code, "caller_rejected")

        # Explicitly passing an internal arg that aliases public allocation 2 is also rejected
        caller_aliasing_internal = copy.deepcopy(caller_missing_internal)
        caller_aliasing_internal["arguments"].append(
            {"allocation": 2, "offset": 0, "extent": 16, "stride": 1}
        )
        ans2 = s._worker.request(
            {
                "operation": "verify-pipeline-caller",
                "profile": "a100@v0",
                "device": "cuda:0",
                "program": prog_wire,
                "caller": caller_aliasing_internal,
            }
        )
        self.assertFalse(ans2["accepted"])

    def test_explicit_witness_forwarded_to_admission_passes_and_emit(self):
        """PR #1557 review fix #7: explicit witness= is validated at admission and forwarded."""
        valid_witness = make_i32_caller([1] * 16)
        # Violates separation [0, 1] by reusing allocation 0 for output
        invalid_witness = copy.deepcopy(valid_witness)
        invalid_witness["arguments"][1] = {"allocation": 0, "offset": 0, "extent": 16, "stride": 1}
        with self.assertRaises(Rejected) as ctx:
            Session(TWO_STAGE_MLIR, TWO_STAGE_CONTRACT, witness=invalid_witness, target="a100@v0", executable=EXE)
        self.assertEqual(ctx.exception.code, "witness_rejected")

        # Valid explicit witness succeeds through admission, lowering, and emission
        s = Session(TWO_STAGE_MLIR, TWO_STAGE_CONTRACT, witness=valid_witness, target="a100@v0", executable=EXE)
        s_low = s.lower("inc", "loop.parallelize", grid=1, block=16)
        emitted = s_low.emit_one("inc")
        self.assertIn(b"gpu.func", emitted)

    def test_worker_timeout_raises_internal_error(self):
        """PR #1557 review fix #8: worker timeouts raise InternalError, not subprocess.TimeoutExpired."""
        worker = WorkerClient(EXE, timeout=5.0)
        try:
            with mock.patch.object(
                worker,
                "_exchange_once_locked",
                side_effect=subprocess.TimeoutExpired([str(EXE), "--worker"], 0.01),
            ):
                with self.assertRaises(InternalError) as ctx:
                    worker.request({"operation": "registry"}, timeout=0.01)
            self.assertEqual(ctx.exception.exception, "timeout")
        finally:
            worker.close()

    def test_tile_and_size_mutually_exclusive(self):
        """PR #1557 review fix #10: passing both tile= and size= is rejected."""
        s = Session(TWO_STAGE_MLIR, TWO_STAGE_CONTRACT, target="a100@v0", executable=EXE)
        with self.assertRaises(Rejected) as ctx:
            s.lower("inc", "loop.tile_serial", tile=4, size=8)
        self.assertEqual(ctx.exception.code, "invalid_params")


if __name__ == "__main__":
    unittest.main()
