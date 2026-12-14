"""`reduction.cta_row_reduce` (#1687): one warp or one block per row, warp shuffles and a shared-memory exchange.

- `Positive`: the three TritonBench pipelines at their task shapes lower on a100@v0 and h100@v0 and replay; a dead
  residual sum is not written, a live one is.
- `Refusals`: every mutation is a one-line change to a source that is accepted unchanged.
- `Gpu` (CUDA only): small shapes against an FP64 PyTorch reference, for each thread schedule.
"""
from __future__ import annotations

import os
from pathlib import Path
import tempfile
import unittest

import cta_row_reduce_sources as S
from kcert import Rejected, Session

ROOT = Path(__file__).resolve().parents[2]
EXE = Path(os.environ.get("KCERT_SOURCE_CORE", ROOT / "outputs/public-native/source_core"))
FAMILY = "reduction.cta_row_reduce"
POLICY = "fp32-reassociated-stats/v1"
TARGETS = ("a100@v0", "h100@v0")
TINY_JSD = dict(rows=128, columns=256, subs=64)
TINY_RMS = dict(batches=2, subs=8, columns=256)

# One fold over [R, C] with a [C] and an [R] broadcast. BODY defines %next from %acc, %v, %wc and %rv.
FOLD = """module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<{N}xf32>, %w: memref<{C}xf32>, %d: memref<{R}xf32>, %out: memref<{R}xf32>, %groups: index) {
    func.call @fold(%x, %w, %d, %out, %groups) {kcert.stage = "fold"} : (memref<{N}xf32>, memref<{C}xf32>, memref<{R}xf32>, memref<{R}xf32>, index) -> ()
    return
  }
  func.func @fold(%x: memref<{N}xf32>, %w: memref<{C}xf32>, %d: memref<{R}xf32>, %out: memref<{R}xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c_j = arith.constant {J} : index
    %c_c = arith.constant {C} : index
    %init = arith.constant {SEED} : f32
    scf.for %g = %zero to %groups step %one {
      %g_base = arith.muli %g, %c_j : index
      scf.for %j = %zero to %c_j step %one {
        %r = arith.addi %g_base, %j : index
        %base = arith.muli %r, %c_c : index
        %rv = memref.load %d[%r] : memref<{R}xf32>
        %res = scf.for %c = %zero to %c_c step %one iter_args(%acc = %init) -> (f32) {
          %idx = arith.addi %base, %c : index
          %v = memref.load %x[%idx] : memref<{N}xf32>
          %wc = memref.load %w[%c] : memref<{C}xf32>
{BODY}
          scf.yield %next : f32
        } {kcert.id = "k"}
        memref.store %res, %out[%r] : memref<{R}xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
"""
WEIGHTED = """          %q = arith.divf %wc, %rv : f32
          %next = math.fma %v, %q, %acc : f32"""
LARGEST = """          %gt = arith.cmpf ogt, %v, %acc : f32
          %next = arith.select %gt, %v, %acc : f32"""
SMALLEST = """          %gt = arith.cmpf ogt, %acc, %v : f32
          %next = arith.select %gt, %v, %acc : f32"""
TANH = """          %t = math.tanh %v {kcert.arithmetic = "h100-tanh-fp32/v1"} : f32
          %next = arith.addf %acc, %t : f32"""
FLT_MAX = "3.4028234663852886e+38"
INF, NEG_INF, NAN = "0x7F800000", "0xFF800000", "0x7FC00000"


def fold(body=WEIGHTED, seed="0.0", rows=16, columns=256, subs=4):
    text = S._fill(FOLD, BODY=body, SEED=seed, N=rows * columns, R=rows, C=columns, J=subs)
    return text, S.contract(["input", "input", "input", "output"], [rows // subs], [(0, 3), (1, 3), (2, 3)])


def edit(source, *changes):
    """Replace the first occurrence of each text, which must be present."""
    text, contract = source
    for old, new in changes:
        assert old in text, old
        text = text.replace(old, new, 1)
    return text, contract


def twice():
    """Two RMSNorm slices that call the same functions on different buffers."""
    text, _ = S.rmsnorm(**TINY_RMS)
    functions = text[text.index("  func.func @add_residual"):]
    cells, rows, width = "memref<4096xf32>", "memref<16xf32>", "memref<256xf32>"
    params = ", ".join(f"%x{i}: {cells}, %residual{i}: {cells}, %weight{i}: {width}, %out{i}: {cells}" for i in (0, 1))
    calls = "".join(f"""    %h{i} = memref.alloc() : {cells}
    %sq{i} = memref.alloc() : {rows}
    func.call @add_residual(%x{i}, %residual{i}, %h{i}, %n) {{kcert.stage = "add_res{i}"}} : ({cells}, {cells}, {cells}, index) -> ()
    func.call @row_sq_sum(%h{i}, %sq{i}, %batches) {{kcert.stage = "sq_sum{i}"}} : ({cells}, {rows}, index) -> ()
    func.call @rms_scale(%h{i}, %sq{i}, %weight{i}, %out{i}, %n) {{kcert.stage = "norm{i}"}} : ({cells}, {rows}, {width}, {cells}, index) -> ()
""" for i in (0, 1))
    text = f"""module attributes {{kcert.schema = "kcert.program/v1"}} {{
  func.func @pipeline({params}, %batches: index) {{
    %c_sh = arith.constant 2048 : index
    %n = arith.muli %batches, %c_sh : index
{calls}    return
  }}
{functions}"""
    return text, S.contract(["input", "input", "input", "output"] * 2, [2],
                            [(i + j, i + 3) for i in (0, 4) for j in range(3)])


def twice_caller(batches=2, bases=None, scratch=None):
    """Distinct allocations; `bases` moves argument i onto argument j's addresses, `scratch` adds explicit internals."""
    words = [4096, 4096, 256, 4096] * 2
    base = [(i + 1) << 20 for i in range(8)]
    for i, j in (bases or {}).items():
        base[i] = base[j]
    allocations = [(i, b, w) for i, (b, w) in enumerate(zip(base, words))]
    arguments = [(i, w) for i, w in enumerate(words)]
    internals = []
    if scratch is not None:
        for owner, w in zip(scratch, [4096, 16] * 2):
            internals.append((owner, w))
            if owner >= 8 and owner not in [a[0] for a in allocations]:
                allocations.append((owner, (owner + 1) << 20, w))
    view = lambda owner, w: {"allocation": owner, "offset": 0, "extent": w, "stride": 1}
    return {"arguments": [view(*a) for a in arguments] + [{"integer": batches}] + [view(*a) for a in internals],
            "allocations": [{"identity": i, "base": b, "virtual_base": b, "size": 4 * w, "live": True, "readable": True,
                             "writable": True, "buffer": {"kind": "pattern", "bytes": [0]}} for i, b, w in allocations]}


def session(source, target="a100@v0", policies=("exact", POLICY)):
    return Session(source[0], source[1], target=target, allowed_policies=policies, executable=EXE)


def lower(source, target="a100@v0", stages=None, **params):
    s = session(source, target)
    return s.lower([st.id for st in s.stages()] if stages is None else stages, FAMILY, **params)


def lower_jsd(source, target="a100@v0", **params):
    s = session(source, target)
    return s.lower("jsd_rows", FAMILY, **params).lower("jsd_mean", FAMILY)


@unittest.skipUnless(EXE.exists(), "native public core not built")
class Positive(unittest.TestCase):
    def test_task_pipelines_lower_and_replay(self):
        cases = {
            "jsd": (S.jsd(), lower_jsd, ["jsd_rows", "jsd_mean"]),
            "rmsnorm": (S.rmsnorm(), lower, ["norm"]),
            "rmsnorm_live": (S.rmsnorm(live=True), lower, ["norm"]),
            "softmax": (S.softmax(), lower, ["normalize"]),
        }
        for target in TARGETS:
            for name, (source, how, ids) in cases.items():
                with self.subTest(target=target, task=name):
                    s = how(source, target)
                    self.assertEqual([st.id for st in s.stages()], ids)
                    for st in s.stages():
                        self.assertEqual((st.state, st.policy), ("lowered", POLICY))
                        self.assertIn("nvvm.shfl.sync bfly", s.mlir(st.id))
                    rep = Session.replay(source[0], source[1], s.recipe(), executable=EXE)
                    self.assertEqual(rep.candidate_identity, s.candidate_identity)
                    self.assertEqual(rep.mlir(), s.mlir())

    def test_residual_buffer_is_written_only_when_live(self):
        stores = {}
        for live in (False, True):
            s = lower(S.rmsnorm(live=live))
            (stage,) = s.stages()
            stores[live] = (len(stage.writes), s.mlir("norm").count("memref.store") + s.mlir("norm").count("vector.store"))
        self.assertEqual(stores[False][0], 1)
        self.assertEqual(stores[True][0], 2)
        self.assertGreater(stores[True][1], stores[False][1])

    def test_buffer_read_by_a_later_stage_is_written(self):
        """Fusing only add + square sum leaves `norm` reading both results, so both are written."""
        s = lower(S.rmsnorm(**TINY_RMS), stages=["add_res", "sq_sum"])
        first, last = s.stages()
        self.assertEqual((first.id, last.id, last.state), ("sq_sum", "norm", "serial"))
        self.assertEqual(len(first.writes), 2)

    def test_schedules(self):
        for params in ({"warps": 1, "vector_width": 1}, {"warps": 1, "rows_per_block": 4}, {"warps": 8, "vector_width": 4}):
            with self.subTest(**params):
                text = lower(fold(), **params).mlir("fold")
                self.assertEqual("vector<4xf32>" in text, params.get("vector_width", 4) == 4)
                self.assertEqual("kcert.dynamic_smem_bytes" in text, params["warps"] > 1)
        # 250 columns do not divide into 4-word loads.
        self.assertNotIn("vector<4xf32>", lower(fold(columns=250)).mlir("fold"))

    def test_picks(self):
        lower(fold(LARGEST, "-" + FLT_MAX))
        lower(fold(SMALLEST, FLT_MAX))
        for body in (LARGEST, SMALLEST):
            for seed in (INF, NEG_INF):
                lower(fold(body, seed))

    def test_fused_default_warps(self):
        """Threads divide the row, and hold at most 64 columns each."""
        for columns, warps in ((32, 1), (512, 1), (800, 1), (1024, 2), (1152, 4), (4096, 8), (16384, 8), (32768, 16), (65536, 32)):
            with self.subTest(columns=columns):
                (stage,) = lower(S.rmsnorm(batches=2, subs=8, columns=columns)).stages()
                self.assertEqual(tuple(stage.launch.block)[0], 32 * warps * (8 if warps == 1 else 1))
        # 1152 columns split over four warps, but not in 4-word vectors.
        (stage,) = lower(S.rmsnorm(batches=2, subs=8, columns=1152), vector_width=4).stages()
        self.assertEqual(tuple(stage.launch.block)[0], 256)


@unittest.skipUnless(EXE.exists(), "native public core not built")
class Refusals(unittest.TestCase):
    def refuse(self, code, reason, fn):
        with self.assertRaises(Rejected) as ctx:
            fn()
        self.assertEqual(ctx.exception.code, code, ctx.exception)
        if reason is not None:
            self.assertEqual(ctx.exception.diagnostic.get("reason"), reason, ctx.exception.diagnostic)

    def test_policy(self):
        s = session(fold())
        self.refuse("template_refused", "reassociated_order", lambda: s.lower("fold", FAMILY, policy="exact"))
        strict = session(fold(), policies=("exact",))
        with self.assertRaises(Rejected):
            strict.lower("fold", FAMILY)

    def test_schedule(self):
        for params in ({"warps": 3, "rows_per_block": 2}, {"warps": 64}, {"vector_width": 2}, {"vector_width": 8}):
            with self.subTest(**params):
                self.refuse("template_refused", "rr_bind_refused", lambda: lower(fold(), **params))
        self.refuse("template_refused", "rr_bind_refused", lambda: lower(fold(columns=250), vector_width=4))
        # A fused slice keeps whole rows in registers: every thread needs the same number of columns.
        self.refuse("template_refused", "rr_bind_refused",
                    lambda: lower(S.rmsnorm(batches=2, subs=8, columns=240), warps=1, vector_width=1))
        self.refuse("invalid_params", None, lambda: lower(fold(), warps=0))
        self.refuse("invalid_params", None, lambda: lower(fold(), variant="fused"))

    def test_fold_body(self):
        cases = {
            "non-zero sum seed": fold(seed="1.0"),
            "negative-zero sum seed": fold(seed="-0.0"),
            "pick that keeps neither bound": edit(fold(LARGEST), ("arith.select %gt, %v, %acc", "arith.select %gt, %v, %v")),
            "NaN maximum seed": fold(LARGEST, NAN),
            "NaN minimum seed": fold(SMALLEST, "0xFFC00000"),
            "unordered comparison": fold(LARGEST.replace("ogt", "uno"), NEG_INF),
            "carry inside the term": edit(fold(), ("math.fma %v, %q, %acc", "math.fma %acc, %q, %v")),
            "subtracted carry": edit(S.jsd(**TINY_JSD), ("arith.addf %acc, %term", "arith.subf %term, %acc")),
            "stored at another row": edit(fold(), ("%res, %out[%r]", "%res, %out[%j]")),
        }
        for name, source in cases.items():
            with self.subTest(name):
                first = session(source).stages()[0].id
                self.refuse("template_refused", "rr_bind_refused", lambda: lower(source, stages=[first]))

    def test_parser_predicates(self):
        """The source language has no such comparison, so these never reach the binder."""
        for predicate in ("ugt", "ult", "oeq"):
            with self.subTest(predicate):
                self.refuse("parse_error", None, lambda: session(fold(LARGEST.replace("ogt", predicate), NEG_INF)))

    def test_hardware_approximation(self):
        self.refuse("template_refused", "rr_bind_refused", lambda: lower(fold(TANH), "h100@v0"))

    def test_fused_links(self):
        tiny = S.rmsnorm(**TINY_RMS)
        lower(tiny)
        cases = {
            # The scale reads the sum of a different row.
            "statistic of another row": edit(tiny, ("%sv = memref.load %sq[%r]", "%sv = memref.load %sq[%zero]")),
            # The square sum reads a different cell than the thread holds.
            "cell of another row": edit(tiny, ("%v = memref.load %h[%idx]", "%v = memref.load %h[%c]")),
            "different row counts": edit(tiny, ("@add_residual(%x, %residual, %h, %n)", "@add_residual(%x, %residual, %h, %batches)")),
        }
        for name, source in cases.items():
            with self.subTest(name):
                self.refuse("template_refused", "rr_bind_refused", lambda: lower(source))

    def test_separation(self):
        for missing in ([0, 3], [2, 3]):
            text, contract = S.rmsnorm(**TINY_RMS)
            contract["separations"].remove(missing)
            with self.subTest(missing=missing), self.assertRaises(Rejected):
                lower((text, contract))

    def test_launch_check_per_slice(self):
        """Each slice keeps its own launch check, and a worker without the check refuses."""
        source = twice()
        s = session(source)
        for i in (0, 1):
            s = s.lower([f"add_res{i}", f"sq_sum{i}", f"norm{i}"], FAMILY)
        self.assertTrue(s.validate_caller(twice_caller()))
        self.assertTrue(s.validate_caller(twice_caller(batches=0)))
        self.assertFalse(s.validate_caller(twice_caller(batches=3)))
        # The allocations stay distinct, so the contract's separations hold and only the launch check sees the overlap.
        for output, read in ((3, 0), (3, 1), (7, 4), (7, 5)):
            with self.subTest(output=output, read=read):
                self.assertFalse(s.validate_caller(twice_caller(bases={output: read})))
        s._worker.close()
        self.assertFalse(s.validate_caller(twice_caller()))
        again = Session.replay(source[0], source[1], s.recipe(), executable=EXE)
        self.assertTrue(again.validate_caller(twice_caller()))

    def test_dropped_scratch_may_not_alias(self):
        """The kernel does not bind a dropped buffer; the program check refuses a caller that aliases one."""
        s = session(twice()).lower(["add_res0", "sq_sum0", "norm0"], FAMILY)
        self.assertTrue(s.validate_caller(twice_caller(scratch=[8, 9, 10, 11])))
        # %h0 as the later slice's input, and as the later slice's %h1.
        for scratch in ([4, 9, 10, 11], [8, 9, 8, 11]):
            with self.subTest(scratch=scratch):
                self.assertFalse(s.validate_caller(twice_caller(scratch=scratch)))

    def test_non_adjacent(self):
        with self.assertRaises(Rejected):
            lower(S.rmsnorm(**TINY_RMS), stages=["add_res", "norm"])

    def test_duplicate_stage_ids(self):
        s = session(S.jsd(**TINY_JSD)).lower("jsd_rows", FAMILY, names=["same"])
        with tempfile.TemporaryDirectory() as tmp, self.assertRaises(Rejected):
            s.lower("jsd_mean", FAMILY, names=["same"]).build(tmp)


@unittest.skipUnless(EXE.exists(), "native public core not built")
class Gpu(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        try:
            import torch
        except ImportError:
            raise unittest.SkipTest("torch not installed")
        if not torch.cuda.is_available():
            raise unittest.SkipTest("no CUDA device")
        cls.torch = torch
        cls.generator = torch.Generator().manual_seed(1687)

    def randn(self, *shape):
        return self.torch.randn(*shape, generator=self.generator)

    def run_pipeline(self, s, inputs, outputs, scalars):
        """Launch with outputs filled with NaN, so an unwritten word fails the comparison."""
        from kcert.launch import CompiledPipeline
        torch = self.torch
        buffers = {k: v.cuda() for k, v in inputs.items()}
        buffers |= {k: torch.full(shape, float("nan"), device="cuda") for k, shape in outputs.items()}
        with tempfile.TemporaryDirectory() as tmp:
            pipe = CompiledPipeline.from_build(s.build(tmp).manifest_path, compile_cubins=True)
            try:
                pipe.launch(buffers, scalars)
                torch.cuda.synchronize()
            finally:
                pipe.close()
        return {k: buffers[k].cpu().double() for k in outputs}

    def close(self, got, ref, tolerance):
        self.assertGreater(float(ref.abs().max()), 0.0)
        self.assertLess(float((got - ref).abs().max()), tolerance)

    def test_fold(self):
        torch = self.torch
        for columns, params in ((256, {"warps": 1, "vector_width": 1, "rows_per_block": 1}),
                                (256, {"warps": 1, "vector_width": 4, "rows_per_block": 4}),
                                (256, {"warps": 4, "vector_width": 4}), (250, {"warps": 2}), (20, {"warps": 2}), (7, {})):
            x, w, d = self.randn(16, columns), self.randn(columns), self.randn(16).abs() + 1
            X = x.double()
            for body, seed, ref in ((WEIGHTED, "0.0", (X * (w.double() / d.double()[:, None])).sum(-1)),
                                    (LARGEST, "-" + FLT_MAX, X.amax(-1)),
                                    (LARGEST, "0.5", X.amax(-1).clamp_min(0.5)), (SMALLEST, FLT_MAX, X.amin(-1))):
                with self.subTest(columns=columns, params=params, seed=seed):
                    s = lower(fold(body, seed, columns=columns), **params)
                    got = self.run_pipeline(s, {"x": x, "w": w, "d": d}, {"out": (16,)}, {"groups": 4})["out"]
                    self.close(got, ref, 1e-5 if body is WEIGHTED else 1e-30)

    def test_infinite_seeds(self):
        torch = self.torch
        inf = float("inf")
        x, w, d = self.randn(16, 256), self.randn(256), self.randn(16)
        x[3], x[4] = -inf, inf
        # A different column, and so a different thread and warp, decides each row.
        for r in range(5, 16):
            x[r, 23 * r % 256], x[r, (23 * r + 101) % 256] = 50.0 + r, -50.0 - r
        X = x.double()
        for body, seed, ref in ((LARGEST, NEG_INF, X.amax(-1)), (SMALLEST, INF, X.amin(-1)),
                                (LARGEST, INF, torch.full((16,), inf).double()), (SMALLEST, NEG_INF, torch.full((16,), -inf).double())):
            for params in ({"warps": 1}, {"warps": 4}):
                with self.subTest(body=body, seed=seed, **params):
                    got = self.run_pipeline(lower(fold(body, seed), **params), {"x": x, "w": w, "d": d}, {"out": (16,)}, {"groups": 4})["out"]
                    self.assertTrue(torch.equal(got, ref), got)

    def test_softmax_exchanges_two_folds(self):
        """Two folds per row over several warps. Each row has two equal peaks in different warps."""
        torch = self.torch
        rows = torch.arange(32768)
        for warps, vector in ((4, 1), (2, 4), (8, 1)):
            threads = 32 * warps
            # Thread `lane` owns columns lane * vector .. in each chunk of `threads * vector` columns.
            first = rows % 256
            second = (first + 32 * vector * (1 + rows // 256 % (warps - 1))) % 256
            owner = lambda c: c // vector % threads // 32
            self.assertTrue(bool((owner(first) != owner(second)).all()))
            t = self.randn(32768, 256)
            t[rows, first] = t[rows, second] = 12.0
            bias = torch.randint(-4, 5, (256,), generator=self.generator).float()
            t = t.mul(1024).round() / 1024  # so that t - bias + bias is exact and the peaks stay equal
            x = (t - bias).view(8, 16, 256, 256).permute(0, 2, 1, 3).contiguous()
            with self.subTest(warps=warps, vector=vector):
                s = lower(S.softmax(), warps=warps, vector_width=vector)
                self.assertGreaterEqual(s.mlir("normalize").count("gpu.barrier"), 2)
                self.assertIn(f"kcert.dynamic_smem_bytes = {4 * 2 * warps}", s.mlir("normalize"))
                got = self.run_pipeline(s, {"x": x, "bias": bias}, {"out": (32768, 256)}, {"bh_lim": 128})["out"]
                self.close(got, torch.softmax(t.double(), -1), 1e-6)

    def test_jsd(self):
        q, p = self.randn(128, 256).log_softmax(-1), self.randn(128, 256).log_softmax(-1)
        Q, P = q.double(), p.double()
        m = ((Q.exp() + P.exp()) / 2).log()
        ref = 0.5 * (P.exp() * (P - m) + Q.exp() * (Q - m)).sum() / 128
        s = lower_jsd(S.jsd(**TINY_JSD))
        got = self.run_pipeline(s, {"log_q": q, "log_p": p}, {"out": (1,)}, {"groups": 2, "out_one": 1})["out"]
        self.close(got, ref[None], 1e-6)

    def test_rmsnorm(self):
        x, residual, weight = self.randn(16, 256), self.randn(16, 256), self.randn(256)
        h = x + residual
        H = x.double() + residual.double()
        ref = H / (H.pow(2).mean(-1, keepdim=True) + 1e-6).sqrt() * weight.double()
        for live in (False, True):
            for params in ({"warps": 1, "vector_width": 4}, {"warps": 2, "vector_width": 1}):
                with self.subTest(live=live, **params):
                    s = lower(S.rmsnorm(**TINY_RMS, live=live), **params)
                    shapes = {"out": (16, 256)} | ({"h": (16, 256)} if live else {})
                    got = self.run_pipeline(s, {"x": x, "residual": residual, "weight": weight}, shapes, {"batches": 2})
                    self.close(got["out"], ref, 5e-6)
                    if live:
                        self.assertTrue(self.torch.equal(got["h"], h.double()))

    def test_fewer_rows_than_capacity(self):
        """Rows past the requested count keep their caller words."""
        x, residual, weight = self.randn(16, 256), self.randn(16, 256), self.randn(256)
        got = self.run_pipeline(lower(S.rmsnorm(**TINY_RMS)), {"x": x, "residual": residual, "weight": weight},
                                {"out": (16, 256)}, {"batches": 1})["out"]
        self.assertFalse(bool(got[:8].isnan().any()))
        self.assertTrue(bool(got[8:].isnan().all()))


if __name__ == "__main__":
    unittest.main()
