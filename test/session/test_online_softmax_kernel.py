"""`attention.online_softmax` row mode (#1686): source-slice matcher, launch check and emitted kernel.

- Positive: softmax, log-softmax and logsumexp slices in the accepted spellings lower on `a100@v0` and `h100@v0`
  to a non-empty warp-shuffle kernel whose grid, block and shared memory are the launch's, and replay.
- Negative: slices that do not compute the requested function, wrong geometry, aliased buffers and live scratch
  are refused by the Coq-extracted `online_softmax_kernel`.
- GPU (CUDA only, A100 target): the built pipeline against FP64 PyTorch, and the special rows against the words
  the source program computes. Set `KCERT_GPU_LOCK` to a lock file to serialize the launches.
"""
from __future__ import annotations

import contextlib
import fcntl
import os
from pathlib import Path
import tempfile
import unittest

from kcert import Rejected, Session

ROOT = Path(__file__).resolve().parents[2]
CORE = Path(os.environ.get("KCERT_SOURCE_CORE", ROOT / "outputs/public-native/source_core"))
POLICY = "fp32-online-softmax/v1"
NEG_INF, LOWEST = "0xFF800000", "0xFF7FFFFF"
SLICES = {"softmax": ["row_max", "exp_sum", "normalize"], "log_softmax": ["row_max", "exp_sum", "normalize"],
          "logsumexp": ["row_max", "exp_sum"]}
MAX_FORMS = {
    "propagating": """%gt = arith.cmpf ogt, %v, %acc : f32
        %nan = arith.cmpf uno, %v, %v : f32
        %pick = arith.select %gt, %v, %acc : f32
        %next = arith.select %nan, %v, %pick : f32""",
    "greater": """%gt = arith.cmpf ogt, %v, %acc : f32
        %next = arith.select %gt, %v, %acc : f32""",
    "minimum": """%gt = arith.cmpf ogt, %v, %acc : f32
        %next = arith.select %gt, %acc, %v : f32""",
}


def program(kind="softmax", rows=16, width=64, *, exp="fp32-exp-approx/v1", seed=NEG_INF, maximum="propagating",
            tail=None, shift="arith.subf %v, %m : f32", fold="arith.addf %acc, %e : f32", sum_input="%x",
            column="%c", norm_rows=None, scalar=False, after="", alias=False):
    """A row softmax / log-softmax / logsumexp program; the keyword arguments select spellings and defects.

    With `scalar` the row loops run to a runtime count and the normalize stage is one flat loop."""
    n, bound = rows * width, "%lim" if scalar else "%rows"
    extra, kind_lse = (", %lim: index" if scalar else ""), kind == "logsumexp"
    use, use_type = (", %lim", ", index") if scalar else ("", "")
    x, stat, big = f"memref<{n}xf32>", f"memref<{rows}xf32>", f"memref<{n}xf32>"
    out = stat if kind_lse else big
    head = f"""    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %rows = arith.constant {rows} : index
    %width = arith.constant {width} : index
"""
    log = '%lg = math.log %s {kcert.arithmetic = "fp32-log-approx/v1"} : f32'
    if tail is None:
        tail = {"softmax": "%y = arith.divf %e, %s : f32",
                "log_softmax": f"{log}\n        %y = arith.subf %d, %lg : f32",
                "logsumexp": f"{log}\n      %y = arith.addf %lg, %m : f32"}[kind]
    need_exp = f'%e = math.exp %d {{kcert.arithmetic = "{exp}"}} : f32' if "%e" in tail else ""
    body = f"""%d = arith.subf %v, %m : f32
        {need_exp}
        {tail}"""
    if scalar:
        normalize = f"""    scf.for %i = %zero to %count step %one {{
        %r = arith.divui %i, %width : index
        %v = memref.load %x[%i] : {x}
        %m = memref.load %mx[%r] : {stat}
        %s = memref.load %sm[%r] : {stat}
        {body}
        memref.store %y, %out[%i] : {big}
    }}"""
    else:
        normalize = f"""    scf.for %r = %zero to %rows step %one {{
      %m = memref.load %mx[%r] : {stat}
      %s = memref.load %sm[%r] : {stat}
      %base = arith.muli %r, %width : index
      scf.for %c = %zero to %width step %one {{
        %i = arith.addi %base, %c : index
        %v = memref.load %x[%i] : {x}
        {body}
        memref.store %y, %out[%i] : {big}
      }}
    }}"""
    if kind_lse:
        calls = f"""    func.call @exp_sum({sum_input}, %mx, %out{use}) {{kcert.stage = "exp_sum"}} : ({x}, {stat}, {stat}{use_type}) -> ()"""
        finish, norm_func = f"{tail}\n      memref.store %y, %sm[%r] : {stat}", ""
    else:
        target = "%x" if alias else "%out"
        calls = f"""    %sm = memref.alloc() : {stat}
    func.call @exp_sum({sum_input}, %mx, %sm{use}) {{kcert.stage = "exp_sum"}} : ({x}, {stat}, {stat}{use_type}) -> ()
    func.call @normalize(%x, %mx, %sm, {target}{", %count" if scalar else ""}) {{kcert.stage = "normalize"}} : ({x}, {stat}, {stat}, {big}{use_type}) -> ()"""
        finish = f"memref.store %s, %sm[%r] : {stat}"
        norm_func = f"""  func.func @normalize(%x: {x}, %mx: {stat}, %sm: {stat}, %out: {big}{", %count: index" if scalar else ""}) {{
{head.replace(f"constant {rows} :", f"constant {norm_rows or rows} :", 1)}{normalize}
    return
  }}
"""
    outs = f"%x: {x}, %out: {out}" + (f", %other: {x}" if sum_input == "%other" else "")
    if after:
        outs += f", %copy: {stat}"
        calls += f"""
    func.call @after({after}, %copy) {{kcert.stage = "after"}} : ({stat}, {stat}) -> ()"""
        norm_func += f"""  func.func @after(%a: {stat}, %b: {stat}) {{
{head}    scf.for %r = %zero to %rows step %one {{
      %v = memref.load %a[%r] : {stat}
      memref.store %v, %b[%r] : {stat}
    }}
    return
  }}
"""
    count = f"""    %width = arith.constant {width} : index
    %count = arith.muli %lim, %width : index
""" if scalar else ""
    mlir = f"""module attributes {{kcert.schema = "kcert.program/v1"}} {{
  func.func @pipeline({outs}{extra}) {{
{count}    %mx = memref.alloc() : {stat}
    func.call @row_max(%x, %mx{use}) {{kcert.stage = "row_max"}} : ({x}, {stat}{use_type}) -> ()
{calls}
    return
  }}
  func.func @row_max(%x: {x}, %mx: {stat}{extra}) {{
{head}    %init = arith.constant {seed} : f32
    scf.for %r = %zero to {bound} step %one {{
      %base = arith.muli %r, %width : index
      %m = scf.for %c = %zero to %width step %one iter_args(%acc = %init) -> (f32) {{
        %i = arith.addi %base, {column} : index
        %v = memref.load %x[%i] : {x}
        {MAX_FORMS[maximum]}
        scf.yield %next : f32
      }}
      memref.store %m, %mx[%r] : {stat}
    }}
    return
  }}
  func.func @exp_sum(%x: {x}, %mx: {stat}, %sm: {stat}{extra}) {{
{head}    %init = arith.constant 0.0 : f32
    scf.for %r = %zero to {bound} step %one {{
      %m = memref.load %mx[%r] : {stat}
      %base = arith.muli %r, %width : index
      %s = scf.for %c = %zero to %width step %one iter_args(%acc = %init) -> (f32) {{
        %i = arith.addi %base, %c : index
        %v = memref.load %x[%i] : {x}
        %d = {shift}
        %e = math.exp %d {{kcert.arithmetic = "{exp}"}} : f32
        %next = {fold}
        scf.yield %next : f32
      }}
      {finish}
    }}
    return
  }}
{norm_func}}}
"""
    roles = ["input", "output"] + (["input"] if sum_input == "%other" else [])
    if alias:
        roles = ["output", "output"]
    if after:
        roles.append("output")
    contract = {
        "schema": "kcert.program-contract/v1",
        "buffers": [{"argument": i, "role": role, "alignment": 16} for i, role in enumerate(roles)],
        "scalars": [{"argument": len(roles), "lower": 0, "upper": rows}] if scalar else [],
        "separations": [[i, j] for j in range(len(roles)) for i in range(j)],
    }
    return mlir, contract


def session(mlir, contract, target="a100@v0"):
    return Session(mlir, contract, target=target, allowed_policies=("exact", POLICY), executable=CORE)


@contextlib.contextmanager
def gpu_lock():
    path = os.environ.get("KCERT_GPU_LOCK")
    if not path:
        yield
        return
    with open(path) as handle:
        fcntl.flock(handle, fcntl.LOCK_EX)
        yield


@unittest.skipUnless(CORE.exists(), "native public core not built")
class OnlineSoftmaxKernelTest(unittest.TestCase):
    def lowered(self, kind, *, target="a100@v0", params=None, **options):
        mlir, contract = program(kind, **options)
        return mlir, contract, session(mlir, contract, target).lower(SLICES[kind], "attention.online_softmax",
                                                                     kind=kind, **(params or {}))

    def refused(self, reason, kind="softmax", params=None, stages=None, **options):
        mlir, contract = program(kind, **options)
        with self.assertRaises(Rejected) as ctx:
            session(mlir, contract).lower(stages or SLICES[kind], "attention.online_softmax", **(params or {}))
        self.assertEqual(ctx.exception.code, "template_refused", ctx.exception.diagnostic)
        self.assertEqual(ctx.exception.diagnostic.get("reason"), reason)

    def test_kernel_geometry_and_replay(self):
        # (width, factors, block, shared bytes)
        shapes = ((64, {}, 16, 0), (256, {}, 64, 16), (256, {"steps": 2, "lanes": 2, "rows2": 2}, 64, 16),
                  (256, {"steps": 1, "lanes": 8, "rows2": 1}, 32, 0), (1000, {}, 8, 0))
        for target in ("a100@v0", "h100@v0"):
            for kind in SLICES:
                for width, params, block, shared in shapes:
                    with self.subTest(target=target, kind=kind, width=width, params=params):
                        mlir, contract, s = self.lowered(kind, target=target, width=width, params=params)
                        stage, = s.stages()
                        text = s.emit_one(stage.id, argument_metadata="none").decode()
                        self.assertIn(f'sym_name = "online_{kind}_row"', text)
                        self.assertIn(f"known_block_size = array<i32: {block}, 1, 1>, known_grid_size = array<i32: 16, 1, 1>", text)
                        rounds = {8: 3, 16: 4}.get(block, 5)
                        self.assertEqual(text.count("nvvm.shfl.sync bfly"), 2 * rounds)
                        self.assertEqual(text.count("gpu.dynamic_shared_memory"), int(shared > 0))
                        self.assertEqual(text.count("gpu.barrier"), 2 * int(shared > 0))
                        self.assertIn("OnlineSoftmaxKernel.online_softmax_kernel_refines", text)
                        launch = s._program["stages"][0]["launch"]
                        self.assertEqual((launch["grid"][0], launch["block"][0], launch["dynamic_smem"]), (16, block, shared))
                        self.assertNotIn("memref.alloc", s.mlir())
                        again = Session.replay(mlir, contract, s.recipe(), executable=CORE)
                        self.assertEqual(again.candidate_identity, s.candidate_identity)

    def test_accepted_spellings(self):
        log = '%lg = math.log %s {kcert.arithmetic = "fp32-log-approx/v1"} : f32\n        '
        one = "%u = arith.constant 1.0 : f32\n        %q = arith.divf %u, %s : f32\n        "
        for kind, options in (
            ("softmax", {"maximum": "greater", "seed": LOWEST, "scalar": True}),
            ("softmax", {"tail": '%y = arith.divf %e, %s {kcert.arithmetic = "fp32-div-approx/v1"} : f32'}),
            ("softmax", {"tail": one + "%y = arith.mulf %e, %q : f32"}),
            ("softmax", {"fold": "arith.addf %e, %acc : f32"}),
            ("softmax", {"exp": "fp32-exp-software/v2"}),
            ("log_softmax", {"tail": log + "%l = arith.addf %m, %lg : f32\n        %y = arith.subf %v, %l : f32"}),
            ("log_softmax", {"exp": "fp32-exp-software/v2", "scalar": True}),
            ("logsumexp", {"tail": log + "%y = arith.addf %m, %lg : f32", "maximum": "greater"}),
            ("logsumexp", {"exp": "fp32-exp-software/v2", "scalar": True}),
        ):
            with self.subTest(kind=kind, options=options):
                self.lowered(kind, width=256, **options)

    def test_mismatched_bodies_refused(self):
        log = '%lg = math.log %s {kcert.arithmetic = "fp32-log-approx/v1"} : f32\n        '
        for kind, options in (
            ("softmax", {"maximum": "minimum"}),
            ("softmax", {"seed": "0.0"}),
            ("softmax", {"shift": "arith.addf %v, %m : f32"}),
            ("softmax", {"shift": "arith.subf %m, %v : f32"}),
            ("softmax", {"fold": "arith.mulf %acc, %e : f32"}),
            ("softmax", {"fold": "arith.addf %acc, %d : f32"}),
            ("softmax", {"sum_input": "%other"}),
            ("softmax", {"column": "%r"}),
            ("softmax", {"tail": "%y = arith.mulf %e, %s : f32"}),
            ("softmax", {"tail": "%y = arith.divf %s, %e : f32"}),
            ("softmax", {"tail": "%y = arith.divf %e, %m : f32"}),
            ("log_softmax", {"tail": log + "%y = arith.addf %d, %lg : f32"}),
            ("log_softmax", {"tail": log + "%l = arith.subf %m, %lg : f32\n        %y = arith.subf %v, %l : f32"}),
            ("logsumexp", {"tail": log + "%y = arith.subf %lg, %m : f32"}),
            ("logsumexp", {"tail": log + "%y = arith.addf %lg, %s : f32"}),
        ):
            with self.subTest(kind=kind, options=options):
                self.refused("source-slice", kind, {"kind": kind}, width=256, **options)
        self.refused("caller", norm_rows=8, width=256)  # normalize visits fewer rows than the folds
        self.refused("source-slice", stages=["row_max"], params={"rows": 16, "width": 256, "kind": "softmax"}, width=256)
        self.refused("source-slice", stages=["exp_sum", "normalize"], width=256,
                     params={"rows": 16, "width": 256, "kind": "softmax"})

    def test_requests_refused(self):
        for params in ({"rows": 8, "width": 256}, {"rows": 32, "width": 128}, {"rows": 8, "width": 512},
                       {"rows": 16, "width": 128}, {"rows": 1, "width": 256}):
            with self.subTest(params=params):
                self.refused("source-slice", params=params, width=256)
        self.refused("kind", params={"kind": "log_softmax"}, width=256)
        self.refused("kind", "log_softmax", {"kind": "softmax"}, width=256)
        self.refused("kind", "logsumexp", {"kind": "log_softmax"}, width=256)
        self.refused("exp-profile", params={"exp_profile": "fp32-exp-software/v2"}, width=256)
        self.refused("exp-profile", params={"exp_profile": "fp32-exp-approx/v1"}, exp="fp32-exp-software/v2", width=256)
        self.refused("schedule", params={"steps": 1, "lanes": 8, "rows2": 2}, width=256)
        self.refused("envelope", params={"steps": 1, "lanes": 4, "rows2": 1}, width=16)

    def test_aliased_and_live_buffers_refused(self):
        self.refused("source-slice", alias=True, width=256)
        self.refused("live_intermediate", after="%mx", width=256)
        self.refused("live_intermediate", after="%sm", width=256)
        self.refused("live_intermediate", "logsumexp", after="%mx", width=256)

    def test_policy_is_not_exact(self):
        mlir, contract = program(width=256)
        with self.assertRaises(Rejected) as ctx:
            session(mlir, contract).lower(SLICES["softmax"], "attention.online_softmax", policy="exact")
        self.assertEqual(ctx.exception.code, "policy_not_allowed")

    def test_launch_check(self):
        """Overlapping input and output, and a row count above the buffer, are refused at validation."""
        mlir, contract = program("softmax", rows=4, width=64, scalar=True)
        size = 4 * 64 * 4

        def caller(offset, rows, readable=True, writable=True):
            allocations = [{"identity": i, "base": base, "virtual_base": base, "size": 2 * size, "live": True,
                            "readable": readable or i == 1, "writable": writable or i == 0,
                            "bytes": [0] * (2 * size)} for i, base in ((0, 1 << 20), (1, 1 << 24))]
            shared = offset is not None
            return {"arguments": [{"allocation": 0, "offset": 0, "extent": 256, "stride": 1},
                                  {"allocation": 0 if shared else 1, "offset": offset or 0, "extent": 256, "stride": 1},
                                  {"integer": rows}], "allocations": allocations}

        for separations in (contract["separations"], []):
            # Without a contract separation only the kernel's own launch check can refuse the overlap.
            with self.subTest(separations=separations):
                s = session(mlir, {**contract, "separations": separations}).lower(
                    SLICES["softmax"], "attention.online_softmax")
                self.assertTrue(s.validate_caller(caller(None, 4)))
                self.assertTrue(s.validate_caller(caller(None, 0)))
                self.assertFalse(s.validate_caller(caller(0, 4)))
                self.assertFalse(s.validate_caller(caller(64, 4)))
                self.assertFalse(s.validate_caller(caller(None, 5)))
                self.assertFalse(s.validate_caller(caller(None, 4, readable=False)))
                self.assertFalse(s.validate_caller(caller(None, 4, writable=False)))
                # A restarted worker has no checker for the stage: refuse until the recipe is replayed.
                s._worker.close()
                self.assertFalse(s.validate_caller(caller(None, 4)))
                self.assertFalse(s.validate_caller(caller(0, 4)))
                again = Session.replay(mlir, {**contract, "separations": separations}, s.recipe(), executable=CORE)
                self.assertTrue(again.validate_caller(caller(None, 4)))

    def test_native_write_to_dropped_buffer_refused(self):
        """A lowered logsumexp writes the row maximum buffer that the softmax slice then overwrites and drops."""
        mlir, contract = program("softmax", width=256)
        lse, _ = program("logsumexp", width=256)
        big, stat = "memref<4096xf32>", "memref<16xf32>"
        call = '    func.call @row_max(%x, %mx) {kcert.stage = "row_max"}'
        mlir = mlir.replace(call, f"""    %m0 = memref.alloc() : {stat}
    func.call @row_max(%x, %m0) {{kcert.stage = "lse_max"}} : ({big}, {stat}) -> ()
    func.call @lse_sum(%x, %m0, %mx) {{kcert.stage = "lse_sum"}} : ({big}, {stat}, {stat}) -> ()
""" + call, 1)
        mlir = mlir[:mlir.rindex("}")] + lse[lse.index("  func.func @exp_sum"):].replace("@exp_sum", "@lse_sum")
        s = session(mlir, contract).lower(["lse_max", "lse_sum"], "attention.online_softmax", names=["lse"])
        with self.assertRaises(Rejected) as ctx:
            s.lower(SLICES["softmax"], "attention.online_softmax")
        self.assertEqual(ctx.exception.code, "template_refused")
        self.assertEqual(ctx.exception.diagnostic["reason"], "live_intermediate")

    def test_nested_row_loops(self):
        """Constant inner row loops must fit the buffers, also when the witness runs no row."""
        mlir, contract = program("softmax", rows=16, width=64, scalar=True)

        def nested(inner):
            text = mlir.replace("""    scf.for %r = %zero to %lim step %one {
""", f"""    %inner = arith.constant {inner} : index
    scf.for %g = %zero to %lim step %one {{
    %first = arith.muli %g, %inner : index
    scf.for %q = %zero to %inner step %one {{
      %r = arith.addi %first, %q : index
""").replace("""      memref.store %m, %mx[%r] : memref<16xf32>
    }
""", """      memref.store %m, %mx[%r] : memref<16xf32>
    }
    }
""").replace("""      memref.store %s, %sm[%r] : memref<16xf32>
    }
""", """      memref.store %s, %sm[%r] : memref<16xf32>
    }
    }
""").replace("%width = arith.constant 64 : index\n    %count", f"%width = arith.constant {64 * inner} : index\n    %count")
            limited = {**contract, "scalars": [{"argument": 2, "lower": 0, "upper": 16 // inner}]}
            return session(text, limited).lower(SLICES["softmax"], "attention.online_softmax", rows=16, width=64)

        self.assertIn("value = 8 : index", nested(8).emit_one("online_softmax").decode())
        for inner in (17, 1 << 40, 1 << 56):
            with self.subTest(inner=inner), self.assertRaises(Rejected) as ctx:
                nested(inner)
            self.assertEqual(ctx.exception.code, "template_refused", ctx.exception.diagnostic)
            self.assertEqual(ctx.exception.diagnostic["reason"], "source-slice")

    def test_default_tree_uses_source_exponential(self):
        """Width 16 fits the software exponential's wider envelope, not the approximate one's."""
        _, _, s = self.lowered("softmax", width=16, exp="fp32-exp-software/v2")
        self.assertEqual(s._program["stages"][0]["launch"]["block"][0], 4)
        self.refused("lanes", width=16)

    def test_non_integer_geometry_refused(self):
        mlir, contract = program(width=256)
        for params in ({"rows": "16"}, {"rows": 16.0}, {"rows": True}, {"width": "256"},
                       {"rows": "16", "width": 256}, {"lanes": "4"}):
            with self.subTest(params=params), self.assertRaises(Rejected) as ctx:
                session(mlir, contract).lower(SLICES["softmax"], "attention.online_softmax", **params)
            self.assertEqual(ctx.exception.code, "invalid_params")
        self.lowered("softmax", width=256, params={"rows": None, "width": None, "lanes": None})

    def test_launch_check_per_slice(self):
        """Two slices calling the same functions on different buffers keep separate launch checks."""
        mlir, _ = program("softmax", rows=4, width=64)
        functions = mlir[mlir.index("  func.func @row_max"):]
        big, stat = "memref<256xf32>", "memref<4xf32>"
        calls = "".join(f"""    %m{i} = memref.alloc() : {stat}
    %s{i} = memref.alloc() : {stat}
    func.call @row_max(%x{i}, %m{i}) {{kcert.stage = "row_max{i}"}} : ({big}, {stat}) -> ()
    func.call @exp_sum(%x{i}, %m{i}, %s{i}) {{kcert.stage = "exp_sum{i}"}} : ({big}, {stat}, {stat}) -> ()
    func.call @normalize(%x{i}, %m{i}, %s{i}, %y{i}) {{kcert.stage = "normalize{i}"}} : ({big}, {stat}, {stat}, {big}) -> ()
""" for i in (0, 1))
        mlir = f"""module attributes {{kcert.schema = "kcert.program/v1"}} {{
  func.func @pipeline(%x0: {big}, %y0: {big}, %x1: {big}, %y1: {big}) {{
{calls}    return
  }}
{functions}"""
        contract = {"schema": "kcert.program-contract/v1", "scalars": [], "separations": [],
                    "buffers": [{"argument": i, "role": role, "alignment": 16}
                                for i, role in enumerate(("input", "output") * 2)]}
        s = session(mlir, contract)
        for i in (0, 1):
            s = s.lower([f"{name}{i}" for name in SLICES["softmax"]], "attention.online_softmax", names=[f"softmax{i}"])

        def caller(*owners):
            return {"arguments": [{"allocation": a, "offset": 0, "extent": 256, "stride": 1} for a in owners],
                    "allocations": [{"identity": a, "base": (a + 1) << 20, "virtual_base": (a + 1) << 20, "size": 1024,
                                     "live": True, "readable": True, "writable": True, "bytes": [0] * 1024}
                                    for a in sorted(set(owners))]}

        self.assertTrue(s.validate_caller(caller(0, 1, 2, 3)))
        self.assertFalse(s.validate_caller(caller(0, 0, 2, 3)))
        self.assertFalse(s.validate_caller(caller(0, 1, 2, 2)))


def _cuda():
    try:
        import torch
    except ImportError:
        return None
    return torch if torch.cuda.is_available() else None


@unittest.skipUnless(CORE.exists(), "native public core not built")
@unittest.skipUnless(_cuda(), "no CUDA device")
class OnlineSoftmaxKernelGpuTest(unittest.TestCase):
    def run_kernel(self, kind, x, params=None, **options):
        """Launch the lowered pipeline on `x`; the output buffer starts as a sentinel."""
        import torch
        from kcert.launch import CompiledPipeline
        rows, width = x.shape
        s = session(*program(kind, rows, width, **options)).lower(SLICES[kind], "attention.online_softmax",
                                                                  kind=kind, **(params or {}))
        with tempfile.TemporaryDirectory() as tmp:
            pipe = CompiledPipeline.from_build(s.build(tmp).manifest_path, compile_cubins=True)
            try:
                with gpu_lock():
                    out = torch.full((rows,) if kind == "logsumexp" else (rows, width), 1234.5, device="cuda")
                    pipe.launch({"x": x.cuda(), "out": out}, {"lim": rows} if options.get("scalar") else {})
                    torch.cuda.synchronize()
                    return out.cpu()
            finally:
                pipe.close()

    def check(self, kind, x, got):
        """The relative budget (softmax) and absolute budget (logarithmic forms) of the theorem, with the
        `fp32-exp-approx/v1` load of the widest tested tree; the bound is far above the observed error."""
        import torch
        ref = getattr(torch, kind)(x.double(), -1)
        error = (got.double() - ref).abs()
        self.assertTrue(bool(torch.isfinite(got).all()))
        self.assertGreater(int((got != 0).sum()), got.numel() // 2)
        scale = ref.abs() if kind == "softmax" else 1 + ref.abs() + x.abs().amax(-1, keepdim=kind != "logsumexp")
        self.assertLess(float((error / scale.clamp_min(1e-30)).max()), 2e-5)

    def test_matches_fp64(self):
        import torch
        gen = torch.Generator().manual_seed(1686)
        for rows, width, params in ((32768, 256, {}), (257, 64, {}), (64, 256, {"steps": 2, "lanes": 2, "rows2": 2}),
                                    (64, 256, {"steps": 1, "lanes": 8, "rows2": 1}), (33, 1000, {}), (40, 32768, {}),
                                    (16, 384, {}), (5, 4096, {"steps": 1, "lanes": 4, "rows2": 32})):
            for kind in SLICES:
                with self.subTest(kind=kind, rows=rows, width=width, params=params):
                    x = torch.randn(rows, width, generator=gen) * 3 + torch.randn(rows, 1, generator=gen) * 50
                    self.check(kind, x, self.run_kernel(kind, x, params, scalar=True))

    def test_source_spellings(self):
        import torch
        x = torch.randn(64, 256, generator=torch.Generator().manual_seed(7)) * 4
        log = '%lg = math.log %s {kcert.arithmetic = "fp32-log-approx/v1"} : f32\n        '
        total = log + "%l = arith.addf %m, %lg : f32\n        %y = arith.subf %v, %l : f32"
        for kind, options in (("softmax", {"maximum": "greater", "seed": LOWEST}), ("log_softmax", {"tail": total}),
                              ("softmax", {"exp": "fp32-exp-software/v2"})):
            with self.subTest(kind=kind, options=options):
                self.check(kind, x, self.run_kernel(kind, x, **options))

    def test_special_rows(self):
        """Rows: 0 all -inf, 1 one finite element among -inf, 2 a NaN, 3 a +inf, 4 ordinary.

        The source program subtracts the row maximum, so an all -inf row gives (-inf) - (-inf) = NaN from the -inf
        seed (torch.logsumexp gives -inf there). From the -FLT_MAX seed the sum is +0: softmax 0 / 0 and
        log_softmax -inf - log 0 are NaN and logsumexp is -inf. These are the words of
        `online_softmax_kernel_refines`; the other rows are outside the theorem and only tested."""
        import torch
        x = torch.randn(5, 256, generator=torch.Generator().manual_seed(3))
        x[0] = x[1] = -torch.inf
        x[1, 77], x[2, 9], x[3, 200] = 2.5, torch.nan, torch.inf
        for seed in (NEG_INF, LOWEST):
            for kind in SLICES:
                with self.subTest(seed=seed, kind=kind):
                    got = self.run_kernel(kind, x, seed=seed)
                    self.check(kind, x[4:], got[4:])
                    if kind == "logsumexp":
                        self.assertTrue(bool(got[0] == -torch.inf if seed == LOWEST else got[0].isnan()))
                        self.assertAlmostEqual(float(got[1]), 2.5, places=6)
                        self.assertTrue(bool(got[2:4].isnan().all()))
                        continue
                    self.assertTrue(bool(got[0].isnan().all()))
                    self.assertTrue(bool(got[2].isnan().all()))
                    ref = getattr(torch, kind)(x[1], -1)
                    self.assertTrue(bool(torch.equal(got[1], ref)))
                    self.assertTrue(bool(got[3].isnan().any()))


if __name__ == "__main__":
    unittest.main()
