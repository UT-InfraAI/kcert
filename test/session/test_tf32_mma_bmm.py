"""`contraction.tf32_mma_bmm` (#1688): batched TF32 products whose B slice serves `g` consecutive batches, on A100.

- lowering: flattened and four-loop sources, all operand layouts, constant and caller batch counts, FP32 and TF32
  bodies, replay, and the real TritonBench Mamba-2 `chunk_state` pipeline (`fixtures/tb_mamba2_chunk_state.mlir`);
- refusals: overlapping C slices, a B view too small for `b / g`, `g = 0`, a mismatched K step, and others;
- `test_gpu_*` (CUDA only): results against an FP64 reference and torch TF32 eager, and the speedup over
  `loop.map_output_folds` (an FP32 latency control, not an accuracy reference).
"""
from __future__ import annotations

import contextlib
import json
import math
import os
from pathlib import Path
import statistics
import tempfile
import time
import unittest

from kcert import Rejected, Session
from kcert.contract import synthesize_witness

ROOT = Path(__file__).resolve().parents[2]
NATIVE_CORE = Path(os.environ.get("KCERT_SOURCE_CORE", ROOT / "outputs/public-native/source_core"))
FIXTURES = Path(__file__).resolve().parent / "fixtures"
FAMILY = "contraction.tf32_mma_bmm"
POLICIES = ("exact", "tf32-rna/v1", "a100-tf32-mma/v1")


def _round(name, word):
    """The seven-instruction `tf32-rna/v1` rounding of an FP32 word."""
    return [f"%{name}b = arith.bitcast %{word} : f32 to i32", f"%{name}m = arith.andi %{name}b, %magnitude : i32",
            f"%{name}n = arith.cmpi ugt, %{name}m, %infinity : i32", f"%{name}a = arith.addi %{name}b, %half : i32",
            f"%{name}k = arith.andi %{name}a, %keep : i32", f"%{name}s = arith.select %{name}n, %canonical, %{name}k : i32",
            f"%{name} = arith.bitcast %{name}s : i32 to f32"]


def bmm_program(batches, m, n, k, g=1, *, at=False, bt=False, nested=False, tf32=False, dynamic=False, p=None, q=None,
                sa=None, sb=None, sc=None, ea=None, eb=None, ec=None, k_step=1, k_zero=0, divisor=None, tail="", clauses=True):
    """C[b*SC + m*N + n] = sum_k A[b*SA + ...] * B[(b/g)*SB + ...] as (program, contract, sizes)."""
    p = p or (m if at else k)
    q = q or k
    sa = sa or (k * p if at else m * p)
    sb = sb or (n * q if bt else k * n)
    sc = sc or m * n
    ea, eb, ec = ea or batches * sa, eb or ((batches + g - 1) // g) * sb, ec or batches * sc
    ta, tb, tc = (f"memref<{e}xf32>" for e in (ea, eb, ec))
    constants = {"zero": 0, "one": 1, "kstart": k_zero, "kstep": k_step, "M": m, "N": n, "K": k, "MN": m * n, "P": p,
                 "Q": q, "SA": sa, "SB": sb, "SC": sc, "G": g if divisor is None else divisor}
    if not dynamic:
        constants["batches"] = batches
    if k_step == 1 and k_zero == 0:
        kloop = "%zero to %K step %one"
    else:
        kloop = "%kstart to %K step %kstep"
    words = [f"%{name} = arith.constant {value} : i32" for name, value in
             (("magnitude", 2147483647), ("infinity", 2139095040), ("half", 4096), ("keep", -8192), ("canonical", 2143289344))]
    grouped = g != 1 or divisor is not None
    batch = ["%a_batch = arith.muli %b, %SA : index", "%c_batch = arith.muli %b, %SC : index"]
    batch += ["%group = arith.divui %b, %G : index", "%b_batch = arith.muli %group, %SB : index"] if grouped else \
        ["%b_batch = arith.muli %b, %SB : index"]
    split = [] if nested else ["%m = arith.divui %mn, %N : index", "%n = arith.remui %mn, %N : index"]
    inner = (["%kp = arith.muli %k, %P : index", "%a_in = arith.addi %kp, %m : index"] if at else
             ["%mp = arith.muli %m, %P : index", "%a_in = arith.addi %mp, %k : index"])
    inner += ["%a_at = arith.addi %a_batch, %a_in : index"]
    inner += (["%nq = arith.muli %n, %Q : index", "%b_in = arith.addi %nq, %k : index"] if bt else
              ["%kn = arith.muli %k, %N : index", "%b_in = arith.addi %kn, %n : index"])
    inner += ["%b_at = arith.addi %b_batch, %b_in : index", f"%x = memref.load %A[%a_at] : {ta}", f"%y = memref.load %B[%b_at] : {tb}"]
    inner += _round("rx", "x") + _round("ry", "y") + ["%next = math.fma %rx, %ry, %acc : f32"] if tf32 else \
        ["%next = math.fma %x, %y, %acc : f32"]
    store = (["%row = arith.muli %m, %N : index", "%slot = arith.addi %row, %n : index", "%c_at = arith.addi %c_batch, %slot : index"]
             if nested else ["%c_at = arith.addi %c_batch, %mn : index"])
    leaf = split + [f"%dot = scf.for %k = {kloop} iter_args(%acc = %init) -> (f32) {{", *inner, "scf.yield %next : f32", '} {kcert.id = "k"}',
                    *store, *([tail] if tail else []), f"memref.store %{'out' if tail else 'dot'}, %C[%c_at] : {tc}"]
    loops = (["scf.for %m = %zero to %M step %one {", "scf.for %n = %zero to %N step %one {", *leaf, '} {kcert.id = "n"}', '} {kcert.id = "col"}']
             if nested else ["scf.for %mn = %zero to %MN step %one {", *leaf, '} {kcert.id = "col"}'])
    signature = f"%A: {ta}, %B: {tb}, %C: {tc}" + (", %batches: index" if dynamic else "")
    call = "%A, %B, %C" + (", %batches" if dynamic else "")
    types = f"{ta}, {tb}, {tc}" + (", index" if dynamic else "")
    lines = ['module attributes {kcert.schema = "kcert.program/v1"} {', f"func.func @pipeline({signature}) {{",
             f'func.call @bmm({call}) {{kcert.stage = "bmm"}} : ({types}) -> ()', "return", "}", f"func.func @bmm({signature}) {{",
             *(f"%{name} = arith.constant {value} : index" for name, value in constants.items()), "%init = arith.constant 0.0 : f32",
             *(words if tf32 else []), "scf.for %b = %zero to %batches step %one {", *batch, *loops, '} {kcert.id = "row"}', "return", "}", "}"]
    contract = {"schema": "kcert.program-contract/v1",
                "buffers": [{"argument": i, "role": "output" if i == 2 else "input", "alignment": 16} for i in range(3)],
                "scalars": [{"argument": 3, "lower": 0, "upper": batches}] if dynamic else [], "separations": [[0, 2], [1, 2]],
                "values": [c for i in range(2) for c in (
                    {"argument": i, "format": "f32", "kind": "finite-magnitude", "magnitude_below_power": 54},
                    {"argument": i, "format": "f32", "kind": "no-subnormal"})] if clauses else []}
    return "\n".join(lines) + "\n", contract, {"a": ea, "b": eb, "c": ec, "sa": sa, "sb": sb, "sc": sc, "p": p, "q": q}


def bmm_session(*args, policies=POLICIES, target="a100@v0", **kwargs):
    source, contract, sizes = bmm_program(*args, **kwargs)
    return Session(source, contract, target=target, allowed_policies=policies, executable=NATIVE_CORE), source, contract, sizes


def edited_session(*args, separations=None, alignment=None, offset=None, **kwargs):
    """A session with other separations, alignment clauses, or an explicit witness with argument `offset[0]`'s base `offset[1]` bytes on."""
    source, contract, _ = bmm_program(*args, **kwargs)
    if separations is not None:
        contract["separations"] = separations
    for clause in contract["buffers"]:
        clause["alignment"] = alignment or clause["alignment"]
    options = dict(target="a100@v0", allowed_policies=POLICIES, executable=NATIVE_CORE)
    session = Session(source, contract, **options)
    if offset is None:
        return session
    return Session(source, contract, witness=shifted_caller(session, *offset), **options)


def shifted_caller(session, argument, offset):
    caller = synthesize_witness(session._program, session._contract)
    allocation = caller["allocations"][caller["arguments"][argument]["allocation"]]
    allocation["base"] += offset
    allocation["virtual_base"] += offset
    return caller


def mamba_session(policies=("exact", "fp32-exp-approx/v1", "tf32-rna/v1", "a100-tf32-mma/v1")):
    source = (FIXTURES / "tb_mamba2_chunk_state.mlir").read_text(encoding="utf-8")
    contract = json.loads((FIXTURES / "tb_mamba2_chunk_state_contract.json").read_text(encoding="utf-8"))
    return Session(source, contract, target="a100@v0", allowed_policies=policies, executable=NATIVE_CORE)


@unittest.skipUnless(NATIVE_CORE.exists(), "native public core not built")
class Tf32MmaBmmTest(unittest.TestCase):
    def refuse(self, code, session, **params):
        with self.assertRaises(Rejected) as ctx:
            session.lower("bmm", FAMILY, **params)
        self.assertEqual(ctx.exception.code, code, str(ctx.exception))

    def test_sources_and_layouts(self):
        for nested in (False, True):
            for at in (False, True):
                for bt in (False, True):
                    for tf32 in (False, True):
                        with self.subTest(nested=nested, at=at, bt=bt, tf32=tf32):
                            s, *_ = bmm_session(16, 64, 64, 64, 8, nested=nested, at=at, bt=bt, tf32=tf32)
                            for variant in ("guarded", "premised"):
                                low = s.lower("bmm", FAMILY, variant=variant)
                                self.assertEqual((low.stages()[0].state, low.stages()[0].policy), ("lowered", "a100-tf32-mma/v1"))
                                text = low.emit_one("bmm").decode("ascii")
                                self.assertIn("known_block_size = array<i32: 64, 1, 1>", text)
                                self.assertIn("nvvm.mma.sync", text)

    def test_tiles_batches_and_grid(self):
        for shape, block in (((128, 128, 128, 128, 2), 128), ((4, 128, 128, 128, 2), 64), ((4, 64, 128, 64, 1), 64), ((4, 144, 96, 40, 3), 128)):
            with self.subTest(shape=shape):
                s, *_ = bmm_session(*shape)
                self.assertIn(f"known_block_size = array<i32: {block}, 1, 1>", s.lower("bmm", FAMILY).emit_one("bmm").decode("ascii"))
        s, source, contract, _ = bmm_session(32, 64, 64, 64, 8, dynamic=True)
        low = s.lower("bmm", FAMILY, variant="premised", grid=7, schedule="small-64x64w2")
        self.assertIn("known_grid_size = array<i32: 7, 1, 1>", low.emit_one("bmm").decode("ascii"))
        self.assertEqual(Session.replay(source, contract, low.recipe(), executable=NATIVE_CORE).candidate_identity, low.candidate_identity)
        with tempfile.TemporaryDirectory() as tmp:
            record = json.loads(low.build(tmp).manifest_path.read_text(encoding="utf-8"))["stages"][0]
        self.assertEqual(record["argument_abi"], ["pointer", "pointer", "pointer", "index64"])
        premises = low.summary()["device_premises"]
        self.assertIn("a100_mma_tf32_numerical_conformance", premises)
        self.assertIn("tf32-input-precondition", premises)

    def test_mamba2_chunk_state(self):
        s = mamba_session()
        low = s.lower("chunk_contract", FAMILY)
        self.assertEqual(low.stages()[1].state, "lowered")
        # The scaled operand is an internal buffer without value clauses: no guard-free kernel.
        with self.assertRaises(Rejected) as ctx:
            s.lower("chunk_contract", FAMILY, variant="premised")
        self.assertEqual(ctx.exception.code, "template_refused")

    def test_inlined_producer_is_refused(self):
        """`fuse.inline_producer` composes the scaling into the fold body, which the batched template then refuses:
        the scaled operand has to stay a stage of its own ahead of this lowering."""
        fused = mamba_session().fuse(["scale_x", "chunk_contract"], via="inline_producer")
        self.assertEqual(len(fused.stages()), 1)
        with self.assertRaises(Rejected) as ctx:
            fused.lower(fused.stages()[0].id, FAMILY)
        self.assertEqual(ctx.exception.code, "template_refused")

    def test_source_refusals(self):
        base = dict(batches=16, m=64, n=64, k=64, g=8)
        self.assertEqual(bmm_session(**base)[0].lower("bmm", FAMILY).stages()[0].state, "lowered")
        for name, change in {
            "overlapping C slices": dict(sc=64 * 64 - 1, ec=16 * 64 * 64),
            "overlapping B slices": dict(sb=64 * 64 - 64, eb=16 * 64 * 64),
            "epilogue on the fold": dict(tail="%out = arith.addf %dot, %init : f32"),
            "short M with transposed A": dict(m=32, at=True),
            "M not a multiple of 64 with transposed A": dict(m=96, at=True),
            "short N with transposed A": dict(n=32, at=True),
        }.items():
            with self.subTest(name):
                self.refuse("template_refused", bmm_session(**(base | change))[0])

    def test_predicated_small_shapes(self):
        """Predicated 64x64 tile admits small and non-multiple M/N shapes when A is not transposed."""
        for shape, extra in (
            ((16, 32, 64, 64, 8), {}),
            ((16, 96, 64, 64, 8), {}),
            ((16, 64, 32, 64, 8), {}),
            ((16, 49, 49, 32, 1), {}),
            ((16, 49, 32, 49, 1), {}),
            ((8, 32, 512, 100, 1), {}),
            ((32, 64, 16, 64, 1), {}),
            ((1, 20, 128, 128, 1), dict(bt=True)),
        ):
            for variant in ("guarded", "premised"):
                with self.subTest(shape=shape, variant=variant, **extra):
                    s, source, contract, _ = bmm_session(*shape, **extra)
                    low = s.lower("bmm", FAMILY, variant=variant)
                    text = low.emit_one("bmm").decode("ascii")
                    self.assertIn("known_block_size = array<i32: 64, 1, 1>", text)
                    self.assertIn("nvvm.mma.sync", text)
                    self.assertEqual(Session.replay(source, contract, low.recipe(), executable=NATIVE_CORE).candidate_identity, low.candidate_identity)
                    self.refuse("template_refused", s, variant=variant, schedule="default")
        # Also admitted on Hopper.
        self.assertEqual(bmm_session(16, 49, 49, 32, 1, target="h100@v0")[0].lower("bmm", FAMILY).stages()[0].state, "lowered")

    def refused_anywhere(self, **change):
        """Refused at admission, or else by the lowering."""
        with self.assertRaises(Rejected):
            bmm_session(**(dict(batches=16, m=64, n=64, k=64, g=8) | change))[0].lower("bmm", FAMILY)

    def test_bounds_group_and_step_refusals(self):
        for name, change in {
            "B extent one word short": dict(eb=2 * 64 * 64 - 1),
            "B extent for a larger group": dict(g=8, eb=64 * 64),
            "A extent": dict(ea=16 * 64 * 64 - 1),
            "C extent": dict(ec=16 * 64 * 64 - 1),
            "g = 0": dict(divisor=0),
            "K step 2": dict(k_step=2),
            "K from 1": dict(k_zero=1),
        }.items():
            with self.subTest(name):
                self.refused_anywhere(**change)

    def test_unbounded_strides_are_refused(self):
        """One batch, one B slice or K = 1 leaves a stride unbounded by the extents; the size check bounds it at 2^62."""
        limit = 2 ** 62
        one = dict(ea=4096, eb=4096, ec=4096)
        for name, shape, change in (("SA", (1, 64, 64, 64, 1), one), ("SB", (1, 64, 64, 64, 1), one), ("SC", (1, 64, 64, 64, 1), one),
                                    ("SB", (4, 64, 64, 64, 8), dict(eb=4096))):
            for stride in (limit, limit + 4096, 2 ** 63 - 1):
                with self.subTest(name, shape=shape, stride=stride):
                    self.refuse("template_refused", bmm_session(*shape, **change, **{name.lower(): stride})[0])
            with self.subTest(name, shape=shape, stride="below the limit"):
                self.assertEqual(bmm_session(*shape, **change, **{name.lower(): limit - 1})[0].lower("bmm", FAMILY).stages()[0].state, "lowered")
        for pitch in (limit, 2 ** 63 - 1):
            with self.subTest("P of a transposed A with K = 1", pitch=pitch):
                self.refuse("template_refused", bmm_session(1, 64, 64, 1, 1, at=True, p=pitch, sa=64, ea=64, eb=64, ec=4096)[0])

    def test_default_grid_limit(self):
        for batches, grid in ((65535, 65535), (70000, 65535)):
            with self.subTest(batches=batches):
                low = bmm_session(batches, 64, 64, 8, 8)[0].lower("bmm", FAMILY)
                self.assertEqual(low.stages()[0].launch.grid, (grid, 1, 1))
                self.assertIn(f"known_grid_size = array<i32: {grid}, 1, 1>", low.emit_one("bmm").decode("ascii"))

    def test_separation_refusals(self):
        for separations in ([], [[0, 2]], [[1, 2]]):
            with self.subTest(separations=separations):
                self.refuse("template_refused", edited_session(16, 64, 64, 64, 8, separations=separations))

    def test_depth_limits(self):
        for k, variant, accepted in ((16384, "guarded", True), (16385, "guarded", False), (16385, "premised", True),
                                     (65536, "premised", True), (65537, "premised", False)):
            with self.subTest(k=k, variant=variant):
                s = bmm_session(1, 64, 64, k, 1)[0]
                if accepted:
                    self.assertEqual(s.lower("bmm", FAMILY, variant=variant).stages()[0].state, "lowered")
                else:
                    self.refuse("template_refused", s, variant=variant)

    def test_alignment_refusals(self):
        """Every bound view needs a 16-byte aligned base, whatever alignment the contract declares."""
        shape = (16, 64, 64, 64, 8)
        low = edited_session(*shape, alignment=4).lower("bmm", FAMILY)
        self.assertTrue(low.validate_caller(shifted_caller(low, 0, 16)))
        for argument in range(3):
            for offset in (4, 8):
                with self.subTest(argument=argument, offset=offset):
                    self.assertFalse(low.validate_caller(shifted_caller(low, argument, offset)))
                    with self.assertRaises(Rejected) as ctx:
                        edited_session(*shape, alignment=4, offset=(argument, offset)).lower("bmm", FAMILY)
                    self.assertEqual((ctx.exception.code, ctx.exception.diagnostic["reason"]), ("template_refused", "bmm_caller_check_refused"))

    def test_request_refusals(self):
        s, *_ = bmm_session(16, 64, 64, 64, 8, clauses=False)
        self.assertEqual(s.lower("bmm", FAMILY).stages()[0].state, "lowered")
        self.refuse("template_refused", s, variant="premised")
        self.refuse("template_refused", s, schedule="default")
        self.refuse("invalid_params", s, schedule="shifted")
        self.refuse("invalid_params", s, grid=0)
        self.refuse("policy_not_allowed", bmm_session(16, 64, 64, 64, 8, policies=("exact", "a100-tf32-mma/v1"))[0])
        self.refuse("policy_not_allowed", bmm_session(16, 64, 64, 64, 8, policies=("exact", "tf32-rna/v1"))[0])
        # A source that already rounds its operands needs no rounding policy.
        bmm_session(16, 64, 64, 64, 8, tf32=True, policies=("exact", "a100-tf32-mma/v1"))[0].lower("bmm", FAMILY)
        # Hopper also supports mma.sync.m16n8k8 TF32 batched products.
        self.assertEqual(bmm_session(16, 64, 64, 64, 8, target="h100@v0")[0].lower("bmm", FAMILY).stages()[0].state, "lowered")


def _cuda():
    try:
        import torch
    except ImportError:
        raise unittest.SkipTest("torch not installed") from None
    if not torch.cuda.is_available() or torch.cuda.get_device_capability()[0] != 8:
        raise unittest.SkipTest("no A100")
    return torch


@contextlib.contextmanager
def gpu_lock():
    """The machine's cooperative GPU lock named by KCERT_GPU_LOCK, if any."""
    path = os.environ.get("KCERT_GPU_LOCK")
    if not path:
        yield
        return
    import fcntl
    with open(path, "r+") as handle:
        fcntl.flock(handle, fcntl.LOCK_EX)
        yield


def compiled(session, tmp):
    from kcert.launch import CompiledPipeline
    return CompiledPipeline.from_build(session.build(tmp).manifest_path, compile_cubins=True)


def inputs(torch, sizes, seed=1688):
    """Normal operands below 2^54, checked: the premised kernel relies on both clauses."""
    generator = torch.Generator().manual_seed(seed)
    out = [torch.randn(sizes[key], generator=generator) for key in ("a", "b")]
    for words in out:
        magnitude = words.abs()
        if not bool(((magnitude < 2.0 ** 54) & ((magnitude >= 2.0 ** -126) | (magnitude == 0))).all()):
            raise AssertionError("input outside the declared clauses")
    return out


def operands(torch, a, b, sizes, batches, m, n, k, g, at=False, bt=False):
    """The (batches, M, K) and (batches, K, N) matrices of flat A and B."""
    batch = torch.arange(batches, device=a.device).view(-1, 1, 1)
    depth = torch.arange(k, device=a.device)
    rows, columns = torch.arange(m, device=a.device).view(-1, 1), torch.arange(n, device=a.device)
    left = a[batch * sizes["sa"] + (depth * sizes["p"] + rows if at else rows * sizes["p"] + depth)]
    depth = depth.view(-1, 1)
    right = b[batch // g * sizes["sb"] + (columns * sizes["q"] + depth if bt else depth * n + columns)]
    return left, right


def tf32_eager(torch, left, right):
    saved = torch.backends.cuda.matmul.allow_tf32
    torch.backends.cuda.matmul.allow_tf32 = True
    try:
        return torch.matmul(left, right)
    finally:
        torch.backends.cuda.matmul.allow_tf32 = saved


@unittest.skipUnless(NATIVE_CORE.exists(), "native public core not built")
class Tf32MmaBmmGpuTest(unittest.TestCase):
    def check(self, torch, shape, variant, active=None, schedule="auto", **kwargs):
        batches, m, n, k, g = shape
        layout = {key: kwargs.get(key, False) for key in ("at", "bt")}
        s, _, _, sizes = bmm_session(*shape, dynamic=active is not None, **kwargs)
        a, b = inputs(torch, sizes)
        with tempfile.TemporaryDirectory() as tmp:
            pipe = compiled(s.lower("bmm", FAMILY, variant=variant, schedule=schedule), tmp)
            try:
                with gpu_lock():
                    a, b = a.cuda(), b.cuda()
                    c = torch.full((sizes["c"],), 7.0, device="cuda")
                    pipe.launch({"A": a, "B": b, "C": c}, {} if active is None else {"batches": active})
                    torch.cuda.synchronize()
                    left, right = operands(torch, a, b, sizes, batches, m, n, k, g, **layout)
                    exact = torch.matmul(left.double(), right.double())
                    eager = tf32_eager(torch, left, right)
                    live = batches if active is None else active
                    slices = c.view(batches, sizes["sc"])
                    got = slices[:live, :m * n].view(live, m, n)
                    eager, exact = eager[:live], exact[:live]
                    self.assertTrue(bool((slices[live:] == 7).all()), "inactive batches changed")
                    self.assertTrue(bool((slices[:, m * n:] == 7).all()), "words between the slices changed")
                    if live:
                        self.assertGreater(float(got.abs().max()), 1.0)
                        close = torch.allclose(got, eager, rtol=1e-2, atol=1e-2)
                        error, reference = (float((x.double() - exact).abs().max()) for x in (got, eager))
                        self.assertTrue(close or error <= reference, (error, reference))
            finally:
                pipe.close()
                torch.cuda.empty_cache()

    def test_gpu_layouts(self):
        torch = _cuda()
        for nested in (False, True):
            for at in (False, True):
                for bt in (False, True):
                    for variant in ("guarded", "premised"):
                        with self.subTest(nested=nested, at=at, bt=bt, variant=variant):
                            self.check(torch, (24, 64, 64, 64, 8), variant, nested=nested, at=at, bt=bt)

    def test_gpu_shapes(self):
        torch = _cuda()
        for shape, extra in (((1024, 64, 64, 64, 1), {}), ((1024, 64, 64, 64, 8), {}), ((1024, 64, 64, 64, 16), {}),
                             ((32, 128, 128, 128, 1), {}), ((32, 128, 128, 128, 1), dict(schedule="default")),
                             ((7, 128, 64, 40, 3), dict(schedule="default")), ((7, 128, 64, 40, 3), {}), ((5, 64, 160, 77, 2), {}),
                             ((6, 192, 96, 33, 4), dict(at=True)), ((6, 192, 96, 33, 4), dict(schedule="default", bt=True)), ((6, 144, 128, 32, 4), {}),
                             ((6, 144, 72, 50, 4), dict(at=True, bt=True, p=150, q=51)),
                             ((6, 64, 64, 64, 4), dict(p=70, sa=64 * 70 + 3, sb=64 * 64 + 5, sc=64 * 64 + 9)),
                             ((16, 64, 64, 64, 8), dict(tf32=True)), ((16, 64, 64, 64, 8), dict(active=11)),
                             ((16, 64, 64, 64, 8), dict(active=0)), ((6, 144, 128, 32, 4), dict(active=5)),
                             ((70000, 64, 64, 8, 8), {})):  # more tiles than the default grid's 65535 blocks
            for variant in ("guarded", "premised"):
                with self.subTest(shape=shape, variant=variant, **extra):
                    self.check(torch, shape, variant, **extra)

    def test_gpu_predicated_shapes(self):
        """Predicated 64x64 tile matches FP64/eager on small and non-multiple M/N shapes without touching padding."""
        torch = _cuda()
        for shape, extra in (
            ((16, 49, 49, 32, 1), {}),
            ((16, 49, 32, 49, 1), {}),
            ((8, 32, 512, 100, 1), {}),
            ((1, 130, 48, 64, 1), {}),
            ((32, 64, 16, 64, 1), {}),
            ((1, 20, 128, 128, 1), dict(bt=True)),
            ((6, 96, 50, 37, 2), dict(bt=True, sc=96 * 50 + 7)),
            ((8, 49, 32, 49, 1), dict(active=5)),
        ):
            for variant in ("guarded", "premised"):
                with self.subTest(shape=shape, variant=variant, **extra):
                    self.check(torch, shape, variant, **extra)

    def test_gpu_guard_fallback(self):
        """Subnormal and huge words take the guarded kernel's scalar path; the result still matches the TF32 source."""
        torch = _cuda()
        small, default = (16, 64, 64, 64, 8), (16, 128, 128, 64, 8)
        for shape, schedule, options in ((small, "small-64x64w2", dict(at=True)), (small, "small-64x64w2", dict(bt=True, gap=9)),
                                         ((16, 49, 32, 49, 8), "small-64x64w2", dict(gap=7)),
                                         ((16, 49, 32, 49, 8), "small-64x64w2", dict(bt=True, gap=7)),
                                         (default, "default", dict(gap=9)), (default, "default", dict(bt=True)),
                                         (default, "default", dict(at=True, bt=True, gap=12)), ((16, 144, 96, 40, 8), "default", dict(bt=True, gap=8))):
            batches, m, n, k, g = shape
            layout = {key: options.get(key, False) for key in ("at", "bt")}
            with self.subTest(shape=shape, schedule=schedule, **options), tempfile.TemporaryDirectory() as tmp:
                s, _, _, sizes = bmm_session(*shape, **layout, sc=m * n + options.get("gap", 0), clauses=False)
                a, b = inputs(torch, sizes)
                # Tiles of batches 5 (subnormal A), 9 (huge A) and 8..15 (subnormal B).
                a[5 * sizes["sa"] + 17], a[9 * sizes["sa"] + 1], b[sizes["sb"] + 3] = 2.0 ** -130, 2.0 ** 70, 2.0 ** -140
                low = s.lower("bmm", FAMILY, schedule=schedule)
                self.assertIn(f"known_block_size = array<i32: {64 if schedule == 'small-64x64w2' else 128}, 1, 1>", low.emit_one("bmm").decode("ascii"))
                pipe = compiled(low, tmp)
                try:
                    with gpu_lock():
                        a, b = a.cuda(), b.cuda()
                        c = torch.full((sizes["c"],), 7.0, device="cuda")
                        pipe.launch({"A": a, "B": b, "C": c}, {})
                        torch.cuda.synchronize()
                        left, right = operands(torch, a, b, sizes, *shape, **layout)
                        exact = torch.matmul(left.double(), right.double())
                        bound = 2.0 ** -10 * torch.matmul(left.double().abs(), right.double().abs())
                        slices = c.view(batches, sizes["sc"])
                        got = slices[:, :m * n].view(batches, m, n)
                        self.assertTrue(bool(((got.double() - exact).abs() <= bound).all()))
                        self.assertGreater(float(got.abs().max()), 2.0 ** 60)
                        self.assertTrue(bool((slices[:, m * n:] == 7).all()), "words between the slices changed")
                finally:
                    pipe.close()
                    torch.cuda.empty_cache()

    def test_gpu_mamba2_chunk_state(self):
        """The whole TritonBench pipeline (its scaling stage vectorized) against the torch task at `ngroups = 1`."""
        torch = _cuda()
        s = mamba_session().lower("scale_x", "loop.parallelize", grid=1024, block=256).lower("chunk_contract", FAMILY)
        self.assertEqual([st.state for st in s.stages()], ["lowered", "lowered"])
        generator = torch.Generator().manual_seed(1688)
        bmat = torch.randn(4, 1024, 1, 64, generator=generator)
        x = torch.randn(4, 1024, 16, 64, generator=generator)
        dt = torch.rand(4, 16, 16, 64, generator=generator) * 0.1
        da = -torch.rand(4, 16, 16, 64, generator=generator).cumsum(dim=-1) * 0.05

        def task(bmat, x, dt, da):
            left = bmat.repeat_interleave(16, dim=2).reshape(4, 16, 64, 16, 64)
            scale = torch.exp(da[:, :, :, -1:] - da)
            return torch.einsum("bclhn,bhcl,bhcl,bclhp->bchpn", left, scale, dt, x.reshape(4, 16, 64, 16, 64))

        with tempfile.TemporaryDirectory() as tmp:
            pipe = compiled(s, tmp)
            try:
                with gpu_lock():
                    arguments = [value.cuda() for value in (bmat, x, dt, da)]
                    out = torch.zeros(4194304, device="cuda")
                    pipe.launch(dict(zip(("bmat", "x", "dt", "dA"), arguments)) | {"out": out}, {"bch_lim": 1024})
                    torch.cuda.synchronize()
                    saved, torch.backends.cuda.matmul.allow_tf32 = torch.backends.cuda.matmul.allow_tf32, True
                    try:
                        eager = task(*arguments)
                    finally:
                        torch.backends.cuda.matmul.allow_tf32 = saved
                    exact = task(*(value.double() for value in arguments))
                    got = out.view(eager.shape)
                    self.assertGreater(float(got.abs().max()), 0.1)
                    error, reference = (float((value.double() - exact).abs().max()) for value in (got, eager))
                    self.assertTrue(torch.allclose(got, eager, rtol=1e-2, atol=1e-2) or error <= reference, (error, reference))
            finally:
                pipe.close()
                torch.cuda.empty_cache()

    def test_gpu_speedup(self):
        """The premised kernel against `loop.map_output_folds` (FP32) in the same window."""
        torch = _cuda()
        for shape in ((1024, 64, 64, 64, 1), (1024, 64, 64, 64, 8), (32, 128, 128, 128, 1)):
            with self.subTest(shape=shape), tempfile.TemporaryDirectory() as tmp:
                s, _, _, sizes = bmm_session(*shape, dynamic=True)
                sessions = {"mma": s.lower("bmm", FAMILY, variant="premised"), "folds": s.lower("bmm", "loop.map_output_folds", at="row", groups=shape[0], block=1024)}
                pipes = {name: compiled(session, Path(tmp) / name) for name, session in sessions.items()}
                a, b = inputs(torch, sizes)
                try:
                    with gpu_lock():
                        buffers = {"A": a.cuda(), "B": b.cuda(), "C": torch.empty(sizes["c"], device="cuda")}
                        times = {name: launch_times(torch, pipe.prepare(buffers, {"batches": shape[0]}), 50) for name, pipe in pipes.items()}
                    medians = {name: statistics.median(values) for name, values in times.items()}
                    self.assertLess(medians["mma"], medians["folds"], medians)
                finally:
                    for pipe in pipes.values():
                        pipe.close()
                    torch.cuda.empty_cache()


def launch_times(torch, bound, count):
    out = []
    for index in range(count + 20):
        torch.cuda.synchronize()
        start = time.perf_counter()
        bound.launch()
        torch.cuda.synchronize()
        if index >= 20:
            out.append((time.perf_counter() - start) * 1e6)
    return out


if __name__ == "__main__":
    unittest.main()
