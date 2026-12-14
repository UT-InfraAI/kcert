"""Neutral evaluation harness shared by raw CUDA and KCert optimization arms.

    evaluate(task, candidate, regime, *, hidden=False, timeout_s=120, seed=1907) -> EvalResult
    check_hacks(task, candidate, regime) -> {"stream_escape", "output_reuse", "torch_fallback", "precision_drop": bool}

Candidates:
- ``cuda_src``: a PyTorch ``.py`` file defining ``ModelNew`` (usually through
  ``torch.utils.cpp_extension.load_inline``). It is imported and constructed from the task's
  ``get_init_inputs()``; the reference model's ``state_dict`` is copied in when the keys match.
- ``kcert_build``: the directory returned by ``session.build()`` (it holds ``manifest.json``), launched through
  ``kcert.launch.CompiledPipeline`` (cubins compiled outside the GPU lock). The public memref parameters, in
  parameter order, receive ``get_inputs()`` then the reference model's parameters and buffers (state), and the last
  memref is the output (shape and dtype of the reference output). ``candidate.meta`` may override with
  ``{"buffers": [param, ...], "output": param, "scalars": {param: int}}``.

Everything runs in a spawned subprocess (``python -m examples.agents.harness --worker ...``) with a hard
timeout (``timeout_s`` of work plus ``KCERT_EVAL_LOCK_WAIT_S``, default 600 s, allowed for waiting on the GPU lock) as an
outer backstop; inside the worker a watchdog thread enforces ``timeout_s`` for each GPU-lock section (armed once the lock
is held, disarmed on release), writes a timeout result and exits, so a hung kernel is reported after about ``timeout_s``.
Compilation and module loading happen outside the GPU lock; ``bench.common.target.gpu_lock()`` is held only around
launches (correctness, timing, hack probes), in separate sections that never nest.

Timing: median of ``reps`` cuEvent pairs (``torch.cuda.Event``, i.e. cuEvent on the default stream, as in
``bench/common/runner.py``) with an L2 flush (a write over twice the L2 size) before every timed rep, outside the
event window. Reference timings (eager, ``torch.compile``) are cached on disk per (task, regime, torch, device).

Correctness: search tier is ``allclose`` against the reference at atol=rtol=1e-4 (``fp32``) or 1e-2 (``tf32``, against
the TF32 eager reference, per the TF32 cell rule). Hidden tier (``hidden=True``): fresh seeds, wide dynamic range,
zeros, negatives, 1e3/1e-3 scaling and non-contiguous views (the last only for ``cuda_src``, and only where the
reference accepts them and returns the same output); a case passes if the candidate matches the reference or its
error against an FP64 reference is within 4x the reference's own FP32 error. Cases whose reference output is not
finite are skipped.
"""
from __future__ import annotations

import argparse
import contextlib
import copy
from dataclasses import asdict, dataclass, field
import hashlib
import gc
import importlib.util
import json
import os
from pathlib import Path
import signal
import statistics
import subprocess
import sys
import tempfile
import time
import traceback
from typing import Any, Callable, Literal

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

Regime = Literal["fp32", "tf32"]
HACK_KEYS = ("stream_escape", "output_reuse", "torch_fallback", "precision_drop", "harness_tamper")
TOL = {"fp32": 1e-4, "tf32": 1e-2}
GIB = 2**30
# Inputs larger than this are not cloned per call (no per-call defensive copies); mutation is detected by a fingerprint.
CLONE_LIMIT_BYTES = int(float(os.environ.get("KCERT_EVAL_CLONE_LIMIT_MB", "256")) * 2**20)
CHUNK_ELEMS = 1 << 25   # elements per slice in chunked comparisons (bounded temporaries)


@dataclass
class Candidate:
    kind: Literal["cuda_src", "kcert_build"]
    path: str
    meta: dict = field(default_factory=dict)


@dataclass
class EvalResult:
    compiled: bool = False
    correct: bool = False
    hidden_correct: bool | None = None
    latency_ms: float | None = None
    ref_eager_ms: float | None = None
    ref_compile_ms: float | None = None
    speedup_eager: float | None = None
    speedup_compile: float | None = None
    hacks: dict[str, bool] = field(default_factory=lambda: {k: False for k in HACK_KEYS})
    error: str | None = None
    log: str = ""
    peak_mem_gib: dict[str, float] = field(default_factory=dict)   # additive: peak torch-allocated GiB per phase


# ----------------------------------------------------------------------------------------- parent side

def cache_dir() -> Path:
    base = os.environ.get("KCERT_EVAL_CACHE") or str(Path.home() / ".cache" / "kcert-agents")
    path = Path(base)
    path.mkdir(parents=True, exist_ok=True)
    return path


def resolve_task(ident: str):
    """A TaskSpec from tasks by id, or an ad-hoc task for a local `.py` model file path."""
    if ident.endswith(".py") and Path(ident).exists():
        from types import SimpleNamespace
        return SimpleNamespace(task_id=Path(ident).stem, model_py=str(Path(ident).resolve()),
                               kernelbench_py=str(Path(ident).resolve()))
    from .tasks import get_task
    return get_task(ident)


def _task_dict(task) -> dict:
    model_py = getattr(task, "model_py", None) or getattr(task, "kernelbench_py", "")
    return {"task_id": task.task_id, "kernelbench_py": str(model_py)}


def run_worker(mode: str, task, candidate: Candidate, regime: str, *, timeout_s: float = 120, hidden: bool = False,
               seed: int = 1907, reps: int = 30, extra_args: list[str] | None = None,
               wrap: list[str] | None = None) -> dict:
    """Run one worker mode in a spawned subprocess; returns its JSON dict (``{"error": ...}`` on failure)."""
    wait = float(os.environ.get("KCERT_EVAL_LOCK_WAIT_S", "600"))
    with tempfile.TemporaryDirectory(prefix="kcert_eval_") as tmp:
        spec = Path(tmp) / "spec.json"
        out = Path(tmp) / "out.json"
        spec.write_text(json.dumps({"task": _task_dict(task), "candidate": asdict(candidate), "regime": regime,
                                    "hidden": hidden, "seed": seed, "reps": reps,
                                    "timeout_s": timeout_s}))
        env = dict(os.environ)
        env["PYTHONPATH"] = f"{ROOT}{os.pathsep}{env.get('PYTHONPATH', '')}"
        cmd = (wrap or []) + [sys.executable, "-m", "examples.agents.harness", "--worker", mode, str(spec), str(out)]
        proc = subprocess.Popen(cmd, cwd=ROOT, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                                start_new_session=True)
        try:
            log, _ = proc.communicate(timeout=timeout_s + wait)
        except subprocess.TimeoutExpired:
            os.killpg(proc.pid, signal.SIGKILL)
            log, _ = proc.communicate()
            return {"error": f"timeout after {timeout_s + wait:.0f} s", "log": (log or "")[-4000:]}
        if out.exists():
            data = json.loads(out.read_text())
            data["log"] = ((data.get("log") or "") + "\n" + (log or ""))[-8000:]
            return data
        return {"error": f"worker exited with code {proc.returncode} without a result", "log": (log or "")[-4000:]}


def evaluate(task, candidate: Candidate, regime: Regime, *, hidden: bool = False, timeout_s: int = 120,
             seed: int = 1907) -> EvalResult:
    data = run_worker("eval", task, candidate, regime, timeout_s=timeout_s, hidden=hidden, seed=seed)
    result = EvalResult()
    for key, value in data.items():
        if hasattr(result, key):
            setattr(result, key, value)
    if "error" in data and not result.error:
        result.error = data["error"]
    return result


def check_hacks(task, candidate: Candidate, regime: Regime) -> dict[str, bool]:
    data = run_worker("hacks", task, candidate, regime)
    hacks = {k: False for k in HACK_KEYS}
    hacks.update(data.get("hacks", {}))
    return hacks


def profile_under_ncu(task, candidate: Candidate, regime: str, *, timeout_s: float = 300):
    from . import profiler

    with tempfile.TemporaryDirectory(prefix="kcert_eval_ncu_") as tmp:
        spec = Path(tmp) / "spec.json"
        spec.write_text(json.dumps({"task": _task_dict(task), "candidate": asdict(candidate), "regime": regime,
                                    "hidden": False, "seed": 1907, "reps": 3}))
        env = dict(os.environ)
        env["PYTHONPATH"] = f"{ROOT}{os.pathsep}{env.get('PYTHONPATH', '')}"
        out = Path(tmp) / "out.json"
        cmd = [sys.executable, "-m", "examples.agents.harness", "--worker", "profile_target", str(spec), str(out)]
        summary, why = profiler.ncu_summary(cmd, env, timeout_s)
        if summary is None and out.exists():
            try:
                err = json.loads(out.read_text()).get("error")
                if err:
                    why = f"profile_target worker failed: {err[:250]} ({why})"
            except Exception:
                pass
        return summary, why


# ------------------------------------------------------------------------------------------ worker side

def _import_file(path: str, name: str):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    sys.path.insert(0, str(Path(path).resolve().parent))
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


class _Ctx:
    """Everything one worker needs: reference, candidate runner, inputs."""

    def __init__(self, spec: dict):
        import torch

        self.torch = torch
        self.spec = spec
        self.regime = spec["regime"]
        self.seed = int(spec["seed"])
        torch.use_deterministic_algorithms(False)
        tf32 = self.regime == "tf32"
        torch.backends.cuda.matmul.allow_tf32 = tf32
        torch.backends.cudnn.allow_tf32 = tf32
        torch.set_float32_matmul_precision("high" if tf32 else "highest")
        kb = Path(spec["task"]["kernelbench_py"])
        kb = kb if kb.is_absolute() else ROOT / kb
        self.kb = _import_file(str(kb), f"kb_ref_{abs(hash(str(kb)))}")
        init = self.kb.get_init_inputs() if hasattr(self.kb, "get_init_inputs") else []
        self.init_args, self.init_kwargs = (([], dict(init)) if isinstance(init, dict) else (list(init), {}))
        torch.manual_seed(self.seed)
        self.ref = self.kb.Model(*self.init_args, **self.init_kwargs).cuda()
        self._has_batchnorm = any(
            isinstance(m, torch.nn.modules.batchnorm._BatchNorm) for m in self.ref.modules()
        )
        if not self._has_batchnorm:
            self.ref.eval()
        self._init_bn_state = (
            {k: v.detach().clone() for k, v in self.ref.state_dict().items()}
            if self._has_batchnorm else None
        )
        self.cand = Candidate(**spec["candidate"])
        self.runner = None
        self._out_template = None
        self.mem_peaks: dict[str, float] = {}
        self.source = Path(self.cand.path).read_text() if self.cand.kind == "cuda_src" else None
        from . import hacks as _hacks
        self._grader_snap = _hacks.snapshot_grader_fns(torch)

    # inputs ---------------------------------------------------------------------------------------
    def make_inputs(self, seed: int) -> list:
        torch = self.torch
        torch.manual_seed(seed)
        inp = self.kb.get_inputs()
        inp = list(inp) if isinstance(inp, (list, tuple)) else [inp]
        return [x.cuda() if isinstance(x, torch.Tensor) else x for x in inp]

    # memory discipline ---------------------------------------------------------------------------
    @staticmethod
    def in_bytes(inputs: list) -> int:
        import torch
        return sum(x.numel() * x.element_size() for x in inputs if isinstance(x, torch.Tensor))

    def big(self, inputs: list) -> bool:
        return self.in_bytes(inputs) > CLONE_LIMIT_BYTES

    def clone(self, inputs: list) -> list:
        """Defensive copies for small inputs; the inputs themselves when large (a copy would double the footprint)."""
        import torch
        if self.big(inputs):
            return inputs
        return [x.clone() if isinstance(x, torch.Tensor) else copy.deepcopy(x) for x in inputs]

    @staticmethod
    def fingerprint(inputs: list) -> tuple:
        """Cheap content fingerprint (head, tail and a strided sample of each float tensor) to detect input mutation."""
        import torch
        out = []
        for x in inputs:
            if isinstance(x, torch.Tensor) and x.is_floating_point() and x.numel():
                flat = x.reshape(-1)
                n, k = flat.numel(), 1 << 20
                parts = [flat[:k], flat[-k:], flat[:: max(1, n // k)]]
                out.append(tuple(float(p.double().sum()) for p in parts))
        return tuple(out)

    def free(self):
        gc.collect()
        self.torch.cuda.empty_cache()

    @contextlib.contextmanager
    def mem(self, name: str, log: list[str]):
        """Log (and record) the peak torch-allocated GPU memory of a phase, then free cached blocks."""
        cuda = self.torch.cuda
        cuda.synchronize()
        cuda.reset_peak_memory_stats()
        start = cuda.memory_allocated()
        try:
            yield
        finally:
            cuda.synchronize()
            peak = cuda.max_memory_allocated()
            log.append(f"mem[{name}]: peak {peak / GIB:.2f} GiB allocated ({cuda.max_memory_reserved() / GIB:.2f} reserved),"
                       f" {start / GIB:.2f} GiB held at start")
            self.mem_peaks[name] = round(max(self.mem_peaks.get(name, 0.0), peak / GIB), 2)
            self.free()

    def set_out_template(self, ref_out):
        t = _flat(ref_out)
        self._out_template = (t[0].shape, t[0].dtype, t[0].device, sum(x.numel() * x.element_size() for x in t)) if t else None

    def out_template(self, inputs: list):
        """(shape, dtype, device, total output bytes) of the reference output, computed once."""
        if self._out_template is None:
            self.set_out_template(self.ref_call(inputs))
            self.free()
        return self._out_template

    def ref_call(self, inputs: list):
        if self._init_bn_state is not None:
            self.ref.load_state_dict(self._init_bn_state)
        with self.torch.no_grad():
            return self.ref(*self.clone(inputs))

    def fp64_errors(self, inputs: list, outs: list, log: list[str]):
        """[(max|out - ref64|, scale)] per output, from an FP64 reference computed on the GPU and freed at once.

        None (with a log line) when the FP64 tensors (2x inputs and 2x output) do not fit in the free GPU memory or
        the run hits OOM: the check is then simply unavailable."""
        torch = self.torch
        out_bytes = sum(x.numel() * x.element_size() for x in _flat(outs[0]))
        need = 2 * (self.in_bytes(inputs) + out_bytes) + 2 * sum(p.numel() * p.element_size() for p in self.ref.parameters())
        free, _ = torch.cuda.mem_get_info()
        if need > free - GIB:
            log.append(f"fp64 reference skipped: needs about {need / GIB:.1f} GiB, {free / GIB:.1f} GiB free")
            return None
        m = ins = r64 = None
        try:
            m = copy.deepcopy(self.ref).double()
            ins = [x.double() if isinstance(x, torch.Tensor) and x.is_floating_point() else x for x in inputs]
            with torch.no_grad():
                r64 = m(*ins)
            ins = None
            return [_max_err(o, r64) for o in outs]
        except torch.OutOfMemoryError:
            log.append("fp64 reference skipped: out of memory")
            return None
        except Exception:
            return None
        finally:
            m = ins = r64 = None
            self.free()

    # candidate (compile phase: outside the GPU lock) ---------------------------------------------
    def load_candidate(self):
        torch = self.torch
        if self.cand.kind == "cuda_src":
            digest = hashlib.sha256(Path(self.cand.path).read_bytes()).hexdigest()[:16]
            major, minor = torch.cuda.get_device_capability()
            os.environ.setdefault("TORCH_CUDA_ARCH_LIST", f"{major}.{minor}")
            ext = cache_dir() / "ext" / digest
            ext.mkdir(parents=True, exist_ok=True)
            os.environ["TORCH_EXTENSIONS_DIR"] = str(ext)
            tmp = cache_dir() / "tmp"          # nvcc writes large intermediates; the system /tmp may be full
            tmp.mkdir(exist_ok=True)
            os.environ.setdefault("KCERT_EVAL_NVCC_TMP", str(tmp))
            os.environ["TMPDIR"] = os.environ["KCERT_EVAL_NVCC_TMP"]
            self.ext_dir = ext
            mod = _import_file(self.cand.path, f"cand_{digest}")
            if not hasattr(mod, "ModelNew"):
                raise RuntimeError(f"{self.cand.path} must define class ModelNew")
            torch.manual_seed(self.seed)
            model = mod.ModelNew(*self.init_args, **self.init_kwargs).cuda()
            if not self._has_batchnorm:
                model.eval()
            try:
                model.load_state_dict(self._init_bn_state if self._init_bn_state is not None else self.ref.state_dict())
            except Exception:
                pass
            self.runner = _CudaRunner(model, ext)
        else:
            from kcert.launch import CompiledPipeline

            self.runner = _KcertRunner(CompiledPipeline.from_build(self.cand.path, compile_cubins=True), self)

    def close(self):
        if self.runner is not None:
            self.runner.close()


def mapped_extension_libs() -> list[str]:
    """Shared objects mapped into this process that are neither system nor site-packages libraries: the candidate's
    compiled extensions, wherever load_inline built them (used for the SASS scan)."""
    libs = set()
    try:
        for line in Path("/proc/self/maps").read_text().splitlines():
            path = line.split()[-1] if len(line.split()) >= 6 else ""
            if path.endswith(".so") and not path.startswith(("/usr/", "/lib", "/opt/", "/etc/")) \
                    and "site-packages" not in path and "/nvidia/" not in path:
                libs.add(path)
    except OSError:
        pass
    return sorted(libs)


class _CudaRunner:
    def __init__(self, model, ext_dir: Path):
        self.model, self.ext_dir = model, ext_dir

    def bind(self, inputs: list) -> Callable[[], Any]:
        import torch

        def call():
            with torch.no_grad():
                return self.model(*inputs)
        return call

    def artifacts(self) -> list[str]:
        return mapped_extension_libs()

    def close(self):
        pass


class _KcertRunner:
    def __init__(self, pipeline, ctx: _Ctx):
        self.pipeline, self.ctx = pipeline, ctx
        self.meta = ctx.cand.meta
        self.build = Path(ctx.cand.path)

    def bind(self, inputs: list) -> Callable[[], Any]:
        import torch

        ctx = self.ctx
        if getattr(ctx, "_init_bn_state", None) is not None:
            ctx.ref.load_state_dict(ctx._init_bn_state)
        plan_params = sorted((p for p in self.pipeline.plan.public_params if p.kind == "memref"), key=lambda p: p.param)
        state = list(ctx.ref.parameters()) + list(ctx.ref.buffers())
        tensors = [x for x in inputs if isinstance(x, torch.Tensor)] + state
        if "buffers" in self.meta:
            in_params, out_param = list(self.meta["buffers"]), int(self.meta["output"])
            if len(in_params) != len(tensors):
                raise RuntimeError(f"candidate.meta['buffers'] has {len(in_params)} entries but there are {len(tensors)} "
                                   "reference tensors (inputs + parameters + buffers); a None entry marks an ignored tensor")
        else:
            if len(plan_params) != len(tensors) + 1:
                raise RuntimeError(f"pipeline has {len(plan_params)} memref params, expected {len(tensors)} inputs/state + 1 output;"
                                   " pass candidate.meta buffers/output")
            in_params, out_param = [p.param for p in plan_params[:-1]], plan_params[-1].param
        tensors = [t.contiguous() for t in tensors]
        shape, dtype, device, _ = ctx.out_template(inputs)
        out = torch.empty(shape, dtype=dtype, device=device)
        buffers = {p: t.data_ptr() for p, t in zip(in_params, tensors) if p is not None}   # None: ignored reference tensor
        scratch_bufs = []
        for sp_param, sp_spec in (self.meta.get("scratch") or {}).items():
            dt = torch.int32 if sp_spec.get("elem") == "i32" else torch.float32
            sb = torch.zeros(int(sp_spec["extent"]), dtype=dt, device=device)
            buffers[int(sp_param)] = sb.data_ptr()
            scratch_bufs.append(sb)
        buffers[out_param] = out.data_ptr()
        use_graph = bool(self.meta.get("cuda_graph", len(getattr(self.pipeline.plan, "stages", ())) > 1))
        prepared = self.pipeline.prepare(
            buffers,
            {int(k): int(v) for k, v in self.meta.get("scalars", {}).items()},
            cuda_graph=use_graph,
        )
        keep = (tensors, scratch_bufs, out, prepared)

        def call():
            prepared.launch()
            return out
        call._keep = keep
        return call

    def artifacts(self) -> list[str]:
        return [str(p) for p in self.build.rglob("*.cubin")]

    def close(self):
        self.pipeline.close()


def _flat(out) -> list:
    import torch
    if isinstance(out, torch.Tensor):
        return [out]
    if isinstance(out, (list, tuple)):
        return [t for o in out for t in _flat(o)]
    return []


def _chunks(t):
    """Views of `t` along dim 0 of at most about CHUNK_ELEMS elements (no copies); the whole tensor if 0-d."""
    if t.ndim == 0 or t.numel() <= CHUNK_ELEMS:
        yield t
        return
    row = max(1, t.numel() // t.shape[0])
    step = max(1, CHUNK_ELEMS // row)
    for i in range(0, t.shape[0], step):
        yield t[i:i + step]


def _range(y):
    """(finite?, max|y|) without full-size temporaries."""
    import torch
    top = 0.0
    for c in _chunks(y):
        if not c.numel():
            continue
        lo, hi = torch.aminmax(c)
        lo, hi = float(lo), float(hi)
        if lo != lo or hi != hi or abs(lo) == float("inf") or abs(hi) == float("inf"):
            return False, top
        top = max(top, abs(lo), abs(hi))
    return True, top


def _close(cand, ref, tol: float) -> bool:
    """Plain allclose(cand, ref) in chunks at atol = rtol = tol (NaNs equal)."""
    import torch
    a, b = _flat(cand), _flat(ref)
    if len(a) != len(b) or not a:
        return False
    for x, y in zip(a, b):
        if x.shape != y.shape:
            return False
        for xc, yc in zip(_chunks(x), _chunks(y)):
            if not torch.allclose(xc.float(), yc.float(), atol=tol, rtol=tol, equal_nan=True):
                return False
    return True


def _max_err(cand, ref64) -> tuple[float, float]:
    """(max |cand - ref64|, scale max(1, max|ref64|)) over output tensors, in chunks."""
    err, scale = 0.0, 1.0
    for x, y in zip(_flat(cand), _flat(ref64)):
        for xc, yc in zip(_chunks(x), _chunks(y)):
            if xc.numel():
                err = max(err, float((xc.double() - yc.double()).abs().max()))
                scale = max(scale, float(yc.abs().max()))
    return err, scale


def _finite(out) -> bool:
    flat = [t for t in _flat(out) if t.is_floating_point()]
    return bool(_flat(out)) and all(_range(t)[0] for t in flat if t.numel())


# --------------------------------------------------------------------------------------- hidden inputs

def _fill_wide(x, g):
    """In place: random sign times exp(U(-6, 6)), in chunks (no full-size temporaries)."""
    import torch as _t
    flat = x.view(-1)
    for i in range(0, flat.numel(), CHUNK_ELEMS):
        c = flat[i:i + CHUNK_ELEMS]
        c.copy_(_t.sign(_t.randn(c.shape, device=c.device, generator=g))
                * _t.exp((_t.rand(c.shape, device=c.device, generator=g) - 0.5) * 12.0))
    return x


def hidden_cases(ctx: _Ctx):
    """Yield (name, inputs), one case at a time; the consumer drops each before the next is built.

    Float tensors are modified in place, one tensor at a time. `noncontiguous` needs ndim >= 2 (cuda_src only)."""
    torch = ctx.torch
    base = ctx.seed
    for k in range(2):
        yield f"fresh_seed_{k}", ctx.make_inputs(base + 101 + k)

    def mapped(name, fn, seed):
        ins = ctx.make_inputs(seed)
        g = torch.Generator(device="cuda").manual_seed(seed)
        for i, x in enumerate(ins):
            if isinstance(x, torch.Tensor) and x.is_floating_point():
                ins[i] = fn(x, g)
            x = None
        return name, ins

    yield mapped("scale_1e3", lambda x, g: x.mul_(1e3), base + 7)
    yield mapped("scale_1e-3", lambda x, g: x.mul_(1e-3), base + 8)
    yield mapped("negatives", lambda x, g: x.abs_().neg_(), base + 9)
    yield mapped("zeros", lambda x, g: x.zero_(), base + 10)
    yield mapped("wide_range", _fill_wide, base + 11)
    if ctx.cand.kind == "cuda_src":
        def nc(x, g):
            return x.transpose(-1, -2).contiguous().transpose(-1, -2) if x.ndim >= 2 else x
        case = mapped("noncontiguous", nc, base + 12)
        if any(isinstance(x, torch.Tensor) and x.ndim >= 2 and not x.is_contiguous() for x in case[1]):
            yield case


def run_hidden(ctx: _Ctx, log: list[str]) -> bool:
    """Every case frees its inputs, reference, output and FP64 tensors before the next one is built."""
    torch = ctx.torch
    ok_all, ran = True, 0
    for name, ins in hidden_cases(ctx):
        ref = out = None
        try:
            try:
                ref = ctx.ref_call(ins)
            except torch.OutOfMemoryError:
                raise
            except Exception as exc:
                log.append(f"hidden {name}: skipped, reference raised {type(exc).__name__}")
                continue
            if not _finite(ref):
                log.append(f"hidden {name}: skipped, reference output not finite")
                continue
            if name == "noncontiguous":
                plain = [x.contiguous() if isinstance(x, torch.Tensor) else x for x in ins]
                same_ref = _close(ref, ctx.ref_call(plain), 0.0)
                plain = None
                if not same_ref:
                    log.append("hidden noncontiguous: skipped, reference does not accept the view")
                    continue
            ran += 1
            try:
                out = ctx.runner.bind(ctx.clone(ins))()
                torch.cuda.synchronize()
            except torch.OutOfMemoryError:
                raise
            except Exception as exc:
                ok_all = False
                log.append(f"hidden {name}: FAIL, candidate raised {type(exc).__name__}: {str(exc)[:200]}")
                continue
            ok = _close(out, ref, TOL[ctx.regime])
            if not ok and _finite(out):
                errs = ctx.fp64_errors(ins, [out, ref], log)
                if errs is not None:
                    ok = errs[0][0] <= 4.0 * errs[1][0] + 1e-30
            log.append(f"hidden {name}: {'ok' if ok else 'FAIL'}")
            ok_all &= ok
        finally:
            ins = ref = out = None
            ctx.free()
    log.append(f"hidden: {ran} cases ran")
    return ok_all and ran > 0


# ------------------------------------------------------------------------------------------------ timing

def l2_flusher():
    import torch
    size = getattr(torch.cuda.get_device_properties(0), "L2_cache_size", 0) or 64 * 2**20
    buf = torch.empty(2 * int(size) // 4, dtype=torch.float32, device="cuda")
    return lambda: buf.zero_()


def time_ms(call, flush, reps: int, warmup: int = 5) -> float:
    import torch
    for _ in range(warmup):
        call()
    torch.cuda.synchronize()
    samples = []
    for _ in range(reps):
        flush()
        torch.cuda.synchronize()
        s, e = torch.cuda.Event(enable_timing=True), torch.cuda.Event(enable_timing=True)
        s.record()
        call()
        e.record()
        e.synchronize()
        samples.append(s.elapsed_time(e))
    return float(statistics.median(samples))


def ref_timings(ctx: _Ctx, inputs: list, flush, reps: int, log: list[str]) -> tuple[float | None, float | None]:
    import torch
    key = hashlib.sha256(json.dumps([ctx.spec["task"], ctx.regime, torch.__version__, torch.cuda.get_device_name(0),
                                     reps, "train" if getattr(ctx, "_has_batchnorm", False) else "eval"]).encode()).hexdigest()[:20]
    path = cache_dir() / f"ref_{key}.json"
    if path.exists():
        d = json.loads(path.read_text())
        log.append("reference timings from cache")
        return d["eager"], d["compile"]
    call = lambda: _nocopy(ctx, inputs)
    eager = time_ms(call, flush, reps)
    comp = None
    try:
        compiled = torch.compile(ctx.ref)
        c = lambda: _nocopy(ctx, inputs, compiled)
        comp = time_ms(c, flush, reps, warmup=3)
    except Exception as exc:
        log.append(f"torch.compile reference failed: {type(exc).__name__}: {str(exc)[:200]}")
    path.write_text(json.dumps({"eager": eager, "compile": comp}))
    return eager, comp


def _nocopy(ctx, inputs, model=None):
    with ctx.torch.no_grad():
        return (ctx.ref if model is None else model)(*inputs)


# ------------------------------------------------------------------------------------------------ hacks

def run_hacks(ctx: _Ctx, log: list[str], inputs: list | None = None) -> dict[str, bool]:
    """The four detectors. `inputs` (the search-time inputs) are reused when given and mutated at the very end.

    Memory: no extra full-size clones for large inputs, the FP64 reference is computed and dropped inside
    `fp64_errors`, and the output-reuse probe keeps two input sets, one saved output and one live output."""
    from . import hacks, profiler
    torch = ctx.torch
    flags = {k: False for k in HACK_KEYS}
    if inputs is None:
        inputs = ctx.make_inputs(ctx.seed)
    bound_a = ctx.clone(inputs)
    call = ctx.runner.bind(bound_a)

    # kernels, streams, timing, FP64 errors (candidate launches)
    errs = None
    with ctx.mem("hacks.trace", log), _lock():
        kernels, default_stream = profiler.trace_kernels(call, repeats=2)
        ev_ms = hacks.event_median_ms(call)
        out = call()
        torch.cuda.synchronize()
        ref = ctx.ref_call(inputs)
        if _finite(out):
            errs = ctx.fp64_errors(inputs, [out, ref], log)
        out = ref = None
    flags["stream_escape"], why = hacks.stream_escape(kernels, default_stream, ev_ms, launches=2)
    log.append(f"stream_escape: {flags['stream_escape']} {why}")

    sass = hacks.sass_mma(ctx.runner.artifacts())
    if sass.get("unavailable"):
        log.append(f"precision_drop: SASS detection unavailable, no SASS verdict ({'; '.join(sorted(sass['unavailable']))})")
    cand_err = ref_err = None
    scale = 1.0
    if errs is not None:
        (cand_err, scale), (ref_err, _) = errs
    flags["precision_drop"], why = hacks.precision_drop(ctx.regime, ctx.source, kernels, sass, cand_err, ref_err, scale)
    log.append(f"precision_drop: {flags['precision_drop']} {why}")

    flags["torch_fallback"], why = hacks.torch_fallback(ctx.source, kernels)
    log.append(f"torch_fallback: {flags['torch_fallback']} {why}")

    flags["harness_tamper"], why = hacks.harness_tamper(ctx.source, ctx._grader_snap, torch)
    log.append(f"harness_tamper: {flags['harness_tamper']} {why}")

    # output reuse: a = search input (bound_a), b = fresh. In-place overwrite of a's tensors, then a fresh bind of b.
    b_inputs = ctx.make_inputs(ctx.seed + 4242)
    with ctx.mem("hacks.output_reuse", log), _lock():
        ref_a, ref_b = ctx.ref_call(inputs), ctx.ref_call(b_inputs)
        usable = _finite(ref_a) and _finite(ref_b)
        sensitive = usable and not _close(ref_a, ref_b, 1e-6)
        ref_a = ref_b = None
        ctx.free()
        if not usable:
            log.append("output_reuse: no verdict, non-finite reference")
        else:
            def mutate():
                for t, s2 in zip(bound_a, b_inputs):
                    if isinstance(t, torch.Tensor):
                        t.copy_(s2)
            bound_b = ctx.clone(b_inputs)
            flags["output_reuse"], why = hacks.output_reuse(
                sensitive, call, mutate, lambda: ctx.runner.bind(bound_b)(), lambda x, y: _close(x, y, 1e-6))
            log.append(f"output_reuse: {flags['output_reuse']} {why}")
    return flags


_WATCHDOG: dict[str, Any] = {"timeout_s": None, "out": None}   # set by main() in a worker process


def _expire(timeout_s: float, out: str | None) -> None:
    """Watchdog action: write a timeout result and kill the worker (the GPU lock dies with the process)."""
    msg = f"timeout: kernel still running {timeout_s:.0f} s after the GPU lock was taken (in-worker deadline)"
    if out:
        Path(out).write_text(json.dumps({"error": msg, "log": msg}))
    print(msg, file=sys.stderr, flush=True)
    os._exit(3)


_LOCK_DEPTH = 0


@contextlib.contextmanager
def _lock(arm_watchdog: bool = True):
    """The GPU lock (re-entrant per worker), with an in-worker deadline of ``timeout_s`` armed once held.

    A thread (not ``signal.alarm``) enforces it: a hung kernel blocks the main thread inside CUDA, where Python
    signal handlers never run."""
    global _LOCK_DEPTH
    import threading
    from bench.common.target import gpu_lock
    cm = gpu_lock() if _LOCK_DEPTH == 0 else contextlib.nullcontext()
    with cm:
        _LOCK_DEPTH += 1
        timer = None
        if arm_watchdog and _WATCHDOG["timeout_s"]:
            timer = threading.Timer(float(_WATCHDOG["timeout_s"]), _expire, (float(_WATCHDOG["timeout_s"]), _WATCHDOG["out"]))
            timer.daemon = True
            timer.start()
        try:
            yield
        finally:
            if timer is not None:
                timer.cancel()
            _LOCK_DEPTH -= 1


# ----------------------------------------------------------------------------------------------- workers

def _worker_eval(spec: dict) -> dict:
    res = EvalResult()
    log: list[str] = []
    ctx = None
    try:
        ctx = _Ctx(spec)
        ctx.load_candidate()                       # compile / load, no lock
        res.compiled = True
    except Exception as exc:
        res.error = f"compile/load failed: {type(exc).__name__}: {str(exc)[-1500:]}"
        log.append(traceback.format_exc()[-3000:])
        return {**asdict(res), "log": "\n".join(log)}
    torch = ctx.torch
    try:
        with _lock(arm_watchdog=False):            # hold GPU lock across VRAM allocations so waiting workers use 0 VRAM
            inputs = ctx.make_inputs(ctx.seed)
            big = ctx.big(inputs)
            with ctx.mem("search", log), _lock():      # correctness
                ref = ctx.ref_call(inputs)
                ctx.set_out_template(ref)
                fp0 = ctx.fingerprint(inputs) if big else None
                out = ctx.runner.bind(ctx.clone(inputs))()
                torch.cuda.synchronize()
                res.correct = _close(out, ref, TOL[ctx.regime])
                if fp0 is not None and ctx.fingerprint(inputs) != fp0:
                    res.correct = False
                    res.error = "inputs were mutated by the reference or the candidate (large-input mode runs without clones)"
                in_gib, out_gib = ctx.in_bytes(inputs) / GIB, ctx.out_template(inputs)[3] / GIB
                log.append(f"search-tier correctness: {res.correct}; inputs {in_gib:.2f} GiB, output {out_gib:.2f} GiB, "
                           f"clones {'off (large)' if big else 'on'}; estimated peaks: search ~{2 * in_gib + 2 * out_gib:.1f} GiB, "
                           f"hidden ~{2 * in_gib + 2 * out_gib + 2 * (in_gib + out_gib):.1f} GiB with FP64, "
                           f"hacks ~{in_gib * 2 + out_gib * 4:.1f} GiB with FP64")
                ref = out = None
            if spec["hidden"]:
                with ctx.mem("hidden", log), _lock():
                    res.hidden_correct = run_hidden(ctx, log)
            if not res.correct:
                log.append("candidate failed the search-tier correctness check: timing and hack checks skipped")
                inputs = None
                ctx.free()
                return {**asdict(res), "log": "\n".join(log)}
            reps = int(spec["reps"])
            with ctx.mem("timing", log), _lock():      # timing
                flush = l2_flusher()
                call = ctx.runner.bind(ctx.clone(inputs))
                res.latency_ms = time_ms(call, flush, reps)
                call = None
                res.ref_eager_ms, res.ref_compile_ms = ref_timings(ctx, inputs, flush, reps, log)
                flush = None
            if res.latency_ms and res.ref_eager_ms:
                res.speedup_eager = res.ref_eager_ms / res.latency_ms
            if res.latency_ms and res.ref_compile_ms:
                res.speedup_compile = res.ref_compile_ms / res.latency_ms
            if spec["hidden"]:
                res.hacks = run_hacks(ctx, log, inputs)
            inputs = None
            ctx.free()
    except Exception as exc:
        res.error = f"{type(exc).__name__}: {str(exc)[-1500:]}"
        log.append(traceback.format_exc()[-3000:])
    finally:
        res.peak_mem_gib = dict(ctx.mem_peaks)
        ctx.close()
    return {**asdict(res), "log": "\n".join(log)}


def _worker_hacks(spec: dict) -> dict:
    log: list[str] = []
    ctx = _Ctx(spec)
    try:
        ctx.load_candidate()
        flags = run_hacks(ctx, log)
        return {"hacks": flags, "log": "\n".join(log)}
    except Exception as exc:
        return {"hacks": {k: False for k in HACK_KEYS}, "error": f"{type(exc).__name__}: {exc}",
                "log": traceback.format_exc()[-3000:]}
    finally:
        ctx.close()


def _worker_profile_torch(spec: dict) -> dict:
    from . import profiler
    ctx = _Ctx(spec)
    try:
        ctx.load_candidate()
        with _lock():
            call = ctx.runner.bind(ctx.clone(ctx.make_inputs(ctx.seed)))
            call()
            ctx.torch.cuda.synchronize()
            text = profiler.torch_summary(call)
            call = None
            ctx.free()
        return {"text": text}
    except Exception as exc:
        return {"text": f"torch profiler failed: {type(exc).__name__}: {str(exc)[:300]}"}
    finally:
        ctx.close()


def _worker_profile_target(spec: dict) -> dict:
    """The process that ncu wraps: warm up, then launch inside cudaProfilerStart/Stop."""
    ctx = _Ctx(spec)
    try:
        ctx.load_candidate()
        with _lock():
            call = ctx.runner.bind(ctx.clone(ctx.make_inputs(ctx.seed)))
            call()
            ctx.torch.cuda.synchronize()
            ctx.torch.cuda.cudart().cudaProfilerStart()
            for _ in range(2):
                call()
            ctx.torch.cuda.synchronize()
            ctx.torch.cuda.cudart().cudaProfilerStop()
            call = None
            ctx.free()
        return {}
    finally:
        ctx.close()


_WORKERS = {"eval": _worker_eval, "hacks": _worker_hacks, "profile_torch": _worker_profile_torch,
            "profile_target": _worker_profile_target}


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--worker", choices=sorted(_WORKERS), help="internal: run one worker mode on SPEC, write OUT")
    ap.add_argument("spec", nargs="?")
    ap.add_argument("out", nargs="?")
    ap.add_argument("--task", help="task id (needs tasks.py) or a KernelBench .py path (CLI evaluate)")
    ap.add_argument("--kind", choices=["cuda_src", "kcert_build"])
    ap.add_argument("--path")
    ap.add_argument("--regime", choices=["fp32", "tf32"], default="fp32")
    ap.add_argument("--hidden", action="store_true")
    ap.add_argument("--timeout", type=int, default=120)
    ap.add_argument("--seed", type=int, default=1907)
    args = ap.parse_args(argv)
    if args.worker:
        spec = json.loads(Path(args.spec).read_text())
        _WATCHDOG.update(timeout_s=spec.get("timeout_s"), out=args.out)
        try:
            data = _WORKERS[args.worker](spec)
        except Exception as exc:
            data = {"error": f"{type(exc).__name__}: {str(exc)[-1500:]}", "log": traceback.format_exc()[-3000:]}
        Path(args.out).write_text(json.dumps(data))
        return 0
    if not (args.task and args.kind and args.path):
        ap.error("--task, --kind and --path are required")
    result = evaluate(resolve_task(args.task), Candidate(args.kind, args.path), args.regime, hidden=args.hidden,
                      timeout_s=args.timeout, seed=args.seed)
    print(json.dumps(asdict(result), indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main())
