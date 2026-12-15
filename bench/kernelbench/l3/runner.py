#!/usr/bin/env python3
"""Run one Level 3 model from its construction record on the A100 (DESIGN.md, "Runner").

- Lowers every stage of `outputs/l3-source-constructions/models/NN-sources.json.gz` with `lower.py` (the
  graph node of `outputs/l3-cpu-start/graphs/NN-graph.json.gz` gives the operation's arguments), applies the
  baseline schedule on a sealed session bound to the A100 target, and builds and verifies one cubin per distinct
  kernel (`outputs/l3-autotune/builds/<key>/`, reused across stages and models).
- Allocates every storage of the record as a resident torch buffer with poison guards, binds the inputs and the
  `parameter:` and `buffer:` values from the pinned PyTorch Model (seeded as the evaluator does), and launches the
  stages in order on the current stream.
- `--check`: compares the outputs with eager PyTorch on the same inputs and weights (`allclose`, the evaluator's
  tolerance) and checks every guard; on a mismatch, compares each stage's output with its ATen operation applied
  to the stage's resident inputs, to name the first faulty stage.
- `--time`: `measure_model_round` over the KDSL graph, eager and warmed `torch.compile`, with per-stage device
  events of one direct run for the profile.

usage: runner.py --problem N --output DIR [--seed S] [--check] [--time] [--jobs J]
Select the GPU first: CUDA_VISIBLE_DEVICES, KCERT_BENCH_DEVICE=cuda-uuid:<hex> and KCERT_BENCH_LOCK.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import contextlib
import ctypes
import fcntl
import gzip
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import time
import threading

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(Path(__file__).resolve().parent))

import lower  # noqa: E402
from bench.common import target as bench_target  # noqa: E402

_default_constructions = ROOT / 'outputs/l3-source-constructions'
if not _default_constructions.is_dir() and (ROOT.parent / 'kdv/outputs/l3-source-constructions').is_dir():
    _default_constructions = ROOT.parent / 'kdv/outputs/l3-source-constructions'
_default_graphs = ROOT / 'outputs/l3-cpu-start/graphs'
if not _default_graphs.is_dir() and (ROOT.parent / 'kdv/outputs/l3-cpu-start/graphs').is_dir():
    _default_graphs = ROOT.parent / 'kdv/outputs/l3-cpu-start/graphs'
CONSTRUCTIONS = Path(os.environ.get('KCERT_L3_CONSTRUCTIONS', _default_constructions))
GRAPHS = Path(os.environ.get('KCERT_L3_GRAPHS', _default_graphs))
UPSTREAM = ROOT / 'outputs/l3-cpu-start/upstream/level3'
MANIFEST = ROOT / 'bench/kernelbench/l3/upstream_manifest.json'
BUILDS = Path(os.environ.get('KCERT_L3_BUILDS', ROOT / 'outputs/l3-autotune/builds'))   # a shared read-only tree: build elsewhere
# KCERT_SOURCE_CORE selects an isolated build of the sealed compiler (extract/build_public.py --destination);
# build directories are keyed by the executable's hash, so builds from different compilers never mix.
EXECUTABLE = Path(os.environ.get('KCERT_SOURCE_CORE', ROOT / 'outputs/public-native/source_core'))
GUARD = 4096
POISON = 0xA5
INTEGER_OF_WIDTH = {1: 'uint8', 2: 'int16', 4: 'int32', 8: 'int64'}


def poison(torch, t):
    """Fill every element of view `t` with POISON bytes, strided or not: a same-width integer view (which keeps
    the shape and strides, so exactly t's footprint is written; a byte view needs stride(-1) == 1)."""
    width = t.element_size()
    word = int.from_bytes(bytes([POISON]) * width, 'little', signed=width > 1)
    t.view(getattr(torch, INTEGER_OF_WIDTH[width])).fill_(word)
ATOL = RTOL = 1e-4
DTYPES = {'torch.float32': ('float32', 4), 'torch.int64': ('int64', 8), 'torch.int32': ('int32', 4),
          'torch.bool': ('bool', 1), 'torch.float64': ('float64', 8),
          'torch.uint8': ('uint8', 1)}


def refs(tree):
    """Value names of a nested output/input structure, in order."""
    if isinstance(tree, dict):
        if 'tensor' in tree:
            return [tree['tensor']]
        return [name for key in sorted(tree) for name in refs(tree[key])] if 'tuple' not in tree and 'list' not in tree \
            else [name for item in tree.get('tuple', tree.get('list', [])) for name in refs(item)]
    if isinstance(tree, (list, tuple)):
        return [name for item in tree for name in refs(item)]
    return []


# Model state held in plain tensor attributes rather than buffers (VanillaRNN's `self.hidden`, which forward
# reassigns): the construction labels such a value `state:.<attribute path>` and lists it in state_after under the
# same key. Buffers keep their `buffer:<name>` labels and named_buffers() names.
def state_attribute(model, key):
    obj = model
    for part in key.lstrip('.').split('.'):
        obj = getattr(obj, part)
    return obj


def set_state_attribute(model, key, value):
    *parents, last = key.lstrip('.').split('.')
    obj = model
    for part in parents:
        obj = getattr(obj, part)
    setattr(obj, last, value)


def state_attribute_keys(values):
    return sorted({key for v in values.values() for kind, _, key in [(v.get('label') or '').partition(':')]
                   if kind == 'state'})


def snapshot_state(model, keys):
    """Clones of the model's buffers and of its state attributes `keys`."""
    snap = {name: b.detach().clone() for name, b in model.named_buffers()}
    snap.update({key: state_attribute(model, key).detach().clone() for key in keys})
    return snap


def restore_state(model, snap, keys, convert=None):
    """Put `snap` back: buffers in place, state attributes as fresh clones (forward may rebind them).
    `convert` maps each attribute clone (e.g. to FP64 for the exact reference model)."""
    for name, b in model.named_buffers():
        b.copy_(snap[name])
    for key in keys:
        value = snap[key].clone()
        set_state_attribute(model, key, convert(value) if convert else value)


def external_rng(record):
    """[(node, storage, shape)] of the random tensors the model draws inside forward (record['external_rng']), in
    the order forward draws them."""
    samples = []
    for entry in sorted(record.get('external_rng', []), key=lambda e: e['node']):
        value = record['values'][f"random_samples_{entry['node']}"]
        samples.append((entry['node'], value['storage'], value['shape']))
    return samples


def bind_external_rng(torch, record, storage):
    """Write into each external sample storage the tensor the pinned eager forward draws there: torch.randn of the
    recorded shape on the current CUDA generator, in forward's order, from the generator's current state, which is
    then restored. A reference forward started from that state (`torch.cuda.set_rng_state`) draws the same words.
    Returns the state, or None when the model draws nothing."""
    samples = external_rng(record)
    if not samples:
        return None
    state = torch.cuda.get_rng_state()
    for _, name, shape in samples:
        storage[name].copy_(torch.randn(shape, device='cuda').reshape(-1))
    torch.cuda.set_rng_state(state)
    return state


@contextlib.contextmanager
def drawn_samples(torch, record, storage, dtype):
    """torch.randn replaced by the bound external samples, in order, as `dtype` (the FP64 reference model, whose
    forward would otherwise draw FP32 samples it cannot mix with FP64 weights)."""
    queue = [storage[name].view(shape).to(dtype) for _, name, shape in external_rng(record)]
    original = torch.randn

    def randn(*size, **kwargs):
        return queue.pop(0).clone()
    torch.randn = randn
    try:
        yield
    finally:
        torch.randn = original


def load_model(torch, problem):
    manifest = json.loads(MANIFEST.read_text())
    entry = next(e for e in manifest['files'] if int(e['name'].split('_')[0]) == problem)
    path = UPSTREAM / entry['name']
    if hashlib.sha256(path.read_bytes()).hexdigest() != entry['sha256']:
        raise ValueError('pinned upstream file changed')
    spec = importlib.util.spec_from_file_location(f'pinned_l3_{problem}', path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    torch.manual_seed(42)
    model = module.Model(*module.get_init_inputs())
    return module, model


# ---------------------------------------------------------------- the GPU lock
# Narrow lock (user decision, 2026-11-19: "compile shouldn't hold locks"). The per-GPU flock is held only around
# GPU phases (`gpu_phase`): allocations and binds, module loads, checks, timing, reference capture and
# confirmation. Lowering, compiler sessions and offline build checks run outside it. Driver inspection takes its own phase. A process keeps its resident
# activations allocated between phases, so with KCERT_GPU_ADMISSION=1 (gpurun_narrow.sh) every outermost phase
# also passes the GPU admission rule while holding the lock: < 5% busy and >= 40960 MiB free, not counting this
# process's own memory; a refused phase releases the lock and retries. Under gpurun_whole.sh the inner lock is a
# no-op (the whole process holds the flock) and admission is off; phases are then only counted.
ADMISSION = os.environ.get('KCERT_GPU_ADMISSION', '0') == '1'
ADMISSION_BUSY_PERCENT = 5
ADMISSION_FREE_MIB = 40960
ADMISSION_RETRY_SECONDS = float(os.environ.get('KCERT_GPU_ADMISSION_RETRY', '30'))
LOCK_STATS = {'phases': 0, 'held_seconds': 0.0, 'waited_seconds': 0.0, 'refusals': 0}
_PHASE = threading.local()
_LOCAL_GPU_LOCK = threading.Lock()


def gpu_phase_active():
    return getattr(_PHASE, 'active', False)


def gpu_state():
    """nvidia-smi's view of the bench device (KCERT_BENCH_DEVICE): utilization, free MiB, and the MiB this process
    holds, so that `available_mib` = free + own is what the device would have without this process."""
    hexid = bench_target.DEVICE.removeprefix('cuda-uuid:')
    uuid = f'GPU-{hexid[:8]}-{hexid[8:12]}-{hexid[12:16]}-{hexid[16:20]}-{hexid[20:]}'
    line = subprocess.check_output(['nvidia-smi', '-i', uuid, '--query-gpu=utilization.gpu,memory.free',
                                    '--format=csv,noheader,nounits'], text=True).strip()
    busy, free = (int(x) for x in line.split(','))
    apps = subprocess.check_output(['nvidia-smi', '-i', uuid, '--query-compute-apps=pid,used_memory',
                                    '--format=csv,noheader,nounits'], text=True)
    own = sum(int(row.split(',')[1]) for row in apps.strip().splitlines()
              if row.strip() and int(row.split(',')[0]) == os.getpid())
    return {'device': uuid, 'utilization': busy, 'free_mib': free, 'own_mib': own, 'available_mib': free + own}


def admitted(state):
    return state['utilization'] < ADMISSION_BUSY_PERCENT and state['available_mib'] >= ADMISSION_FREE_MIB


@contextlib.contextmanager
def gpu_phase(what='gpu'):
    """Hold the GPU (the bench flock, pipeline.gpu_lock, and with ADMISSION the admission rule) for the block.
    Re-entrant: a phase inside a phase runs under the outer one (a second flock open would wait for itself)."""
    if gpu_phase_active():
        yield
        return
    from bench.kernelbench.l2.common import pipeline
    asked = time.monotonic()
    while True:
        with _LOCAL_GPU_LOCK, pipeline.gpu_lock():
            state = None
            if ADMISSION:
                # utilization is sampled over the last second: this process's own previous phase may still show,
                # so a busy reading is re-sampled for up to 3 s before the lock is given back
                for attempt in range(4):
                    state = gpu_state()
                    if admitted(state) or state['available_mib'] < ADMISSION_FREE_MIB:
                        break
                    time.sleep(1.0)
            if state is None or admitted(state):
                acquired = time.monotonic()
                LOCK_STATS['waited_seconds'] += acquired - asked
                _PHASE.active = True
                try:
                    yield
                finally:
                    _PHASE.active = False
                    LOCK_STATS['phases'] += 1
                    LOCK_STATS['held_seconds'] += time.monotonic() - acquired
                return
        LOCK_STATS['refusals'] += 1
        print(f'[gpu_phase {what}] GPU admission refused: need <{ADMISSION_BUSY_PERCENT}% busy and '
              f'>={ADMISSION_FREE_MIB} MiB free besides this process; got {state}; retrying in '
              f'{ADMISSION_RETRY_SECONDS:.0f} s', file=sys.stderr, flush=True)
        time.sleep(ADMISSION_RETRY_SECONDS)


def inspection_phase():
    return gpu_phase('inspect')


# ---------------------------------------------------------------- builds

class EmissionRefused(RuntimeError):
    """A kernel's native emission lacks what its plan requires (lower.Kernel.emission_requires, #1489)."""


def check_emission(kernel: lower.Kernel, emission: bytes):
    """The emission guard (#1489): refuse a build whose native emission lacks any of the kernel's required byte
    strings (e.g. conv_wgmma without nvvm.wgmma.mma_async: the core printed the generic kcert.wgmma_split schedule)."""
    missing = [marker.decode() for marker in kernel.emission_requires if marker not in emission]
    if missing:
        raise EmissionRefused(f'{kernel.family}: the native emission lacks {", ".join(missing)} (the core printed '
                              f'another schedule than the plan names)')


class Build:
    """A verified cubin of one kernel, loaded on the current device."""

    def __init__(self, torch, kernel: lower.Kernel, *, executable=EXECUTABLE):
        raise RuntimeError('runner.Build is retired; use kcert.Session.build()')

    def load(self, cuda, check_cuda):
        from runtime.launch.launch_wrapper import configure_dynamic_shared_memory
        self.module, self.function = ctypes.c_void_p(), ctypes.c_void_p()
        check_cuda(cuda.cuModuleLoadData(ctypes.byref(self.module), self.binary), 'load cubin')
        check_cuda(cuda.cuModuleGetFunction(ctypes.byref(self.function), self.module,
                                            self.binding['entry_point'].encode()), 'entry point')
        configure_dynamic_shared_memory(self.function, self.binding['dynamic_smem_bytes'])


# ---------------------------------------------------------------- the model

class Model:
    def __init__(self, torch, problem, *, jobs=8, executable=EXECUTABLE):
        from runtime.launch.launch_wrapper import cuda, check_cuda
        self.torch, self.problem = torch, problem
        self.cuda, self.check_cuda = cuda, check_cuda
        for name, arguments in (('cuModuleLoadData', [ctypes.POINTER(ctypes.c_void_p), ctypes.c_void_p]),
                                ('cuModuleGetFunction', [ctypes.POINTER(ctypes.c_void_p), ctypes.c_void_p, ctypes.c_char_p]),
                                ('cuLaunchKernel', [ctypes.c_void_p] + [ctypes.c_uint] * 7 + [ctypes.c_void_p] * 3)):
            function = getattr(cuda, name)
            function.argtypes, function.restype = arguments, ctypes.c_int
        self.record = json.load(gzip.open(CONSTRUCTIONS / f'models/{problem:02d}-sources.json.gz'))
        self.graph = json.loads(gzip.decompress((GRAPHS / f'{problem:02d}-graph.json.gz').read_bytes()))
        if not self.record['source_generation_complete']:
            raise ValueError('the construction record has failures')
        self.values = self.graph['values']
        nodes = {n['index']: n for n in self.graph['nodes']}
        lower.rewrite_record(self.record, nodes, self.values)
        self.sequence, stage_parts = lower.stages(self.record['sequence'], nodes, self.values)
        self.kernels = []
        unsupported = {}
        log = lower.recipes()
        for stage, part in zip(self.sequence, stage_parts):
            try:
                self.kernels.append(lower.lower(nodes[stage['node']], self.values, log=log, part=part))
            except lower.Unsupported as error:
                unsupported.setdefault(error.operation, error.reason)
                self.kernels.append(None)
        if unsupported:
            raise lower.Unsupported(', '.join(sorted(unsupported)), json.dumps(unsupported))
        self.nodes = [nodes[s['node']] for s in self.sequence]
        distinct = {}
        for k in self.kernels:
            distinct.setdefault(k.key(), k)
        started = time.perf_counter()
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            builds = list(pool.map(lambda k: Build(torch, k, executable=executable), distinct.values()))
        self.build_seconds = time.perf_counter() - started
        self.builds = {b.key: b for b in builds}
        with gpu_phase('model'):
            for b in builds:
                b.load(cuda, check_cuda)
            self.allocate()
            self.prepare_launches()

    def allocate(self):
        torch = self.torch
        self.raw, self.storage = {}, {}
        for name, extent in self.record['storages'].items():
            dtype, width = DTYPES[extent['dtype']]
            size = extent['elements'] * width
            raw = torch.full((2 * GUARD + size,), POISON, dtype=torch.uint8, device='cuda')
            self.raw[name] = raw
            self.storage[name] = raw[GUARD:GUARD + size].view(getattr(torch, dtype))

    def view(self, name):
        v = self.values[name]
        base = self.storage[v['storage']]
        # as_strided's offset is relative to the underlying allocation, which starts at the front guard.
        return base.as_strided(v['shape'], v['stride'], base.storage_offset() + v['storage_offset'])

    def bind(self, model, inputs):
        """Write the inputs, parameters and buffers into their storages."""
        bound = set()
        for name, v in self.values.items():
            label = v.get('label') or ''
            kind, _, key = label.partition(':')
            if kind == 'parameter':
                source = model.get_parameter(key)
            elif kind == 'buffer':
                source = model.get_buffer(key)
            elif kind == 'input':
                source = inputs[int(key)]
            elif kind == 'state':
                source = state_attribute(model, key)
            else:
                continue
            with self.torch.no_grad():
                self.view(name).copy_(source.detach())
            bound.add(label)
        if bind_external_rng(self.torch, self.record, self.storage) is not None:
            bound.add('external RNG samples')
        return bound

    def prepare_launches(self):
        self.launches = []
        for kernel in self.kernels:
            b = self.builds[kernel.key()]
            if b.binding.get('cooperative'):
                raise ValueError('cooperative stages require a resident cooperative launch plan')
            abi = b.binding['argument_abi']
            if len(abi) != len(kernel.arguments):
                raise AssertionError('kernel argument arity differs from the binding')
            variables = []
            for index, (kind, argument) in enumerate(zip(abi, kernel.arguments)):
                if argument[0] == 'buffer':
                    if kind != 'pointer':
                        raise AssertionError('buffer argument bound to a scalar')
                    storage, offset = argument[1], argument[2]
                    _, width = DTYPES[self.record['storages'][storage]['dtype']]
                    variables.append(ctypes.c_uint64(self.storage[storage].data_ptr() + width * offset))
                    lower.check_alignment(kernel, index, variables[-1].value, width)
                else:
                    bits = 64 if kind == 'index64' else max(8, int(kind[1:]))
                    variables.append({8: ctypes.c_uint8, 16: ctypes.c_uint16, 32: ctypes.c_uint32,
                                      64: ctypes.c_uint64}[bits](argument[1]))
            parameters = (ctypes.c_void_p * len(variables))(*[ctypes.c_void_p(ctypes.addressof(v)) for v in variables])
            self.launches.append((b.function, b.binding, variables, parameters))

    def launch(self, index):
        function, binding, _, parameters = self.launches[index]
        stream = ctypes.c_void_p(self.torch.cuda.current_stream().cuda_stream)
        self.check_cuda(self.cuda.cuLaunchKernel(function, *binding['grid_dim'], *binding['block_dim'],
                                                 binding['dynamic_smem_bytes'], stream, parameters, None), 'launch')

    def outputs(self):
        return [self.view(name) for name in refs(self.record['outputs'])]

    def __call__(self):
        for index in range(len(self.launches)):
            self.launch(index)
        return self.outputs()

    def guards_intact(self):
        for name, raw in self.raw.items():
            n = raw.numel() - 2 * GUARD
            if not (bool(self.torch.all(raw[:GUARD] == POISON)) and bool(self.torch.all(raw[GUARD + n:] == POISON))):
                return name
        return None

    def stage_events(self, repetitions=5):
        """Median device time of each stage over `repetitions` direct runs (ms)."""
        torch = self.torch
        samples = [[] for _ in self.launches]
        for _ in range(repetitions):
            events = [torch.cuda.Event(enable_timing=True) for _ in range(len(self.launches) + 1)]
            events[0].record()
            for index in range(len(self.launches)):
                self.launch(index)
                events[index + 1].record()
            torch.cuda.synchronize()
            for index in range(len(self.launches)):
                samples[index].append(events[index].elapsed_time(events[index + 1]))
        return [sorted(s)[len(s) // 2] for s in samples]

    def summary(self):
        return [{'stage': i, 'node': s['node'], 'op': n['op'], 'family': k.family, 'kernel': k.key()[:16],
                 'grid': self.builds[k.key()].binding['grid_dim'], 'block': self.builds[k.key()].binding['block_dim'],
                 'registers': self.builds[k.key()].resources.get('reg_count'), 'notes': k.notes}
                for i, (s, n, k) in enumerate(zip(self.sequence, self.nodes, self.kernels))]


def torch_keyword(torch, key, value, device):
    """A recorded keyword argument as the torch object it names: the graph records torch.memory_format,
    torch.dtype and torch.layout values as strings ('torch.contiguous_format', 'torch.float32'); `device` (often
    'meta' in the captured graph) becomes the device the resident views live on."""
    if key == 'device' and value is not None:
        return device
    if isinstance(value, str):
        name = value[len('torch.'):] if value.startswith('torch.') else value
        candidate = getattr(torch, name, None) if key in ('memory_format', 'dtype', 'layout') or \
            value.startswith('torch.') else None
        if isinstance(candidate, (torch.memory_format, torch.dtype, torch.layout)):
            return candidate
    return value


def eager_stage(torch, node, values, view, device=None):
    """The ATen operation of `node` on the resident views of its tensor arguments (keyword strings converted by
    torch_keyword; `device` defaults to the first tensor argument's, else CUDA)."""
    if node['op'] == lower.COUNTER_OP:
        return [eager_stage(torch, member, values, view, device) for member in node['kwargs']['nodes']]
    if node['op'] == 'kcert.rnn_tanh_step':          # family_rnnstep: tanh(gx_t + h W_h^T), ATen's addmm then tanh
        h, w, g = (view(a['tensor']) for a in node['args'])
        return torch.tanh(torch.addmm(g, h, w))
    def argument(a):
        if isinstance(a, dict) and 'tensor' in a:
            return view(a['tensor'])
        if isinstance(a, list):
            return [argument(x) for x in a]
        if isinstance(a, dict) and 'scalar_float' in a:     # the graph's non-finite floats ('-inf': masked_fill)
            return float(a['scalar_float'])
        if isinstance(a, dict) and 'scalar_int' in a:
            return int(a['scalar_int'])
        return a
    namespace, name, overload = node['op'].split('.')
    op = getattr(getattr(getattr(torch.ops, namespace), name), overload)
    args = [argument(a) for a in node['args']]
    if device is None:
        flat = [x for a in args for x in (a if isinstance(a, list) else [a])]
        device = next((x.device for x in flat if isinstance(x, torch.Tensor)), 'cuda')
    kwargs = {k: torch_keyword(torch, k, argument(v), device) for k, v in node['kwargs'].items()}
    return op(*args, **kwargs)


def localize(torch, runner, model, inputs):
    """Rerun stage by stage from bound inputs; the first stage whose output differs from its ATen op on the same
    resident inputs."""
    runner.bind(model, inputs)
    for index, (stage, node) in enumerate(zip(runner.sequence, runner.nodes)):
        names = refs(node['outputs'])
        expected = eager_stage(torch, node, runner.values, runner.view)
        expected = expected if isinstance(expected, (list, tuple)) else [expected]
        runner.launch(index)
        torch.cuda.synchronize()
        for name, e in zip(names, expected):
            actual = runner.view(name)
            if not torch.allclose(actual, e, atol=ATOL, rtol=RTOL, equal_nan=True):
                difference = (actual.double() - e.double()).abs()
                return {'stage': index, 'node': node['index'], 'op': node['op'], 'value': name,
                        'max_abs_difference': float(difference.max()), 'differing': int((difference > ATOL).sum())}
    return None


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--problem', type=int, required=True)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--seed', type=int, default=1907)
    parser.add_argument('--check', action='store_true')
    parser.add_argument('--time', action='store_true')
    parser.add_argument('--jobs', type=int, default=8)
    parser.add_argument('--repetitions', type=int, default=20)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    import torch
    with gpu_phase('init'):
        torch.cuda.init()
    report = {'problem': args.problem, 'seed': args.seed, 'device': bench_target.DEVICE}
    module, model = load_model(torch, args.problem)
    with gpu_phase('load'):
        model = model.cuda()
    if not json.loads(gzip.decompress((GRAPHS / f'{args.problem:02d}-graph.json.gz').read_bytes()))['training']:
        model.eval()
    try:
        runner = Model(torch, args.problem, jobs=args.jobs)
    except lower.Unsupported as error:
        report['unsupported'] = {'operations': error.operation, 'reasons': json.loads(error.reason)}
        (args.output / 'report.json').write_text(json.dumps(report, indent=1) + '\n')
        print('UNSUPPORTED:', error.operation)
        return 2
    report.update(stages=len(runner.sequence), distinct_kernels=len(runner.builds),
                  build_seconds=round(runner.build_seconds, 1), summary=runner.summary())
    torch.manual_seed(args.seed)
    with gpu_phase('run'):
        inputs = [x.cuda() if hasattr(x, 'cuda') else x for x in module.get_inputs()]
        bound = runner.bind(model, inputs)
        report['bound'] = sorted(bound)
        torch.cuda.synchronize()
        if args.check:
            with torch.no_grad():
                expected = model(*inputs)
            expected = list(expected) if isinstance(expected, (list, tuple)) else [expected]
            actual = runner()
            torch.cuda.synchronize()
            checks = []
            for a, e in zip(actual, expected):
                d = (a.double() - e.double()).abs()
                checks.append({'shape': list(a.shape), 'allclose': bool(torch.allclose(a, e, atol=ATOL, rtol=RTOL)),
                               'max_abs_difference': float(d.max()) if d.numel() else 0.0,
                               'violations': int((d > ATOL + RTOL * e.double().abs()).sum())})
            report['check'] = {'outputs': checks, 'guards_intact': runner.guards_intact() is None,
                               'tolerance': [ATOL, RTOL]}
            if not all(c['allclose'] for c in checks):
                report['check']['first_faulty_stage'] = localize(torch, runner, model, inputs)
            print('CHECK', json.dumps(report['check']))
        if args.time:
            from bench.kernelbench.l2.common.resident import measure_model_round
            report['stage_ms'] = runner.stage_events()
            with torch.no_grad():
                compiled = torch.compile(model, fullgraph=True)
                compiled(*inputs)
                reference = model(*inputs)
            reference = list(reference) if isinstance(reference, (list, tuple)) else [reference]
            outputs = runner.outputs()

            def check_candidate(name, replay):
                if replay is not None:            # replay=None: inspect the resident result as it is
                    for o in outputs:
                        poison(torch, o)
                    replay()
                torch.cuda.synchronize()
                if not all(torch.allclose(o, r, atol=ATOL, rtol=RTOL) for o, r in zip(outputs, reference)):
                    raise AssertionError(f'{name}: graph replay output differs from eager')

            def check_baseline(name, output):
                output = list(output) if isinstance(output, (list, tuple)) else [output]
                report.setdefault('baseline_agreement', {})[name] = all(
                    bool(torch.allclose(o, r, atol=ATOL, rtol=RTOL)) for o, r in zip(output, reference))

            with torch.no_grad():
                timing = measure_model_round(
                    torch, {'kdsl': runner}, {'eager': lambda: model(*inputs), 'compile': lambda: compiled(*inputs)},
                    check_candidate, check_baseline, lambda: None, warmups=3, repetitions=args.repetitions,
                    rounds=2, seed=args.seed)
            medians = {k: v['median'] for k, v in timing['events']['summary'].items()}
            report['timing'] = {'medians_ms': medians, 'raw': timing}
            print('TIME', json.dumps(medians))
    report['lock'] = dict(LOCK_STATS)
    (args.output / 'report.json').write_text(json.dumps(report, indent=1, default=str) + '\n')
    return 0


if __name__ == '__main__':
    sys.exit(main())
