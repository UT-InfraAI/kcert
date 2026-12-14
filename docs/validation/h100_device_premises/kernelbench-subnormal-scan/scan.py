"""Scan the TF32 mma operands of the recorded KernelBench A100 packages for words that round to a subnormal TF32
word (tf32-rna/v1: (w + 0x1000) & 0xffffe000), and, for split-TF32, for subnormal lo parts
(lo = rna(a - rna(a)), the only other operand of the 3xTF32 body).

CPU only. Run with CUDA_VISIBLE_DEVICES="" and the PyTorch venv, `python -I -B scan.py JOB ...`.

Jobs (one JSON line per (problem, seed, tensor) appended to --out):
  l1 N...        L1 problems: x = torch.rand on the CUDA device, one Generator per batch, seed + b (reproduced
                 with the CPU Philox mirror in cuda_rand.py); weights = set_seed(42), Model(*get_init_inputs()).
  l2 N...        L2 problems: x as above with batch seed seed*2^20 + b (kernelbench_l2_common.experiment);
                 if that hash is not recorded, the L1 scheme (seed + b) is tried as well.
  split N...     L1 split-TF32 GEMMs: CPU torch.Generator(seed), torch.rand A then B (gemm.py/splitk.py).
  sdpa           L1 #97: torch.manual_seed(seed); Q, K, V = get_inputs() on the CPU; P = softmax(QK^T * 2^-5).
  dwsep          L1 #86: x as l1; depthwise conv (FP32, CPU) output = the pointwise TF32 operand.
"""
import argparse, hashlib, importlib.util, json, os, sys, time
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))
from cuda_rand import cuda_rand  # noqa: E402

LEVEL2 = Path('<outputs>/claude-h100-premises-588/subnormal-scan/level2')
BENCH = ROOT / 'bench/problems'
INDEX = json.loads((HERE / 'recorded_hashes.json').read_text())


def rna_bits(u):
    nan = (u & np.uint32(0x7FFFFFFF)) > np.uint32(0x7F800000)
    r = (u + np.uint32(0x1000)) & np.uint32(0xFFFFE000)
    return np.where(nan, np.uint32(0x7FC00000), r).astype(np.uint32)


def subnormal(u):
    return ((u & np.uint32(0x7F800000)) == 0) & ((u & np.uint32(0x7FFFFF)) != 0)


class Counter:
    FIELDS = ('words', 'zeros', 'nonfinite', 'raw_subnormal', 'rna_subnormal', 'split_lo_subnormal', 'split_lo_zero')

    def __init__(self):
        self.c = dict.fromkeys(self.FIELDS, 0)
        self.min_abs = np.inf  # smallest nonzero |word|
        self.min_rna = np.inf  # smallest nonzero |rna(word)|
        self.min_lo = np.inf   # smallest nonzero |lo part|
        self.max_abs = 0.0
        self.sha = hashlib.sha256()

    def add(self, a):
        a = np.ascontiguousarray(a, dtype=np.float32).reshape(-1)
        self.sha.update(a.tobytes())
        u = a.view(np.uint32)
        c = self.c
        c['words'] += a.size
        absu = u & np.uint32(0x7FFFFFFF)
        c['zeros'] += int(np.count_nonzero(absu == 0))
        fin = absu < np.uint32(0x7F800000)
        c['nonfinite'] += int(a.size - np.count_nonzero(fin))
        c['raw_subnormal'] += int(np.count_nonzero(subnormal(u)))
        r = rna_bits(u)
        c['rna_subnormal'] += int(np.count_nonzero(subnormal(r)))
        hi = r.view(np.float32)
        with np.errstate(invalid='ignore', over='ignore'):
            diff = np.where(fin, a - hi, np.float32(0)).astype(np.float32)
        lo = rna_bits(diff.view(np.uint32))
        c['split_lo_subnormal'] += int(np.count_nonzero(subnormal(lo)))
        c['split_lo_zero'] += int(np.count_nonzero((lo & np.uint32(0x7FFFFFFF)) == 0))
        nz = absu[(absu != 0) & fin]
        if nz.size:
            self.min_abs = min(self.min_abs, float(nz.min().view(np.float32)))
            self.max_abs = max(self.max_abs, float(nz.max().view(np.float32)))
        rn = (r & np.uint32(0x7FFFFFFF))
        rn = rn[(rn != 0) & fin]
        if rn.size:
            self.min_rna = min(self.min_rna, float(rn.min().view(np.float32)))
        ln = lo & np.uint32(0x7FFFFFFF)
        ln = ln[ln != 0]
        if ln.size:
            self.min_lo = min(self.min_lo, float(ln.min().view(np.float32)))

    def record(self, **meta):
        h = self.sha.hexdigest()
        rec = dict(meta, **self.c, min_abs_nonzero=self.min_abs, max_abs=self.max_abs, min_rna_nonzero=self.min_rna,
                   min_lo_nonzero=self.min_lo, sha256=h, recorded_in=[p for p in INDEX.get(h, [])][:4],
                   recorded_count=len(INDEX.get(h, [])))
        return rec


def emit(out, rec):
    rec = {k: (None if isinstance(v, float) and not np.isfinite(v) else v) for k, v in rec.items()}
    with open(out, 'a') as f:
        f.write(json.dumps(rec) + '\n')
    print(json.dumps({k: rec[k] for k in rec if k not in ('recorded_in',)}), flush=True)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def upstream_l1(n):
    hits = sorted(p for p in BENCH.glob(f'kernelbench_*/upstream/{n}_*.py'))
    if not hits:
        raise FileNotFoundError(n)
    return hits[0]


def upstream_l2(n):
    hits = sorted(LEVEL2.glob(f'{n}_*.py'))
    return hits[0]


def input_shapes(torch, module):
    rand, randn = torch.rand, torch.randn
    try:
        torch.rand = lambda *s, **kw: rand(*s, device='meta', **{k: v for k, v in kw.items() if k != 'device'})
        torch.randn = lambda *s, **kw: randn(*s, device='meta', **{k: v for k, v in kw.items() if k != 'device'})
        return [tuple(t.shape) if hasattr(t, 'shape') else t for t in module.get_inputs()]
    finally:
        torch.rand, torch.randn = rand, randn


def model_params(torch, module):
    torch.manual_seed(42)
    init = module.get_init_inputs()
    torch.manual_seed(42)
    with torch.no_grad():
        model = module.Model(*init)
    return model


def scan_params(torch, model, meta, out):
    for name, p in model.named_parameters():
        c = Counter()
        c.add(p.detach().contiguous().numpy())
        emit(out, c.record(**meta, tensor=name, shape=list(p.shape), role='parameter'))
    for name, b in model.named_buffers():
        if b.dtype == torch.float32 and b.numel():
            c = Counter()
            c.add(b.detach().contiguous().numpy())
            emit(out, c.record(**meta, tensor='buffer:' + name, shape=list(b.shape), role='buffer (not an mma operand)'))


def device_x(shape, seed, scheme):
    per = int(np.prod(shape[1:]))
    for b in range(shape[0]):
        s = seed + b if scheme == 'l1' else seed * (1 << 20) + b
        yield cuda_rand(per, s)


def scan_x(shape, seed, scheme, meta, out):
    c = Counter()
    for chunk in device_x(shape, seed, scheme):
        c.add(chunk)
    rec = c.record(**meta, tensor='x', shape=list(shape), seed=seed, scheme=scheme, role='input')
    emit(out, rec)
    return rec


def job_device(args, level):
    import torch
    torch.set_num_threads(args.threads)
    for n in args.problems:
        path = upstream_l1(n) if level == 1 else upstream_l2(n)
        module = load(path, f'kb{level}_{n}')
        shapes = input_shapes(torch, module)
        meta = dict(level=level, problem=n, upstream=path.name, package=args.package)
        if not args.skip_params:
            scan_params(torch, model_params(torch, module), meta, args.out)
        for seed in args.seeds:
            primary = 'l1' if level == 1 else 'l2'
            rec = scan_x(shapes[0], seed, primary, meta, args.out)
            if level == 2 and not rec['recorded_count'] and args.try_alt:
                scan_x(shapes[0], seed, 'l1', meta, args.out)
        if len(shapes) > 1:
            emit(args.out, dict(meta, tensor='other inputs', shapes=[list(s) if isinstance(s, tuple) else s for s in shapes[1:]],
                                note='not scanned: extra get_inputs entries'))


SPLIT = {  # gemm.py / splitk.py PROBLEMS: (upstream package, a shape, b shape, generator)
    1: ((4096, 4096), (4096, 4096), 'rand'),
    2: ((2048, 8192), (8192, 4096), 'rand'),
    3: ((128, 512, 1024), (128, 1024, 2048), 'rand'),
    6: ((256, 524288), (524288, 256), 'rand'),
    7: ((32768, 64), (64, 32768), 'rand'),
    9: ((32768, 32), (32, 32768), 'rand'),
    10: ((16, 1024, 2048), (2048, 768), 'rand'),
    11: ((8, 256, 512, 256), (256, 768), 'rand'),
    13: ((4096, 4096), (4096, 4096), 'symmetric'),
    16: ((8192, 2048), (8192, 4096), 'rand'),
    18: ((8192, 2048), (4096, 8192), 'rand'),
}


def job_split(args):
    import torch
    torch.set_num_threads(args.threads)
    sys.path.insert(0, str(ROOT))
    from bench.problems.kernelbench_split_tf32.workload import SplitShape  # noqa: F401  (layout of the A/B shapes)
    from bench.problems.kernelbench_split_tf32.gemm import PROBLEMS as GEMM_PROBLEMS
    for n in args.problems:
        package = GEMM_PROBLEMS[n][0] if n in GEMM_PROBLEMS else {6: 'kernelbench_large_k_matmul'}[n]
        path = sorted((BENCH / package / 'upstream').glob(f'{n}_*.py'))[0]
        module = load(path, f'kb1_{n}')
        shapes = input_shapes(torch, module)
        a_shape, b_shape, kind = SPLIT[n]
        assert [tuple(s) for s in shapes[:2]] == [a_shape, b_shape] or kind == 'symmetric', (n, shapes, a_shape, b_shape)
        meta = dict(level=1, problem=n, upstream=path.name, package='kernelbench_split_tf32')
        for seed in args.seeds:
            g = torch.Generator(device='cpu').manual_seed(seed)
            if kind == 'rand':
                a = torch.rand(a_shape, generator=g, dtype=torch.float32)
                b = torch.rand(b_shape, generator=g, dtype=torch.float32)
            else:
                m, k = a_shape
                a = torch.rand(m, k, generator=g, dtype=torch.float32); a = (a + a.T) / 2
                b = torch.rand(k, b_shape[1], generator=g, dtype=torch.float32); b = (b + b.T) / 2
            for name, t in (('A', a), ('B', b)):
                c = Counter()
                flat = t.contiguous().view(-1)
                for s in range(0, flat.numel(), 1 << 26):
                    c.add(flat[s:s + (1 << 26)].numpy())
                emit(args.out, c.record(**meta, tensor=name, shape=list(t.shape), seed=seed, scheme='cpu Generator(seed): rand A, rand B', role='input'))
            del a, b


def job_sdpa(args):
    import torch
    torch.set_num_threads(args.threads)
    path = BENCH / 'kernelbench_sdpa/upstream/97_ScaledDotProductAttention.py'
    module = load(path, 'kb1_97')
    meta = dict(level=1, problem=97, upstream=path.name, package='kernelbench_sdpa')
    for seed in args.seeds:
        torch.manual_seed(seed)
        q, k, v = module.get_inputs()
        for name, t in (('Q', q), ('K', k), ('V', v)):
            c = Counter()
            flat = t.contiguous().view(-1)
            for s in range(0, flat.numel(), 1 << 26):
                c.add(flat[s:s + (1 << 26)].numpy())
            emit(args.out, c.record(**meta, tensor=name, shape=list(t.shape), seed=seed, scheme='cpu manual_seed(seed); get_inputs()', role='input'))
        del v
        B, H, S, D = q.shape
        cp, cs = Counter(), Counter()
        min_exp = np.inf
        with torch.no_grad():
            for bh in range(B * H):
                b, h = divmod(bh, H)
                s = (q[b, h] @ k[b, h].T) * (2.0 ** -5)  # FP32 on the CPU (the split-TF32 qk output is ~FP32-accurate)
                e = torch.exp(s - s.max(dim=1, keepdim=True).values)
                min_exp = min(min_exp, float(e.min()))
                p = e / e.sum(dim=1, keepdim=True)
                cs.add(s.numpy())
                cp.add(p.numpy())
        emit(args.out, cs.record(**meta, tensor='S*2^-5 (scaled scores; softmax input, not an mma operand)', shape=[B, H, S, S], seed=seed,
                                  role='intermediate (CPU FP32 recomputation)'))
        emit(args.out, cp.record(**meta, tensor='P = softmax(S*2^-5) (pv A operand)', shape=[B, H, S, S], seed=seed,
                                  role='intermediate (CPU FP32 recomputation)', min_unnormalized_exp=min_exp))
        del q, k


def job_dwsep(args):
    import torch
    torch.set_num_threads(args.threads)
    path = BENCH / 'kernelbench_depthwise_separable_conv2d/upstream/86_conv_depthwise_separable_2D.py'
    module = load(path, 'kb1_86')
    shape = input_shapes(torch, module)[0]
    model = model_params(torch, module)
    meta = dict(level=1, problem=86, upstream=path.name, package='kernelbench_depthwise_separable_conv2d')
    scan_params(torch, model, meta, args.out)
    dw = model.depthwise
    for seed in args.seeds:
        cx, cy = Counter(), Counter()
        with torch.no_grad():
            for b, chunk in enumerate(device_x(shape, seed, 'l1')):
                cx.add(chunk)
                xb = torch.from_numpy(chunk).view(1, *shape[1:])
                cy.add(dw(xb).numpy())
        emit(args.out, cx.record(**meta, tensor='x', shape=list(shape), seed=seed, scheme='l1', role='input (depthwise stage, FP32 CUDA-core: not an mma operand)'))
        emit(args.out, cy.record(**meta, tensor='depthwise output (pointwise TF32 B operand)', shape=[shape[0], dw.out_channels, *shape[2:]], seed=seed,
                                  role='intermediate (CPU FP32 recomputation)'))


def main():
    p = argparse.ArgumentParser()
    p.add_argument('job', choices=['l1', 'l2', 'split', 'sdpa', 'dwsep'])
    p.add_argument('problems', nargs='*', type=int)
    p.add_argument('--seeds', nargs='+', type=int, required=True)
    p.add_argument('--out', required=True)
    p.add_argument('--package', default='')
    p.add_argument('--threads', type=int, default=8)
    p.add_argument('--skip-params', action='store_true')
    p.add_argument('--try-alt', action='store_true')
    a = p.parse_args()
    t = time.time()
    {'l1': lambda: job_device(a, 1), 'l2': lambda: job_device(a, 2), 'split': lambda: job_split(a),
     'sdpa': lambda: job_sdpa(a), 'dwsep': lambda: job_dwsep(a)}[a.job]()
    print('done', a.job, a.problems, round(time.time() - t, 1), 's', flush=True)


if __name__ == '__main__':
    main()
