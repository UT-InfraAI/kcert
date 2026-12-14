"""shfl.sync litmus (issue 1701, full-warp + G2 partial-warp + G1/G6 controls).
Usage:
  litmus.py safe|safe-full|safe-partial|list|list-partial|CASE [--cubin DIR] [--rounds N]
  litmus.py ptx DIR [--arch sm_80|sm_90]
  litmus.py verify-cpu [--arch sm_80|sm_90] [--ptxas PATH] [--cuobjdump PATH]

No torch; PTX is JIT-compiled unless --cubin.
Every case: BLOCKS blocks, random words, shuffle(s).
  'model'    = the PTX ISA formula must hold on every lane;
  'xor'      = words[lane ^ delta] of the same warp must hold on every lane;
  'seq'      = multi-round sequence (P2 OnlineSoftmax ascending / P3 uniform-for) matches exact xor reference every round;
  'mismatch' = hazard control (H1): at least one lane must NOT match words[lane ^ delta];
  'observe'  = undefined form (H2/H3/RISKY): outcome is only recorded (run in isolated process with timeout).
"""
import collections
import ctypes as C
import json
import os
import random
import re
import shutil
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

BLOCKS = 256
NONE = 0xDEADBEEF


def case(mode='bfly', delta=1, clamp=31, mask=0xffffffff, nx=128, ny=1, pre='', skip='',
         expect='xor', reg=False, payload='i32', seq_deltas=None, uniform_if=False,
         uniform_for=0, group='full'):
    return dict(locals())


SPIN = (
    'and.b32 %s, %lane, 7;\n'
    ' mul.lo.u32 %s, %s, 97;\n'
    'L0: ld.volatile.global.u32 %w,[%d];\n'
    ' sub.u32 %s, %s, 1;\n'
    ' setp.gt.s32 %q, %s, 0;\n'
    ' @%q bra L0;\n'
)

# G6 divergent loop: lane l runs (l mod 3) volatile iterations before reaching the shuffle.
DIV_MOD3 = (
    'rem.u32 %s, %lane, 3;\n'
    ' setp.eq.u32 %q, %s, 0;\n'
    ' @%q bra L_DIV_DONE;\n'
    'L_DIV:\n'
    ' ld.volatile.global.u32 %w, [%d];\n'
    ' sub.u32 %s, %s, 1;\n'
    ' setp.gt.u32 %q, %s, 0;\n'
    ' @%q bra L_DIV;\n'
    'L_DIV_DONE:\n'
)

# --- C1: existing 25 full-warp premise cases + 10 defined model cases + 5 2D laneid cases ---
SAFE_FULL = {}
for d in (16, 8, 4, 2, 1):
    for nx in (32, 128, 1024):
        SAFE_FULL[f'premise_d{d}_b{nx}'] = case(delta=d, nx=nx)
    SAFE_FULL[f'premise_d{d}_register_operands'] = case(delta=d, reg=True)
    SAFE_FULL[f'premise_d{d}_after_divergent_loop'] = case(delta=d, pre=SPIN)
SAFE_FULL.update(
    neg_clamp15_d16=case(delta=16, clamp=15, expect='model'),
    neg_clamp7_d8=case(delta=8, clamp=7, expect='model'),
    neg_clamp4127_d16=case(delta=16, clamp=4127, expect='model'),
    clamp4127_d8=case(delta=8, clamp=4127, expect='model'),
    delta0=case(delta=0, expect='model'),
    delta3=case(delta=3, expect='model'),
    delta32=case(delta=32, expect='model'),
    neg_up_d1=case('up', 1, 0, expect='model'),
    neg_down_d1=case('down', 1, 31, expect='model'),
    neg_idx_1=case('idx', 1, 31, expect='model'),
)
for nx, ny in ((8, 8), (16, 4), (32, 2), (64, 2), (48, 2)):
    SAFE_FULL[f'laneid_2d_{nx}x{ny}'] = case('none', 0, nx=nx, ny=ny, expect='observe')

# --- G2 / G1 / G6 safe partial-warp & nested-control-flow cases ---
SAFE_PARTIAL = {}
for k in (1, 2, 3, 4):
    n = 1 << k
    mask = (1 << n) - 1
    deltas = tuple(1 << i for i in range(k))
    # P1: k in 1..4 x every delta in 2^0..2^(k-1) x i32/f32 payloads + register operands
    for d in deltas:
        SAFE_PARTIAL[f'p1_k{k}_d{d}_i32'] = case(delta=d, nx=n, mask=mask, payload='i32', group='partial')
        SAFE_PARTIAL[f'p1_k{k}_d{d}_f32'] = case(delta=d, nx=n, mask=mask, payload='f32', group='partial')
        SAFE_PARTIAL[f'p1_k{k}_d{d}_reg'] = case(delta=d, nx=n, mask=mask, reg=True, payload='i32', group='partial')
    # P2: OnlineSoftmax ascending sequence, all deltas 1..2^(k-1) in one kernel, checked every round
    SAFE_PARTIAL[f'p2_online_softmax_seq_k{k}'] = case(
        mode='seq', delta=1, nx=n, mask=mask, seq_deltas=deltas, expect='seq', payload='f32', group='partial'
    )
    # P3 (partial): divergent loop (l mod 3), block-uniform if, block-uniform for (3 iterations)
    SAFE_PARTIAL[f'p3_divergent_loop_k{k}_d{deltas[-1]}'] = case(
        delta=deltas[-1], nx=n, mask=mask, pre=DIV_MOD3, group='partial'
    )
    SAFE_PARTIAL[f'p3_uniform_if_k{k}'] = case(
        delta=deltas[-1], nx=n, mask=mask, uniform_if=True, group='partial'
    )
    SAFE_PARTIAL[f'p3_uniform_for_k{k}'] = case(
        mode='ufor', delta=deltas[-1], nx=n, mask=mask, uniform_for=3, expect='seq', group='partial'
    )

# P3 (full-warp G6/G1 controls): divergent loop (l mod 3), block-uniform if, block-uniform for (3 iterations)
SAFE_PARTIAL['p3_divergent_loop_full_d16'] = case(delta=16, nx=32, mask=0xffffffff, pre=DIV_MOD3, group='partial')
SAFE_PARTIAL['p3_uniform_if_full'] = case(delta=16, nx=32, mask=0xffffffff, uniform_if=True, group='partial')
SAFE_PARTIAL['p3_uniform_for_full'] = case(
    mode='ufor', delta=16, nx=32, mask=0xffffffff, uniform_for=3, expect='seq', group='partial'
)

# C2: k = 5 written as partial mask 0xffffffff, block 32 (must equal full-call result)
SAFE_PARTIAL['c2_k5_full_mask_as_partial'] = case(delta=16, nx=32, mask=0xffffffff, group='partial')

SAFE = {**SAFE_FULL, **SAFE_PARTIAL}

# --- Undefined / hazard cases (run each in its own process with a timeout, GH200 first) ---
RISKY_FULL = dict(
    mask_without_caller=case(delta=1, mask=0x0000ffff, expect='observe'),
    mask_without_peer=case(delta=16, mask=0x0000ffff, skip='setp.ge.u32 %q, %lane, 16;\n @%q bra DONE;\n', expect='observe'),
    partial_block_16=case(delta=8, nx=16, expect='observe'),
    partial_block_16_d16=case(delta=16, nx=16, expect='observe'),
    partial_block_48=case(delta=16, nx=48, expect='observe'),
    exited_lane=case(delta=1, skip='setp.eq.u32 %q, %lane, 5;\n @%q exit;\n', expect='observe'),
    skipping_lane=case(delta=1, skip='setp.eq.u32 %q, %lane, 5;\n @%q bra DONE;\n', expect='observe'),
    crossed_shuffles=case('crossed', 1, expect='observe'),
)

RISKY_PARTIAL = {}
for k in (1, 2, 3, 4):
    n = 1 << k
    mask = (1 << n) - 1
    # H1: delta = 2^k puts partner outside the block; expect mismatch (proves litmus sensitivity)
    RISKY_PARTIAL[f'h1_k{k}_delta_outside_block'] = case(
        delta=n, nx=n, mask=mask, expect='mismatch', group='partial'
    )
    # H2: mask omits lane 0 while lane 0 executes (undefined, may hang; record only)
    RISKY_PARTIAL[f'h2_k{k}_mask_omits_lane0'] = case(
        delta=1, nx=n, mask=(mask & ~1), expect='observe', group='partial'
    )
    # H3: block of 2^k threads with full mask 0xffffffff naming absent lanes (undefined; record only)
    RISKY_PARTIAL[f'h3_k{k}_mask_names_absent_lanes'] = case(
        delta=1, nx=n, mask=0xffffffff, expect='observe', group='partial'
    )

RISKY = {**RISKY_FULL, **RISKY_PARTIAL}
CASES = {**SAFE, **RISKY}


def output_words_per_thread(c):
    if c['mode'] == 'seq':
        return len(c['seq_deltas']) + 1  # per-round result + %laneid
    if c['mode'] == 'ufor':
        return c['uniform_for'] + 1      # per-iteration result + %laneid
    return 3                             # res, pred, lane


def ptx(c, target='sm_80'):
    b, k, m = (('%b', '%c', '%m') if c['reg'] else (str(c['delta']), str(c['clamp']), f"0x{c['mask']:08x}"))
    stride = output_words_per_thread(c) * 4

    def shfl_stmt(mode, dst, pred, src, delta_op, clamp_op, mask_op):
        return f' shfl.sync.{mode}.b32 {dst}|{pred}, {src}, {delta_op}, {clamp_op}, {mask_op};\n'

    if c['mode'] == 'none':
        body = (
            ' mov.u32 %r, 0;\n mov.u32 %v, 0;\n'
            ' st.global.u32 [%e], %r;\n st.global.u32 [%e+4], %v;\n'
        )
    elif c['mode'] == 'crossed':
        s = shfl_stmt('bfly', '%r', '%p', '%w', b, k, m) + ' selp.u32 %v, 1, 0, %p;\n'
        body = (
            ' and.b32 %s, %lane, 1;\n setp.eq.u32 %q, %s, 0;\n @%q bra EVEN;\n'
            + s + ' xor.b32 %r, %r, 1;\n bra DONE2;\nEVEN:\n' + s + 'DONE2:\n'
            ' st.global.u32 [%e], %r;\n st.global.u32 [%e+4], %v;\n'
        )
    elif c['mode'] == 'seq':
        # P2: ascending OnlineSoftmax sequence; store each round's shuffled word and combine into %w.
        lines = []
        for idx, delta_val in enumerate(c['seq_deltas']):
            lines.append(shfl_stmt('bfly', '%r', '%p', '%w', str(delta_val), str(c['clamp']), f"0x{c['mask']:08x}"))
            lines.append(f' st.global.u32 [%e+{idx * 4}], %r;\n')
            lines.append(' xor.b32 %w, %w, %r;\n')
        body = ''.join(lines)
    elif c['mode'] == 'ufor':
        # P3: one shuffle per iteration of a block-uniform for loop (unrolled/counted with uniform trip count).
        iters = c['uniform_for']
        lines = [
            ' mov.u32 %s, 0;\n',
            ' mov.u64 %a, %e;\n',
            'L_UFOR:\n',
            shfl_stmt('bfly', '%r', '%p', '%w', b, k, m),
            ' st.global.u32 [%a], %r;\n',
            ' add.u32 %w, %r, 1;\n',
            ' add.u64 %a, %a, 4;\n',
            ' add.u32 %s, %s, 1;\n',
            f' setp.lt.u32 %q, %s, {iters};\n',
            ' @%q bra L_UFOR;\n',
        ]
        body = ''.join(lines)
    else:
        s = shfl_stmt(c['mode'], '%r', '%p', '%w', b, k, m) + ' selp.u32 %v, 1, 0, %p;\n'
        if c['uniform_if']:
            # Block-uniform condition (%ctaid.x < BLOCKS, always true in launch) guarding the shuffle.
            body = (
                ' mov.u32 %s, %ctaid.x;\n'
                f' setp.lt.u32 %q, %s, {BLOCKS};\n'
                ' mov.u32 %r, 0;\n mov.u32 %v, 0;\n'
                ' @!%q bra L_IF_END;\n'
                + s +
                'L_IF_END:\n'
                ' st.global.u32 [%e], %r;\n st.global.u32 [%e+4], %v;\n'
            )
        else:
            body = s + ' st.global.u32 [%e], %r;\n st.global.u32 [%e+4], %v;\n'

    lane_off = (output_words_per_thread(c) - 1) * 4
    ptx_ver = '8.0' if target == 'sm_90' else '7.0'
    return f""".version {ptx_ver}
.target {target}
.address_size 64
.visible .entry k(.param .u64 pin, .param .u64 pout, .param .u32 pb, .param .u32 pc, .param .u32 pm) {{
 .reg .b32 %r,%w,%s,%t,%y,%n,%g,%v,%b,%c,%m,%lane; .reg .b64 %i,%o,%a,%d,%e; .reg .pred %p,%q;
 ld.param.u64 %i,[pin]; ld.param.u64 %o,[pout]; ld.param.u32 %b,[pb]; ld.param.u32 %c,[pc]; ld.param.u32 %m,[pm];
 mov.u32 %lane,%laneid; mov.u32 %t,%tid.x; mov.u32 %y,%tid.y; mov.u32 %n,%ntid.x; mad.lo.u32 %t,%y,%n,%t;
 mov.u32 %g,%ctaid.x; mad.lo.u32 %g,%g,{c['nx']*c['ny']},%t;
 mul.wide.u32 %a,%g,4; add.u64 %d,%i,%a; ld.global.u32 %w,[%d]; mul.wide.u32 %a,%g,{stride}; add.u64 %e,%o,%a; st.global.u32 [%e+{lane_off}],%lane;
 {c['pre']}{c['skip']}{body}DONE: ret;
}}"""


def model(c, l):
    b, k = c['delta'], c['clamp']
    seg, lim = (k >> 8) & 31, k & 31
    hi = (l & seg) | (lim & ~seg & 31)
    lo = l & seg
    v = b & 31
    j = {'bfly': l ^ v, 'up': l - v, 'down': l + v, 'idx': lo | (v & ~seg & 31)}[c['mode']]
    p = j >= hi if c['mode'] == 'up' else j <= hi
    return (j if p else l), int(p)


def make_words(c, N, seed):
    rnd = random.Random(seed)
    if c['payload'] == 'f32':
        # Finite normals, subnormals, signed zeros, negative values, lane-unique encodings.
        vals = []
        for idx in range(N):
            tag = idx & 7
            if tag == 0:
                raw = rnd.getrandbits(32) & 0x7F7FFFFF  # positive normal/subnormal/zero
            elif tag == 1:
                raw = (rnd.getrandbits(32) & 0x7F7FFFFF) | 0x80000000  # negative
            elif tag == 2:
                raw = rnd.getrandbits(23)  # positive subnormal
            elif tag == 3:
                raw = struct.unpack('<I', struct.pack('<f', float((idx % 1024) - 512) * 0.25 + rnd.random()))[0]
            else:
                raw = rnd.getrandbits(32)
            vals.append(raw)
        return vals
    return [rnd.getrandbits(32) for _ in range(N)]


class Gpu:
    def __init__(s):
        s.cu = C.CDLL('libcuda.so.1')
        s.ck(s.cu.cuInit(0))
        d, x = C.c_int(), C.c_void_p()
        s.ck(s.cu.cuDeviceGet(C.byref(d), 0))
        n = C.create_string_buffer(99)
        s.cu.cuDeviceGetName(n, 99, d)
        s.name = n.value.decode()
        s.ck(s.cu.cuCtxCreate_v2(C.byref(x), 4, d))

    def ck(s, r):
        if r:
            raise RuntimeError(f'CUDA error {r}')

    def run(s, c, code, seed):
        n = c['nx'] * c['ny']
        N = n * BLOCKS
        ow = output_words_per_thread(c)
        w = (C.c_uint32 * N)(*make_words(c, N, seed))
        o = (C.c_uint32 * (ow * N))(*([NONE] * (ow * N)))
        m, f, pi, po = C.c_void_p(), C.c_void_p(), C.c_uint64(), C.c_uint64()
        cu = s.cu
        s.ck(cu.cuModuleLoadData(C.byref(m), code))
        s.ck(cu.cuModuleGetFunction(C.byref(f), m, b'k'))
        for p, h in ((pi, w), (po, o)):
            s.ck(cu.cuMemAlloc_v2(C.byref(p), C.c_size_t(C.sizeof(h))))
            s.ck(cu.cuMemcpyHtoD_v2(p, h, C.c_size_t(C.sizeof(h))))
        a = [pi, po, C.c_uint32(c['delta']), C.c_uint32(c['clamp']), C.c_uint32(c['mask'])]
        A = (C.c_void_p * 5)(*[C.cast(C.byref(x), C.c_void_p) for x in a])
        s.ck(cu.cuLaunchKernel(f, BLOCKS, 1, 1, c['nx'], c['ny'], 1, 0, None, A, None))
        s.ck(cu.cuCtxSynchronize())
        s.ck(cu.cuMemcpyDtoH_v2(o, po, C.c_size_t(C.sizeof(o))))
        for p in (pi, po):
            cu.cuMemFree_v2(p)
        cu.cuModuleUnload(m)
        return n, N, w, o


def check(g, name, cubin, rounds):
    c = CASES[name]
    code = open(f'{cubin}/{name}.cubin', 'rb').read() if cubin else ptx(c).encode() + b'\0'
    k = collections.Counter()
    ow = output_words_per_thread(c)
    for r in range(rounds):
        n, N, w, o = g.run(c, code, r)
        if c['mode'] in ('seq', 'ufor'):
            steps = c['seq_deltas'] if c['mode'] == 'seq' else (c['delta'],) * c['uniform_for']
            for blk in range(BLOCKS):
                base_blk = blk * n
                cur = [w[base_blk + i] for i in range(n)]
                expected_rounds = []
                for delta_val in steps:
                    nxt_r = [cur[i ^ delta_val] for i in range(n)]
                    expected_rounds.append(nxt_r)
                    if c['mode'] == 'seq':
                        cur = [cur[i] ^ nxt_r[i] for i in range(n)]
                    else:
                        cur = [(nxt_r[i] + 1) & 0xffffffff for i in range(n)]
                for tid in range(n):
                    t = base_blk + tid
                    lane = o[ow * t + ow - 1]
                    k['threads'] += 1
                    k['lane=tid.x%32'] += lane == (tid % c['nx']) % 32
                    k['lane=linear%32'] += lane == tid % 32
                    all_ok = all(o[ow * t + s_i] == expected_rounds[s_i][tid] for s_i in range(len(steps)))
                    k['seq'] += all_ok
        else:
            for t in range(N):
                res, pred, lane = o[3 * t:3 * t + 3]
                tid = t % n
                tx = tid % c['nx']
                l = tid % 32
                base = t - l
                k['threads'] += 1
                k['lane=tid.x%32'] += lane == tx % 32
                k['lane=linear%32'] += lane == l
                if c['mode'] == 'none':
                    continue
                k['returned'] += res != NONE or pred != NONE
                j = l ^ c['delta']
                k['xor'] += j < 32 and tid - l + j < n and res == w[base + j]
                if c['mode'] != 'crossed':
                    mj, mp = model(c, l)
                    k['model'] += tid - l + mj < n and res == w[base + mj] and pred == mp
    T = k['threads']
    e = c['expect']
    if e == 'observe':
        ok = None
    elif e == 'mismatch':
        ok = k['xor'] < T and k['lane=tid.x%32'] == T
    else:
        ok = k[e] == T and k['lane=tid.x%32'] == T
    return dict(case=name, gpu=g.name, via='cubin' if cubin else 'jit', expect=e, ok=ok, **k)


def verify_cpu(arch='sm_80', ptxas_path=None, cuobjdump_path=None):
    """CPU-only verification: compile every PTX case with ptxas and check SHFL.BFLY SASS."""
    ptxas = ptxas_path or shutil.which('ptxas')
    cuobjdump = cuobjdump_path or shutil.which('cuobjdump')
    if not ptxas:
        raise RuntimeError('ptxas not found on PATH; pass --ptxas PATH')
    compiled = 0
    sass_checks = {}
    with tempfile.TemporaryDirectory() as tmp:
        tmp_dir = Path(tmp)
        for name, c in CASES.items():
            ptx_file = tmp_dir / f'{name}.ptx'
            cubin_file = tmp_dir / f'{name}.cubin'
            ptx_file.write_text(ptx(c, target=arch), encoding='utf-8')
            res = subprocess.run([ptxas, f'-arch={arch}', '-O3', str(ptx_file), '-o', str(cubin_file)],
                                 capture_output=True, text=True)
            if res.returncode != 0:
                raise RuntimeError(f'ptxas failed on {name} ({arch}):\n{res.stderr}')
            compiled += 1
            if cuobjdump and name in ('p1_k1_d1_i32', 'p1_k2_d1_i32', 'p1_k3_d1_i32', 'p1_k4_d1_i32',
                                      'p1_k2_d1_f32', 'p2_online_softmax_seq_k4',
                                      'p3_divergent_loop_k1_d1', 'p3_divergent_loop_k2_d2',
                                      'p3_divergent_loop_k3_d4', 'p3_divergent_loop_k4_d8'):
                dump = subprocess.run([cuobjdump, '-sass', str(cubin_file)], capture_output=True, text=True)
                if dump.returncode != 0:
                    raise RuntimeError(f'cuobjdump failed on {name}:\n{dump.stderr}')
                shfl_lines = [line.strip() for line in dump.stdout.splitlines() if 'SHFL.BFLY' in line]
                if not shfl_lines:
                    raise RuntimeError(f'No SHFL.BFLY instruction found in SASS of {name}')
                warpsync_lines = [line.strip() for line in dump.stdout.splitlines() if 'WARPSYNC' in line]
                bsync_lines = [line.strip() for line in dump.stdout.splitlines() if 'BSYNC' in line]
                mask_hex = f"0x{c['mask']:x}"
                sync_ok = (not name.startswith('p3_divergent_loop_')) or any(
                    mask_hex in line.lower() for line in warpsync_lines
                ) or bool(bsync_lines)
                if not sync_ok:
                    raise RuntimeError(f'Expected WARPSYNC {mask_hex} or BSYNC in SASS of {name}')
                sass_checks[name] = dict(shfl_count=len(shfl_lines), expected_mask=mask_hex,
                                         warpsync_matches=any(mask_hex in line.lower() for line in warpsync_lines),
                                         bsync_count=len(bsync_lines), sample=shfl_lines[0])
    return dict(arch=arch, total_cases=len(CASES), safe_full=len(SAFE_FULL),
                safe_partial=len(SAFE_PARTIAL), risky_full=len(RISKY_FULL),
                risky_partial=len(RISKY_PARTIAL), compiled=compiled, sass_checks=sass_checks)


if __name__ == '__main__':
    a = sys.argv[1:]
    opt = lambda f, d: a[a.index(f) + 1] if f in a else d
    if a[0] == 'list':
        print('\n'.join(RISKY))
        sys.exit()
    if a[0] == 'list-partial':
        print('\n'.join(RISKY_PARTIAL))
        sys.exit()
    if a[0] == 'ptx':
        arch = opt('--arch', 'sm_80')
        os.makedirs(a[1], exist_ok=True)
        for n, c in CASES.items():
            open(f'{a[1]}/{n}.ptx', 'w').write(ptx(c, target=arch))
        sys.exit()
    if a[0] == 'verify-cpu':
        summary = verify_cpu(arch=opt('--arch', 'sm_80'), ptxas_path=opt('--ptxas', None),
                             cuobjdump_path=opt('--cuobjdump', None))
        print(json.dumps(summary, indent=2))
        sys.exit(0)
    g = Gpu()
    bad = 0
    if a[0] == 'safe':
        selected = SAFE
    elif a[0] == 'safe-full':
        selected = SAFE_FULL
    elif a[0] == 'safe-partial':
        selected = SAFE_PARTIAL
    else:
        selected = [a[0]]
    default_rounds = 10 if a[0] == 'safe-partial' else 4
    rounds = int(opt('--rounds', default_rounds))
    for n in selected:
        r = check(g, n, opt('--cubin', None), rounds)
        bad += r['ok'] is False
        print(json.dumps(r), flush=True)
    sys.exit(bad > 0)
