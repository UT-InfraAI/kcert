"""Ratio of recorded FP8 worst words to the premise bound (option C, #1648), exact rationals. usage: c_ratio.py RECORD.json..  (run.py records; gh200-worst.json cases too)
budget_C = min(A(max(norm, 2^E)), B(norm)); A: 34 steps of 2^-13, B: 2^-10 (E4M3) / 2^-11 (E5M2); flush 2^-126 per step."""
import json, sys
from fractions import Fraction as Q
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parent))
sys.argv, paths = sys.argv[:1], sys.argv[1:]
from model import decode
def bud(x, den):
    e = Q(0)
    for _ in range(34): e += (x + e) / den + Q(2) ** -126
    return e
CAP = dict(e4m3=2**10, e5m2=2**11)
for path in paths:
    rec = json.load(open(path))
    for name, test in rec.get('tests', {}).items():
        fmt = name.split('_')[0]
        if fmt not in CAP or 'x' in name: continue
        for fam, r in test['families'].items():
            c = r.get('worst')
            if not c: continue
            s = decode('f32', int(c['seed'], 16)); t = [s] + [(decode(fmt, int(a, 16))[0] * decode(fmt, int(b, 16))[0], decode(fmt, int(a, 16))[1] + decode(fmt, int(b, 16))[1]) for a, b in zip(c['a'], c['b'])]
            nz = [x for x in t if x[0]]
            ideal = sum(v for v, _ in t); norm = sum(abs(v) for v, _ in t); top = Q(2) ** max(k for _, k in nz) if nz else Q(0)
            err = abs(decode('f32', int(c['result'], 16))[0] - ideal)
            A, B, old = bud(max(norm, top), 2**13), bud(norm, CAP[fmt]), bud(norm, 2**13)
            print(path.split('/')[-1], name, fam, 'old %.3f' % (err / old), 'C %.3f' % (err / min(A, B)), 'A %.3f B %.3f' % (err / A, err / B))
    for f, c in rec.get('cases', {}).items():
        t = [(decode(f, a)[0] * decode(f, b)[0], decode(f, a)[1] + decode(f, b)[1]) for a, b in zip(c['a'], c['b'])]
        nz = [x for x in t if x[0]]; ideal = sum(v for v, _ in t); norm = sum(abs(v) for v, _ in t); top = Q(2) ** max(k for _, k in nz)
        for m in c['measured']:
            err = abs(Q(m) - ideal); A, B, old = bud(max(norm, top), 2**13), bud(norm, CAP[f]), bud(norm, 2**13)
            print(path.split('/')[-1], f, 'searched', 'old %.3f' % (err / old), 'C %.3f' % (err / min(A, B)), 'A %.3f B %.3f' % (err / A, err / B))
