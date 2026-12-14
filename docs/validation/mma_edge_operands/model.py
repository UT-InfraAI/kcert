"""Compare the device model of run.py with the recorded worst-case words, in exact rationals. usage: model.py RECORD.json..

E: largest nominal exponent of the nonzero terms (products and seed); a subnormal operand counts as exponent 1 and is not
normalized. Each term is cut toward zero to a multiple of 2^(E-G); the sum is cut to P significant bits."""
import json, sys
from fractions import Fraction as Q
F = dict(bf16=(7, 127, 16), tf32=(10, 127, 19), e4m3=(3, 7, 8), e5m2=(2, 15, 8), f32=(23, 127, 32))


def decode(fmt, raw):
    """(value, nominal exponent)"""
    f, bias, width = F[fmt]
    e, m = (raw >> f) & ((1 << (width - 1 - f)) - 1), raw & ((1 << f) - 1)
    n = max(e, 1) - bias
    return (-1) ** (raw >> (width - 1)) * (m + ((e > 0) << f)) * Q(2) ** (n - f), n


def cut(v, u):
    return (abs(v) // u) * u * (1 if v >= 0 else -1)


def predict(left, right, case, g, p):
    terms = [decode('f32', int(case['seed'], 16))]
    for a, b in zip(case['a'], case['b']):
        (x, i), (y, j) = decode(left, int(a, 16)), decode(right, int(b, 16))
        terms.append((x * y, i + j))
    terms = [t for t in terms if t[0]]
    u = Q(2) ** (max(n for _, n in terms) - g)
    s = sum(cut(v, u) for v, _ in terms)
    if abs(s) < Q(2) ** -126:
        return 0
    e = -126
    while Q(2) ** (e + 1) <= abs(s):
        e += 1
    return cut(s, Q(2) ** (e + 1 - p))


for path in sys.argv[1:]:
    total = same = 0
    for name, test in json.load(open(path))['tests'].items():
        pair = name.split('_')[0].split('x')
        g, p = (13, 14) if pair[0] in ('e4m3', 'e5m2') else (25, 24)
        for family, r in test['families'].items():
            ok = predict(pair[0], pair[-1], r['worst'], g, p) == decode('f32', int(r['worst']['result'], 16))[0]
            total, same = total + 1, same + ok
            if not ok:
                print(path, name, family, 'differs')
    print(path, same, 'of', total, 'words predicted')
