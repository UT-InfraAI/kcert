#!/usr/bin/env python3
"""Cross-check the split mode of test/native/tf32_wgmma_oracle.c (#596) against the Python reference chain
(runtime.numerics.mma_tf32_contract: tf32-rna/v1 and the binary32 FMA) on random words, specials included, for NN and
TN layouts: every source word, every norm (FP64 sum of the exact split products) and every tile guard. CPU only.

usage: python3 test/native/check_wgmma_split_oracle.py ORACLE
"""
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

import numpy as np

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from runtime.numerics import mma_tf32_contract as contract  # noqa: E402


def f(word):
    return struct.unpack('<f', struct.pack('<I', word & 0xFFFFFFFF))[0]


def w(value):
    return struct.unpack('<I', struct.pack('<f', value))[0]


def sub(x, y):
    return w(np.float32(f(x)) - np.float32(f(y)))


def split(word):
    hi = contract.tf32_rna_word(word)
    return hi, contract.tf32_rna_word(sub(word, hi))


def operand_ok(raw):
    rounded = contract.tf32_rna_word(raw)
    return (raw & 0x7FFFFFFF) < 0x5B800000 and not ((rounded >> 23) & 0xFF == 0 and rounded & 0x7FFFFF)


def main():
    oracle = sys.argv[1]
    rng = np.random.default_rng(596)
    specials = [0x7F800000, 0xFF800000, 0x7FC00000, 0x00000001, 0x807FFFFF, 0x7F7FFFFF, 0x5B800000, 0x00800000, 0x80000000]
    checked = 0
    for tn in (0, 1):
        rows, n, kact = 70, 9, 13
        a = rng.uniform(-1, 1, (rows, kact)).astype(np.float32).view(np.uint32)
        b = rng.uniform(-1, 1, (n, kact) if tn else (kact, n)).astype(np.float32).view(np.uint32)
        a.reshape(-1)[rng.integers(0, a.size, 6)] = rng.choice(specials, 6)
        b.reshape(-1)[rng.integers(0, b.size, 3)] = rng.choice(specials, 3)
        a[3, 4] = w(np.float32(2.0 ** -120))       # a word whose difference is subnormal
        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            (tmp / 'a').write_bytes(a.tobytes()); (tmp / 'b').write_bytes(b.tobytes())
            subprocess.run([oracle, str(tmp / 'a'), str(tmp / 'b'), str(rows), str(n), str(kact), str(kact),
                            str(kact if tn else n), str(tn), '8', str(tmp / 'o'), 'split'], check=True)
            source = np.fromfile(tmp / 'o.source', dtype=np.uint32).reshape(rows, n)
            norm = np.fromfile(tmp / 'o.norm', dtype=np.float64).reshape(rows, n)
            guard = np.fromfile(tmp / 'o.guard', dtype=np.uint8)
        for r in range(rows):
            for c in range(n):
                acc, total = 0, 0.0
                for k in range(kact):
                    ah, al = split(int(a[r, k]))
                    bh, bl = split(int(b[c, k] if tn else b[k, c]))
                    acc = contract.fp32_fma(ah, bh, contract.fp32_fma(ah, bl, contract.fp32_fma(al, bh, acc)))
                    total += abs(f(al) * f(bh)) + abs(f(ah) * f(bl)) + abs(f(ah) * f(bh))
                expected = 0x7FFFFFFF if contract.is_nan(acc) else acc
                if int(source[r, c]) != expected:
                    raise SystemExit(f'source ({r}, {c}) tn={tn}: {source[r, c]:#x} vs {expected:#x}')
                if not (np.isnan(total) and np.isnan(norm[r, c])) and not (np.isinf(total) and np.isinf(norm[r, c])) \
                        and abs(norm[r, c] - total) > 1e-12 * max(1.0, abs(total)):
                    raise SystemExit(f'norm ({r}, {c}) tn={tn}: {norm[r, c]!r} vs {total!r}')
                checked += 1
        col_tiles = -(-n // 8)
        for t in range(guard.size):
            r0, c0 = 64 * (t // col_tiles), 8 * (t % col_tiles)
            ok = all(operand_ok(int(a[r, k])) and operand_ok(sub(int(a[r, k]), contract.tf32_rna_word(int(a[r, k]))))
                     for r in range(r0, min(r0 + 64, rows)) for k in range(kact))
            ok = ok and all(operand_ok(int(x)) and operand_ok(sub(int(x), contract.tf32_rna_word(int(x))))
                            for c in range(c0, min(c0 + 8, n)) for k in range(kact)
                            for x in [b[c, k] if tn else b[k, c]])
            if bool(guard[t]) != ok:
                raise SystemExit(f'guard tile {t} tn={tn}: {guard[t]} vs {ok}')
    print('PASSED: split oracle agrees with the Python reference on', checked, 'outputs')


if __name__ == '__main__':
    main()
