#!/usr/bin/env python3
"""DESIGN.md result rows from beam.json files, with the tier recomputed by beam.tier_rule from the recorded errors
(no GPU, no rerun).

usage: rows.py [--changes] beam.json ...
  prints one '| # | Track | KDSL graph ms | PyTorch ... | headline | model error / tol (FP64) |' row per track;
  with --changes, instead lists the tracks whose tier differs from the one stored in the file.
A result whose tier comes from the FP64 rule (2026-11-19) is marked "(tight by the FP64 rule: ...)", and one valid
by FP64 dominance (tier fp64, #1470) "(valid by FP64 dominance, #1470: ...)".
"""
from __future__ import annotations

import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import beam  # noqa: E402

BASE = {'strict': [('eager', 'eager_fp32'), ('compile', 'compile_fp32')],
        'tf32': [('eager (defaults)', 'eager'), ('eager TF32', 'eager_tf32'), ('compile', 'compile')]}


def rng(xs, fmt='{:.2f}'):
    lo, hi = min(xs), max(xs)
    a, b = fmt.format(lo), fmt.format(hi)
    return a if a == b else f'{a}–{b}'


def g3(x):
    return f'{x:.3g}'


def worst_class_error(c, track):
    out = max(c['errors'][k] for k in beam.CLASS_REFERENCES[track] if k in c['errors'])
    state = max((c.get('state_errors', {}).get(k, 0.0) for k in beam.STATE_REFERENCES[track]), default=0.0)
    return max(out, state)


def row(problem, track, t):
    cs = t['confirmation']
    kd = [c['events_ms']['graph:kdsl'] for c in cs]
    refs = ', '.join(f"{name} {rng([c['events_ms']['graph:' + k] for c in cs])}" for name, k in BASE[track]
                     if all('graph:' + k in c['events_ms'] for c in cs))     # compile may be unavailable (RNNs)
    heads = [(h['speedup'], h['against']) for c in cs for h in c['headline'].values()]
    lo, hi = min(h[0] for h in heads), max(h[0] for h in heads)
    worst_against = sorted({a for s, a in heads if s == lo})
    label = 'win' if lo > 1.0 else 'parity' if lo >= 0.95 else 'loss'
    groups = t.get('groups') or []
    checks = [g['check'] for g in groups] if groups and all('check' in g for g in groups) else None
    tier, rule = beam.tier_rule(cs, track, checks)
    eot = max(worst_class_error(c, track) for c in cs)
    fp64 = [c['errors'].get('fp64') for c in cs if c['errors'].get('fp64') is not None]
    if tier is None:
        head = (f"not a valid result: {g3(eot)}× the 1e-4 tolerance from the same-class reference "
                f"({g3(eot / 100)}× at 1e-2)")
    else:
        head = f"{lo:.2f}–{hi:.2f}× ({'/'.join(worst_against)}): {label}"
        if tier == 'fp64':
            torch64 = [c['errors'][beam.FP64_REFERENCES[track]] for c in cs]
            who = 'torch FP32' if track == 'strict' else 'torch TF32'
            head += (f" (valid by FP64 dominance, #1470: {rng(fp64, '{:.3g}')} from FP64, {who} "
                     f"{rng(torch64, '{:.3g}')}; {g3(eot)}× at 1e-4 from the class reference)")
        elif rule == 'fp64':
            torch64 = [c['errors']['eager_tf32_vs_fp64'] for c in cs]
            head += (f" (tight by the FP64 rule: {rng(fp64, '{:.3g}')} from FP64, torch TF32 {rng(torch64, '{:.3g}')};"
                     f" {g3(eot)}× at 1e-4 from eager TF32)")
        elif tier == 'loose':
            head += f" (1e-2 tier: {g3(eot)}× at 1e-4)"
    return (f"| {problem} | {track} | {rng(kd)} | {refs} | {head} | "
            f"{rng(fp64, '{:.3g}') if fp64 else '-'} |"), tier, rule


def main(argv):
    changes = '--changes' in argv
    for path in [a for a in argv if a != '--changes']:
        d = json.loads(Path(path).read_text())
        for track, t in d['tracks'].items():
            if 'confirmation' not in t:
                continue
            text, tier, rule = row(d['problem'], track, t)
            if not changes:
                print(text)
            elif tier != t.get('model_tier'):
                print(f"#{d['problem']} {track}: {t.get('model_tier')} -> {tier} (rule {rule}) {path}")


if __name__ == '__main__':
    main(sys.argv[1:])
