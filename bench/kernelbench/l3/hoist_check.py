#!/usr/bin/env python3
"""Bitwise check of the input-projection hoist (lower.hoist_input_projections, helper of lower.rewrite_record).

Runs the strict baseline configuration of a model twice on the same inputs and weights, with the hoist off
(KCERT_L3_HOIST=0) and on (the default), and requires
- every stage present in both configurations (by graph node) to publish the same words, bit for bit;
- every hoisted member's output, read through its remapped view of the batched storage after the run, to be
  bitwise the words that member's own addmm stage published without the hoist;
- the model outputs to be bitwise equal;
- the hoisted plan to be 'ordered' (the baseline's first plan of an addmm).
Exits 1 on any difference. With --expect-none, requires that the hoist finds no group (non-RNN models).

usage: hoist_check.py --problem N [--expect-none] [--output FILE]
Select the GPU first (CUDA_VISIBLE_DEVICES, KCERT_BENCH_DEVICE, KCERT_BENCH_LOCK).
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
sys.path.insert(0, str(Path(__file__).resolve().parent))

import engine  # noqa: E402
import plans  # noqa: E402
import runner as R  # noqa: E402


def words(torch, x):
    x = x.detach().cpu().contiguous()
    return x.view(torch.int32) if x.dtype == torch.float32 else x


def run(torch, problem, hoist):
    os.environ['KCERT_L3_HOIST'] = '1' if hoist else '0'
    start = time.time()
    ex = engine.Executor(torch, problem)
    ex.fill_references()
    config = ex.baseline()
    outs = [words(torch, o) for o in ex.config_launcher(config)()]
    torch.cuda.synchronize()
    stages = {ex.nodes[i]['index']: words(torch, r) for i, r in enumerate(ex.references)}
    hoisted = [(n, g['plan']) for g, n in zip(config, ex.nodes) if 'hoisted' in n]
    members = {}                # member node -> its output words read through the remapped view (after the run)
    graph_nodes = {n['index']: n for n in ex.graph['nodes']}
    for n, _ in hoisted:
        for m in n['hoisted']:
            members[m] = words(torch, ex.view(graph_nodes[m]['outputs']['tensor']))
    result = {'stages': len(ex.sequence), 'hoisted': ex.hoisted, 'outs': outs, 'refs': stages, 'members': members,
              'plans': sorted({(p['kind'], plans.numerics(p)) for _, p in hoisted}), 'seconds': round(time.time() - start, 1)}
    del ex
    torch.cuda.empty_cache()
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--problem', type=int, required=True)
    parser.add_argument('--expect-none', action='store_true', help='require that no group is hoisted')
    parser.add_argument('--output', type=Path, default=None)
    args = parser.parse_args()
    import torch
    torch.cuda.init()
    off, on = run(torch, args.problem, False), run(torch, args.problem, True)
    common = [k for k in on['refs'] if k in off['refs']]
    differ = [k for k in common if not torch.equal(off['refs'][k], on['refs'][k])]
    member_differ = [m for m, w in on['members'].items() if not torch.equal(off['refs'][m].reshape(-1), w.reshape(-1))]
    outputs = len(off['outs']) == len(on['outs']) and all(torch.equal(x, y) for x, y in zip(off['outs'], on['outs']))
    ordered = all(numerics == 'ordered' for _, numerics in on['plans'])
    ok = not differ and not member_differ and outputs and ordered and (on['hoisted'] == 0 or not args.expect_none)
    report = {'problem': args.problem, 'stages': [off['stages'], on['stages']], 'hoisted_groups': on['hoisted'],
              'hoisted_plans': on['plans'], 'common_stages': len(common), 'differing_stages': len(differ),
              'first_differing': differ[:5], 'members_checked': len(on['members']),
              'differing_members': member_differ[:5], 'outputs_bitwise': outputs, 'passed': ok,
              'seconds': [off['seconds'], on['seconds']]}
    print(json.dumps(report))
    if args.output:
        args.output.write_text(json.dumps(report, indent=1) + '\n')
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
