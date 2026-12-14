#!/usr/bin/env python3
"""CPU-only lowering coverage of Level 3 models: runs engine.Executor's lowering loop (lower.stages, lower.lower,
plans.stage_info) without CUDA and lists every refusal by (operation, reason), with a count and one example stage.

usage: coverage.py N [N ...]
"""
from __future__ import annotations

import collections
import gzip
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
sys.path.insert(0, str(Path(__file__).resolve().parent))

import lower  # noqa: E402
import plans  # noqa: E402
import runner as R  # noqa: E402


def view_text(values, argument):
    if isinstance(argument, dict) and 'tensor' in argument:
        v = values[argument['tensor']]
        return f"{argument['tensor']}{v['shape']}/{v['stride']}+{v['storage_offset']}@{v['storage']}"
    if isinstance(argument, list):
        return '[' + ', '.join(view_text(values, a) for a in argument[:3]) + (', ...]' if len(argument) > 3 else ']')
    return repr(argument)


def coverage(problem):
    record = json.load(gzip.open(R.CONSTRUCTIONS / f'models/{problem:02d}-sources.json.gz'))
    graph = json.loads(gzip.decompress((R.GRAPHS / f'{problem:02d}-graph.json.gz').read_bytes()))
    values = graph['values']
    nodes = {n['index']: n for n in graph['nodes']}
    rewrites = lower.rewrite_record(record, nodes, values)
    sequence, stage_parts = lower.stages(record['sequence'], nodes, values)
    refused = collections.OrderedDict()
    ops = collections.Counter()
    for index, (stage, part) in enumerate(zip(sequence, stage_parts)):
        node = nodes[stage['node']]
        ops[node['op']] += 1
        try:
            plans.stage_info(lower.lower(node, values, log={}, part=part))
        except lower.Unsupported as error:
            key = (error.operation, error.reason)
            if key not in refused:
                refused[key] = {'count': 0, 'stage': index, 'node': node['index'],
                                'args': [view_text(values, a) for a in node['args']],
                                'out': view_text(values, node['outputs']) if 'tensor' in node['outputs'] else None}
            refused[key]['count'] += 1
    import family_cell
    protected = {values[v]['storage'] for v in R.refs(record['outputs'])} | \
        {values[v]['storage'] for v in R.refs(record.get('state_after', {}))} | \
        {v['storage'] for v in values.values() if v.get('label')}
    rewrites['cells'] = len(family_cell.find(sequence, nodes, values, protected))
    return {'problem': problem, 'stages': len(sequence), **rewrites, 'ops': dict(ops), 'external_rng': record.get('external_rng'),
            'refused': [{'operation': k[0], 'reason': k[1], **v} for k, v in refused.items()]}


if __name__ == '__main__':
    for n in sys.argv[1:]:
        print(json.dumps(coverage(int(n)), indent=1))
