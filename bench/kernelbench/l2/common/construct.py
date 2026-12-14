#!/usr/bin/env python3
"""Construct, replay and build a Level 2 pipeline (#481).

`construct(module, kwargs, directory)` builds the spec of `module.spec(**kwargs)`, opens fresh exact sessions
from the unchanged stage sources, applies each stage's registered schedule, checks the selected kernels,
writes every stage emission and replay record and the pipeline replay record, replays the pipeline and every
stage emission in a fresh process (`python construct.py --replay DIRECTORY`), and builds the receipt-bound
pipeline (under the GPU lock: the receipt loads each binary on the device).
"""
from __future__ import annotations
import argparse
import hashlib
import importlib
import json
from pathlib import Path
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[4]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from bench.kernelbench.l2.common.pipeline import gpu_lock


def sessions(module, kwargs):
    spec = importlib.import_module(module).spec(**kwargs)
    return spec, spec.compilers()


def construct(module, kwargs, directory, *, build=True, fresh_replay=True):
    directory = Path(directory).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    started = time.monotonic()
    spec, cs = sessions(module, kwargs)
    try:
        emissions = []
        for index, (stage, c) in enumerate(zip(spec.stages, cs)):
            emitted, replay = c.artifact(argument_metadata='contract-facts')
            if stage.marker and stage.marker not in emitted:
                raise AssertionError(f'{stage.name}: the expected kernel was not selected')
            (directory / f'stage-{index}-{stage.name}.mlir').write_bytes(emitted)
            (directory / f'stage-{index}-{stage.name}-replay.json').write_text(json.dumps(replay))
            emissions.append(emitted)
        pipe = spec.pipeline(cs)
        (directory / 'pipeline-replay.json').write_text(json.dumps(pipe.artifact()))
        (directory / 'kwargs.json').write_text(json.dumps({'module': module, 'kwargs': kwargs}))
        if fresh_replay:
            subprocess.run([sys.executable, '-I', '-B', __file__, '--replay', str(directory)], check=True)
        record = {'module': module, 'kwargs': kwargs,
                  'pipeline_identity_sha256': hashlib.sha256(pipe.description['identity'].encode()).hexdigest(),
                  'schema_checked': pipe.description.get('schema'),
                  'compiler_executable_sha256': cs[0].problem['compiler_executable_sha256'],
                  'build_identity': cs[0].description['build_identity'],
                  'stages': [{'name': s.name, 'schedule': c.schedule, 'numerical_policy': c.numerical_policy,
                              'source_sha256': c.problem['source_sha256'], 'contract_sha256': c.problem['contract_sha256'],
                              'emission_sha256': hashlib.sha256(e).hexdigest()}
                             for s, c, e in zip(spec.stages, cs, emissions)],
                  'fresh_process_replay': 'pass' if fresh_replay else 'not run'}
        receipt = None
        if build:
            with gpu_lock():
                receipt = pipe.build(directory / 'native')
                checked = pipe.verify_build(receipt)
            for entry, (metadata, _) in zip(record['stages'], checked):
                entry.update({'resources': metadata['resources'], 'grid': metadata['binding']['grid_dim'],
                              'block': metadata['binding']['block_dim']})
        record['construction_seconds'] = time.monotonic() - started
        (directory / 'construction.json').write_text(json.dumps(record, indent=1))
        return spec, cs, pipe, receipt, record
    except BaseException:
        for c in cs:
            c.close()
        raise


def replay(directory):
    directory = Path(directory)
    meta = json.loads((directory / 'kwargs.json').read_text())
    spec, cs = sessions(meta['module'], meta['kwargs'])
    try:
        pipe = spec.pipeline(cs)
        pipe.replay(json.loads((directory / 'pipeline-replay.json').read_text()))
    finally:
        for c in cs:
            c.close()
    cs = spec.compilers(scheduled=False)
    try:
        for index, (stage, c) in enumerate(zip(spec.stages, cs)):
            if c.replay(json.loads((directory / f'stage-{index}-{stage.name}-replay.json').read_text())) != \
                    (directory / f'stage-{index}-{stage.name}.mlir').read_bytes():
                raise AssertionError(f'fresh-process replay of {stage.name} differs')
    finally:
        for c in cs:
            c.close()
    print(json.dumps({'fresh_process_replay': str(directory)}), flush=True)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--replay', required=True)
    replay(p.parse_args().replay)
