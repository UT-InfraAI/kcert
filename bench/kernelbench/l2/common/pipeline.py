"""Shared Level 2 pipeline description: allocations, stages, contracts, callers and sessions (#481).

A Level 2 operator is one checked `kcert.Session` of ordinary exact stages. Each
stage is an unchanged source with its own contract, bound to named allocations of one shared caller, and a
schedule of registered pass requests. This module only describes and assembles; it adds no compiler rule.

- `Allocation(name, elements)`: one FP32 allocation of the shared caller. Caller inputs come first by
  convention; every allocation is initialized at setup (the pipeline checker requires every region a stage
  reads to be initialized, including workspace that an earlier stage writes).
- `Stage(name, source, contract, bindings, steps)`: `bindings` lists allocation names and scalar entries in
  the stage's argument order. A scalar entry is `('scalar', name)` (a shared-caller scalar) or
  `('index', value)` (an immutable literal).
"""
from __future__ import annotations

from contextlib import contextmanager
import copy
import os
from dataclasses import dataclass, field
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[4]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
from bench.common import target as bench_target

GUARD = 4096
POISON = 0xA5
DEVICE = bench_target.DEVICE            # the physical bench GPU (lock, contention, conditions)
TARGET = bench_target.TARGET_DEVICE     # what compiler sessions bind; per architecture by default
EXECUTABLE = Path(os.environ.get('KCERT_SOURCE_CORE', ROOT / 'outputs/public-native/source_core'))
LOCK = bench_target.LOCK


@contextmanager
def gpu_lock():
    """bench_target.gpu_lock on LOCK: a busy lock is reported and bounded, never waited for silently."""
    with bench_target.gpu_lock(LOCK):
        yield


@dataclass
class Allocation:
    name: str
    elements: int


@dataclass
class Stage:
    name: str
    source: bytes
    contract: dict
    bindings: list
    steps: list = field(default_factory=list)   # [(pass, site, integers, strings)]
    marker: bytes | None = None                 # emitted-kernel marker the schedule must select
    policy: str = 'exact'                       # the stage's numerical policy (#496: 'a100-tf32-mma/v1' budget stages)
    producers: list | None = None               # a budget stage's producer declaration per binding (None, 'caller', {'stage': k})
    skip_if_zero: str | None = None              # bound scalar at which this stage has no observable effects


def buffer_contract(views, scalar_upper, *, scalar_position=None, alignments=None):
    """A v1 contract for a stage whose arguments are `views` [(elements, written)] then one index scalar.

    Read views are readonly and fully initialized; written views are writable and separated from every other
    view of the stage."""
    alignments = alignments or {}
    buffers = []
    for position, (elements, written) in enumerate(views):
        buffers.append({'argument': position, 'alignment': alignments.get(position, 4), 'readable': not written,
                        'writable': written,
                        'initialized': [] if written else [{'start': ['view_offset', position],
                                                            'length': ['constant', elements * 4]}]})
    separations = [[i, j] for i in range(len(views)) for j in range(i + 1, len(views)) if views[i][1] or views[j][1]]
    position = len(views) if scalar_position is None else scalar_position
    return {'schema': 'kcert.source-contract/v1', 'scalars': [{'argument': position, 'lower': 0, 'upper': scalar_upper}],
            'buffers': buffers, 'separations': separations}


class PipelineSpec:
    """Allocations, shared scalars and stages of one operator."""

    def __init__(self, allocations, scalars, stages):
        self.allocations = list(allocations)
        self.scalars = list(scalars)            # [(name, default value)]
        self.stages = list(stages)
        self.index = {a.name: i for i, a in enumerate(self.allocations)}
        if len(self.index) != len(self.allocations):
            raise ValueError('duplicate allocation name')
        self.scalar_index = {name: len(self.allocations) + i for i, (name, _) in enumerate(self.scalars)}
        for stage in self.stages:
            skip_if_zero = getattr(stage, 'skip_if_zero', None)
            if skip_if_zero is not None and ('scalar', skip_if_zero) not in stage.bindings:
                raise ValueError(f'{stage.name}: skip_if_zero must name a bound scalar')
            for binding in stage.bindings:
                if isinstance(binding, tuple):
                    if binding[0] == 'scalar' and binding[1] not in self.scalar_index:
                        raise ValueError(f'{stage.name}: unknown scalar {binding[1]}')
                elif binding not in self.index:
                    raise ValueError(f'{stage.name}: unknown allocation {binding}')

    def size(self, name):
        return self.allocations[self.index[name]].elements * 4

    def shared_caller(self, values=None, *, guard=GUARD):
        """Compact caller: every allocation (fixed initialized patterns, then a guard), then the scalars."""
        values = dict(self.scalars, **(values or {}))
        allocations = []
        for identity, a in enumerate(self.allocations):
            size = a.elements * 4
            allocations.append({'identity': identity, 'base': (identity + 1) << 36, 'virtual_base': (identity + 1) << 36,
                                'size': size + guard, 'live': True, 'readable': True, 'writable': True,
                                'buffer': {'kind': 'segments', 'segments': [
                                    {'size': size, 'buffer': {'kind': 'pattern', 'bytes': [0x30 + identity % 16]}},
                                    {'size': guard, 'buffer': {'kind': 'pattern', 'bytes': [POISON]}}]}})
        return {'arguments': [{'allocation': i} for i in range(len(self.allocations))]
                + [{'integer': values[name]} for name, _ in self.scalars], 'allocations': allocations}

    def data_caller(self, payloads, values=None, *, guard=GUARD):
        """A dense small caller: `payloads` maps allocation names to FP32 sequences written at the start of the
        allocation (the rest keeps its pattern and guard)."""
        import struct
        dense = self.shared_caller(values, guard=guard)
        for entry in dense['allocations']:
            segments = entry.pop('buffer')['segments']
            data = bytearray()
            for segment in segments:
                pattern = bytes(segment['buffer']['bytes'])
                data += (pattern * segment['size'])[:segment['size']]
            name = self.allocations[entry['identity']].name
            if name in payloads:
                words = list(payloads[name])
                data[:4 * len(words)] = struct.pack('<%df' % len(words), *words)
            entry['bytes'] = list(data)
        return dense

    def bindings(self, stage):
        result = []
        for binding in stage.bindings:
            if isinstance(binding, tuple) and binding[0] == 'index':
                result.append({'index': binding[1]})
            elif isinstance(binding, tuple):
                result.append({'argument': self.scalar_index[binding[1]]})
            else:
                result.append({'argument': self.index[binding]})
        return result

    def stage_witness(self, caller, stage):
        arguments = []
        for binding in self.bindings(stage):
            arguments.append({'integer': binding['index']} if 'index' in binding
                             else copy.deepcopy(caller['arguments'][binding['argument']]))
        return {'arguments': arguments, 'allocations': copy.deepcopy(caller['allocations'])}

    def compilers(*args, **kwargs):
        raise RuntimeError('compilers is retired; use kcert.Session')

    def pipeline(*args, **kwargs):
        raise RuntimeError('pipeline is retired; use kcert.Session')
