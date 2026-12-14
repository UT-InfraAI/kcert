"""A Level 2 GEMM chain as an exact `SourcePipeline` over one shared caller (#480).

A `Chain` names its allocations (inputs, parameters, workspace and output), its caller scalars and its
stages. Each stage is one ordinary source with its own contract and registered schedule; its arguments
are bound to the shared caller by name. The shared caller is compact: every allocation is a byte pattern
with a 16-byte tail, so the checker never materializes the original capacities.
"""
from __future__ import annotations

import copy
from dataclasses import dataclass, field
import json
from pathlib import Path

from bench.kernelbench.l1.gemm.gemm_layouts.workload import LayoutShape

GUARD = 16
GEMM_PASS = 'contraction.ordered_fp32_tiles'
SPLIT_PASS = 'contraction.split_tf32_mma'
TF32_POLICY = 'a100-tf32-mma/v1'
WIDE_PASS = 'contraction.tf32_wgmma'
WIDE_STRINGS = ('wide',)


@dataclass
class Stage:
    name: str
    kind: str                      # 'gemm', 'flat' or 'fold'
    source: bytes
    site: int                      # root instructions before the top-level loop
    buffers: list                  # (allocation name, readable, writable) in argument order
    scalars: list                  # (caller scalar name, lower, upper) in argument order
    plan: list                     # registered requests: (pass, sites, integers, strings)
    reads: list = field(default_factory=list)
    alignment: dict = field(default_factory=dict)

    def contract(self, sizes):
        if getattr(self, 'fixed_contract', None) is not None:   # the pre-split stages (wgmma.py)
            return self.fixed_contract
        if self.kind == 'gemm':
            return self.layout.contract()
        buffers = []
        for position, (name, readable, writable) in enumerate(self.buffers):
            buffers.append({'argument': position, 'alignment': self.alignment.get(name, 4), 'readable': readable,
                            'writable': writable,
                            'initialized': [{'start': ['view_offset', position], 'length': ['constant', sizes[name]]}]
                            if readable else []})
        scalars = [{'argument': len(self.buffers) + i, 'lower': lower, 'upper': upper}
                   for i, (_, lower, upper) in enumerate(self.scalars)]
        writable = [i for i, (_, _, w) in enumerate(self.buffers) if w]
        separations = sorted({tuple(sorted((w, other))) for w in writable for other in range(len(self.buffers))
                              if other != w})
        return {'schema': 'kcert.source-contract/v1', 'scalars': scalars, 'buffers': buffers,
                'separations': [list(p) for p in separations]}


def gemm_stage(m, n, k, tile, x='x', w='weight', c='gemm', name='gemm'):
    """The exact ordered GEMM with ``tile``, or with ``tile = ('split', grid)`` the split-TF32 (3xTF32) source of
    #433 under `contraction.split_tf32_mma [grid]` in an `a100-tf32-mma/v1` session (a budget stage of a mixed
    pipeline whose X and W views are declared caller inputs), or with ``tile = ('wide', grid)`` the single-TF32 source
    under `contraction.tf32_wgmma [grid] ["wide"]` (h100@v0, one tensor-core product, the same session and declaration)."""
    split = tile[0] == 'split'
    wide = tile[0] == 'wide'
    if split:
        from bench.kernelbench.l1.gemm.split_tf32.workload import SplitShape
        layout = SplitShape(m, n, k, 'gemm', b_transposed=True)
        plan = [(SPLIT_PASS, [], [int(tile[1])], [])]
    elif wide:
        # One tensor-core product per K step: the single-TF32 source (rna(a) * rna(b), one FMA) under
        # `contraction.tf32_wgmma [grid] ["wide"]` (TMA producer, two consumer warpgroups, 128 x 256 tiles).
        from bench.kernelbench.l1.gemm.tf32_wgmma.workload import Tf32Shape
        layout = Tf32Shape(m, n, k, 'gemm', b_transposed=True)
        variant = tile[2] if len(tile) > 2 else WIDE_STRINGS[0]
        plan = [(WIDE_PASS, [], [int(tile[1])], [variant])]
    else:
        layout = LayoutShape(m, n, k, 'gemm', b_transposed=True)
        plan = [(GEMM_PASS, [], list(tile), [])]
    stage = Stage(name, 'gemm', layout.source(), 0, [(x, True, False), (w, True, False), (c, False, True)],
                  [(name + '_rows', 0, m), (name + '_columns', n, n), (name + '_k', 0, k)], plan)
    stage.layout = layout
    stage.spec = ('gemm', x, w, c)
    if split or wide:
        stage.policy = TF32_POLICY
        stage.declaration = {'producers': ['caller', 'caller', None, None, None, None]}
    return stage


def fixed_scalar(name):
    """The GEMM column counts are fixed (lower = upper) caller scalars: ``gemm_columns``, ``gemm2_columns``."""
    return name.startswith('gemm') and name.endswith('_columns')


def flat_plan(site, grid, block, vectorize=True):
    plan = [('loop.parallelize', [site], [grid, block], [])]
    if vectorize:
        plan.append(('loop.vectorize', [site + 7], [4], []))
    return plan


def fold_plan(site, grid, block):
    return [('loop.map_output_folds', [site], [grid, block], [])]


class Chain:
    """Allocations, caller scalars and stages of one problem.

    ``allocations``: (name, words, role) with role 'input', 'parameter', 'workspace' or 'output'.
    ``scalars``: (name, full value) in caller order.
    """

    def __init__(self, allocations, scalars, stages, output):
        self.allocations = list(allocations)
        self.names = [a[0] for a in self.allocations]
        self.sizes = {name: words * 4 for name, words, _ in self.allocations}
        self.roles = {name: role for name, _, role in self.allocations}
        self.scalars = list(scalars)
        self.scalar_names = [s[0] for s in self.scalars]
        self.stages = list(stages)
        self.output = output
        for stage in self.stages:
            for name, _, _ in stage.buffers:
                if name not in self.sizes:
                    raise ValueError(f'stage {stage.name} binds unknown allocation {name}')
        # A wide GEMM reads X and W directly: the last earlier stage that writes a view it reads (L2 #45's second GEMM reads
        # the hidden activations) is its producer; a view no earlier stage writes is a caller input.
        for index, stage in enumerate(self.stages):
            if getattr(stage, 'declaration', None) is not None and stage.plan and list(stage.plan[0][3]) == list(WIDE_STRINGS):
                producers = list(stage.declaration['producers'])
                for position in (0, 1):
                    name = stage.buffers[position][0]
                    writers = [j for j in range(index) if any(n == name and w for n, _, w in self.stages[j].buffers)]
                    producers[position] = {'stage': writers[-1]} if writers else 'caller'
                stage.declaration = {'producers': producers}

    def bindings(self, stage):
        """Buffers and scalars by name; a scalar entry whose name is an int is that immutable literal (the word
        count of a wide pre-split stage, the column count of the pre-split GEMM: wgmma.py)."""
        return ([{'argument': self.names.index(name)} for name, _, _ in stage.buffers]
                + [{'index': name} if isinstance(name, int) else
                   {'argument': len(self.names) + self.scalar_names.index(name)} for name, _, _ in stage.scalars])

    def pattern(self, name):
        role = self.roles[name]
        return {'input': [0], 'parameter': [0], 'workspace': [0x5a], 'output': [0xa5]}[role]

    def caller(self, values=None):
        """The compact shared caller; ``values`` maps scalar names to active values (default 0)."""
        values = values or {}
        allocations = []
        for identity, name in enumerate(self.names):
            size = self.sizes[name]
            allocations.append({'identity': identity, 'base': (identity + 1) << 36, 'virtual_base': (identity + 1) << 36,
                                'size': size + GUARD, 'live': True, 'readable': True,
                                'writable': self.roles[name] in ('workspace', 'output'),
                                'buffer': {'kind': 'segments', 'segments': [
                                    {'size': size, 'buffer': {'kind': 'pattern', 'bytes': self.pattern(name)}},
                                    {'size': GUARD, 'buffer': {'kind': 'pattern', 'bytes': [0xd0 + identity % 32]}}]}})
        arguments = [{'allocation': i} for i in range(len(self.names))]
        arguments += [{'integer': values.get(name, full if fixed_scalar(name) else 0)}
                      for name, full in self.scalars]
        return {'arguments': arguments, 'allocations': allocations}

    def full_values(self):
        return {name: full for name, full in self.scalars}

    def stage_witness(self, stage, caller):
        return {'arguments': [copy.deepcopy(caller['arguments'][b['argument']]) if 'argument' in b
                              else {'integer': b['index']} for b in self.bindings(stage)],
                'allocations': copy.deepcopy(caller['allocations'])}

    def contracts(self):
        return [stage.contract(self.sizes) for stage in self.stages]

    def save(self, directory):
        directory = Path(directory)
        caller = self.caller()
        for stage, contract in zip(self.stages, self.contracts()):
            target = directory / stage.name
            target.mkdir(parents=True, exist_ok=True)
            (target / 'source.mlir').write_bytes(stage.source)
            (target / 'contract.json').write_text(json.dumps(contract, indent=2) + '\n')
            (target / 'witness.json').write_text(json.dumps(self.stage_witness(stage, caller), separators=(',', ':')) + '\n')
            (target / 'plan.json').write_text(json.dumps(stage.plan) + '\n')
        (directory / 'pipeline.witness.json').write_text(json.dumps(caller, separators=(',', ':')) + '\n')
