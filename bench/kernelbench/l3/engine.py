"""Executor of Level 3 configurations (plans.py) on the A100: builds, group checks, group timing, whole-model runs.

The model's storages are allocated once (record storages plus group workspaces, each with poison guards) and
bound from the pinned Model. A strict baseline run fills every storage with the model's activations; each
stage's output words are kept as its reference. A candidate group then runs alone on those resident
activations:

- check: its output against the reference of its last stage, bit for bit when the plan keeps the ordered FP32
  operations ('ordered'), and within allclose(1e-4, 1e-4) otherwise, with the measured error over the tolerance;
  the output region is then restored, so later groups read the baseline activations;
- time: CUDA-graph replays of the group's launches, interleaved with the other candidates of the round
  (`resident.measure`).

A configuration's cost is the sum of its groups' times (one stream, stages in order).
"""
from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import contextlib
import ctypes
import gzip
import json
import math
import os
import time

import extensions
import family_catslots
import family_cell
import family_conv
import family_persistent
import fusion_f1
import fusion_inline
import gemv_warp
import lower
import plans
import runner as R
from bench.common import target as bench_target  # noqa: F401


_PLAN_KEYS = {}      # id(plan) -> (plan, its JSON): plan dicts are shared by the groups of tied moves


def plan_key(plan):
    entry = _PLAN_KEYS.get(id(plan))
    if entry is None or entry[0] is not plan:
        entry = (plan, json.dumps(plan, sort_keys=True))
        _PLAN_KEYS[id(plan)] = entry          # keeps the plan alive, so its id is not reused
    return entry[1]


def group_key(group):
    """json.dumps([first, count, plan], sort_keys=True), with each plan object's JSON computed once (a model of
    40,000 groups builds every candidate configuration's keys from mostly the same plans)."""
    return f"[{group['first']}, {group['count']}, {plan_key(group['plan'])}]"


def is_cell(group):
    return group.get('plan', {}).get('kind') in family_cell.KINDS      # a join asks before the group has a plan


def is_persistent(group):
    """A persistent RNN layer group (family_persistent, #1423): one cooperative launch for a whole LSTM/GRU layer."""
    return group.get('plan', {}).get('kind') in family_persistent.KINDS


def cell_input_regions(cell):
    """(storage, offset, words): per storage the run writes, the hull of the cell's loads from it (the words its
    first stage finds there, which later members of the run overwrite in the baseline)."""
    hulls = {}
    for load in cell['loads']:
        if load['storage'] in cell['written_storages']:
            lo, hi = hulls.get(load['storage'], (load['offset'], load['offset'] + load['words']))
            hulls[load['storage']] = (min(lo, load['offset']), max(hi, load['offset'] + load['words']))
    return [(s, lo, hi - lo) for s, (lo, hi) in sorted(hulls.items())]


def graph_stage_info(info, graph):
    """Add optional family liveness metadata without changing the stage ABI."""
    module = extensions.for_family(info['family'])
    hook = getattr(module, 'graph_info', None) if module else None
    if hook is None:
        return info
    result = hook(dict(info), graph)
    for key in ('family', 'out', 'out_elements', 'buffers', 'kernel'):
        if result.get(key) != info.get(key):
            raise ValueError(f'graph_info changed stage field {key}')
    return result


# The TF32 track's per-group check (DESIGN.md, "Numerical tracks"). User decision, 2026-11-18: "Yes, relax tf32
# but make a note of it." A 'tf32' group is no longer gated on its own error: it passes when its output is finite
# where the strict reference's is, and the plan is admissible when the MODEL output and state are within
# KernelBench's 1e-2 tolerance of the same-class reference (beam.model_tier; beam.fallbacks steps groups down when
# the composed plan misses it). Each group still records its error over the 1e-4/1e-4 tolerance against the strict
# reference, PyTorch's TF32 error on the same stage and inputs (cuDNN convolutions and cuBLAS matmuls both with
# TF32 on, as eager_tf32), and the limit the superseded gates would have applied with whether it held
# ('old_limit', 'old_gate_passed'): max(1, TF32_MARGIN x torch's error), or TORCH_NOT_TF32_LIMIT where PyTorch's
# TF32 output is bitwise its FP32 output (the 2026-11-16 exception). Strict groups are unchanged.
PINNED_TF32_OPS = {'aten.convolution.default', 'aten.addmm.default', 'aten.mm.default', 'aten.bmm.default'}
TF32_MARGIN = 1.25            # superseded gate (2026-11-18): recorded as old_limit, not applied
TORCH_NOT_TF32_LIMIT = 100.0  # superseded exception (2026-11-16 -> 2026-11-18): recorded as old_limit, not applied
TF32_GROUP_REASON = 'tf32-model-gate-1e-2'
# Convolutions stored into their slots of a channel cat (family_catslots, issue #1366): the search offers the join
# unless KCERT_L3_CAT_SLOTS=0. A saved cat_slots group is decoded (whole_info) either way, so --confirm-only on a
# beam.json that holds one does not depend on the flag.
CAT_SLOTS = os.environ.get('KCERT_L3_CAT_SLOTS', '1') == '1'


def tensor_map_caller(kernel, abi, values):
    """The caller that runtime.launch.tensor_map.tensor_map_parameters reads for a TMA kernel's maps, and its
    addresses: each buffer argument is an allocation of exactly its memref extent at its resident address (`values`,
    one bound value per source argument), each integer argument as bound. CPU only (#1489 tests it)."""
    import premise_check
    maps = abi.count('tensormap')
    if abi[len(abi) - maps:] != ['tensormap'] * maps or len(kernel.arguments) != len(abi) - maps \
            or len(values) != len(kernel.arguments):
        raise AssertionError('tensor maps must close the ABI after the source arguments')
    extents = premise_check.memref_parameters(kernel.source)
    allocations, arguments, addresses = [], [], {}
    for index, argument in enumerate(kernel.arguments):
        if argument[0] == 'buffer':
            identity = len(allocations)
            allocations.append({'identity': identity, 'base': values[index], 'virtual_base': values[index],
                                'size': 4 * extents[index][0], 'live': True, 'readable': True, 'writable': True})
            addresses[identity] = values[index]
            arguments.append({'allocation': identity, 'extent': extents[index][0]})
        else:
            arguments.append({'integer': argument[1]})
    return {'arguments': arguments, 'allocations': allocations}, addresses


class Executor:
    def __init__(self, torch, problem, *, seed=1907, jobs=8):
        from runtime.launch.launch_wrapper import cuda, check_cuda
        self.torch, self.problem, self.jobs = torch, problem, jobs
        self.cuda, self.check_cuda = cuda, check_cuda
        for name, arguments in (('cuModuleLoadData', [ctypes.POINTER(ctypes.c_void_p), ctypes.c_void_p]),
                                ('cuModuleGetFunction', [ctypes.POINTER(ctypes.c_void_p), ctypes.c_void_p, ctypes.c_char_p]),
                                ('cuLaunchKernel', [ctypes.c_void_p] + [ctypes.c_uint] * 7 + [ctypes.c_void_p] * 3)):
            f = getattr(cuda, name)
            f.argtypes, f.restype = arguments, ctypes.c_int
        self.record = json.load(gzip.open(R.CONSTRUCTIONS / f'models/{problem:02d}-sources.json.gz'))
        self.graph = json.loads(gzip.decompress((R.GRAPHS / f'{problem:02d}-graph.json.gz').read_bytes()))
        self.values = self.graph['values']
        nodes = {n['index']: n for n in self.graph['nodes']}
        # the input-projection hoist, the counter batch and dead-stage elimination
        self.rewrites = lower.rewrite_record(self.record, nodes, self.values)
        self.hoisted = self.rewrites['hoisted']
        self.sequence, stage_parts = lower.stages(self.record['sequence'], nodes, self.values)
        self.nodes = [nodes[s['node']] for s in self.sequence]
        unsupported = {}
        self.infos = []
        for node, part in zip(self.nodes, stage_parts):
            try:
                self.infos.append(graph_stage_info(
                    plans.stage_info(lower.lower(node, self.values, log={}, part=part)), self.graph))
            except lower.Unsupported as error:
                unsupported.setdefault(error.operation, error.reason)
        if unsupported:
            raise lower.Unsupported(', '.join(sorted(unsupported)), json.dumps(unsupported))
        if gemv_warp.CLASSIFIER:
            # #1519 (on by default; KCERT_GEMV_CLASSIFIER=0: off): the non-recurrent classifier GEMVs at 8 < M <= 16 that
            # may take the warp form
            for i in gemv_warp.classifier_stages(self.nodes, self.values, self.infos):
                self.infos[i]['gemv_classifier'] = True
        self.outputs_of_model = {self.values[v]['storage'] for v in R.refs(self.record['outputs'])}
        # fused RNN cells (family_cell): runs of elementwise stages one kernel computes, storing only the words a
        # later stage or the model reads; deadness of the others is proven from the record (family_cell.find)
        self.cells = {}
        if os.environ.get('KCERT_L3_CELLS', '1') != '0':
            protected = self.outputs_of_model | \
                {self.values[v]['storage'] for v in R.refs(self.record.get('state_after', {}))} | \
                {v['storage'] for v in self.values.values() if v.get('label')}
            self.cells = family_cell.find(self.sequence, nodes, self.values, protected)
            for first, cell in self.cells.items():
                self.infos[first]['cell'] = cell
        # persistent RNN layers (family_persistent, #1423): {first stage: layer facts}; KCERT_L3_PERSISTENT=0: none
        self.persistent, self.persistent_refused = {}, {}
        if family_persistent.ENABLED:
            try:
                self.persistent = family_persistent.find(self)
            except lower.Unsupported as error:
                self.persistent_refused = {'all': str(error)}
        self._cooperative = {}  # (kernel key, argument words) -> ResidentCooperativeLaunch (its counter stays allocated)
        self._placements = {}   # (kernel key, buffer addresses) -> bound placement launch (wgmma_rne; its maps stay allocated)
        self.builds = {}        # kernel key -> loaded Build, or the error string of a failed build or load
        self.compiled = {}      # kernel key -> Build compiled and verified (CPU only), not yet loaded
        self.module, self.model = R.load_model(torch, problem)
        with R.gpu_phase('executor'):
            self.model = self.model.cuda()
            if not self.graph['training']:
                self.model.eval()
            torch.manual_seed(seed)
            self.inputs = [x.cuda() if hasattr(x, 'cuda') else x for x in self.module.get_inputs()]
            self.raw, self.storage = {}, {}
            for name, extent in self.record['storages'].items():
                dtype, width = R.DTYPES[extent['dtype']]
                self.allocate(name, extent['elements'], dtype, width)
            self.bind()
        self.references = None

    # ------------------------------------------------------------ storages
    def allocate(self, name, elements, dtype='float32', width=4):
        torch = self.torch
        size = elements * width
        raw = torch.full((2 * R.GUARD + size,), R.POISON, dtype=torch.uint8, device='cuda')
        self.raw[name] = raw
        self.storage[name] = raw[R.GUARD:R.GUARD + size].view(getattr(torch, dtype))

    def view(self, name):
        v = self.values[name]
        base = self.storage[v['storage']]
        return base.as_strided(v['shape'], v['stride'], base.storage_offset() + v['storage_offset'])

    def bind(self):
        with R.gpu_phase('bind'):
            self._bind()

    def _bind(self):
        for name, v in self.values.items():
            kind, _, key = (v.get('label') or '').partition(':')
            source = (self.model.get_parameter(key) if kind == 'parameter' else self.model.get_buffer(key) if kind == 'buffer'
                      else self.inputs[int(key)] if kind == 'input'
                      else R.state_attribute(self.model, key) if kind == 'state' else None)
            if source is not None:
                with self.torch.no_grad():
                    self.view(name).copy_(source.detach())
        # random tensors forward draws (#35's h0/c0): the samples eager draws from the generator's current state
        self.rng_state = R.bind_external_rng(self.torch, self.record, self.storage)

    def region(self, out, elements):
        storage, offset = out
        return self.storage[storage][offset:offset + elements]

    def out_elements(self, index):
        return self.infos[index]['out_elements']

    # ------------------------------------------------------------ groups
    def baseline(self):
        """One group per stage with its family's first plan; a stage whose first plan the compiler refuses takes the
        first admissible strict 'ordered' plan one move away (e.g. output folds when no tile divides N)."""
        if getattr(self, '_baseline', None) is None:
            config = [{'first': i, 'count': 1, 'plan': plans.baseline(info)} for i, info in enumerate(self.infos)]
            self.load_all([k for g in config for k in self.group_kernels(g, allocate=False)])
            for g in config:
                if all(not isinstance(self.builds[k.key()], str) for k in self.group_kernels(g, allocate=False)):
                    continue
                for plan in plans.plan_moves(self.infos[g['first']], g['plan'], tf32=False):
                    if plans.numerics(plan) != 'ordered':
                        continue
                    candidate = dict(g, plan=plan)
                    try:
                        kernels = self.group_kernels(candidate, allocate=False)
                    except lower.Unsupported:
                        continue
                    built = self.load_all(kernels)
                    if all(not isinstance(built[k.key()], str) for k in kernels):
                        g['plan'] = plan
                        break
                else:
                    raise RuntimeError(f"stage {g['first']} ({self.nodes[g['first']]['op']}): no admissible ordered plan")
            self._baseline = config
        return [dict(g) for g in self._baseline]

    def group_out(self, group):
        last = group['first'] + group['count'] - 1
        return self.infos[last]['out'], self.out_elements(last)

    def operands(self, index):
        """The (storage, offset) of a binary elementwise stage's two operands, in the node's order."""
        buffers = [a[1:] for a in self.infos[index]['kernel'].arguments if a[0] == 'buffer']
        return tuple(buffers[0]), tuple(buffers[1])

    def node_stages(self, index):
        """The sequence positions of every construction stage of stage `index`'s graph node (consecutive)."""
        node = self.sequence[index]['node']
        return [i for i, s in enumerate(self.sequence) if s['node'] == node]

    def whole_info(self, group):
        """The info of a *joined* group: one covering every construction stage of a single node (a softmax's stats
        and apply parts) whose family lowers the node whole (extensions `whole_info`); None for other groups."""
        if group['count'] < 2 or is_cell(group) or is_persistent(group):     # cells and RNN layers are no joined node
            return None
        key = (group['first'], group['count'])
        cache = self.__dict__.setdefault('_whole', {})
        if key not in cache:
            info = self.infos[group['first']]
            module = extensions.for_family(info['family'])
            hook = getattr(module, 'whole_info', None) if module else None
            span = list(range(group['first'], group['first'] + group['count']))
            cache[key] = hook(info) if hook and self.node_stages(group['first']) == span else None
            if cache[key] is None:
                cache[key] = self.cat_slots_info(group['first'], group['count'])
        return cache[key]

    def cat_slots_info(self, first, count):
        """The info of a cat_slots group (family_catslots) over stages first..first+count-1, or None. The last stage
        is a channel cat of contiguous inputs. The stages before it, in order, form units of one stage and its
        in-place unary elementwise tail (relu_): for each cat input exactly once a *branch*, the convolution writing
        that input, and any number of *other* units (#6's reduce convolutions and max pool, issue #1408) that write
        no cat input. Each branch output is read by nothing but its tail and the cat, nothing after the cat, and is
        not returned or bound by the model (the group never writes it); no unit reads a branch output or the cat
        output's storage; and the slots the branches are stored into tile the cat output exactly once."""
        last = first + count - 1
        cat = self.infos[last]
        if count < 2 or cat['family'] != 'cat' or self.nodes[last]['op'] != 'aten.cat.default' or \
                cat.get('strided') or cat.get('broadcast') or 'inputs' not in cat:
            return None
        widths, inputs = cat['widths'], [tuple(x) for x in cat['inputs']]
        outputs = {s for s, _ in inputs}
        if len(outputs) != len(inputs) or cat['out'][0] in outputs:
            return None
        protected = self.protected_storages()
        branches, others, order, j = {}, [], [], first
        while j < last:
            info = self.infos[j]
            if info['family'] in ('cat', 'cell') or info.get('cell') is not None:
                return None
            k, tail = j + 1, []
            while k < last and self.infos[k]['family'] == 'elementwise' and self.infos[k].get('operands') == 1 and \
                    self.infos[k].get('in_place') and tuple(self.infos[k]['x']) == tuple(info['out']) == \
                    tuple(self.infos[k]['out']):
                tail.append(lower.tail_name(self.infos[k]))
                k += 1
            touched = {name for i in range(j, k) for name in self.sequence[i]['storages']}
            if tuple(info['out']) in inputs:
                p = inputs.index(tuple(info['out']))
                if info['family'] != 'conv' or p in branches:
                    return None
                g = family_conv.Geometry.of(info)
                storage = info['out'][0]
                if g.batch != cat['outer'] or g.oc != widths[p] or g.out_plane != cat['inner'] or \
                        g.inputs % g.batch or storage in protected or self.last_reader(storage) > last:
                    return None
                read = {info[key][0] for key in ('a', 'b', 'bias') if info.get(key)}
                if read & (outputs | {cat['out'][0]}):
                    return None            # reads a branch output, or the storage of the slots it is written into
                branches[p] = {'stage': j, 'count': k - j, 'tail': tail, 'lo': sum(widths[:p]),
                               'in_words': g.inputs // g.batch, 'out_words': g.oc * g.out_plane,
                               'info': {key: v for key, v in info.items() if not isinstance(v, lower.Kernel)}}
                order.append(['branch', p])
            else:
                if touched & (outputs | {cat['out'][0]}):
                    return None            # an other unit reads or writes a branch output or the cat output
                others.append({'stage': j, 'count': k - j, 'tail': tail, 'info': info})
                order.append(['other', len(others) - 1])
            j = k
        if sorted(branches) != list(range(len(inputs))):
            return None
        slots = sorted((branches[p]['lo'], widths[p]) for p in branches)
        if [lo for lo, _ in slots] != [sum(w for _, w in slots[:i]) for i in range(len(slots))] or \
                sum(widths) * cat['inner'] * cat['outer'] != cat['out_elements']:
            return None                        # the slots do not tile the cat output
        return {'family': family_catslots.FAMILY, 'role': 'whole', 'out': tuple(cat['out']),
                'out_elements': cat['out_elements'], 'batch': cat['outer'], 'channels': sum(widths),
                'inner': cat['inner'], 'branches': [branches[p] for p in range(len(inputs))], 'others': others,
                'order': order}

    def cat_slots_joins(self, config, gi):
        """Configurations with the groups that end at config[gi] (a cat stage) replaced by one cat_slots group:
        with each unit's current plan (a group of the configuration over exactly that unit), and with the
        baselines (batch 1 for the branches)."""
        group = config[gi]
        if not CAT_SLOTS or group['count'] != 1 or self.infos[group['first']]['family'] != 'cat':
            return []
        last = group['first']
        cat = self.infos[last]
        if 'inputs' not in cat:
            return []
        # the smallest span: from the earliest stage writing a cat input (a larger span only adds other units)
        writers = [max((j for j in range(last) if tuple(self.infos[j]['out']) == tuple(x)
                        and not self.infos[j].get('in_place')), default=None) for x in cat['inputs']]
        if None in writers:
            return []
        gs = next((g for g in range(gi, -1, -1) if config[g]['first'] <= min(writers)), None)
        if gs is None:
            return []
        first = config[gs]['first']
        info = self.whole_info({'first': first, 'count': last - first + 1})
        if info is None or info['family'] != family_catslots.FAMILY:
            return []

        def current(unit, family):
            g = next((h for h in config[gs:gi] if (h['first'], h['count']) == (unit['stage'], unit['count'])
                      or (h['first'], h['count']) == (unit['stage'], 1)), None)
            ok = g is not None and not is_cell(g) and extensions.for_kind(g['plan']['kind']) is \
                extensions.for_family(family)
            return g['plan'] if ok else None
        base = family_catslots.baseline(info)
        branches = [current(br, 'conv') for br in info['branches']]
        others = [current(o, o['info']['family']) or b for o, b in zip(info['others'], base['others'])]
        candidates = [base]
        if all(p is not None for p in branches):
            candidates.insert(0, dict(base, branches=branches, others=others))
            # every branch whole-batch: stored at the cat's pitch where its plan stores per image, else copied
            modes = ['pitched' if family_catslots.pitched_ok(info, br, p) else 'copy'
                     for br, p in zip(info['branches'], branches)]
            candidates.insert(0, dict(base, branches=branches, others=others, modes=modes))
        joined = {'first': first, 'count': last - first + 1}
        return [config[:gs] + [dict(joined, plan=plan)] + config[gi + 1:] for plan in candidates]

    def group_info(self, group):
        """The stage info a group's plan is for: its anchor's, or the whole node's for a joined group, or a persistent
        RNN layer's (family_persistent)."""
        if is_persistent(group):
            return self.persistent_info(group)
        return self.whole_info(group) or self.infos[group['first']]

    def persistent_info(self, group):
        layer = self.persistent.get(group['first'])
        if layer is None or layer['count'] != group['count']:
            raise lower.Unsupported(family_persistent.FAMILY,
                                    f"no persistent RNN layer of {group['count']} stages at stage {group['first']}")
        return layer['info']

    def join(self, config, gi):
        """The configuration with the groups at gi.. that cover one node's construction stages one by one replaced
        by a single joined group with the family's whole plan (family_softmax: the one-pass softmax_row), or None."""
        group = config[gi]
        span = self.node_stages(group['first'])
        if len(span) < 2 or span[0] != group['first'] or gi + len(span) > len(config):
            return None
        if [(g['first'], g['count']) for g in config[gi:gi + len(span)]] != [(i, 1) for i in span]:
            return None
        joined = {'first': span[0], 'count': len(span)}
        info = self.whole_info(joined)
        if info is None:
            return None
        plan = extensions.for_family(info['family']).whole_plan(info)
        if plan is None:
            return None
        return config[:gi] + [dict(joined, plan=plan)] + config[gi + len(span):]

    def tail_of(self, group):
        """The fused stages after the anchor, in order: a unary op name (lower.tail_name: the body kind, with a
        hardtanh's bounds), or for a binary stage (the residual `add_`) the tuple (op, other operand (storage,
        offset), position of the group's running value among the node's operands). The FP32 operation is the
        stage's, operands in the node's order."""
        if group['plan'].get('kind') == 'inline' or self.whole_info(group) is not None or is_persistent(group):
            return []                          # the later stages are the node's own parts, not fused ops
        tail, value = [], tuple(self.infos[group['first']]['out'])
        for j in range(group['first'] + 1, group['first'] + group['count']):
            info = self.infos[j]
            if info.get('op') == 'masked_fill':     # (op, mask, 0, facts): the running value is the filled operand
                tail.append(('masked_fill', self.operands(j)[1], 0, info['kernel'].masked))
            elif info.get('operands') == 2:
                a, b = self.operands(j)
                position = 0 if a == value else 1
                tail.append((info['op'], b if position == 0 else a, position))
            else:
                tail.append(lower.tail_name(info))
            value = tuple(info['out'])
        return tail

    def require_cell(self, group):
        cell = self.infos[group['first']].get('cell')
        if cell is None or cell['count'] != group['count']:
            raise lower.Unsupported('cell', f"no cell of {group['count']} stages at stage {group['first']}")

    def remap_dead(self, groups):
        """Groups of a configuration saved without dead-stage elimination (lower.eliminate_dead_stages; a beam.json
        from before #1377, or run with KCERT_L3_DEAD=0) moved onto this executor's stages: each group at its new
        position, or None when all its stages are dead (lower.remap_groups)."""
        if not self.rewrites['dead']:
            return list(groups)
        if getattr(self, '_stages_with_dead', None) is None:
            record = json.load(gzip.open(R.CONSTRUCTIONS / f'models/{self.problem:02d}-sources.json.gz'))
            graph = json.loads(gzip.decompress((R.GRAPHS / f'{self.problem:02d}-graph.json.gz').read_bytes()))
            nodes = {n['index']: n for n in graph['nodes']}
            lower.rewrite_record(record, nodes, graph['values'], dead=False)
            self._stages_with_dead = lower.stages(record['sequence'], nodes, graph['values'])[0]
        return lower.remap_groups(groups, self._stages_with_dead, self.sequence)

    def protected_storages(self):
        """Storages the model returns or binds (outputs, returned state, labeled values): never dead."""
        if getattr(self, '_protected', None) is None:
            self._protected = self.outputs_of_model | \
                {self.values[v]['storage'] for v in R.refs(self.record.get('state_after', {}))} | \
                {v['storage'] for v in self.values.values() if v.get('label')}
        return self._protected

    def f1_group(self, group, info, out):
        """fusion_f1.group_kernels for a fused flat group, cached by group key: ((kernels, workspaces) or None,
        record) or None when F1 does not apply (a cell, a joined node, no tail, KCERT_L3_F1=0)."""
        if is_cell(group) or is_persistent(group) or group['count'] < 2 or not fusion_f1.ENABLED or \
                self.whole_info(group) is not None:
            return None
        cache = self.__dict__.setdefault('_f1', {})
        key = group_key(group)
        if key not in cache:
            cache[key] = fusion_f1.group_kernels(self, group, info, group['plan'], out)
        return cache[key]

    def group_kernels(self, group, allocate=True):
        """The group's kernels; allocates its missing workspaces (a GPU phase) unless `allocate` is False."""
        kernels, workspaces = self.group_lowering(group)
        if allocate:
            self.allocate_workspaces(workspaces)
        return kernels

    def allocate_workspaces(self, workspaces):
        missing = {name: elements for name, elements in workspaces.items() if name not in self.storage}
        if missing:
            with R.gpu_phase('workspaces'):
                for name, elements in missing.items():
                    self.allocate(name, elements)

    def group_lowering(self, group):
        """(kernels, {workspace: FP32 elements}) of the group's plan: CPU only (sources, no allocation)."""
        if group['plan'].get('kind') == 'inline':
            return fusion_inline.group_kernels(self, group)      # producer inlining, each link checked (#1419)
        info = self.group_info(group)
        tail = [] if is_cell(group) or is_persistent(group) else self.tail_of(group)
        out, _ = self.group_out(group)
        f1 = self.f1_group(group, info, out)
        if f1 is not None and f1[0] is not None:
            kernels, workspaces = f1[0]          # checked by pipeline-fusion-check (fusion_f1)
        elif f1 is not None and any(fusion_f1.needs_keep(self, group)):
            # a live intermediate is fused only by F1 'keep' (M0's text fusion drops it)
            raise lower.Unsupported('fusion', f"live intermediate, F1 not available: {f1[1].get('reason')}")
        else:
            kernels, workspaces = plans.kernels(info, group['plan'], tail, out)
        if is_cell(group):
            self.require_cell(group)
        return kernels, workspaces

    def group_bytes(self, group, resident=()):
        """Device bytes evaluating `group` adds, without allocating: its workspaces not yet allocated and not in
        `resident` (names), plus its output region's preserved copy (FP32 words). Workspaces are FP32 words."""
        out, elements = self.group_out(group)
        workspaces = self.workspaces_of(group)
        fresh = sum(n for name, n in workspaces.items() if name not in self.storage and name not in resident)
        return 4 * (fresh + elements), set(workspaces)

    def workspaces_of(self, group):
        """{workspace name: FP32 elements} of the group's plan, cached by group key ({} if it does not lower)."""
        cache = self.__dict__.setdefault('_workspaces', {})
        key = group_key(group)
        if key not in cache:
            try:
                out, _ = self.group_out(group)
                if is_cell(group):
                    self.require_cell(group)
                tail = [] if is_cell(group) or is_persistent(group) else self.tail_of(group)
                if group['plan'].get('kind') == 'inline':
                    cache[key] = self.group_lowering(group)[1]
                else:
                    cache[key] = plans.kernels(self.group_info(group), group['plan'], tail, out)[1]
            except Exception:
                cache[key] = {}
        return cache[key]

    def evict_workspaces(self, groups):
        """Free every group workspace (`ws:` storages) except those `groups` use. Workspaces are allocated per plan
        and were never freed, so a long search accumulated every candidate's split-K partials and im2col buffers
        (#18 ran out of memory in its TF32 search). Safe between rounds: launchers read workspace pointers when they
        are made (inside evaluate/time/config_launcher), and group_kernels re-allocates a missing workspace, poisoned
        as at first allocation, when an evicted group is evaluated again."""
        keep = set()
        for g in groups:
            keep.update(self.workspaces_of(g))
        drop = [name for name in self.storage if name.startswith('ws:') and name not in keep]
        for name in drop:
            del self.storage[name], self.raw[name]
        if drop:
            self.torch.cuda.empty_cache()
        return len(drop)

    def can_fuse(self, group):
        """Whether the stage after `group` can join its tail: a fusable elementwise op reading the group's
        output, which no later stage reads and the model does not return."""
        nxt = group['first'] + group['count']
        if nxt >= len(self.infos) or group['plan'].get('kind') == 'inline' or is_persistent(group):
            return False
        info = self.infos[nxt]
        if info['family'] != 'elementwise' or info.get('op') not in plans.tail_ops(self.infos[group['first']]):
            return False
        out, _ = self.group_out(group)
        if info.get('op') == 'masked_fill':
            # masked_fill of the group's output by a (broadcast) mask in another storage
            if self.operands(nxt)[0] != tuple(out) or self.operands(nxt)[1][0] == out[0] or \
                    getattr(info.get('kernel'), 'masked', None) is None:
                return False
        elif info.get('operands') == 2:
            # a binary stage (residual add) reading the group's output as either operand; both operands and the
            # output full-shape contiguous views of the same shape (no broadcast), the other operand not
            # written by the group
            node = self.nodes[nxt]
            views = [self.values[a['tensor']] for a in node['args'][:2]] + [self.values[node['outputs']['tensor']]]
            if any(list(v['shape']) != list(views[0]['shape']) or not lower.contiguous(v['shape'], v['stride'])
                   for v in views):
                return False
            if tuple(out) not in self.operands(nxt) or self.operands(nxt)[0] == self.operands(nxt)[1]:
                return False
        elif tuple(info['x']) != tuple(out):
            return False
        elif self.infos[group['first']]['family'] == 'elementwise':
            # an elementwise chain (lower.fused_pointwise): the unary stage reads the group's n output words
            # through a full-shape contiguous view and writes a contiguous view of the same shape
            node = self.nodes[nxt]
            views = [self.values[node['args'][0]['tensor']], self.values[node['outputs']['tensor']]]
            if any(list(v['shape']) != list(views[0]['shape']) or not lower.contiguous(v['shape'], v['stride'])
                   for v in views):
                return False
        if self.infos[group['first']]['family'] == 'elementwise' and info.get('n') != self.infos[group['first']].get('n'):
            return False
        dead = (self.last_reader(out[0]) <= nxt and out[0] not in self.outputs_of_model) or tuple(info['out']) == tuple(out)
        if dead:
            return True
        # a live intermediate: only F1 'keep' (fusion_f1), for a flat anchor and an out-of-place flat tail
        anchor = self.infos[group['first']]
        flat_anchor = anchor['family'] == 'elementwise' or (anchor['family'] == 'bn' and anchor.get('role') == 'apply')
        return fusion_f1.ENABLED and flat_anchor and not info.get('in_place') and \
            fusion_f1.classify(self, dict(group, count=group['count'] + 1))[-1][1] == 'f1'

    def last_reader(self, storage):
        """The last stage index whose storages include `storage` (-1 if none)."""
        if getattr(self, '_last_reader', None) is None:
            self._last_reader = {}
            for i, s in enumerate(self.sequence):
                for name in s['storages']:
                    self._last_reader[name] = i
        return self._last_reader.get(storage, -1)

    def compile_all(self, kernels):
        """Build and verify (or take from the cache) every kernel not built yet, in parallel. Each artifact
        takes the lock only for driver inspection. Returns {key: Build (loaded or not) or error string}."""
        todo = {k.key(): k for k in kernels if k.key() not in self.builds and k.key() not in self.compiled}

        def build(kernel):
            try:
                # a kernel may name its own build (wgmma_rne.RneKernel: a checked Hopper placement, #1426)
                return kernel.key(), getattr(kernel, 'builder', R.Build)(self.torch, kernel)
            except Exception as error:
                return kernel.key(), f'{type(error).__name__}: {error}'[:300]
        if todo:
            if R.gpu_phase_active():
                raise RuntimeError('precompile every kernel before entering a GPU phase')
            with ThreadPoolExecutor(max_workers=self.jobs) as pool:
                for key, result in pool.map(build, todo.values()):
                    if isinstance(result, str):
                        self.builds[key] = result
                    else:
                        self.compiled[key] = result
        return {k.key(): self.builds.get(k.key(), self.compiled.get(k.key())) for k in kernels}

    def load_all(self, kernels):
        """compile_all, then load every compiled kernel (cuModuleLoadData: a GPU phase); {key: Build or error}."""
        self.compile_all(kernels)
        pending = [key for key in dict.fromkeys(k.key() for k in kernels) if key in self.compiled]
        if pending:
            with R.gpu_phase('load'):
                for key in pending:
                    result = self.compiled.pop(key)
                    try:                      # on this thread: it holds the CUDA context
                        result.load(self.cuda, self.check_cuda)
                        if result.binding.get('cooperative'):
                            self.check_co_resident(result)
                    except Exception as error:
                        result = f'{type(error).__name__}: {error}'[:300]
                    self.builds[key] = result
        return {k.key(): self.builds[k.key()] for k in kernels}

    build_all = load_all

    def check_co_resident(self, build):
        """Plan-time co-residency of a cooperative build (runtime.launch.cooperative): the inspected resources and the
        driver's occupancy must hold the whole grid on this device, under the bench profile (h100@v0 on the GH200).
        A refusal (CooperativePlanRejected) fails the build, so the group fails its check and is never launched."""
        from runtime.launch import cooperative
        multiprocessors = cooperative.device_multiprocessors(self.cuda)
        record = cooperative.check_cooperative_grid(bench_target.PROFILE, build.metadata, build.binding, multiprocessors)
        capacity = cooperative.driver_co_resident(self.cuda, build.function, build.binding, multiprocessors)
        if record['grid'] > capacity:
            raise cooperative.CooperativePlanRejected(f"cooperative: grid {record['grid']} exceeds the driver's "
                                                      f"co-resident {capacity}")
        build.occupancy = dict(record, driver_co_resident_capacity=capacity)

    def launcher(self, kernels):
        launches = []
        for kernel in kernels:
            b = self.builds[kernel.key()]
            if hasattr(b, 'launch_for'):
                # a checked placement (wgmma_rne.RneBuild, #1426): re-bound for the resident storages of its buffer
                # arguments, its tensor maps encoded once; one callable launching its whole sequence
                addresses = [self.storage[a[1]].data_ptr() + (4 if a[1].startswith('ws:') else
                                                              R.DTYPES[self.record['storages'][a[1]]['dtype']][1]) * a[2]
                             for a in kernel.arguments if a[0] == 'buffer']
                key = (kernel.key(), tuple(addresses))
                if key not in self._placements:
                    self._placements[key] = b.launch_for(addresses)
                launches.append((None, self._placements[key], None, None))
                continue
            variables = []
            for index, (kind, argument) in enumerate(zip(b.binding['argument_abi'], kernel.arguments)):
                if argument[0] == 'buffer':
                    storage, offset = argument[1], argument[2]
                    width = 4 if storage.startswith('ws:') else R.DTYPES[self.record['storages'][storage]['dtype']][1]
                    variables.append(ctypes.c_uint64(self.storage[storage].data_ptr() + width * offset))
                    lower.check_alignment(kernel, index, variables[-1].value, width)
                else:
                    bits = 64 if kind == 'index64' else max(8, int(kind[1:]))
                    variables.append({8: ctypes.c_uint8, 16: ctypes.c_uint16, 32: ctypes.c_uint32,
                                      64: ctypes.c_uint64}[bits](argument[1]))
            if 'tensormap' in b.binding['argument_abi']:
                # a TMA kernel (the h100@v0 wgmma convolution, #1426): its ABI ends with one tensor map per
                # described map, encoded for the resident addresses (one device copy per distinct encoding, kept for
                # the executor's life, so a captured graph never reads a freed map)
                variables += self.tensor_maps(kernel, b, variables)
            if len(variables) != len(b.binding['argument_abi']):
                raise AssertionError('argument arity differs from the binding')
            if b.binding.get('cooperative'):
                # a grid-barrier kernel (family_persistent): one resident cooperative launch per kernel and argument
                # words, kept for the executor's life, so a captured graph's counter address stays valid
                from runtime.launch.cooperative import ResidentCooperativeLaunch
                key = (kernel.key(), tuple(v.value for v in variables))
                if key not in self._cooperative:
                    self._cooperative[key] = ResidentCooperativeLaunch(self.cuda, b.function, b.metadata,
                                                                       bench_target.PROFILE, variables)
                launches.append((None, self._cooperative[key], variables, None))
                continue
            parameters = (ctypes.c_void_p * len(variables))(*[ctypes.c_void_p(ctypes.addressof(v)) for v in variables])
            launches.append((b.function, b.binding, variables, parameters))

        def run():
            stream = ctypes.c_void_p(self.torch.cuda.current_stream().cuda_stream)
            for function, binding, _, parameters in launches:
                if function is None:
                    binding(stream)             # ResidentCooperativeLaunch: counter zeroed, cooperative launch
                    continue
                self.check_cuda(self.cuda.cuLaunchKernel(function, *binding['grid_dim'], *binding['block_dim'],
                                                         binding['dynamic_smem_bytes'], stream, parameters, None), 'launch')
        run.launches = launches
        return run

    def tensor_maps(self, kernel, build, variables):
        """The tensor-map arguments of a TMA kernel (runtime/launch/tensor_map.py) for its resident buffers: each buffer
        argument is a caller allocation of exactly its memref extent at its resident address."""
        from runtime.launch.tensor_map import encode, tensor_map_parameters
        abi = build.binding['argument_abi']
        maps = abi.count('tensormap')
        caller, addresses = tensor_map_caller(kernel, abi, [v.value for v in variables])
        if not hasattr(self, '_map_buffers'):
            self._map_buffers = {}
        result = []
        for parameters in tensor_map_parameters(build.binding, caller, addresses):
            image = bytes(encode(self.cuda, parameters))
            if image not in self._map_buffers:
                buffer = self.torch.tensor(list(image), dtype=self.torch.uint8, device='cuda')
                if buffer.data_ptr() % 64:
                    raise AssertionError('a tensor map device copy is not 64-byte aligned')
                self._map_buffers[image] = buffer
            result.append(ctypes.c_uint64(self._map_buffers[image].data_ptr()))
        if len(result) != maps:
            raise AssertionError('tensor map count differs from the ABI')
        return result

    def config_kernels(self, config, allocate=True):
        return [k for g in config for k in self.group_kernels(g, allocate=allocate)]

    def config_launcher(self, config):
        self.compile_all(self.config_kernels(config, allocate=False))     # outside the lock
        with R.gpu_phase('config'):
            return self._config_launcher(config)

    def _config_launcher(self, config):
        kernels = self.config_kernels(config)
        built = self.build_all(kernels)
        failed = {k: v for k, v in built.items() if isinstance(v, str)}
        if failed:
            raise RuntimeError(f'configuration has failed builds: {failed}')
        run = self.launcher(kernels)
        outputs = [self.view(v) for v in R.refs(self.record['outputs'])]

        def model():
            run()
            return outputs
        model.kernels = kernels
        model.outputs = outputs
        return model

    def premise_checked_run(self, model):
        """One run of a configuration (a config_launcher model) with its kernels launched one at a time in the same
        order, checking before each premised TF32 kernel the words of its premised buffer arguments
        (premise_check.premised_views: the declared views). Returns (outputs, report); raises
        premise_check.PremiseViolation, after the whole run, if any stage read a word outside its premise. Call it
        inside a GPU phase, in place of model()."""
        import premise_check as P
        report, bad = [], []
        for index, kernel in enumerate(model.kernels):
            for view in P.premised_views(kernel):
                result = P.check_view(self.torch, self.storage[view['storage']], view)
                entry = {'kernel': index, 'family': kernel.family, 'notes': kernel.notes, **view, **result}
                report.append(entry)
                if P.violations(result):
                    bad.append(entry)
            self.launcher([kernel])()
        if bad:
            raise P.PremiseViolation(f'{len(bad)} premised TF32 stage inputs outside their declared value premises: '
                                     + json.dumps(bad[:5], default=str)[:2000])
        return model.outputs, report

    # ------------------------------------------------------------ references, checks and timing
    def fill_references(self, checks=True):
        """Run the strict baseline once; keep every stage's output words. Without `checks` (beam.py --confirm-only,
        which checks no group) the run only fills the storages with the model's activations: no reference words,
        inputs of in-place stages or PyTorch stage errors are kept (#31: 18 GiB of references, and 8 GiB
        temporaries for each attention bmm's error)."""
        config = self.baseline()
        self.compile_all(self.config_kernels(config, allocate=False))     # outside the lock
        with R.gpu_phase('fill_references'):
            self._fill_references(config, checks)

    def _fill_references(self, config, checks=True):
        self.config_launcher(config)               # loads every baseline kernel
        self.references, self.before, self.pinned_error, self.torch_not_tf32 = [], {}, {}, {}
        self.cell_inputs = {}
        if not checks:
            self.references = None
            for group in config:
                self.launcher(self.group_kernels(group))()
            self.torch.cuda.synchronize()
            return
        for i, group in enumerate(config):
            if i in self.cells:          # a cell's inputs as its first stage finds them (family_cell, check_cell)
                self.cell_inputs[i] = {region: self.region(region[:2], region[2]).clone()
                                       for region in cell_input_regions(self.cells[i])}
            # An in-place stage (relu_, add_) reads the region it writes: keep that region's words before it
            # runs, so a check of a group starting there can restore its input instead of poisoning it.
            node = self.nodes[i]
            read = {self.values[a['tensor']]['storage'] for a in node['args'] if isinstance(a, dict) and 'tensor' in a}
            # (a span stage into a strided output reads the words of its span it keeps: family_span)
            if self.infos[i]['out'][0] in read or (self.infos[i]['family'] == 'span' and not self.infos[i]['in_place']):
                self.before[i] = self.region(self.infos[i]['out'], self.out_elements(i)).clone()
            self.launcher(self.group_kernels(group))()
            self.torch.cuda.synchronize()
            # Cloned stage by stage: an in-place stage later overwrites the storage.
            self.references.append(self.region(self.infos[i]['out'], self.out_elements(i)).clone())
            if node['op'] in PINNED_TF32_OPS and i not in self.before:
                self.pinned_error[i] = self.pinned_stage_error(i)

    def pinned_stage_error(self, i):
        """Error over tolerance of PyTorch's TF32 arithmetic for stage i (cuDNN convolutions and cuBLAS matmuls
        both with TF32 on, as eager_tf32) against the strict reference, on the same resident inputs."""
        torch = self.torch

        def eager(tf32):
            saved = torch.backends.cudnn.allow_tf32, torch.backends.cuda.matmul.allow_tf32
            torch.backends.cudnn.allow_tf32, torch.backends.cuda.matmul.allow_tf32 = tf32, tf32
            try:
                with torch.no_grad():
                    out = R.eager_stage(torch, self.nodes[i], self.values, lambda n: self.view(n).clone())
            finally:
                torch.backends.cudnn.allow_tf32, torch.backends.cuda.matmul.allow_tf32 = saved
            return (out[0] if isinstance(out, (list, tuple)) else out).contiguous().reshape(-1)
        result = eager(True)
        # Whether PyTorch used TF32 here at all: its TF32 output bitwise equal to its FP32 output means it did not
        # (TORCH_NOT_TF32_LIMIT).
        fp32 = eager(False)
        self.torch_not_tf32[i] = bool(result.numel() == fp32.numel() and
                                      torch.equal(result.view(torch.int32), fp32.view(torch.int32)))
        reference = self.references[i]
        if result.numel() != reference.numel():
            return None
        return float(((result - reference).abs() / (1e-4 + 1e-4 * reference.abs())).max()) if reference.numel() else 0.0

    def check_cell(self, group, run):
        """A fused cell (family_cell): its inputs as its first stage found them, then each output region bit for
        bit against the strict baseline's words after the stage that last wrote it. The words the cell does not
        store (dead: no later stage or model output reads them) are not compared; memory is left as found."""
        torch = self.torch
        cell = self.cells[group['first']]
        found = {}
        for region, words in self.cell_inputs[group['first']].items():
            found[region] = self.region(region[:2], region[2]).clone()
            self.region(region[:2], region[2]).copy_(words)
        outputs = []
        for out in cell['outputs']:
            j = out['stage']
            if tuple(self.infos[j]['out']) != (out['storage'], out['offset']) or self.out_elements(j) != cell['n']:
                raise AssertionError(f'cell output {out} is not stage {j}\'s output region')
            region = self.region((out['storage'], out['offset']), cell['n'])
            found.setdefault((out['storage'], out['offset'], cell['n']), region.clone())
            region.view(torch.uint8).fill_(R.POISON)
            outputs.append((region, self.references[j]))
        run()
        torch.cuda.synchronize()
        bitwise = all(bool(torch.equal(r.view(torch.int32), ref.view(torch.int32))) for r, ref in outputs)
        ratio = max(float(((r - ref).abs() / (1e-4 + 1e-4 * ref.abs())).max()) for r, ref in outputs)
        finite = all(bool(torch.isfinite(r).all()) == bool(torch.isfinite(ref).all()) for r, ref in outputs)
        for region, words in found.items():
            self.region(region[:2], region[2]).copy_(words)
        torch.cuda.synchronize()
        return {'passed': finite and bitwise, 'bitwise': bitwise, 'error_over_tolerance': ratio, 'numerics': 'ordered',
                'limit': 1.0, 'pinned_error_over_tolerance': None, 'outputs': len(outputs)}

    def check_group(self, group, run):
        with R.gpu_phase('check'):
            return self._check_group(group, run)

    def _check_group(self, group, run):
        if is_cell(group):
            return self.check_cell(group, run)
        if is_persistent(group):
            return self.check_persistent(group, run)
        torch = self.torch
        last = group['first'] + group['count'] - 1
        out, elements = self.group_out(group)
        region, reference = self.region(out, elements), self.references[last]
        # The check leaves memory as it found it: a later in-place stage may have rewritten this region since
        # its reference was taken (conv -> relu_), and the next group reads that final state.
        found = region.clone()
        # every other storage the group writes (a stats group's save_mean and running statistics) is restored too
        others = {key: self.region(key[:2], key[2]).clone() for key in self.written_regions(group)
                  if key[:2] != tuple(out)}
        region.view(torch.uint8).fill_(R.POISON)
        if group['first'] in self.before:     # in place: the group's input is (part of) its output region
            self.region(self.infos[group['first']]['out'], self.out_elements(group['first'])).copy_(
                self.before[group['first']])
        # A binary tail whose other operand is the group's output region (the residual add in place on the other
        # branch's words) reads that region: restore its words as they were before that stage ran.
        for j, op in zip(range(group['first'] + 1, last + 1), self.tail_of(group)):
            if isinstance(op, tuple) and tuple(op[1]) == tuple(out) and j in self.before:
                region.copy_(self.before[j])
        run()
        torch.cuda.synchronize()
        numerics = plans.numerics(group['plan'])
        if region.dtype.is_floating_point:
            tolerance = 1e-4 + 1e-4 * reference.abs()
            ratio = float(((region - reference).abs() / tolerance).max()) if elements else 0.0
            bitwise = bool(torch.equal(region.view(torch.int32), reference.view(torch.int32)))
            finite = bool(torch.isfinite(region).all()) == bool(torch.isfinite(reference).all())
        else:                                  # integer or bool outputs (eq.Scalar's mask): exact equality
            bitwise = bool(torch.equal(region, reference))
            ratio, finite = (0.0 if bitwise else math.inf), True
        # TF32 groups: recorded, not gated (2026-11-18); the model gate decides. Strict groups: the absolute
        # tolerance ('reordered') or bit for bit ('ordered').
        pinned = self.pinned_error.get(group['first'])
        old_limit = None
        if numerics == 'tf32':
            old_limit = TORCH_NOT_TF32_LIMIT if self.torch_not_tf32.get(group['first']) else \
                max(1.0, TF32_MARGIN * pinned) if pinned is not None else 1.0
            limit, reason = None, TF32_GROUP_REASON   # no per-group limit
        else:
            limit, reason = 1.0, 'absolute'
        passed = finite and (bitwise if numerics == 'ordered' else limit is None or ratio <= limit)
        region.copy_(found)
        for key, words in others.items():
            self.region(key[:2], key[2]).copy_(words)
        torch.cuda.synchronize()
        return {'passed': passed, 'bitwise': bitwise, 'error_over_tolerance': ratio, 'numerics': numerics,
                'limit': limit, 'limit_reason': reason, 'pinned_error_over_tolerance': pinned,
                **({'old_limit': old_limit, 'old_gate_passed': finite and ratio <= old_limit} if old_limit is not None else {})}

    def check_persistent(self, group, run):
        """A persistent RNN layer (family_persistent): every record region its kernels write poisoned first, then each
        live region (the layer's sequence, the last h / c read later) within allclose(1e-4, 1e-4) of the strict
        baseline's words after the stage that last wrote it ('reordered'); the GRU's unused c0 / c_n ABI workspaces
        must keep their words. Memory is left as found."""
        torch = self.torch
        info = self.group_info(group)
        facts = info['facts']
        regions = self.written_regions(group)
        found = {key: self.region(key[:2], key[2]).clone() for key in regions}
        untouched = {name: self.storage[name].clone() for name in facts['untouched'] if name in self.storage}
        for key in regions:
            self.region(key[:2], key[2]).view(torch.uint8).fill_(R.POISON)
        run()
        torch.cuda.synchronize()
        ratios, bitwise, finite, per = [], True, True, {}
        for live in facts['live']:
            j = live['stage']
            region, reference = self.region((live['storage'], live['offset']), live['words']), self.references[j]
            ratio = float(((region - reference).abs() / (1e-4 + 1e-4 * reference.abs())).max()) if live['words'] else 0.0
            same = bool(torch.equal(region.view(torch.int32), reference.view(torch.int32)))
            finite = finite and bool(torch.isfinite(region).all()) == bool(torch.isfinite(reference).all())
            bitwise = bitwise and same
            ratios.append(ratio)
            per[f"{live['role']}{'' if live.get('direction') is None else live['direction']}"] = ratio
        kept = all(bool(torch.equal(self.storage[name].view(torch.int32), words.view(torch.int32)))
                   for name, words in untouched.items())
        for key, words in found.items():
            self.region(key[:2], key[2]).copy_(words)
        torch.cuda.synchronize()
        ratio = max(ratios, default=0.0)
        return {'passed': finite and kept and ratio <= 1.0, 'bitwise': bitwise, 'error_over_tolerance': ratio,
                'numerics': 'reordered', 'limit': 1.0, 'limit_reason': 'absolute', 'pinned_error_over_tolerance': None,
                'live_errors': per, 'abi_workspaces_untouched': kept}

    def written_regions(self, group):
        """(storage, offset, elements) of every record storage the group's kernels may write (writable buffers of
        their witnesses, clipped to the storage): besides its output region, e.g. a batch-norm stats group's
        save_mean and running statistics, which later groups read."""
        if is_persistent(group):
            return family_persistent.written_regions(self, self.group_info(group), group['plan'])
        regions = set()
        for kernel in self.group_kernels(group, allocate=False):
            buffers = [a for a in kernel.arguments if a[0] == 'buffer']
            for argument, allocation in zip(buffers, kernel.witness['allocations']):
                storage, offset = argument[1], argument[2]
                if not allocation['writable'] or storage.startswith('ws:'):
                    continue
                width = R.DTYPES[self.record['storages'][storage]['dtype']][1]
                elements = min((allocation['size'] - 16) // width, self.storage[storage].numel() - offset)
                regions.add((storage, offset, elements))
        return regions

    @contextlib.contextmanager
    def preserved(self, groups):
        """Restore, on exit, every region the groups write (their output regions, and any other storage their
        kernels write): timing replays groups many times on the resident activations, and a group without its
        in-place tail (conv, then relu_ as its own stage) or a batch-norm stats group (save_mean, running
        statistics) would otherwise leave words that later stages and checks read."""
        regions = {}
        for g in groups:
            out, elements = self.group_out(g)
            regions.setdefault((out[0], out[1], elements), None)
            for key in self.written_regions(g):
                regions.setdefault(key, None)
        saved = {key: self.region((key[0], key[1]), key[2]).clone() for key in regions}
        try:
            yield
        finally:
            for (storage, offset, elements), words in saved.items():
                self.region((storage, offset), elements).copy_(words)
            self.torch.cuda.synchronize()

    def time(self, operations, *, repetitions=10, rounds=2):
        """Median CUDA-graph replay time (ms) of each operation, interleaved."""
        with R.gpu_phase('time'):
            return self._time(operations, repetitions=repetitions, rounds=rounds)

    def _time(self, operations, *, repetitions, rounds):
        from bench.kernelbench.l2.common.resident import measure
        torch = self.torch
        graphs = {}
        for name, run in operations.items():
            stream = torch.cuda.Stream()
            stream.wait_stream(torch.cuda.current_stream())
            with torch.cuda.stream(stream):
                run()
            stream.synchronize()
            g = torch.cuda.CUDAGraph()
            with torch.cuda.graph(g, stream=stream):
                run()
            graphs[name] = g
        result = measure(torch, {n: g.replay for n, g in graphs.items()}, list(graphs), warmups=2,
                         repetitions=repetitions, rounds=rounds, seed=self.problem)
        return {n: v['median'] for n, v in result['summary'].items()}
