#!/usr/bin/env python3
"""Beam search over whole-model configurations of one Level 3 model (DESIGN.md, "Beam search").

State: a configuration (plans.py): the model's stages in groups, each with a plan. Moves: change one plan
parameter, swap a group's lowering, fuse the next elementwise stage into a group's tail, or split it off again.
The compiler decides admissibility; refused or failed builds are recorded and dropped.

Cost: the sum of the groups' CUDA-graph times, each group run alone on the model's resident activations
(engine.py). Every round re-times all groups of the round's configurations together, interleaved, so costs
within a round are comparable. Gates: an 'ordered' plan must publish the strict baseline's words bit for bit;
'reordered' and 'tf32' plans must stay within allclose(1e-4, 1e-4) of them (the measured error over the
tolerance is kept).

Two tracks: 'strict' (strict FP32 operations: ordered and reordered plans) and 'tf32' (also declared TF32
budget stages), the second starting from the first's best. Each track's best is confirmed on the whole model
against eager and warmed torch.compile on two seeds (`measure_model_round`), and reported with each GEMM
group's a-priori error bound over the evaluator tolerance.

usage: beam.py --problem N --output DIR [--width 4] [--rounds 8]
"""
from __future__ import annotations

import argparse
import contextlib
import copy
import json
import math
import os
from pathlib import Path
from statistics import median
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import engine  # noqa: E402
import fusion_inline  # noqa: E402
import lower  # noqa: E402
import plans  # noqa: E402
import runner as R  # noqa: E402

GAIN = 0.01
# Models with more groups than this (the RNNs: 1,000 to 74,000 stages, one per timestep, layer and gate) search
# *tied* moves only: one candidate per signature class and move, applied to every group of the class, and each
# round times one group per signature (the groups of a signature run the same kernels on different storages),
# assigning its time to all of them; every group is still checked on its own activations.
TIED_GROUPS = int(os.environ.get('KCERT_L3_TIED_GROUPS', '256'))
TIED_SAMPLES = 3
TIED_CHECKS = 8
EVAL_CHUNK = int(os.environ.get('KCERT_L3_EVAL_CHUNK', '256'))   # at most this many groups checked/timed per batch
EVAL_BUDGET = float(os.environ.get('KCERT_L3_EVAL_BUDGET_GIB', '16')) * 2 ** 30   # and at most this many new bytes
PRELOWER = 4096    # a round of at most this many groups has every group's sources made before it takes the lock


def chunked(items, size, cost=None, budget=math.inf):
    """Consecutive chunks of at most `size` items whose summed cost(item, seen) stays within `budget` (an item over
    the budget alone is its own chunk). `seen` is a per-chunk set the cost may use to count shared things once."""
    chunks, current, spent, seen = [], [], 0.0, set()
    for item in items:
        trial = set(seen)
        c = cost(item, trial) if cost else 0.0
        if current and (len(current) >= size or spent + c > budget):
            chunks.append(current)
            current, spent, seen = [], 0.0, set()
            trial = set()
            c = cost(item, trial) if cost else 0.0
        current.append(item)
        spent += c
        seen = trial
    return chunks + [current] if current or not chunks else chunks


STORAGE_FIELDS = ('a', 'b', 'out', 'bias', 'x', 'inputs', 'buffers')     # (storage, offset) fields of a stage info


def signature(ex, group):
    """What a group computes, independent of its storages: anchor family and shape (the whole node's for a joined
    group, engine.group_info), its tail ops, and its plan (the anchor-and-tail part cached per span of stages)."""
    cache = ex.__dict__.setdefault('_signatures', {})
    span = (group['first'], group['count'])
    if engine.is_persistent(group):
        # a persistent RNN layer (family_persistent): its shape facts, not its thousands of stages
        if ('persistent',) + span not in cache:
            info = {k: v for k, v in ex.group_info(group).items()
                    if isinstance(v, (int, float, str, bool, list, tuple, type(None))) and k not in ('out', 'layer')}
            cache[('persistent',) + span] = json.dumps(['persistent', info], sort_keys=True)
        return cache[('persistent',) + span] + engine.plan_key(group['plan'])
    if span not in cache:
        info = {k: v for k, v in ex.group_info(group).items()
                if k not in ('a', 'b', 'out', 'bias', 'x', 'kernel', 'inputs', 'buffers')
                and isinstance(v, (int, float, str, bool, list, tuple, type(None)))}
        for units in ('branches', 'others'):   # a cat_slots group (family_catslots): its units' shapes, not storages
            if units in info:
                info[units] = [dict({k: v for k, v in u.items() if k not in ('stage', 'info')},
                                    info={k: v for k, v in u['info'].items() if k not in STORAGE_FIELDS
                                          and isinstance(v, (int, float, str, bool, list, tuple, type(None)))})
                               for u in info[units]]
        tail = [ex.infos[j].get('op') if ex.infos[j].get('operands') == 2 else lower.tail_name(ex.infos[j])
                for j in range(group['first'] + 1, group['first'] + group['count'])]
        cache[span] = json.dumps([info, tail], sort_keys=True)
    return cache[span] + engine.plan_key(group['plan'])


def neighbours(ex, config, *, tf32):
    """One-group moves, and their *tied* forms: the same change applied to every group of the same signature
    (identical layers share a schedule, so a model with 16 equal GEMMs moves them in one step)."""
    result = []
    tied_only = len(config) > TIED_GROUPS
    signatures = [signature(ex, g) for g in config]
    classes = {}
    for j, s in enumerate(signatures):
        classes.setdefault(s, []).append(j)
    for gi, group in enumerate(config):
        info = ex.group_info(group)
        same = classes[signatures[gi]]
        if tied_only and gi != same[0]:
            continue
        # join: one node's construction stages (a softmax's stats and apply groups) into one whole group
        joined = ex.join(config, gi)
        if joined is not None:
            if not (tied_only and len(same) > 1):
                result.append((f"g{gi}:join", joined))
            if len(same) > 1 and gi == same[0]:
                tied = list(config)
                for j in reversed(same):
                    tied = ex.join(tied, j) or tied
                result.append((f"g{gi}:join-tied", tied))
        for plan in plans.plan_moves(info, group['plan'], tf32=tf32):
            if not (tied_only and len(same) > 1):
                new = list(config)
                new[gi] = dict(group, plan=plan)
                result.append((f"g{gi}:plan", new))
            if len(same) > 1 and gi == same[0]:
                tied = list(config)
                for j in same:
                    tied[j] = dict(config[j], plan=plan)
                result.append((f"g{gi}:plan-tied", tied))
        if engine.CAT_SLOTS and not tied_only:
            # the convolutions feeding a channel cat, stored into its slots (family_catslots; opt-in)
            for k, joined in enumerate(ex.cat_slots_joins(config, gi)):
                result.append((f"g{gi}:catslots{k}", joined))
        cell = cell_at(ex, config, gi)
        if cell is not None:
            # the run of stages from this one as one fused cell (family_cell; its dead words are not stored)
            if not (tied_only and len(same) > 1):
                result.append((f"g{gi}:cell", config[:gi] + [cell[0]] + config[gi + cell[1]:]))
            if len(same) > 1 and gi == same[0]:
                tied, j, members = [], 0, set(same)
                while j < len(config):
                    c = cell_at(ex, config, j) if j in members else None
                    tied.append(config[j] if c is None else c[0])
                    j += 1 if c is None else c[1]
                result.append((f"g{gi}:cell-tied", tied))
        if ex.can_fuse(group) and not engine.is_cell(group) and gi + 1 < len(config) and config[gi + 1]['count'] == 1:
            if not (tied_only and len(same) > 1):
                result.append((f"g{gi}:fuse", config[:gi] + [dict(group, count=group['count'] + 1)] + config[gi + 2:]))
            if len(same) > 1 and gi == same[0]:
                fusable = [j for j in same if ex.can_fuse(config[j]) and j + 1 < len(config) and config[j + 1]['count'] == 1]
                tied, skip = [], set()
                for j, g in enumerate(config):
                    if j in skip:
                        continue
                    if j in fusable:
                        tied.append(dict(g, count=g['count'] + 1))
                        skip.add(j + 1)
                    else:
                        tied.append(g)
                result.append((f"g{gi}:fuse-tied", tied))
        if fusion_inline.ENABLED and not tied_only:
            # producer inlining (#1419, opt-in KCERT_L3_INLINE=1): a run of stages whose elementwise members are
            # recomputed in their consumers, each link checked by pipeline-fusion-check (form F3)
            for end, candidate in fusion_inline.ranges(ex, config, gi):
                result.append((f"g{gi}:inline{candidate['count']}", config[:gi] + [candidate] + config[end + 1:]))
        if fusion_inline.RESIDUAL and not tied_only:
            # the one-pass residual apply (#1522, opt-in KCERT_L3_RESIDUAL_ONEPASS=1; lower.sink_residual_applies)
            for end, candidate in fusion_inline.residual_ranges(ex, config, gi):
                result.append((f"g{gi}:residual{candidate['count']}", config[:gi] + [candidate] + config[end + 1:]))
        if (fusion_inline.ENABLED or fusion_inline.RESIDUAL) and not tied_only:
            if group['plan'].get('kind') == 'inline':
                for k, moved in enumerate(fusion_inline.member_moves(ex, group, tf32)):
                    result.append((f"g{gi}:inline-plan{k}", config[:gi] + [moved] + config[gi + 1:]))
        if group['plan'].get('kind') == 'inline':
            if not tied_only:
                counts = group['plan'].get('counts') or [1] * len(group['plan']['plans'])
                result.append((f"g{gi}:inline-split", config[:gi] + [
                    {'first': group['first'] + sum(counts[:m]), 'count': counts[m], 'plan': p}
                    for m, p in enumerate(group['plan']['plans'])] + config[gi + 1:]))
        elif ex.whole_info(group) is not None:
            # split a joined group back into its node's construction stages, each with its baseline plan
            if not tied_only:
                result.append((f"g{gi}:split", config[:gi] + [
                    {'first': j, 'count': 1, 'plan': plans.baseline(ex.infos[j])}
                    for j in range(group['first'], group['first'] + group['count'])] + config[gi + 1:]))
        elif group['count'] > 1 and not tied_only and not engine.is_cell(group) and not engine.is_persistent(group):
            last = group['first'] + group['count'] - 1
            result.append((f"g{gi}:unfuse", config[:gi] + [dict(group, count=group['count'] - 1),
                                                          {'first': last, 'count': 1, 'plan': plans.baseline(ex.infos[last])}]
                           + config[gi + 1:]))
    result += persistent_moves(ex, config)
    return result


def persistent_moves(ex, config):
    """Each RNN layer the executor found (family_persistent), when the configuration's groups tile its stages, as one
    persistent group; and every such layer at once. The fused input projection keeps the plan of the hoisted
    projection's group when it is that same GEMM (else the GEMM baseline)."""
    import family_persistent
    if not getattr(ex, 'persistent', None):
        return []
    at = {g['first']: i for i, g in enumerate(config)}
    spans = []
    for first, layer in sorted(ex.persistent.items()):
        gi = at.get(first)
        if gi is None or engine.is_persistent(config[gi]):
            continue
        covered, gj = 0, gi
        while covered < layer['count'] and gj < len(config):
            covered += config[gj]['count']
            gj += 1
        if covered != layer['count']:
            continue
        # the projection: the hoist group's GEMM plan when the fused projection is that very GEMM (one direction,
        # time-major input), else the GEMM baseline of the fused shape
        info = layer['info']
        projection = plans.baseline(info['projection'])
        if layer['dirs'] == 1 and info['input_time_major']:
            hoist = layer['directions'][0]['hoist']
            g = next((h for h in config[gi:gj] if h['first'] == hoist and h['count'] == 1), None)
            if g is not None and plans.numerics(g['plan']) != 'tf32' and extensions_kind_is_gemm(g['plan']):
                projection = copy.deepcopy(g['plan'])
        plan = family_persistent.plan_of(family_persistent.start_parameters(ex.problem), projection)
        spans.append((gi, gj, {'first': first, 'count': layer['count'], 'plan': plan}))
    result = [(f'g{gi}:persistent', config[:gi] + [group] + config[gj:]) for gi, gj, group in spans]
    if len(spans) > 1:
        every = list(config)
        for gi, gj, group in reversed(spans):
            every = every[:gi] + [group] + every[gj:]
        result.append(('persistent-all', every))
    return result


def extensions_kind_is_gemm(plan):
    import extensions
    return extensions.for_kind(plan['kind']) is None and plan['kind'].startswith('gemm')


def persistent_start(ex):
    """The baseline with every persistent RNN layer as one persistent group (KCERT_L3_PERSISTENT_START=1), or None."""
    moves = persistent_moves(ex, ex.baseline())
    if not moves:
        return None
    return moves[-1][1]


def cell_at(ex, config, gi):
    """(the cell group, the number of groups it replaces) when a cell (family_cell) starts at group gi's stage and
    the groups from gi cover exactly its stages; else None."""
    group = config[gi]
    cell = ex.infos[group['first']].get('cell')
    if cell is None or engine.is_cell(group):
        return None
    covered, k = 0, gi
    while covered < cell['count'] and k < len(config):
        covered += config[k]['count']
        k += 1
    if covered != cell['count']:
        return None
    return {'first': group['first'], 'count': cell['count'], 'plan': plans.cell_baseline(cell)}, k - gi


def config_key(config):
    return json.dumps([engine.group_key(g) for g in config])


class Search:
    def __init__(self, ex, log):
        self.ex, self.log = ex, log
        self.checks = {}        # group key -> check result or {'passed': False, 'error': ...}
        self.cost = {}          # group key -> ms in the latest round that timed it
        self.groups = {}        # group key -> group
        self.resident = []      # groups whose workspaces stay allocated between chunks and rounds (the beam)
        self.gpu_seconds = 0.0  # time inside evaluate's GPU phases (waiting for the lock included)

    def evaluate(self, configs):
        """Build and check every new group; time every group of `configs` in interleaved batches.

        A round is checked and timed in chunks of at most EVAL_CHUNK groups whose new device bytes (workspaces not
        yet allocated plus preserved output copies) stay within EVAL_BUDGET, evicting the workspaces of groups
        outside the beam after each chunk: a round's candidates otherwise hold every new group's workspaces (TF32
        im2col buffers run to GiB) and every live output region's preserved copy at once (#18, SqueezeNet at batch
        64, ran out of memory in its first TF32 round). A round within both limits is one chunk, as before."""
        groups = {}
        for config in configs:
            for g in config:
                groups.setdefault(engine.group_key(g), g)
        self.groups.update(groups)
        new = [g for k, g in groups.items() if k not in self.checks]
        # tied mode: up to TIED_CHECKS groups of each new signature are built and checked (spread over the class,
        # its first and last included) and the class takes the worst result; the whole model is still compared
        # with PyTorch at confirmation. Checking all 5,632 instances of an LSTM's GEMM shape per plan would cost
        # minutes per round for kernels that differ only in their storages.
        sampled = []
        if len(groups) > TIED_GROUPS:
            classes = {}
            for g in new:
                classes.setdefault(signature(self.ex, g), []).append(g)
            new = []
            for members in classes.values():
                step = max(1, len(members) // TIED_CHECKS)
                sample = members[::step][:TIED_CHECKS]
                if members[-1] is not sample[-1]:
                    sample.append(members[-1])
                sampled.append((sample, members))
                new += sample
        new += self._unbuilt_members(groups, new)

        def cost(g, seen):       # seen: workspace names an earlier group of the same chunk already counted
            size, names = self.ex.group_bytes(g, seen)
            seen.update(names)
            return size

        new_chunks = chunked(new, EVAL_CHUNK, cost, EVAL_BUDGET)
        # Outside the lock (CPU only): every new group's sources and every kernel build of the round.
        lowered = []
        for chunk in new_chunks:
            kernels = {}
            for g in chunk:
                try:
                    kernels[engine.group_key(g)] = self.ex.group_lowering(g)
                except Exception as error:
                    self.checks[engine.group_key(g)] = {'passed': False, 'error': f'lowering: {error}'[:300]}
            lowered.append(kernels)
        self.ex.compile_all([k for kernels in lowered for ks, _ in kernels.values() for k in ks])
        # the sources of the groups this round may time, unless there are very many (an RNN's tied rounds time a
        # few samples per signature, lowered under the lock as before)
        sources = {k: v for kernels in lowered for k, v in kernels.items()}
        if len(groups) <= PRELOWER:
            for k, g in groups.items():
                if k not in sources and self.checks.get(k, {}).get('passed', True):
                    sources[k] = self.ex.group_lowering(g)
        # Then one GPU phase for the round's loads, workspaces, checks and timing, in the order they always ran.
        started = time.monotonic()
        with R.gpu_phase('evaluate'):
            self._measure(groups, new_chunks, lowered, sampled, cost, sources)
        self.gpu_seconds += time.monotonic() - started
        return len(new)

    def _loaded(self, group, sources):
        """Whether every kernel of the group is built and loaded (so it can be launched on its own)."""
        key = engine.group_key(group)
        try:
            ks, _ = sources[key] if key in sources else self.ex.group_lowering(group)
        except Exception:
            return False
        return all(not isinstance(self.ex.builds.get(k.key(), ''), str) for k in ks)

    def _unbuilt_members(self, groups, new):
        """Groups whose passing check was inherited from a tied sample of their signature (an earlier round over
        TIED_GROUPS groups) and whose kernels were never built, that this round must build and check itself:
        - a round within TIED_GROUPS times every passing group on its own, so all of them (#1445: on GH200 #30 a
          600-group tied round sampled the candidate union, and the assembled configuration, 470 groups, then timed
          sampled-only members whose kernels did not exist: KeyError in engine.launcher);
        - a tied round times each signature through a few of its members, so one member of each signature that has
          no member checked on its own (or new) in this round."""
        inherited = [g for k, g in groups.items()
                     if self.checks.get(k, {}).get('sampled') and self.checks[k]['passed']]
        if not inherited:
            return []
        if len(groups) <= TIED_GROUPS:
            todo = [g for g in inherited if not self._loaded(g, {})]
        else:
            covered = {signature(self.ex, g) for g in new}
            covered |= {signature(self.ex, g) for k, g in groups.items()
                        if self.checks.get(k, {}).get('passed') and 'sampled' not in self.checks[k]}
            todo = []
            for g in inherited:
                s = signature(self.ex, g)
                if s not in covered:
                    covered.add(s)
                    if not self._loaded(g, {}):
                        todo.append(g)
        for g in todo:
            del self.checks[engine.group_key(g)]      # checked on its own below, replacing the inherited result
        return todo

    def _measure(self, groups, new_chunks, lowered, sampled, cost, sources):
        for chunk, kernels in zip(new_chunks, lowered):
            built = self.ex.build_all([k for ks, _ in kernels.values() for k in ks])
            for key, (ks, workspaces) in kernels.items():
                failed = [built[k.key()] for k in ks if isinstance(built[k.key()], str)]
                if failed:
                    self.checks[key] = {'passed': False, 'error': failed[0]}
                    continue
                self.ex.allocate_workspaces(workspaces)
                self.checks[key] = self.ex.check_group(groups[key], self.ex.launcher(ks))
            if len(new_chunks) > 1:
                self.ex.evict_workspaces(self.resident)
        for sample, members in sampled:
            results = [self.checks[engine.group_key(g)] for g in sample]
            worst = max(results, key=lambda r: (not r['passed'], r.get('error_over_tolerance', 0.0)))
            for g in members:
                self.checks.setdefault(engine.group_key(g), dict(worst, sampled=len(sample)))
        passed = [k for k in groups if self.checks[k]['passed']]
        # tied mode (more than TIED_GROUPS passing groups): up to TIED_SAMPLES groups per signature are timed, spread
        # over the class, and every group of the class takes their median: one sample's noise would otherwise count
        # once per group of the class. A member whose check was inherited from a tied sample ('sampled') can be
        # launched only if its kernels are built (they are when they are its sample's, as an RNN's are), so an
        # unbuilt one is not a sample (members checked on their own stand in). Within TIED_GROUPS every group is
        # timed on its own, as before; an inherited member whose kernels were never built (evaluate builds those
        # first, so only after a tied round whose checks failed to within TIED_GROUPS) takes its signature's median.
        tied = len(passed) > TIED_GROUPS
        inherited = {k for k in passed if 'sampled' in self.checks[k]}
        shared = {}                      # timed keys -> the keys that take their median
        if tied or inherited:
            by_signature = {}
            for k in passed:
                by_signature.setdefault(signature(self.ex, groups[k]), []).append(k)
            timed = []
            for keys in by_signature.values():
                own = [k for k in keys if k not in inherited]
                if tied:
                    step = max(1, len(keys) // TIED_SAMPLES)
                    sample = [k for k in keys[::step][:TIED_SAMPLES]
                              if k not in inherited or self._loaded(groups[k], sources)]
                    if not sample and own:
                        sample = own[::max(1, len(own) // TIED_SAMPLES)][:TIED_SAMPLES]
                    others = keys
                else:
                    sample = own + [k for k in keys if k in inherited and self._loaded(groups[k], sources)]
                    others = [k for k in keys if k not in sample]
                if not sample:
                    for k in keys:               # no launchable member of the signature: not timed this round
                        self.cost[k] = math.inf
                    continue
                timed += sample
                if others:
                    shared[tuple(sample)] = others
            passed = timed
        timed_chunks = chunked(passed, EVAL_CHUNK, lambda k, seen: cost(groups[k], seen), EVAL_BUDGET)
        for chunk in timed_chunks:
            live = {}
            for k in chunk:
                ks, workspaces = sources[k] if k in sources else self.ex.group_lowering(groups[k])
                self.ex.allocate_workspaces(workspaces)
                live[k] = self.ex.launcher(ks)
            with self.ex.preserved([groups[k] for k in live]):
                self.cost.update(self.ex.time(live))
            del live
            if len(timed_chunks) > 1:
                self.ex.evict_workspaces(self.resident)
        for sample, keys in shared.items():
            times = sorted(self.cost[k] for k in sample)
            median = times[len(times) // 2]
            for k in keys:
                self.cost[k] = median

    def total(self, config):
        keys = [engine.group_key(g) for g in config]
        if not all(self.checks.get(k, {}).get('passed') for k in keys):
            return math.inf
        return sum(self.cost[k] for k in keys)

    def assemble(self, start, *, tf32):
        """The cheapest configuration from every passing group evaluated so far: a shortest path over stage
        positions, each group an edge from its first stage to the one after its last. Group costs add and each
        group is checked and timed alone on the model's resident activations, so combining the best group found
        for every span is sound; the assembled configuration is re-timed with the round, and confirmed whole.
        This is what lets many small independent gains (an 84-group model where no single move clears GAIN)
        land together."""
        begin = start[0]['first']
        end = start[-1]['first'] + start[-1]['count']
        edges = {}
        for key, g in self.groups.items():
            if self.checks.get(key, {}).get('passed') and key in self.cost and (tf32 or plans.numerics(g['plan']) != 'tf32'):
                edges.setdefault(g['first'], []).append(g)
        distance, previous = {begin: 0.0}, {}
        for position in range(begin, end):
            if position not in distance:
                continue
            for g in edges.get(position, ()):
                after, cost = position + g['count'], distance[position] + self.cost[engine.group_key(g)]
                if after <= end and cost < distance.get(after, math.inf):
                    distance[after], previous[after] = cost, g
        if end not in distance:
            return None
        config, position = [], end
        while position != begin:
            g = previous[position]
            config.append(g)
            position = g['first']
        return config[::-1]

    def run(self, start, *, tf32, width, rounds, track, budget=None, since=None):
        """Up to `rounds` rounds; with `budget` (seconds since `since`, the process start), no round starts once the
        elapsed time plus the last round's duration would pass it (#1424: #16's 10,302-configuration rounds must end
        within one allocation, confirmation included)."""
        beam = [start]
        self.resident = list(start)
        self.evaluate(beam)
        best, stale = self.total(start), 0
        self.log.append({'track': track, 'round': 0, 'best_ms': best, 'config': start})
        print(f'[{track}] start {best:.3f} ms', flush=True)
        if best == math.inf:
            for g in start:
                check = self.checks.get(engine.group_key(g), {})
                if not check.get('passed'):
                    print(f"[{track}] baseline group {g['first']}+{g['count']} {json.dumps(g['plan'])} failed: "
                          f"{json.dumps(check)[:400]}", flush=True)
            raise SystemExit(f'[{track}] the baseline configuration does not pass')
        for r in range(1, rounds + 1):
            candidates = {config_key(c): c for c in beam}
            for config in beam:
                for _, n in neighbours(self.ex, config, tf32=tf32):
                    candidates.setdefault(config_key(n), n)
            started, lock0 = time.monotonic(), dict(R.LOCK_STATS)
            built = self.evaluate(list(candidates.values()))
            assembled = self.assemble(start, tf32=tf32)
            if assembled is not None and config_key(assembled) not in candidates:
                candidates[config_key(assembled)] = assembled
                self.evaluate([assembled])               # re-times its groups (some from earlier rounds)
            ranked = sorted(candidates.values(), key=self.total)
            beam = [c for c in ranked if self.total(c) < math.inf][:width]
            self.resident = [g for c in beam + [start] for g in c]
            self.ex.evict_workspaces(self.resident)   # only the beam's stay resident
            current = self.total(beam[0])
            stale = stale + 1 if current > best * (1 - GAIN) else 0
            best = min(best, current)
            refused = sum(1 for c in self.checks.values() if not c['passed'])
            self.log.append({'track': track, 'round': r, 'best_ms': current, 'configurations': len(candidates),
                             'new_groups': built, 'failed_groups_total': refused, 'seconds': time.monotonic() - started,
                             'lock': {k: R.LOCK_STATS[k] - lock0[k] for k in R.LOCK_STATS},
                             'beam': [{'ms': self.total(c), 'config': c} for c in beam]})
            held = R.LOCK_STATS['held_seconds'] - lock0['held_seconds']
            print(f'[{track}] round {r}: {len(candidates)} configurations, {built} new groups, best {current:.3f} ms '
                  f'({time.monotonic() - started:.0f} s, GPU phases {held:.0f} s)', flush=True)
            if stale >= 2:
                break
            if budget is not None and r < rounds:
                elapsed, last = time.monotonic() - since, time.monotonic() - started
                if elapsed + last > budget:
                    self.log.append({'track': track, 'round': r, 'budget_stop': {
                        'budget_seconds': budget, 'elapsed_seconds': elapsed, 'last_round_seconds': last}})
                    print(f'[{track}] search budget: stopping after round {r} ({elapsed:.0f} s elapsed, last round '
                          f'{last:.0f} s, budget {budget:.0f} s)', flush=True)
                    break
        return beam[0]


def bound_over_tolerance(torch, ex, group):
    """The a-priori error bound of a GEMM group over the evaluator tolerance 1e-4 + 1e-4 |exact|, worst output:
    gamma_n * sum|a b| for strict FP32 (n = K, or KS + S - 1 split-K), and the split-TF32 envelope
    (bench/kernelbench/l1/gemm/split_tf32/gemm.py) per slice plus the ordered fold of the slices."""
    from bench.kernelbench.l1.gemm.split_tf32.workload import envelope
    info, plan = ex.group_info(group), group['plan']
    if info['family'] != 'gemm':
        return None
    m, n, k = info['m'], info['n'], info['k']
    pitch = info.get('a_pitch', k)
    a = ex.region(info['a'], (m - 1) * pitch + k).as_strided((m, k), (pitch, 1)).double()
    b = ex.region(info['b'], n * k).view(n, k).double()
    exact = a @ b.t() + ex.region(info['bias'], n).double()
    tolerance = 1e-4 + 1e-4 * exact.abs()
    u = 2.0 ** -24
    gamma = lambda steps: steps * u / (1 - steps * u)
    if plan['kind'] == 'gemm_splitk' and plan['body'] == 'single' or plan['kind'] == 'gemm_rne':
        return None                               # single-pass TF32 (also RNE WGMMA): no FP32 bound; gated against torch TF32
    if plan['kind'] == 'gemm_splitk' and plan['body'] == 'split':
        s = plan['slices']
        ks = k // s
        bound = torch.zeros_like(exact)
        for q in range(s):
            norm = a[:, q * ks:(q + 1) * ks].abs() @ b[:, q * ks:(q + 1) * ks].abs().t()
            bound += envelope(norm, ks) + gamma(s + 1) * norm
    else:
        steps = k // plan['slices'] + plan['slices'] if plan['kind'] in ('gemm_splitk', 'gemm_splitk_t') else k + 1
        bound = gamma(steps) * (a.abs() @ b.abs().t() + ex.region(info['bias'], n).double().abs())
    return float((bound / tolerance).max())


BASELINES = ('eager', 'eager_tf32', 'eager_fp32', 'compile', 'compile_fp32')
# Each track is scored against PyTorch in the same arithmetic class, at its fastest: strict against eager and
# compile with TF32 off; tf32 against eager and compile with PyTorch's defaults (cuDNN TF32 convolutions) and eager
# with TF32 on everywhere (cuBLAS TF32 matmuls too). A tf32 result is a win only if it beats torch's TF32 kernels.
TRACK_BASELINES = {'strict': ('eager_fp32', 'compile_fp32'), 'tf32': ('eager', 'eager_tf32', 'compile')}
# --class-references: confirm captures and times only the track's class references (TRACK_BASELINES), not all
# five. Every headline is unchanged (it reads only those); the other speedup columns are then absent. For models
# whose five captured reference graphs and the resident executor do not fit in 80 GB together (#31: 8 GiB
# attention-weight temporaries in every graph pool).
CLASS_ONLY = False
# --pin-host-scalars (user decision 2026-11-19, #30): the eager references' per-call `torch.tensor(<Python
# scalar>, device=<cuda>)` (SwinV2: torch.tensor(1. / 0.01, device=x.device)) copies from pageable host memory,
# which CUDA graph capture refuses. HostScalarPin returns, while the eager references are captured, replayed and
# timed, one device tensor per (value, dtype, device), made by torch.tensor itself on its first call (in the
# warm-up, outside capture): the same value, dtype and ops. Confirmation first checks, outside capture, that
# eager with and without the pin gives bitwise-equal outputs.
PIN_HOST_SCALARS = False


class HostScalarPin:
    def __init__(self, torch):
        self.torch, self.original, self.cache = torch, torch.tensor, {}

    def tensor(self, data, *args, **kwargs):
        device = kwargs.get('device')
        if not args and type(data) in (int, float) and set(kwargs) <= {'device', 'dtype'} and device is not None \
                and self.torch.device(device).type == 'cuda':
            key = (type(data), data, str(kwargs.get('dtype')), str(self.torch.device(device)))
            if key not in self.cache:
                self.cache[key] = self.original(data, **kwargs)
            return self.cache[key]
        return self.original(data, *args, **kwargs)

    def __enter__(self):
        self.torch.tensor = self.tensor
        return self

    def __exit__(self, *exc):
        self.torch.tensor = self.original

    def wrap(self, call):
        def wrapped():
            with self:
                return call()
        return wrapped


@contextlib.contextmanager
def tf32_flags(torch, conv, matmul):
    saved = torch.backends.cudnn.allow_tf32, torch.backends.cuda.matmul.allow_tf32
    torch.backends.cudnn.allow_tf32, torch.backends.cuda.matmul.allow_tf32 = conv, matmul
    try:
        yield
    finally:
        torch.backends.cudnn.allow_tf32, torch.backends.cuda.matmul.allow_tf32 = saved


def torch_stage_ms(torch, ex, group):
    """PyTorch's CUDA-graph time for the group's anchor stage (a convolution or matmul, on the resident inputs)
    with TF32 off and with TF32 on everywhere; None for other anchors. The group's own time also covers its fused
    tail, so a group that beats this beats torch's kernel and its separate epilogue."""
    node = ex.nodes[group['first']]
    if node['op'] not in engine.PINNED_TF32_OPS or engine.is_persistent(group):
        return None
    # one timing per operation and operand layout (an RNN repeats each GEMM shape thousands of times)
    views = [[ex.values[a['tensor']][k] for k in ('shape', 'stride')] if isinstance(a, dict) and 'tensor' in a else a
             for a in node['args']]
    key = json.dumps([node['op'], views, node['kwargs']], sort_keys=True)
    cache = ex.__dict__.setdefault('_torch_ms', {})
    if key in cache:
        return cache[key]
    result = {}
    for name, flags in (('fp32', (False, False)), ('tf32', (True, True))):
        with tf32_flags(torch, *flags), torch.no_grad():
            result[name] = ex.time({'t': lambda: R.eager_stage(torch, node, ex.values, ex.view)})['t']
    cache[key] = result
    return result


def compare_with_torch(torch, ex, report):
    """Each group's torch time in the track's class (strict: TF32 off; tf32: TF32 on) and whether it beats it."""
    for track, t in report['tracks'].items():
        mode = 'tf32' if track == 'tf32' else 'fp32'
        for g in t['groups']:
            g['torch_ms'] = torch_stage_ms(torch, ex, g['group'])
            if g['torch_ms'] is None:
                continue
            g['beats_torch'] = g['ms'] < g['torch_ms'][mode]
            if not g['beats_torch']:
                print(f"[{track}] stage {g['group']['first']} {g['group']['plan']['kind']}: {g['ms']:.3f} ms, "
                      f"torch {mode} {g['torch_ms'][mode]:.3f} ms", flush=True)


@contextlib.contextmanager
def fp32_eager(torch):
    """Eager PyTorch with TF32 off (cuDNN convolutions and cuBLAS matmuls in FP32)."""
    saved = torch.backends.cudnn.allow_tf32, torch.backends.cuda.matmul.allow_tf32
    torch.backends.cudnn.allow_tf32 = torch.backends.cuda.matmul.allow_tf32 = False
    try:
        yield
    finally:
        torch.backends.cudnn.allow_tf32, torch.backends.cuda.matmul.allow_tf32 = saved


def measure_confirmation(torch, run, references, check_candidate, restore, *, repetitions, seed, phased):
    from bench.kernelbench.l2.common.resident import measure_model_round

    events, host, paired_kdsl = {}, {}, {}
    kdsl_events, kdsl_graph, kdsl_host = [], [], []
    phases = [{name: call} for name, call in references.items()] if phased and references else [references]
    for baselines in phases:
        if phased:
            # The preceding round has synchronized and released its captures and their outputs.
            restore()
            torch.cuda.empty_cache()
        timing = measure_model_round(torch, {'kdsl': run}, baselines, check_candidate,
                                     lambda name, output: None, lambda: None, warmups=3,
                                     repetitions=repetitions, rounds=2, seed=seed)
        phase_events = {k: v['median'] for k, v in timing['events']['summary'].items()}
        phase_host = {}
        for round_ in timing['host_synchronized_rounds']:
            for name, samples in round_['samples_ms'].items():
                phase_host.setdefault(name, []).extend(samples)
        phase_host_ms = {k: sorted(v)[len(v) // 2] for k, v in phase_host.items()}
        events.update(phase_events)
        host.update(phase_host_ms)
        if phased and baselines:
            name = next(iter(baselines))
            paired_kdsl[name] = {'graph': phase_events['graph:kdsl'], 'events': phase_events['kdsl'],
                                 'host': phase_host_ms['kdsl']}
            for round_ in timing['events']['raw']:
                kdsl_events.extend(round_['samples']['kdsl'])
                kdsl_graph.extend(round_['samples']['graph:kdsl'])
            kdsl_host.extend(phase_host['kdsl'])
    if paired_kdsl:
        events['kdsl'], events['graph:kdsl'] = median(kdsl_events), median(kdsl_graph)
        host['kdsl'] = sorted(kdsl_host)[len(kdsl_host) // 2]
    return events, host, paired_kdsl


def value_premise_label(confirmation):
    """The label of a tf32 record (#1404): what its TF32 stages assume about the words they read, and how it was
    checked. The stages' theorems hold for inputs in the declared premise; the premise is a fact about the model's
    inputs and weights, and it is declared, not proved, for intermediate activations."""
    checks = [c.get('premise_check', {}) for c in confirmation]
    return {'declared': (['finite-magnitude: |x| < 2^54', 'no-subnormal'] if lower.TF32_NO_SUBNORMAL
                         else ['finite-magnitude: |x| < 2^54']) if lower.TF32_PREMISE else [],
            'scope': 'every readable f32 buffer of every TF32 stage, intermediate activations included',
            'checked': 'at confirmation, on the words every premised stage read, on the confirmed seeds',
            'violations': sum(c.get('violations', 0) for c in checks),
            'stage_inputs_checked': [c.get('stage_inputs_checked', 0) for c in checks],
            'discharge': 'not proved for intermediate activations (future work, as #1356 did for the L2 sigmoid)'}


def premise_summary(report):
    """The confirmation record of premise_check: the premised stage inputs checked on this seed and what they held.
    A flagged view (the pre-rounded convolution's 'tf32-flagged' premise) whose flag is clear has nothing to hold
    and no max_abs; its 'not_tf32' words count as violations with the others (premise_check.violations)."""
    import premise_check
    flagged = [r for r in report if premise_check.FLAGGED in r.get('kinds', ())]
    premise = ('none: no premised stage' if not report else
               '(|x| < 2^54, no-subnormal), declared per stage' if lower.TF32_NO_SUBNORMAL else
               '|x| < 2^54, declared per stage')
    if flagged:
        premise += '; tf32-flagged (with the flag set: tf32-rna/v1 words, |x| < 2^56) on pre-rounded convolutions'
    return {'premise': premise,
            'stage_inputs_checked': len(report), 'words_checked': sum(r['words'] for r in report),
            'violations': sum(premise_check.violations(r) for r in report),
            'flagged_views': len(flagged), 'flags_set': sum(1 for r in flagged if r.get('flag_set')),
            'max_abs': max((r['max_abs'] for r in report if r['max_abs'] is not None), default=0.0),
            'stages': [{k: r.get(k) for k in ('kernel', 'family', 'argument', 'storage', 'extent', 'max_abs', 'flag_set')}
                       for r in report]}


def confirm(torch, ex, config, seeds, repetitions, track, *, phased_references=False):
    results = []
    model = ex.model
    run = ex.config_launcher(config)
    for seed in seeds:
        with R.gpu_phase('confirm'):
            torch.manual_seed(seed)
            inputs = [x.cuda() if hasattr(x, 'cuda') else x for x in ex.module.get_inputs()]
            ex.inputs = inputs
            # Both sides start from the same state (buffers such as batch-norm running statistics), run once, and
            # are compared on their outputs and on the state the model returns (record['state_after']).
            state_keys = R.state_attribute_keys(ex.values)      # state held in plain attributes (RNN hidden)
            state0 = R.snapshot_state(model, state_keys)
            ex.bind()
            # A model drawing random tensors inside forward (#35: torch.randn h0/c0): ex.bind wrote the samples eager
            # draws from the generator's current state; every reference forward restarts from that state, and compile
            # takes aten's generator (inductor's fallback_random) so its samples are eager's too.
            rng = ex.rng_state
            if rng is not None:
                import torch._inductor.config
                torch._inductor.config.fallback_random = True

            def reset_rng():
                if rng is not None:
                    torch.cuda.set_rng_state(rng)
            with torch.no_grad():
                def listed(r):
                    return list(r) if isinstance(r, (list, tuple)) else [r]

                def restore():
                    R.restore_state(model, state0, state_keys)
                    reset_rng()

                # References from the same starting state: the pinned eager model (PyTorch defaults, so cuDNN
                # convolutions in TF32: what the evaluator compares against), eager with TF32 off, and FP64.
                reset_rng()
                reference = listed(model(*inputs))
                pinned_state = R.snapshot_state(model, state_keys)
                restore()
                with fp32_eager(torch):
                    reference_fp32 = listed(model(*inputs))
                fp32_state = R.snapshot_state(model, state_keys)
                restore()
                # FP64 in place (FP32 -> FP64 -> FP32 is exact): a deepcopy would keep closures over the original
                # submodules (#44's `self.mlpf = lambda x: m.c_proj(...)`) in FP32
                model64 = model.double()
                R.restore_state(model64, state0, state_keys, convert=lambda t: t.double() if t.is_floating_point() else t)
                with (R.drawn_samples(torch, ex.record, ex.storage, torch.float64) if rng is not None
                      else contextlib.nullcontext()):
                    exact = listed(model64(*[x.double() if hasattr(x, 'is_floating_point') and x.is_floating_point() else x
                                             for x in inputs]))
                fp64_state = R.snapshot_state(model64, state_keys)
                del model64
                model.float()
                restore()
                # The compared run launches the kernels one at a time and checks the declared value premise of every
                # premised TF32 stage on the words it reads (|x| < 2^54, no-subnormal; premise_check.py, #1404): a
                # violation fails the confirmation here.
                outputs, premise_report = ex.premise_checked_run(run)
                torch.cuda.synchronize()
                ours = [o.clone() for o in outputs]

                def over_one(x, y, chunk=1 << 26):
                    # The same per-element FP64 ratio and max as one whole-tensor expression, in chunks of 2^26
                    # elements so the FP64 temporaries stay bounded (#17's outputs need 8 GiB per temporary).
                    # Chunk maxima are combined with torch.max, which propagates NaN exactly as the whole max does.
                    if x.shape != y.shape:
                        return float(((x.double() - y.double()).abs() / (1e-4 + 1e-4 * y.double().abs())).max())
                    x, y = x.reshape(-1), y.reshape(-1)
                    parts = [((x[i:i + chunk].double() - y[i:i + chunk].double()).abs()
                              / (1e-4 + 1e-4 * y[i:i + chunk].double().abs())).max()
                             for i in range(0, y.numel(), chunk)]
                    return float(torch.stack(parts).max())

                def over(a, r):
                    return max((over_one(x, y) if y.numel() else 0.0) for x, y in zip(a, r))

                errors = {'pinned': over(ours, reference), 'fp32': over(ours, reference_fp32), 'fp64': over(ours, exact),
                          'pinned_vs_fp64': over(reference, exact), 'fp32_vs_fp64': over(reference_fp32, exact)}
                ratios = [over([o], [r]) for o, r in zip(ours, reference)]
                # The state the model returns (batch-norm running statistics), ours against each reference's, and the
                # references' own against FP64: gated like the outputs (model_gate), the pinned comparison recorded.
                my_state = {name: ex.view(R.refs(tree)[0]).clone() for name, tree in ex.record.get('state_after', {}).items()}

                def state_over(a, b):
                    out = {}
                    for name in my_state:
                        # a state attribute the model keeps on the host (#41/#42's unused `self.h0`) compares on ours
                        x, y = a[name], b[name].to(a[name].device)
                        if y.dtype.is_floating_point:
                            out[name] = over([x], [y])
                        else:
                            out[name] = 0.0 if torch.equal(x.to(y.dtype).cpu(), y.cpu()) else float('inf')
                    return out
                state = state_over(my_state, pinned_state)
                state_errors = {'pinned': max(state.values(), default=0.0),
                                'fp32': max(state_over(my_state, fp32_state).values(), default=0.0),
                                'fp64': max(state_over(my_state, fp64_state).values(), default=0.0),
                                'fp32_vs_fp64': max(state_over(fp32_state, fp64_state).values(), default=0.0)}
                restore()
                allclose = {name: all(bool(torch.allclose(o, r.to(o.dtype), atol=1e-4, rtol=1e-4)) for o, r in zip(ours, refs))
                            for name, refs in (('pinned', reference), ('fp32', reference_fp32), ('fp64', exact))}
                # torch.compile(fullgraph=True) refuses nn.LSTM / nn.GRU (dynamo: "Attempted to wrap RNN, GRU, or
                # LSTM"; #35-#42): the compile references are then recorded as unavailable and the track is scored
                # and gated against the remaining references of its class.
                model_fp32 = copy.deepcopy(model)

                def restore_fp32():
                    R.restore_state(model_fp32, state0, state_keys)
                    reset_rng()
                compile_unavailable = None
                import torch._dynamo
                try:
                    compiled = torch.compile(model, fullgraph=True)
                    compiled(*inputs)                      # warm-up (compiles)
                    restore()
                    reference_compile = [r.clone() for r in listed(compiled(*inputs))]
                    restore()
                    # compile with TF32 off: its own module copy (dynamo guards on the module), compiled, warmed and
                    # run under the FP32 flags
                    with fp32_eager(torch):
                        compiled_fp32 = torch.compile(model_fp32, fullgraph=True)
                        compiled_fp32(*inputs)
                        restore_fp32()
                        reference_compile_fp32 = [r.clone() for r in listed(compiled_fp32(*inputs))]
                    restore_fp32()
                except torch._dynamo.exc.Unsupported as error:
                    compile_unavailable = str(error).splitlines()[0]
                    print('compile unavailable:', compile_unavailable, flush=True)
                    torch._dynamo.reset()
                    restore()
                    restore_fp32()
                    compiled = compiled_fp32 = reference_compile = reference_compile_fp32 = None
                if compile_unavailable is None:
                    errors.update({'compile': over(ours, reference_compile), 'compile_vs_fp64': over(reference_compile, exact),
                                   'compile_fp32': over(ours, reference_compile_fp32),
                                   'compile_fp32_vs_fp64': over(reference_compile_fp32, exact)})
                    for name, refs in (('compile', reference_compile), ('compile_fp32', reference_compile_fp32)):
                        allclose[name] = all(bool(torch.allclose(o, r, atol=1e-4, rtol=1e-4)) for o, r in zip(ours, refs))
                # eager with TF32 on for matmuls and convolutions: the tf32 track's model gate is relative to its error
                restore()
                with torch.no_grad(), tf32_flags(torch, True, True):
                    reference_tf32 = [r.clone() for r in listed(model(*inputs))]
                tf32_state = R.snapshot_state(model, state_keys)
                restore()
                state_errors['eager_tf32_vs_fp64'] = max(state_over(tf32_state, fp64_state).values(), default=0.0)
                state_errors['eager_tf32'] = max(state_over(my_state, tf32_state).values(), default=0.0)
                errors.update({'eager_tf32': over(ours, reference_tf32), 'eager_tf32_vs_fp64': over(reference_tf32, exact)})

                def check_candidate(name, replay):
                    if replay is not None:
                        for o in outputs:
                            R.poison(torch, o)    # strided outputs too (#31: stride 256 in the last dimension)
                        replay()
                    torch.cuda.synchronize()
                    if not all(torch.equal(o, r) for o, r in zip(outputs, ours)):
                        raise AssertionError('graph replay differs from the first run')

                def eager_fp32():
                    with fp32_eager(torch):
                        return model(*inputs)

                def eager_tf32():
                    with tf32_flags(torch, True, True):
                        return model(*inputs)

                def compile_fp32():
                    with fp32_eager(torch):
                        return compiled_fp32(*inputs)

                # The references are reduced to errors and allclose flags above; release them (FP64 `exact` is
                # twice the outputs) so timing fits alongside the resident model (#17 ran out of memory here).
                del reference, reference_fp32, exact, reference_compile, reference_compile_fp32, reference_tf32
                torch.cuda.empty_cache()
                references = {'eager': lambda: model(*inputs), 'eager_tf32': eager_tf32, 'eager_fp32': eager_fp32,
                              'compile': lambda: compiled(*inputs), 'compile_fp32': compile_fp32}
                if compile_unavailable is not None:
                    del references['compile'], references['compile_fp32']
                if CLASS_ONLY:
                    references = {k: v for k, v in references.items() if k in TRACK_BASELINES[track]}
                if state_keys:
                    # A forward that rebinds a state attribute (VanillaRNN: `self.hidden = ...`) frees the tensor a
                    # captured graph writes into (`self.hidden.copy_(initial_hidden)`), so replays write freed memory.
                    # Each timed reference first points its module's attributes at one persistent device tensor per
                    # module; the call then overwrites it exactly as the model does. Models without state attributes
                    # keep their callables unwrapped.
                    device = inputs[0].device
                    persistent = {id(m): {key: state0[key].to(device).clone() for key in state_keys}
                                  for m in (model, model_fp32)}

                    def pinned(m, call):
                        def wrapped():
                            for key, tensor in persistent[id(m)].items():
                                R.set_state_attribute(m, key, tensor)
                            return call()
                        return wrapped
                    references = {name: pinned(model_fp32 if name == 'compile_fp32' else model, call)
                                  for name, call in references.items()}
                pin_check = None
                if PIN_HOST_SCALARS:
                    pin = HostScalarPin(torch)
                    for name in [n for n in references if n.startswith('eager')]:
                        restore()
                        with torch.no_grad():
                            plain = [r.clone() for r in listed(references[name]())]
                        restore()
                        with torch.no_grad(), pin:
                            pinned_out = [r.clone() for r in listed(references[name]())]
                        same = len(plain) == len(pinned_out) and all(
                            a.dtype == b.dtype and a.shape == b.shape and bool(torch.equal(a, b)) for a, b in zip(plain, pinned_out))
                        pin_check = dict(pin_check or {}, **{name: same})
                        if not same:
                            raise AssertionError(f'{name}: eager with the host-scalar pin is not bitwise eager without it')
                        del plain, pinned_out
                    restore()
                    pin_check['pinned_scalars'] = [list(map(str, k)) for k in pin.cache]
                    references = {name: pin.wrap(call) if name.startswith('eager') else call
                                  for name, call in references.items()}
                events, host, paired_kdsl = measure_confirmation(
                    torch, run, references, check_candidate, restore, repetitions=repetitions, seed=seed,
                    phased=phased_references)
                restore()

            def ratio(baseline, scope, measurements, prefix=''):
                denominator = paired_kdsl[baseline][scope] if phased_references else measurements[prefix + 'kdsl']
                return round(measurements[prefix + baseline] / denominator, 4)

            results.append({'seed': seed, 'allclose': allclose, 'error_over_tolerance': ratios, 'errors': errors,
                            'state_error_over_tolerance': max(state.values(), default=0.0),
                            'state_within_tolerance': all(v <= 1.0 for v in state.values()),
                            'state_errors': state_errors,
                            'guards_intact': all(bool(torch.all(raw[:R.GUARD] == R.POISON)) and
                                                 bool(torch.all(raw[-R.GUARD:] == R.POISON)) for raw in ex.raw.values()),
                            'events_ms': events, 'host_ms': host,
                            'compile_unavailable': compile_unavailable,
                            'references_timed': sorted(references),
                            'host_scalar_pin': pin_check,
                            'speedup': {
                                'graph': {b: ratio(b, 'graph', events, 'graph:') for b in BASELINES if b in events},
                                'events': {b: ratio(b, 'events', events) for b in BASELINES if b in events},
                                'host': {b: ratio(b, 'host', host) for b in BASELINES if b in host}}})
            if phased_references:
                results[-1]['phased_reference_kdsl_ms'] = paired_kdsl
            results[-1]['premise_check'] = premise_summary(premise_report)
            speedup = results[-1]['speedup']
            # Report the smallest speedup over a reference in the track's arithmetic class, per scope.
            results[-1]['headline'] = {scope: {'against': min((b for b in TRACK_BASELINES[track] if b in values),
                                                              key=lambda b: values[b]),
                                               'speedup': min(values[b] for b in TRACK_BASELINES[track] if b in values)}
                                       for scope, values in speedup.items()}
            print('confirm', track, seed, 'headline', json.dumps(results[-1]['headline']), json.dumps(speedup), 'allclose', allclose,
                  json.dumps({k: round(v, 4) for k, v in errors.items()}), flush=True)
    return results


FALLBACKS = 8


# Model gate tiers (DESIGN.md, "Numerical tracks"): the evaluator's 1e-4/1e-4 tolerance ('tight'), or
# KernelBench's own 1e-2/1e-2 ('loose': accepted and reported as such). Errors are recorded over the 1e-4
# tolerance; atol and rtol both scale by 100, so the 1e-2 test is an error of at most 100 over 1e-4.
TIERS = (('tight', 1.0), ('loose', 100.0))
# The references in each track's class: PyTorch with TF32 off in strict, with TF32 on (matmuls and convolutions)
# in tf32. FP64 is recorded for every result; it gates only a result beyond the loose tier from its class
# (fp64_valid): PyTorch's own arithmetic is far from FP64 where long TF32 chains or deep training-mode batch norm
# amplify rounding (#1/#2 TF32 1.2-1.4x, #10 FP32 2.1-2.3x).
CLASS_REFERENCES = {'strict': ('fp32', 'compile_fp32'), 'tf32': ('eager_tf32',)}
STATE_REFERENCES = {'strict': ('fp32',), 'tf32': ('eager_tf32',)}
# The same-class torch result's own error against FP64 (errors and state_errors keys), per track (#1470).
FP64_REFERENCES = {'strict': 'fp32_vs_fp64', 'tf32': 'eager_tf32_vs_fp64'}


def class_tier(confirmation, track='strict'):
    """The tightest tier at which, on every seed, the outputs and the returned state (batch-norm running
    statistics) are allclose to every same-class reference, with guards intact; None when none holds."""
    def worst(c):
        out = max(c['errors'][k] for k in CLASS_REFERENCES[track] if k in c['errors'])   # compile may be unavailable
        state = max((c['state_errors'].get(k, 0.0) for k in STATE_REFERENCES[track]), default=0.0) \
            if 'state_errors' in c else 0.0
        return max(out, state)
    if not all(c['guards_intact'] for c in confirmation):
        return None
    error = max(worst(c) for c in confirmation)
    return next((name for name, limit in TIERS if error <= limit), None)


def fp64_tight(confirmation):
    """User decision, 2026-11-19 (DESIGN.md, Decisions): a tf32 result is also tight when, on every seed, its
    outputs and returned state are (a) no further from FP64 than torch eager TF32's own (errors['fp64'] <=
    errors['eager_tf32_vs_fp64'], and the same for state_errors, all over the 1e-4/1e-4 tolerance) and (b) within
    the 1e-4 tolerance of FP64 (errors['fp64'] <= 1, state likewise)."""
    for c in confirmation:
        e, s = c['errors'], c.get('state_errors', {})
        if 'fp64' not in e or 'eager_tf32_vs_fp64' not in e:
            return False
        if not (e['fp64'] <= e['eager_tf32_vs_fp64'] and e['fp64'] <= 1.0):
            return False
        sf, st = s.get('fp64', 0.0), s.get('eager_tf32_vs_fp64', 0.0)
        if not (sf <= st and sf <= 1.0):
            return False
    return True


def fp64_valid(confirmation, track='strict', checks=None):
    """User decision, 2026-11-29 (#1470; DESIGN.md, Decisions): FP64 dominance. A result is valid when, on every
    seed, the guards are intact, every searched group passed its check, and both its outputs and its returned state
    are at least as close to FP64 as the same-class torch result's (FP64_REFERENCES: eager FP32 in strict, eager TF32
    in tf32), all over the 1e-4/1e-4 tolerance with a floor of 1 (the tolerance itself), so differences below 1e-4
    never fail it:
      errors['fp64'] <= max(1, errors[ref]),  state_errors['fp64'] <= max(1, state_errors[ref])  (state: 0 if absent).
    Our own errors must also be finite: a NaN or an overflow is never valid, whatever torch's error is. `checks` are
    the selected groups' search checks; None when the caller vouches for them (a searched configuration is made of
    passing groups only: Search.total is inf otherwise)."""
    ref = FP64_REFERENCES[track]
    if not confirmation or (checks is not None and not all(c.get('passed') for c in checks)):
        return False
    for c in confirmation:
        e, s = c['errors'], c.get('state_errors', {})
        if not c['guards_intact'] or 'fp64' not in e or ref not in e:
            return False
        if not (math.isfinite(e['fp64']) and e['fp64'] <= max(1.0, e[ref])):
            return False
        sf = s.get('fp64', 0.0)
        if not (math.isfinite(sf) and sf <= max(1.0, s.get(ref, 0.0))):
            return False
    return True


def tier_rule(confirmation, track='strict', checks=None):
    """(tier, rule): the class tier, except
    - a tf32 result valid at 1e-2 that fp64_tight admits is 'tight' by rule 'fp64' (the label only);
    - a result beyond the loose tier from its class (class_tier None) that fp64_valid admits is valid at tier
      'fp64' by rule 'fp64' (#1470): validity by FP64 dominance, never 'tight';
    rule 'class' otherwise."""
    tier = class_tier(confirmation, track)
    if track == 'tf32' and tier == 'loose' and fp64_tight(confirmation):
        return 'tight', 'fp64'
    if tier is None and fp64_valid(confirmation, track, checks):
        return 'fp64', 'fp64'
    return tier, 'class'


def model_tier(confirmation, track='strict', checks=None):
    return tier_rule(confirmation, track, checks)[0]


def model_gate(confirmation, track='strict', checks=None):
    return model_tier(confirmation, track, checks) is not None


def group_checks(search, report, track, config):
    """The search checks of config's groups, for fp64_valid: the search's own, or (--confirm-only, no search) the
    ones the saved report lists for the track; None when the report lists none."""
    if search is not None:
        return [search.checks.get(engine.group_key(g), {'passed': False}) for g in config]
    saved = {engine.group_key(e['group']): e['check'] for e in report['tracks'].get(track, {}).get('groups', [])}
    return [saved.get(engine.group_key(g), {'passed': False}) for g in config] if saved else None


LEVEL = {'ordered': 0, 'reordered': 1, 'tf32': 2}
WGMMA_KINDS = ('gemm_rne', 'bmm_rne', 'bmm_tn_rne', 'conv_1x1_rne', 'conv_wgmma')  # wgmma_rne / family_bmm / family_conv (h100@v0, #1426, #1427)


def wgmma_group(g):
    return any(kind in json.dumps(g['plan']) for kind in WGMMA_KINDS)


def wgmma_report(search):
    """Every Hopper WGMMA group the search built (#1426): its check (or refusal) and time, against the fastest
    passing non-WGMMA group over the same stages (the bottleneck table of DESIGN.md "Issue #1426")."""
    best = {}
    for key, g in search.groups.items():
        if not wgmma_group(g) and search.checks.get(key, {}).get('passed') and key in search.cost:
            span = (g['first'], g['count'])
            best[span] = min(best.get(span, (math.inf, None)), (search.cost[key], g['plan']), key=lambda t: t[0])
    rows = []
    for key, g in search.groups.items():
        if wgmma_group(g):
            check = search.checks.get(key, {})
            other = best.get((g['first'], g['count']))
            rows.append({'group': g, 'passed': check.get('passed'), 'error': check.get('error'),
                         'ms': search.cost.get(key), 'other_ms': other[0] if other else None,
                         'other_plan': other[1] if other else None})
    return rows


def level(g):
    """How far a group's arithmetic is from the construction's: single-pass TF32 above the other tf32 plans
    (3xTF32, TF32 conv), then strict reorderings (split-K, Winograd), then the construction order."""
    if g['plan'].get('kind') == 'gemm_splitk' and g['plan'].get('body') == 'single' or g['plan'].get('kind') == 'gemm_rne':
        return 3
    return LEVEL[plans.numerics(g['plan'])]


def fallbacks(report, track, failed, last_resorts, search):
    """Configurations to confirm after `failed` misses the model gate, cheapest first. Each replacement swaps a
    group for the passing group over the same stages with the lowest arithmetic level below it that adds the
    least time (single-pass TF32 GEMM -> 3xTF32 -> strict reorderings -> the construction order). Per-group
    gates pass while composed errors can still miss the model gate: #1 at K = 16384, #10's 101 layers of
    reordered convolutions through training-mode batch norm. Steps replace 1, 2, 4, ... groups, so a deep model
    needs few confirmations; then the last resorts (the strict configuration, the construction baseline)."""
    def replacement(g):
        best = None
        for key, h in search.groups.items():
            if (h['first'], h['count']) == (g['first'], g['count']) and level(h) < level(g) and \
                    search.checks.get(key, {}).get('passed') and key in search.cost:
                rank = (level(h), search.cost[key])
                if best is None or rank < best[0]:
                    best = (rank, h)
        return None if best is None else best[1]

    current, steps, batch = list(failed), [], 1
    while len(steps) < FALLBACKS:
        swaps = []
        for i, g in enumerate(current):
            h = replacement(g)
            if h is not None:
                swaps.append((level(g), search.cost[engine.group_key(h)] - search.cost[engine.group_key(g)], i, h))
        if not swaps:
            break
        swaps.sort(key=lambda t: (-t[0], t[1]))         # the furthest arithmetic first, then the cheapest swap
        current = list(current)
        for _, _, i, h in swaps[:batch]:
            current[i] = h
        steps.append(current)
        batch *= 2
    seen = {config_key(c) for c in steps} | {config_key(failed)}
    tail = []
    for c in last_resorts:
        if config_key(c) not in seen:
            seen.add(config_key(c))
            tail.append(c)
    return steps + tail


def saved_report(ex, report):
    """A saved beam.json report on ex's stages. A report without dead-stage elimination (no 'rewrites' entry: saved
    before #1377, or with KCERT_L3_DEAD=0) lists the dead stages too: each track's configuration and groups lose the
    groups of dead stages only and the later groups move down (engine.Executor.remap_dead); the dropped groups are
    kept under 'dead_groups' and search_ms loses their times. A report whose stages were made with another residual
    sink (#1522, 'sunk', KCERT_L3_RESIDUAL_ONEPASS) is refused: its groups name other stage positions. Mutates and
    returns the report."""
    sunk = report.get('rewrites', {}).get('sunk', 0)
    if sunk != ex.rewrites.get('sunk', 0):
        raise SystemExit(f"the saved configuration moved {sunk} normalization stages to their residual joins and this "
                         f"executor {ex.rewrites.get('sunk', 0)} (KCERT_L3_RESIDUAL_ONEPASS)")
    saved = report.get('rewrites', {}).get('dead', 0)
    if saved == ex.rewrites['dead']:
        return report
    if saved:
        raise SystemExit(f"the saved configuration dropped {saved} dead stages and this executor {ex.rewrites['dead']}"
                         ' (KCERT_L3_DEAD)')
    for t in report['tracks'].values():
        mapped = ex.remap_dead(t['config'])
        t['dead_groups'] = [g for g, m in zip(t['config'], mapped) if m is None]
        t['config'] = [m for m in mapped if m is not None]
        if 'groups' in t:
            entries = t['groups']
            mapped = ex.remap_dead([e['group'] for e in entries])
            dead_ms = sum(e['ms'] for e, m in zip(entries, mapped) if m is None)
            t['groups'] = [dict(e, group=m) for e, m in zip(entries, mapped) if m is not None]
            if 'search_ms' in t:
                t['search_ms_with_dead'], t['search_ms'] = t['search_ms'], t['search_ms'] - dead_ms
    report['rewrites'] = dict(ex.rewrites, remapped_from={'dead': saved})
    return report


def stamp(report):
    """The compiler and target every number in the report came from (#1424: record the sealed compiler's SHA-256
    with every confirmation). A --confirm-only run keeps the search's stamp under 'search_compiler' when it differs."""
    from runtime.file_digest import file_sha256
    from bench.common import target as bench_target
    current = {'executable_sha256': file_sha256(R.EXECUTABLE), 'profile': bench_target.PROFILE}
    if report.get('compiler') not in (None, current):
        report.setdefault('search_compiler', report['compiler'])
    report['compiler'] = current
    return report


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--problem', type=int, required=True)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--width', type=int, default=4)
    parser.add_argument('--rounds', type=int, default=8)
    parser.add_argument('--seeds', type=int, nargs='+', default=[1907, 1234])
    parser.add_argument('--repetitions', type=int, default=20)
    parser.add_argument('--strict-from', type=Path, default=None,
                        help="take the strict track's configuration from an earlier search's beam.json (re-checked "
                             "and re-timed here, not searched) and search only the tf32 track from it")
    parser.add_argument('--tracks', nargs='+', default=['strict', 'tf32'], choices=['strict', 'tf32'],
                        help='search and confirm only these tracks (tf32 starts from the strict result)')
    parser.add_argument('--start', type=Path, default=None,
                        help="search each track from that track's configuration in an earlier search's beam.json "
                             "(re-checked and re-timed here) instead of the baseline and the strict result")
    parser.add_argument('--confirm-only', action='store_true',
                        help="confirm the configurations of an earlier search's beam.json (no search)")
    parser.add_argument('--pin-host-scalars', action='store_true',
                        help='eager references: per-call host scalars as device constants (HostScalarPin, #30)')
    parser.add_argument('--class-references', action='store_true',
                        help="time only the track's class references in confirmation (CLASS_ONLY)")
    parser.add_argument('--phased-references', action='store_true',
                        help='time KDSL against one confirmed reference at a time, releasing captures between phases')
    parser.add_argument('--budget-minutes', type=float, default=None,
                        help='search budget: start no round once the elapsed time (from process start) plus the last '
                             "round's duration would exceed it; the best configuration so far is then confirmed")
    args = parser.parse_args()
    global CLASS_ONLY, PIN_HOST_SCALARS
    CLASS_ONLY = args.class_references
    PIN_HOST_SCALARS = args.pin_host_scalars
    args.output.mkdir(parents=True, exist_ok=True)
    path = args.output / 'beam.json'
    import torch
    with R.gpu_phase('init'):
        torch.cuda.init()
    started = time.monotonic()
    budget = None if args.budget_minutes is None else 60.0 * args.budget_minutes
    ex = engine.Executor(torch, args.problem, jobs=int(os.environ.get('KCERT_L3_JOBS', '8')))   # parallel kernel builds
    # No lock around the search: each GPU phase (references, a round's checks and timing, torch comparisons,
    # confirmation) takes it itself (runner.gpu_phase), and builds run outside it.
    # --confirm-only checks no group: its baseline run only fills the activations (compare_with_torch reads them),
    # which leaves room for the confirmation's FP64 reference model (#31: 36 GiB of FP64 attention temporaries)
    ex.fill_references(checks=not args.confirm_only)
    if args.confirm_only:
        report = saved_report(ex, json.loads(path.read_text()))
        configs = {track: t['config'] for track, t in report['tracks'].items() if track in args.tracks}
        with R.gpu_phase('compare'):
            compare_with_torch(torch, ex, report)
        search = None                        # no fallbacks without the search's group timings
    else:
        log = []
        search = Search(ex, log)
        if args.strict_from is not None:
            strict = saved_report(ex, json.loads(args.strict_from.read_text()))['tracks']['strict']['config']
            search.evaluate([strict])
            if search.total(strict) == math.inf:
                raise SystemExit('the --strict-from configuration does not pass here')
            log.append({'track': 'strict', 'round': 0, 'best_ms': search.total(strict), 'config': strict,
                        'from': str(args.strict_from)})
        elif args.start is not None:
            start = saved_report(ex, json.loads(args.start.read_text()))['tracks']
            # --tracks tf32: the strict configuration is re-checked and re-timed (the fallbacks' last resort) but
            # not searched
            strict = search.run(start['strict']['config'], tf32=False, width=args.width,
                                rounds=args.rounds if 'strict' in args.tracks else 0, track='strict',
                                budget=budget, since=started)
        else:
            # KCERT_L3_PERSISTENT_START=1 (#1423): start from the baseline with every RNN layer persistent
            persistent = persistent_start(ex) if os.environ.get('KCERT_L3_PERSISTENT_START') == '1' else None
            strict = search.run(persistent or ex.baseline(), tf32=False, width=args.width, rounds=args.rounds,
                                track='strict', budget=budget, since=started)
        configs = {'strict': strict}
        if 'tf32' in args.tracks:
            tf32_start = start['tf32']['config'] if args.start is not None and 'tf32' in start else strict
            configs['tf32'] = search.run(tf32_start, tf32=True, width=args.width, rounds=args.rounds, track='tf32',
                                         budget=budget, since=started)
        report = {'problem': args.problem, 'rewrites': ex.rewrites, 'log': log, 'checks': search.checks, 'tracks': {}}
        if ex.persistent or ex.persistent_refused:
            report['persistent'] = {'layers': {str(f): {k: v for k, v in layer.items() if k != 'info'}
                                               for f, layer in ex.persistent.items()},
                                    'refused': ex.persistent_refused}
        if any(wgmma_group(g) for g in search.groups.values()):
            report['wgmma'] = wgmma_report(search)
        if args.strict_from:
            report['strict_from'] = str(args.strict_from)
        if args.start:
            report['start'] = str(args.start)
        if budget is not None:
            report['search_budget_seconds'] = budget
        with R.gpu_phase('report'):
            for track, config in configs.items():
                report['tracks'][track] = {
                    'config': config, 'search_ms': search.total(config),
                    'groups': [{'group': g, 'check': search.checks[engine.group_key(g)],
                                'ms': search.cost[engine.group_key(g)],
                                'bound_over_tolerance': bound_over_tolerance(torch, ex, g)} for g in config]}
            compare_with_torch(torch, ex, report)
        report['lock'] = {'search': dict(R.LOCK_STATS), 'search_seconds': time.monotonic() - started}
        # saved before confirmation: a failed confirmation is retried with --confirm-only, without a search
        path.write_text(json.dumps(stamp(report), indent=1, default=str) + '\n')
    # Load every track before captures consume resident memory (#31).
    for config in configs.values():
        ex.load_all(ex.config_kernels(config, allocate=False))
    if search is not None:
        last_resorts = [configs['strict'], ex.baseline()]
        if args.strict_from or 'strict' not in args.tracks:
            del configs['strict'], report['tracks']['strict']
    for track, config in configs.items():
        confirmation = confirm(torch, ex, config, args.seeds, args.repetitions, track,
                               phased_references=args.phased_references)
        ex.bind()
        checks = group_checks(search, report, track, config)
        if not model_gate(confirmation, track, checks) and search is not None:
            # The per-group gates pass but the composed outputs miss the model gate (FP64, eager FP32, compile FP32):
            # confirm the next fastest distinct configurations the search visited, then the strict configuration.
            tried = [{'config': config, 'errors': [c['errors'] for c in confirmation]}]
            first = confirmation
            for alternative in fallbacks(report, track, config, last_resorts, search):
                confirmation = confirm(torch, ex, alternative, args.seeds, args.repetitions, track,
                                       phased_references=args.phased_references)
                ex.bind()
                checks = group_checks(search, report, track, alternative)
                if model_gate(confirmation, track, checks):
                    with R.gpu_phase('report'):
                        report['tracks'][track].update(
                            config=alternative, search_ms=search.total(alternative), groups=[
                                {'group': g, 'check': search.checks[engine.group_key(g)],
                                 'ms': search.cost[engine.group_key(g)],
                                 'bound_over_tolerance': bound_over_tolerance(torch, ex, g)} for g in alternative])
                    break
                tried.append({'config': alternative, 'errors': [c['errors'] for c in confirmation]})
            else:
                confirmation = first                     # none passes: the report keeps the searched config's
                checks = group_checks(search, report, track, config)
            report['tracks'][track]['model_gate_fallbacks'] = tried
        report['tracks'][track]['confirmation'] = confirmation
        if track == 'tf32':
            report['tracks'][track]['value_premise'] = value_premise_label(confirmation)
        tier, rule = tier_rule(confirmation, track, checks)
        report['tracks'][track]['model_gate'] = tier is not None
        report['tracks'][track]['model_tier'] = tier
        report['tracks'][track]['model_tier_rule'] = rule
        report['lock'] = dict(report.get('lock', {}), total=dict(R.LOCK_STATS), seconds=time.monotonic() - started)
        path.write_text(json.dumps(stamp(report), indent=1, default=str) + '\n')
    for track, t in report['tracks'].items():
        print(track, f"{t['search_ms']:.3f} ms", 'headline', json.dumps([c['headline'] for c in t['confirmation']]),
              json.dumps([c['speedup'] for c in t['confirmation']]))


if __name__ == '__main__':
    main()
