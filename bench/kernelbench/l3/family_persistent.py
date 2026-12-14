"""Checked persistent LSTM / GRU layers (issue #1423, W3 of #1062; extensions.py interface, group plans).

A recorded `nn.LSTM` / `nn.GRU` layer is, after the input-projection hoist (lower.hoist_input_projections), per
direction: one hoisted addmm gx = X W_ih^T + b_ih over all timesteps, then per timestep the recurrent addmm
gh = h W_hh^T + b_hh and the cell's elementwise stages (family_cell fuses them), then a stack of the step outputs
(and for a bidirectional layer a cat of the two directions' stacks). A *persistent group* replaces every stage of
one layer, both directions included, by:

1. the layer's input projection as ONE addmm (fused_projection; b3's own form): rows time-major from the shared
   input A (a copy into a workspace when A is batch-major, as the batch-first LSTMs' x is), the directions' W_ih and
   b_ih side by side (packed by cats into workspaces when bidirectional), writing gx straight in the terminal's
   layout gx[t][b][d][gate*H + j] (into the hoist storage when unidirectional), with its own GEMM plan
   (plan['projection'], searched by the GEMM family's moves); every gx word is the hoisted stage's FP32 dot;
2. for a bidirectional layer, the two directions' W_hh and b_hh (and initial states, unless adjacent) packed by cats
   into workspaces;
3. the checked terminal of study/compiler_requests/rnn-persistent (b3_source) with `loop.persistent_rnn
   [units, groups, threads]`: one cooperative launch (runtime.launch.cooperative) for the whole layer, writing
   the layer's sequence straight into the record's sequence storage (the stack's, or the cat's when bidirectional)
   and h_n / c_n into the storages of the last step's h / c when those are read later, else into workspaces;
4. for a bidirectional layer, copies of h_n / c_n into the two directions' last-step storages that are read later.

Every word a later stage or the model reads from the layer's storages is one of: the sequence storage, a
direction's last h, a direction's last c (LSTM). `find` proves this from the record (storage level: every
storage written in the span and touched after it, or returned / bound by the model, must be one of those) and
refuses the layer otherwise. Words that nothing reads after the span (per-step gate buffers, intermediate h / c,
a bidirectional layer's per-direction stacks) keep stale words, as for family_cell.

Numerics: the terminal folds each dot in `slices` partial sums (and the hoisted projection may use a reordered
GEMM plan): 'reordered', checked within allclose(1e-4, 1e-4) of the strict baseline's words in every live region
(engine.check_persistent); the GRU's unused c0 / c_n ABI workspaces are checked untouched.

Plan: {'kind': 'persistent_rnn', 'units': U, 'groups': G, 'threads': T, 'slices': S, 'projection': gemm plan}. The start (units, groups, threads, slices) is START, overridden for a
process by KCERT_L3_RNN_PLAN (JSON, e.g. '{"slices": 2}' or '{"35": {"slices": 2}}'); per profile and problem
by PER_PROFILE (the GH200 W2 screen's best). KCERT_L3_PERSISTENT=0 turns the
family off (no persistent move is offered; saved persistent groups are refused).
"""
from __future__ import annotations

import importlib.util
import json
import math
import os
import re
import sys
from pathlib import Path

import lower

FAMILY = 'persistent_rnn'
KINDS = {'persistent_rnn'}
TAIL_OPS = set()
LOWERINGS = {}
GROUP_PLANS = True           # plans.plan_moves dispatches on the plan kind
ENABLED = os.environ.get('KCERT_L3_PERSISTENT', '1') != '0'
# Moves (GH200 W2 screen, #1423: units 1, and units 2 on a bidirectional layer, exceed the 132-SM co-residency;
# threads 128 with groups 2 is refused by the compiler); a refused or non-co-resident schedule fails its build.
UNITS = (2, 4)
GROUPS = (1, 2, 5, 10)
THREADS = (256, 384, 512)
SLICES = (2, 4, 8)
START = {'units': 4, 'groups': 2, 'threads': 256, 'slices': 4}
# Start with the GH200 W2 graph results and the A100 a100-rnn-reconfirm archive winners.
# The A100 unidirectional GRUs (#39 and #40) use START, including four slices.
_LSTM_UNI, _BIDIR, _GRU_UNI = ({'units': 2, 'groups': 10, 'threads': 256, 'slices': 2},
                               {'units': 4, 'groups': 5, 'threads': 256, 'slices': 2},
                               {'units': 2, 'groups': 5, 'threads': 256, 'slices': 4})
PER_PROFILE = {
    'h100@v0': {35: _LSTM_UNI, 36: _LSTM_UNI, 37: _LSTM_UNI, 38: _BIDIR, 39: _GRU_UNI, 40: _GRU_UNI, 41: _BIDIR,
                42: _BIDIR},
    'a100@v0': {
        **{p: {'groups': 5, 'slices': 2} for p in (35, 36, 37)},
        **{p: {'slices': 8} for p in (38, 41, 42)},
    },
}
PASS = 'loop.persistent_rnn'
LABEL = re.compile(r'parameter:(?P<module>[\w.]+)\.bias_(?P<which>hh|ih)_l(?P<layer>\d+)(?P<reverse>_reverse)?$')
STACK = 'aten.stack.default'
CAT = 'aten.cat.default'

_B3 = None


def b3_source(*args, **kwargs):
    """study/compiler_requests/rnn-persistent/b3_source.py (loaded once; its `lower` import is this process's)."""
    global _B3
    if _B3 is None:
        sys.modules.setdefault('bench.kernelbench.l3.lower', lower)
        path = Path(__file__).resolve().with_name('b3_source.py')
        spec = importlib.util.spec_from_file_location('b3_source', path)
        _B3 = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(_B3)
    return _B3.b3_source(*args, **kwargs)


class Refused(ValueError):
    pass


# ------------------------------------------------------------------------------------------------ the record

def _views(node, values):
    import family_cell
    return family_cell.node_views(node, values)


def _written(node, values):
    import family_cell
    out = []
    for member in family_cell.elementary(node):
        out += lower._written_storages(member, values)
    return set(out)


def _tensor(values, arg):
    if not (isinstance(arg, dict) and 'tensor' in arg):
        raise Refused(f'not a tensor argument: {arg!r}')
    return values[arg['tensor']]


def _contiguous_rows(v, rows, cols):
    return list(v['shape']) == [rows, cols] and (list(v['stride']) == [cols, 1] or rows == 1)


def _label(values, arg):
    if not (isinstance(arg, dict) and 'tensor' in arg):
        return None
    m = LABEL.match(values[arg['tensor']].get('label') or '')
    return m


def find(ex):
    """{first stage: layer facts} for every RNN layer of the executor's record that a persistent group can
    replace; layers it cannot are listed under ex.persistent_refused {(module, layer): reason}."""
    seq, nodes, values = ex.sequence, ex.nodes, ex.values
    rec, hoists = {}, {}
    for i, node in enumerate(nodes):
        if node['op'] != 'aten.addmm.default' or len(node['args']) != 3:
            continue
        m = _label(values, node['args'][0])
        if m is None:
            continue
        key = (m['module'], int(m['layer']), 1 if m['reverse'] else 0)
        if m['which'] == 'hh':
            rec.setdefault(key, []).append(i)
        elif str(node['index']).startswith('hoist:'):
            if key in hoists:
                hoists[key] = None             # two hoists for one direction: not the recorded layout
            else:
                hoists[key] = i
        else:
            hoists[key] = None                 # an un-hoisted per-step projection
    layers, refused = {}, {}
    if not rec:
        ex.persistent_refused = {}
        return layers
    touched_after = _Touch(seq, nodes, values)
    protected = ex.protected_storages()
    for module, layer in sorted({(k[0], k[1]) for k in rec}):
        try:
            facts = _layer(ex, module, layer, rec, hoists, touched_after, protected)
        except Refused as error:
            refused[(module, layer)] = str(error)
            continue
        layers[facts['first']] = facts
    ex.persistent_refused = {f'{m}.l{l}': r for (m, l), r in refused.items()}
    # spans must not overlap
    ends = sorted((f['first'], f['first'] + f['count']) for f in layers.values())
    for (a0, a1), (b0, b1) in zip(ends, ends[1:]):
        if b0 < a1:
            raise lower.Unsupported(FAMILY, f'overlapping layer spans {a0}+{a1 - a0} and {b0}+{b1 - b0}')
    return layers


class _Touch:
    """Stage indices touching each storage (record stage storages and node views)."""

    def __init__(self, seq, nodes, values):
        self.by_storage = {}
        for i, (stage, node) in enumerate(zip(seq, nodes)):
            names = set(stage['storages']) | {v['storage'] for v in _views(node, values)}
            for s in names:
                self.by_storage.setdefault(s, []).append(i)

    def after(self, storage, end):
        return any(i > end for i in self.by_storage.get(storage, ()))


def _layer(ex, module, layer, rec, hoists, touched, protected):
    seq, nodes, values = ex.sequence, ex.nodes, ex.values
    dirs = 2 if (module, layer, 1) in rec else 1
    keys = [(module, layer, d) for d in range(dirs)]
    if any(hoists.get(k) is None for k in keys):
        raise Refused('a direction without exactly one hoisted input projection')
    hoist_at = {d: hoists[k] for d, k in enumerate(keys)}
    a = {d: sorted(rec[k]) for d, k in enumerate(keys)}
    steps = len(a[0])
    if steps < 3 or any(len(a[d]) != steps for d in a):
        raise Refused(f'{steps} recurrent steps')
    first_node = nodes[a[0][0]]
    bias0, h_in, w_t = (_tensor(values, x) for x in first_node['args'])
    batch, hidden = h_in['shape']
    gh = bias0['shape'][0]
    if gh % hidden or gh // hidden not in (3, 4):
        raise Refused(f'gate width {gh} for hidden {hidden}')
    gates = gh // hidden
    kind = 'lstm' if gates == 4 else 'gru'
    if (kind == 'lstm') != ('lstm' in module.lower()) and (kind == 'gru') != ('gru' in module.lower()):
        raise Refused(f'{module}: {gates} gates')
    hoist_set = set(hoist_at.values())
    per = {}
    for d in range(dirs):
        idx = a[d]
        weight = bias = None
        for i in idx:
            b_, h_, w_ = (_tensor(values, x) for x in nodes[i]['args'])
            wkey = (w_['storage'], w_['storage_offset'], tuple(w_['shape']), tuple(w_['stride']))
            bkey = (b_['storage'], b_['storage_offset'], tuple(b_['shape']), tuple(b_['stride']))
            if weight is None:
                weight, bias = wkey, bkey
            if (wkey, bkey) != (weight, bias) or list(h_['shape']) != [batch, hidden]:
                raise Refused('recurrent addmms differ in weight, bias or state shape')
        # W_hh^T [H, G*H] stride [1, H]: the parameter row-major [G*H, H]; b_hh [G*H]
        if list(weight[2]) != [hidden, gh] or list(weight[3]) != [1, hidden]:
            raise Refused(f'W_hh view {weight[2]} {weight[3]}')
        if list(bias[2]) != [gh] or list(bias[3]) != [1]:
            raise Refused(f'b_hh view {bias[2]} {bias[3]}')

        def chain(t):              # the stages of step t < T - 1 (its addmm first), hoists excluded
            return [i for i in range(idx[t], idx[t + 1]) if i not in hoist_set]
        gaps = [len(chain(t)) for t in range(steps - 1)]
        if len(set(gaps)) != 1:
            raise Refused(f'step chains of different lengths {sorted(set(gaps))}')
        prev = chain(steps - 2)
        ops = [nodes[i]['op'] for i in prev]
        # the last step: its stages follow the step before it op for op, except those dead-stage elimination
        # dropped (#37's last layer computes no h_{T-1}: only c_n is returned); position in the chain -> stage
        last, i, q = {}, idx[-1], 0
        while i < len(seq) and q < len(ops) and i not in hoist_set:
            r = next((r for r in range(q, len(ops)) if ops[r] == nodes[i]['op'] and
                      _shape(values, nodes[i]) == _shape(values, nodes[prev[r]])), None)
            if r is None:
                break
            last[r], q, i = i, r + 1, i + 1
        if 0 not in last:
            raise Refused('the last step has no recurrent addmm')
        last_end = max(last.values())
        # the state a step hands to the next: storages written in step T-2 and read in step T-1, at the positions (in
        # the chain) of their last writer; the same positions in the last step give h_n / c_n (absent when dead)
        written = {}
        for r, i in enumerate(prev):
            for s_ in _written(nodes[i], values):
                written[s_] = r
        read_next = {v['storage'] for i in last.values() for v in _views(nodes[i], values)}
        carried = {s_: r for s_, r in written.items() if s_ in read_next}
        h_prev = _tensor(values, nodes[idx[-1]]['args'][1])['storage']
        if h_prev not in carried:
            raise Refused('the recurrent addmm does not read the previous step\'s output')
        state = {'h': carried.pop(h_prev)}
        if kind == 'lstm':
            if len(carried) != 1:
                raise Refused(f'{len(carried) + 1} carried states for an LSTM')
            (c_prev, state['c']), = carried.items()
        elif carried:
            raise Refused(f'{len(carried) + 1} carried states for a GRU')
        final, initial = {}, {}
        for name, r in state.items():
            if r not in last:
                continue                       # not computed in the record: nothing reads it
            j = last[r]
            out = values[nodes[j]['outputs']['tensor']]
            if not _contiguous_rows(out, batch, hidden):
                raise Refused(f'{name}_n view {out["shape"]} {out["stride"]}')
            final[name] = (out['storage'], out['storage_offset'], j)
        # the initial state: h0 is what the first addmm reads; c0 the view the first step reads at the position
        # where the last step reads c_{T-2}
        h0 = _tensor(values, nodes[idx[0]]['args'][1])
        if not _contiguous_rows(h0, batch, hidden):
            raise Refused('h0 view')
        initial['h'] = (h0['storage'], h0['storage_offset'])
        if kind == 'lstm':
            pos = [(r, k) for r, i in last.items() for k, v in enumerate(_arg_views(nodes[i], values))
                   if v is not None and v['storage'] == c_prev]
            if len(pos) != 1:
                raise Refused('c_{t-1} is read more than once per step')
            r, k = pos[0]
            c0 = _arg_views(nodes[chain(0)[r]], values)[k]
            if c0 is None or not _contiguous_rows(c0, batch, hidden):
                raise Refused('c0 view')
            initial['c'] = (c0['storage'], c0['storage_offset'])
        # the hoisted gx: the view of the hoist storage each full step reads, at original time tau
        hoist_node = nodes[hoist_at[d]]
        hstorage = values[hoist_node['outputs']['tensor']]['storage']
        at_time, row_stride = {}, None
        for t in range(steps - 1):
            vs = [v for i in chain(t) for v in _views(nodes[i], values) if v['storage'] == hstorage]
            if not vs:
                raise Refused(f'step {t} reads no hoisted projection')
            cols = set()
            base = min(v['storage_offset'] for v in vs)
            for v in vs:
                if len(v['shape']) != 2 or v['shape'][0] != batch or v['stride'][1] != 1:
                    raise Refused('a gx view that is not [B, w] rows')
                if row_stride is None:
                    row_stride = v['stride'][0]
                if v['stride'][0] != row_stride or v['storage_offset'] - base + v['shape'][1] > gh:
                    raise Refused('gx views of different row strides')
                cols.update(range(v['storage_offset'] - base, v['storage_offset'] - base + v['shape'][1]))
            if cols != set(range(gh)):
                raise Refused(f'step {t} reads {len(cols)} of the {gh} gate columns')
            at_time[t if d == 0 else steps - 1 - t] = base     # rev step t processes original time T-1-t
        taus = sorted(at_time)
        tstride = (at_time[taus[1]] - at_time[taus[0]]) // (taus[1] - taus[0])
        origin = at_time[taus[0]] - taus[0] * tstride
        if any(at_time[tau] != origin + tau * tstride for tau in taus) or origin < 0:
            raise Refused('gx rows are not affine in time')
        times = [origin + tau * tstride for tau in range(steps)]
        # the projection's operands: A [rows, K] row-major (x, or the layer below's sequence), W_ih^T [K, G*H] with
        # stride [1, K] (the parameter row-major [G*H, K]), b_ih [G*H]
        hb, ha, hw = (_tensor(values, x) for x in hoist_node['args'])
        k_in = ha['shape'][1]
        if len(ha['shape']) != 2 or list(ha['stride']) != [k_in, 1] or list(hw['shape']) != [k_in, gh] or \
                list(hw['stride']) != [1, k_in] or list(hb['shape']) != [gh] or list(hb['stride']) != [1]:
            raise Refused('hoisted projection operands')
        per_ih = {'a': (ha['storage'], ha['storage_offset']), 'k': k_in, 'weight': (hw['storage'], hw['storage_offset']),
                  'bias': (hb['storage'], hb['storage_offset'])}
        per[d] = {'ih': per_ih, 'addmms': idx, 'chains': (idx[0], last_end), 'hoist': hoist_at[d], 'hoist_storage': hstorage,
                  'gx': {'storage': hstorage, 'storage_offset': times[0], 'shape': [steps, batch, gh],
                         'stride': [tstride, row_stride, 1]},
                  'weight': (weight[0], weight[1]), 'bias': (bias[0], bias[1]), 'final': final, 'initial': initial,
                  'h_steps': [_tensor(values, nodes[idx[t + 1]]['args'][1]) for t in range(steps - 1)]}
    # the sequence: per direction a stack of the step outputs in time order, then (bidirectional) their cat
    lo = min(min(p['addmms'][0], p['hoist']) for p in per.values())
    hi = max(p['chains'][1] for p in per.values())
    stacks, sequence = {}, None
    for d, p in per.items():
        if 'h' not in p['final']:
            continue                           # no h_{T-1}: no sequence either
        outs = [(v['storage'], v['storage_offset']) for v in p['h_steps']] + [p['final']['h'][:2]]
        expected = outs if d == 0 else outs[::-1]
        for i in range(p['chains'][1] + 1, min(len(seq), hi + 4 + dirs)):
            node = nodes[i]
            if node['op'] == STACK and node['args'] and isinstance(node['args'][0], list):
                got = [(_tensor(values, x)['storage'], _tensor(values, x)['storage_offset']) for x in node['args'][0]]
                dim = node['args'][1] if len(node['args']) > 1 else node['kwargs'].get('dim', 0)
                if got == expected and dim == 0:
                    stacks[d] = i
                    break
    if dirs == 1 and 0 in stacks:
        sequence = stacks[0]
    elif dirs == 2 and len(stacks) == 2:
        outs = {d: values[nodes[stacks[d]]['outputs']['tensor']] for d in (0, 1)}
        for i in range(max(stacks.values()) + 1, min(len(seq), max(stacks.values()) + 3)):
            node = nodes[i]
            if node['op'] == CAT and isinstance(node['args'][0], list) and len(node['args'][0]) == 2:
                got = [_tensor(values, x) for x in node['args'][0]]
                dim = node['args'][1] if len(node['args']) > 1 else node['kwargs'].get('dim', 0)
                if [(g['storage'], g['storage_offset']) for g in got] == \
                        [(outs[d]['storage'], outs[d]['storage_offset']) for d in (0, 1)] and dim % 3 == 2:
                    sequence = i
                    break
    elif stacks:
        raise Refused('one direction stacked, the other not')
    end = max([hi] + list(stacks.values()) + ([sequence] if sequence is not None else []))
    allowed = set()
    for p in per.values():
        allowed.update(range(min(p['addmms'][0], p['hoist']), p['chains'][1] + 1))
        allowed.add(p['hoist'])
    allowed.update(stacks.values())
    if sequence is not None:
        allowed.add(sequence)
    if allowed != set(range(lo, end + 1)):
        stray = sorted(set(range(lo, end + 1)) - allowed)[:4]
        raise Refused(f'stages {stray} inside the layer belong to none of its steps')
    seq_view = None
    if sequence is not None:
        v = values[nodes[sequence]['outputs']['tensor']]
        if list(v['shape']) != [steps, batch, dirs * hidden] or not lower.contiguous(v['shape'], v['stride']):
            raise Refused(f'sequence view {v["shape"]} {v["stride"]}')
        seq_view = (v['storage'], v['storage_offset'], sequence)
    # liveness: every storage the span writes and anything after it (or the model) touches must be produced
    produced = {}
    if seq_view is not None:
        produced[seq_view[0]] = ('sequence', None)
    for d, p in per.items():
        for name, f in p['final'].items():
            produced.setdefault(f[0], (name, d))
    written = set()
    for i in range(lo, end + 1):
        written |= _written(nodes[i], values)
    live = sorted(s for s in written if s in protected or touched.after(s, end))
    unproduced = [s for s in live if s not in produced]
    if unproduced:
        raise Refused(f'storages {unproduced[:4]} are read after the layer and are not its sequence or final state')
    for s in [p['hoist_storage'] for p in per.values()]:
        if s in live:
            raise Refused('a hoisted projection is read after the layer')
    live_regions = []
    for s in live:
        role, d = produced[s]
        if role == 'sequence':
            live_regions.append({'role': 'sequence', 'storage': s, 'offset': seq_view[1],
                                 'words': steps * batch * dirs * hidden, 'stage': seq_view[2]})
        else:
            storage, offset, j = per[d]['final'][role]
            live_regions.append({'role': f'{role}_n', 'direction': d, 'storage': storage, 'offset': offset,
                                 'words': batch * hidden, 'stage': j})
    if not live_regions:
        raise Refused('nothing the layer computes is read')
    for r in live_regions:
        info = ex.infos[r['stage']]
        if tuple(info['out']) != (r['storage'], r['offset']) or ex.out_elements(r['stage']) != r['words']:
            raise Refused(f"{r['role']}: stage {r['stage']} writes {info['out']} x {ex.out_elements(r['stage'])}")
    facts = {'module': module, 'layer': layer, 'kind': kind, 'first': lo, 'count': end - lo + 1, 'steps': steps,
             'batch': batch, 'hidden': hidden, 'gates': gates, 'dirs': dirs, 'live': live_regions,
             'directions': [{key: p[key] for key in ('hoist', 'hoist_storage', 'gx', 'ih', 'weight', 'bias', 'final',
                                                     'initial')}
                            for _, p in sorted(per.items())],
             'sequence': None if seq_view is None else list(seq_view[:2]),
             # the GRU terminal keeps the LSTM ABI: its c0 / c_n buffers are workspaces it must not touch
             'untouched': [] if kind == 'lstm' else [f'ws:prnn{lo}:c0u', f'ws:prnn{lo}:cnu']}
    facts['projection'] = fused_projection(facts)
    facts['info'] = info_of(ex, facts)
    return facts


def fused_projection(facts):
    """The layer's input projections as ONE addmm writing gx straight in the terminal's layout [T][B][dirs][G*H]
    (b3's own form, rnn-persistent/benchmark_b3.py add_linear): rows taken time-major from the shared input A (a
    copy into a workspace when A is batch-major: the batch-first LSTMs' x), the directions' W_ih / b_ih side by side
    (packed into workspaces when bidirectional). Each gx word is the same FP32 dot as the hoisted stage's."""
    steps, batch, dirs, gh = facts['steps'], facts['batch'], facts['dirs'], facts['gates'] * facts['hidden']
    first = facts['first']
    ds = facts['directions']
    k = ds[0]['ih']['k']
    gx = ds[0]['gx']
    o, ts, rs = gx['storage_offset'], gx['stride'][0], gx['stride'][1]
    for d in ds[1:]:
        if d['ih']['a'] != ds[0]['ih']['a'] or d['ih']['k'] != k or \
                (d['gx']['storage_offset'], d['gx']['stride']) != (o, gx['stride']):
            raise Refused('the directions project different inputs')
    if o % gh or ts % gh or rs % gh:
        raise Refused('gx rows do not start at row boundaries')
    a_storage, a_offset = ds[0]['ih']['a']
    a_view = (a_storage, a_offset + (o // gh) * k, [steps, batch, k], [(ts // gh) * k, (rs // gh) * k, 1])
    ws = f'ws:prnn{first}:'
    time_major = a_view[3] == [batch * k, k, 1]
    return {'k': k, 'a_view': a_view, 'time_major': time_major,
            'a': (a_view[0], a_view[1]) if time_major else (ws + 'xa', 0),
            'weight': ds[0]['ih']['weight'] if dirs == 1 else (ws + 'wih', 0),
            'bias': ds[0]['ih']['bias'] if dirs == 1 else (ws + 'bih', 0),
            'out': (ds[0]['hoist_storage'], 0) if dirs == 1 else (ws + 'gx', 0),
            'workspaces': {**({} if time_major else {ws + 'xa': steps * batch * k}),
                           **({} if dirs == 1 else {ws + 'wih': dirs * gh * k, ws + 'bih': dirs * gh,
                                                    ws + 'gx': steps * batch * dirs * gh})}}


def _view(storage, offset, shape, stride):
    return {'storage': storage, 'storage_offset': offset, 'shape': list(shape), 'stride': list(stride),
            'dtype': 'torch.float32'}


def projection_info(facts):
    """The fused projection's GEMM stage info (plans.stage_info of lower.addmm on its views)."""
    import plans
    pr = facts['projection']
    rows, n, k = facts['steps'] * facts['batch'], facts['dirs'] * facts['gates'] * facts['hidden'], pr['k']
    values = {'bias': _view(*pr['bias'], [n], [1]), 'lhs': _view(*pr['a'], [rows, k], [k, 1]),
              'weight': _view(*pr['weight'], [k, n], [1, k]), 'out': _view(*pr['out'], [rows, n], [n, 1])}
    node = {'op': 'aten.addmm.default', 'args': [{'tensor': 'bias'}, {'tensor': 'lhs'}, {'tensor': 'weight'}],
            'kwargs': {}, 'outputs': {'tensor': 'out'}}
    return plans.stage_info(lower.addmm(node, values))


def _shape(values, node):
    out = node.get('outputs')
    return list(values[out['tensor']]['shape']) if isinstance(out, dict) and 'tensor' in out else None


def _arg_views(node, values):
    return [values[a['tensor']] if isinstance(a, dict) and 'tensor' in a else None for a in node['args']]


# ------------------------------------------------------------------------------------------------ the group

class Projections(dict):
    """The fused projection's GEMM stage info (kept out of beam.signature: not a JSON value)."""


def info_of(ex, facts):
    projection = Projections(projection_info(facts))
    last = facts['first'] + facts['count'] - 1
    return {'family': FAMILY, 'kind': facts['kind'], 'steps': facts['steps'], 'batch': facts['batch'],
            'hidden': facts['hidden'], 'gates': facts['gates'], 'dirs': facts['dirs'], 'layer': facts['layer'],
            'projection_shape': [projection[k] for k in ('m', 'n', 'k')],
            'input_time_major': facts['projection']['time_major'],
            'out': tuple(ex.infos[last]['out']), 'out_elements': ex.out_elements(last),
            'projection': projection, 'facts': Facts(facts)}


class Facts(dict):
    """The layer facts (kept out of beam.signature)."""


def start_parameters(problem, profile=None):
    if profile is None:
        from bench.common import target as bench_target
        profile = bench_target.PROFILE
    start = dict(START, **PER_PROFILE.get(profile, {}).get(problem, {}))
    text = os.environ.get('KCERT_L3_RNN_PLAN')
    if text:
        override = json.loads(text)
        if str(problem) in override:
            override = override[str(problem)]
        elif any(k.isdigit() for k in override):
            override = {}
        start.update({k: int(v) for k, v in override.items() if k in START})
    return start


def baseline(info):
    import plans
    return plan_of(START, plans.baseline(info['projection']))


def plan_of(parameters, projection):
    return {'kind': 'persistent_rnn', **{k: int(parameters[k]) for k in START}, 'projection': projection}


def admissible(info, plan):
    return info['hidden'] % plan['slices'] == 0 and info['hidden'] % plan['units'] == 0 and \
        info['batch'] % plan['groups'] == 0 and plan['units'] <= plan['threads'] and plan['groups'] <= plan['threads']


def numerics(plan):
    return 'reordered'


def moves(info, plan, tf32):
    import plans
    result = []
    for key, choices in (('units', UNITS), ('groups', GROUPS), ('threads', THREADS), ('slices', SLICES)):
        for value in choices:
            if value != plan[key]:
                candidate = dict(plan, **{key: value})
                if admissible(info, candidate):
                    result.append(candidate)
    for p in plans.plan_moves(info['projection'], plan['projection'], tf32=False):
        if plans.numerics(p) != 'tf32':
            result.append(dict(plan, projection=p))
    return result


def _cat(name, inputs, out, dim):
    """A family_cat kernel over synthetic views: inputs [(storage, offset, shape, stride)], out the same."""
    import family_cat
    values = {f'in{p}': {'storage': s, 'storage_offset': o, 'shape': list(sh), 'stride': list(st),
                         'dtype': 'torch.float32'} for p, (s, o, sh, st) in enumerate(inputs)}
    s, o, sh, st = out
    values['out'] = {'storage': s, 'storage_offset': o, 'shape': list(sh), 'stride': list(st), 'dtype': 'torch.float32'}
    node = {'op': family_cat.OP, 'args': [[{'tensor': f'in{p}'} for p in range(len(inputs))], dim], 'kwargs': {},
            'outputs': {'tensor': 'out'}}
    kernel = family_cat.concatenate(node, values)
    if kernel.source:
        return [kernel]
    info = family_cat.info(kernel)
    return family_cat.kernels(info, family_cat.baseline(info), [], tuple(info['out']))[0]


def _copy_view(x, out):
    """A copy (lower.pointwise clone) from view x into the contiguous view out."""
    return lower.pointwise({'op': 'aten.clone.default', 'args': [{'tensor': 'x'}], 'kwargs': {},
                            'outputs': {'tensor': 'out'}}, {'x': x, 'out': out})


def _copy(source, destination, words):
    """A flat copy (lower.pointwise clone) of `words` contiguous FP32 words."""
    values = {'x': {'storage': source[0], 'storage_offset': source[1], 'shape': [words], 'stride': [1],
                    'dtype': 'torch.float32'},
              'out': {'storage': destination[0], 'storage_offset': destination[1], 'shape': [words], 'stride': [1],
                      'dtype': 'torch.float32'}}
    return lower.pointwise({'op': 'aten.clone.default', 'args': [{'tensor': 'x'}], 'kwargs': {},
                            'outputs': {'tensor': 'out'}}, values)


def contiguous_pair(a, b, words):
    return a[0] == b[0] and b[1] == a[1] + words


def kernels(info, plan, tail, out, *, state_storage_sizes=None):
    import plans
    if tail:
        raise lower.Unsupported(FAMILY, 'fused elementwise tails')
    if not ENABLED:
        raise lower.Unsupported(FAMILY, 'KCERT_L3_PERSISTENT=0')
    if not admissible(info, plan):
        raise lower.Unsupported(FAMILY, f'inadmissible schedule {plan}')
    facts = info['facts']
    first, steps, batch, hidden, gates, dirs = (facts[k] for k in ('first', 'steps', 'batch', 'hidden', 'gates', 'dirs'))
    gh, cells = gates * hidden, dirs * batch * hidden
    ws = f'ws:prnn{first}:'
    kernels_, workspaces = [], {}
    directions = facts['directions']
    # 1. the fused input projection (fused_projection): A time-major, W_ih / b_ih side by side, one GEMM into gx
    pr = facts['projection']
    k = pr['k']
    workspaces.update(pr['workspaces'])
    if not pr['time_major']:
        s_, o_, shape, stride = pr['a_view']
        kernels_.append(_copy_view(_view(s_, o_, shape, stride), _view(*pr['a'], shape, [batch * k, k, 1])))
    if dirs == 2:
        kernels_ += _cat('wih', [(p['ih']['weight'][0], p['ih']['weight'][1], [gh, k], [k, 1]) for p in directions],
                         (pr['weight'][0], 0, [dirs * gh, k], [k, 1]), 0)
        kernels_ += _cat('bih', [(p['ih']['bias'][0], p['ih']['bias'][1], [gh], [1]) for p in directions],
                         (pr['bias'][0], 0, [dirs * gh], [1]), 0)
    ks, w = plans.kernels(info['projection'], plan['projection'], (), tuple(pr['out']))
    kernels_ += ks
    workspaces.update(w)
    gx = tuple(pr['out'])
    # 3. W_hh, b_hh and the initial states
    if dirs == 1:
        weight, bias = directions[0]['weight'], directions[0]['bias']
    else:
        weight, bias = (ws + 'w', 0), (ws + 'b', 0)
        workspaces[ws + 'w'], workspaces[ws + 'b'] = dirs * gh * hidden, dirs * gh
        kernels_ += _cat('w', [(p['weight'][0], p['weight'][1], [gh, hidden], [hidden, 1]) for p in directions],
                         (weight[0], 0, [dirs * gh, hidden], [hidden, 1]), 0)
        kernels_ += _cat('b', [(p['bias'][0], p['bias'][1], [gh], [1]) for p in directions],
                         (bias[0], 0, [dirs * gh], [1]), 0)

    def state(name):
        starts = [p['initial'][name] for p in directions]
        if dirs == 1 or contiguous_pair(starts[0], starts[1], batch * hidden):
            storage, offset = starts[0]
            if state_storage_sizes is None or (offset == 0 and state_storage_sizes[storage] == cells):
                return (storage, offset), []
            # The checked terminal expects a complete flat allocation for each state.
            buffer = ws + name + '0'
            workspaces[buffer] = cells
            return (buffer, 0), [_copy((storage, offset), (buffer, 0), cells)]
        buffer = ws + name + '0'
        workspaces[buffer] = cells
        return (buffer, 0), _cat(name + '0', [(s, o, [batch, hidden], [hidden, 1]) for s, o in starts],
                                 (buffer, 0, [dirs * batch, hidden], [hidden, 1]), 0)
    h0, extra = state('h')
    kernels_ += extra
    untouched = []
    if facts['kind'] == 'lstm':
        c0, extra = state('c')
        kernels_ += extra
    else:
        c0 = (ws + 'c0u', 0)
        workspaces[ws + 'c0u'] = cells
        untouched.append(ws + 'c0u')
    # 4. the outputs: the sequence storage, and h_n / c_n into the last-step storages read later
    live = {(r['role'], r.get('direction')): r for r in facts['live']}
    if facts['sequence'] is not None:
        sequence = tuple(facts['sequence'])
    else:
        sequence = (ws + 'out', 0)
        workspaces[ws + 'out'] = steps * cells
    scatter = []

    def final(name):
        regions = [live.get((f'{name}_n', d)) for d in range(dirs)]
        if dirs == 1 and regions[0] is not None:
            return (regions[0]['storage'], regions[0]['offset'])
        buffer = ws + name + 'n'
        workspaces[buffer] = cells
        for d, r in enumerate(regions):
            if r is not None:
                scatter.append(_copy((buffer, d * batch * hidden), (r['storage'], r['offset']), batch * hidden))
        return (buffer, 0)
    hn = final('h')
    if facts['kind'] == 'lstm':
        cn = final('c')
    else:
        cn = (ws + 'cnu', 0)
        workspaces[ws + 'cnu'] = cells
        untouched.append(ws + 'cnu')
    source, contract, witness = b3_source(steps, batch, hidden, dirs, plan['slices'], kind=facts['kind'])
    terminal = lower.Kernel(FAMILY, source, contract, witness,
                            [(PASS, [], [plan['units'], plan['groups'], plan['threads']], [])],
                            [('buffer', *b) for b in (weight, bias, gx, h0, c0, sequence, cn, hn)],
                            notes={'kind': facts['kind'], 'steps': steps, 'batch': batch, 'hidden': hidden,
                                   'dirs': dirs, 'slices': plan['slices']})
    kernels_ += [terminal] + scatter
    if sorted(untouched) != sorted(facts['untouched']):
        raise AssertionError('untouched workspaces differ from the layer facts')
    return kernels_, workspaces


def written_regions(ex, info, plan):
    """(storage, offset, elements) of every record storage the group's kernels write: the hoist storages, the
    sequence and the live final states (workspaces excluded)."""
    facts = info['facts']
    regions = set()
    out = facts['projection']['out']
    if not out[0].startswith('ws:'):          # one direction: gx into its hoist storage
        regions.add((out[0], out[1], ex.storage[out[0]].numel() - out[1]))
    if facts['sequence'] is not None:
        regions.add((facts['sequence'][0], facts['sequence'][1], facts['steps'] * facts['batch'] * facts['dirs'] * facts['hidden']))
    for r in facts['live']:
        if r['role'] != 'sequence':
            regions.add((r['storage'], r['offset'], r['words']))
    return regions
