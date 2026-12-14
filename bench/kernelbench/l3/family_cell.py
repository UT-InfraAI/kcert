"""Fused RNN cells (extensions.py interface, group plans): a run of elementwise stages as one kernel that stores
only the words a later stage or the model reads (RNN step 1; study/compiler_requests/rnn-step1/REQUEST.md).

After the hoist (lower.hoist_input_projections) a GRU step is the recurrent gate GEMM gh = h W_hh^T + b_hh and
seven elementwise stages on [B, H] views (the gate chain `kcert.span_chain`: r and z in place on gh's column
slices; `gh_n.mul_(r)`, `add(gx_n, .)`, `tanh_`, `sub(h, n)`, `mul_(., z)`, `add_(., n)`). Only the last one's
output h' is read after the step; the in-place gate words and n are read inside the step only. A *cell* is such
a run: one flat loop over the B * H elements (row = i / H, col = i mod H) that

- loads every operand that no earlier member wrote at its own view address (offset + row * s0 + col * s1, in its
  own buffer argument; the view's words are in bounds for every i < B * H),
- takes an operand some earlier member wrote from that member's SSA value (the operand view must be exactly that
  member's output view: same storage, offset, shape and strides; a partial overlap with any word written earlier
  in the run is refused),
- applies each member's construction FP32 operation in stage order (lower.unary_body, `arith.<op> %x0, %x1`),
- stores the live outputs at %i: the cell's outputs are the final values of the written locations whose words a
  stage after the run, or the model (outputs, returned state, bound storages), reads.

Deadness is proven from the record (`find`): for every storage the run writes, every later stage's tensor views
(a merged chain's member nodes included) and the protected storages give the words read after the run; the live
written words must lie inside the outputs. Words the run writes that nothing reads afterwards (the GRU's gate
slices and n) are not stored: those storages keep stale words, which the executor accepts (engine.check_group
checks the outputs only, from the words the run's inputs held at its first stage).

Each output word is the same FP32 operations on the same operand words as the unfused stages: 'ordered' (checked
bit for bit against the strict baseline's words). Each output is one store per iteration at %i into its own buffer
argument, separated (contract `separations`) from every other argument; `loop.parallelize` admits K such stores:
its independence evidence is the pairwise check of every load and store footprint of the body
(analyses/execution/IterationIndependence.v, `iteration_footprints_check`), where stores into different arguments
need a separation and stores into one argument need both at the induction variable. MAX_OUTPUTS = 2: the LSTM
cell stores c' and h' (the GRU cell h' only).

Plan: {'kind': 'cell', 'block': B, 'grid': G} on a group of `count` stages starting at the cell's first stage.
"""
from __future__ import annotations

import collections
import math
import re

import lower

FAMILY = 'cell'
KINDS = {'cell'}
TAIL_OPS = set()
LOWERINGS = {}
GROUP_PLANS = True           # plans.plan_moves dispatches on the plan kind (the anchor is the run's first stage)
BLOCKS = (128, 256, 512, 1024)
MAX_OUTPUTS = 2
MAX_STAGES = 16


def elementary(node):
    """The member nodes of a stage: a merged chain's nodes, or the node itself."""
    import family_span
    if node['op'] == family_span.CHAIN_OP:
        return list(node['kwargs']['nodes'])
    return [node]


def operation(node):
    """(kind, body lines over %x0 [, %x1] ending in %r, constants) of an elementwise member node, or None."""
    op = node['op']
    if op in lower.UNARY_OPS:
        kind = lower.UNARY_OPS[op]
        if kind == 'hardtanh' or len(node['args']) != 1 or node['kwargs']:
            return None
        body, constants = lower.unary_body(kind, None)
        return kind, body, constants
    if op in lower.BINARY_OPS:
        if len(node['args']) != 2 or not all(isinstance(a, dict) and 'tensor' in a for a in node['args']) or \
                node['kwargs'].get('alpha', 1) != 1 or set(node['kwargs']) - {'alpha'}:
            return None
        kind = lower.BINARY_OPS[op]
        return kind, [f'%r = arith.{kind} %x0, %x1 : f32'], {}
    return None


class Words:
    """A set of word indices as sorted disjoint half-open intervals (2D row views are one interval per row)."""
    __slots__ = ('spans',)

    def __init__(self, spans=()):
        merged = []
        for a, b in sorted(spans):
            if b <= a:
                continue
            if merged and a <= merged[-1][1]:
                merged[-1][1] = max(merged[-1][1], b)
            else:
                merged.append([a, b])
        self.spans = [tuple(x) for x in merged]

    def __or__(self, other):
        return Words(self.spans + other.spans)

    def __and__(self, other):
        out, i, j = [], 0, 0
        a, b = self.spans, other.spans
        while i < len(a) and j < len(b):
            lo, hi = max(a[i][0], b[j][0]), min(a[i][1], b[j][1])
            if lo < hi:
                out.append((lo, hi))
            if a[i][1] < b[j][1]:
                i += 1
            else:
                j += 1
        return Words(out)

    def __le__(self, other):
        return (self & other).spans == self.spans

    def __bool__(self):
        return bool(self.spans)


def view_words(v):
    rows, cols = v['shape']
    s0, s1 = v['stride']
    o = v['storage_offset']
    if s1 == 1:
        return Words([(o + r * s0, o + r * s0 + cols) for r in range(rows)])
    return Words([(o + r * s0 + c * s1, o + r * s0 + c * s1 + 1) for r in range(rows) for c in range(cols)])


def location(v):
    return (v['storage'], v['storage_offset'], tuple(v['shape']), tuple(v['stride']))


def node_views(node, values):
    """Every tensor view a node touches (arguments, nested lists, kwargs, outputs; a chain's members)."""
    names = []

    def walk(a):
        if isinstance(a, dict) and 'tensor' in a:
            names.append(a['tensor'])
        elif isinstance(a, list):
            for x in a:
                walk(x)
        elif isinstance(a, dict):
            for x in a.values():
                walk(x)
    for member in elementary(node):
        walk(member['args'])
        walk({k: v for k, v in member['kwargs'].items() if k != 'nodes'})
        walk(member.get('outputs'))
    return [values[n] for n in names if n in values]


def build(sequence, nodes, values, first, count):
    """The cell over stages [first, first + count): its members, loads, locations and written words, or a reason."""
    members = []
    for j in range(first, first + count):
        stage = sequence[j]
        for node in elementary(nodes[stage['node']]):
            members.append((j, node))
    parsed = []
    for j, node in members:
        spec = operation(node)
        if spec is None:
            return f'{node["op"]}: not a fusable elementwise member'
        out = values[node['outputs']['tensor']]
        args = [values[a['tensor']] for a in node['args'][:2 if node['op'] in lower.BINARY_OPS else 1]]
        if any(v['dtype'] != 'torch.float32' or len(v['shape']) != 2 or v['shape'] != out['shape'] for v in args + [out]):
            return 'a member view that is not a 2D FP32 tensor of its output shape'
        parsed.append((j, spec, out, args))
    if not parsed:
        return 'no members'
    rows = parsed[0][2]['shape'][0]
    cols = min(p[2]['shape'][1] for p in parsed)
    if any(p[2]['shape'][0] != rows or p[2]['shape'][1] % cols for p in parsed):
        return 'member shapes are not column multiples of one [B, H]'
    # an elementwise member over [B, m H] (the LSTM's gate bias add over all four gates) is m members over its
    # column slices [B, H] (each element's operation is the same; slices at column offsets q H)
    expanded = []
    for j, spec, out, args in parsed:
        for q in range(out['shape'][1] // cols):
            def sliced(v, q=q):
                return dict(v, shape=[rows, cols], storage_offset=v['storage_offset'] + q * cols * v['stride'][1])
            expanded.append((j, spec, sliced(out), [sliced(v) for v in args]))
    shape = [rows, cols]
    loc_value, loc_writer, written = {}, {}, collections.defaultdict(Words)
    loads, ops = {}, []
    for k, (j, spec, out, args) in enumerate(expanded):
        kind, body, constants = spec
        operands = []
        for v in args:
            key = location(v)
            if key in loc_value:
                operands.append(loc_value[key])
                continue
            if view_words(v) & written.get(v['storage'], Words()):
                return 'an operand partially overlaps words the cell wrote'
            operands.append(('load', key))
            loads.setdefault(key, v)
        key = location(out)
        if key not in loc_value and view_words(out) & written.get(out['storage'], Words()):
            return 'an output partially overlaps words the cell wrote'
        written[out['storage']] |= view_words(out)
        ops.append({'stage': j, 'kind': kind, 'body': body, 'constants': constants, 'operands': operands, 'out': key})
        loc_value[key] = ('op', k)
        loc_writer[key] = j
    if shape is None:
        return 'no members'
    return {'members': members, 'shape': shape, 'ops': ops, 'loads': loads, 'locations': loc_value,
            'writers': loc_writer, 'written': written}


class Readers:
    """Words of each storage read by the stages after a position (from the record's views and stage storages)."""

    def __init__(self, sequence, nodes, values, protected):
        self.protected = protected
        self.by_storage = collections.defaultdict(list)       # storage -> sorted stage indices touching it
        self.views = collections.defaultdict(list)            # (stage index, storage) -> the views it touches
        for i, stage in enumerate(sequence):
            touched = set(stage['storages'])
            for v in node_views(nodes[stage['node']], values):
                touched.add(v['storage'])
                self.views[(i, v['storage'])].append(v)
            for s in touched:
                self.by_storage[s].append(i)

    def live(self, storage, words, after):
        """The subset of `words` (of `storage`) that a stage after `after`, or the model, may read."""
        import bisect
        if storage in self.protected:
            return words
        stages = self.by_storage.get(storage, [])
        read = Words()
        for i in stages[bisect.bisect_right(stages, after):]:
            views = self.views.get((i, storage))
            if not views:          # listed among the stage's storages without a view we can see: all of it
                return words
            for v in views:
                if len(v['shape']) != 2:
                    return words
                read = read | (view_words(v) & words)
        return read


def find(sequence, nodes, values, protected, *, max_outputs=None):
    """{first stage: cell facts} for every run that starts at a `kcert.span_chain` stage (an RNN's gate chain) and
    extends over the elementwise stages after it: the longest run whose live outputs number at most max_outputs,
    each the full final view of one location, contiguous [B, H] and written by its location's last writer stage."""
    import family_span
    max_outputs = MAX_OUTPUTS if max_outputs is None else max_outputs
    readers = Readers(sequence, nodes, values, protected)
    cells = {}
    for first, stage in enumerate(sequence):
        if nodes[stage['node']]['op'] != family_span.CHAIN_OP:
            continue
        best = None
        for count in range(2, MAX_STAGES + 1):
            if first + count > len(sequence):
                break
            facts = build(sequence, nodes, values, first, count)
            if isinstance(facts, str):
                break
            last = first + count - 1
            outputs, ok = [], True
            for storage, words in facts['written'].items():
                live = readers.live(storage, words, last)
                if not live:
                    continue
                cover = [key for key in facts['locations'] if key[0] == storage and view_words(
                    {'storage': key[0], 'storage_offset': key[1], 'shape': list(key[2]), 'stride': list(key[3])}) & live]
                covered = Words()
                for key in cover:
                    covered |= view_words({'storage_offset': key[1], 'shape': list(key[2]), 'stride': list(key[3])})
                if not live <= covered:
                    ok = False
                    break
                outputs += cover
            if not ok or not outputs or len(outputs) > max_outputs:
                continue
            if not all(lower.contiguous(list(key[2]), list(key[3])) for key in outputs):
                continue
            if location_of_stage_out(sequence, nodes, values, last) not in outputs:
                continue             # the group's output (the last stage's) must be one of the cell's outputs
            best = (count, facts, outputs)
        if best is not None:
            count, facts, outputs = best
            cells[first] = spec(facts, count, outputs)
    return cells


def location_of_stage_out(sequence, nodes, values, j):
    node = nodes[sequence[j]['node']]
    return location(values[node['outputs']['tensor']])


def spec(facts, count, outputs):
    """JSON-able cell facts: the loads (buffer arguments), the member ops over SSA references, the outputs."""
    rows, cols = facts['shape']
    loads = sorted(facts['loads'])
    load_index = {key: j for j, key in enumerate(loads)}
    ops = []
    for op in facts['ops']:
        refs = [('load', load_index[x[1]]) if x[0] == 'load' else x for x in op['operands']]
        ops.append({'stage': op['stage'], 'kind': op['kind'], 'body': op['body'], 'constants': op['constants'],
                    'operands': refs})
    out = [{'storage': key[0], 'offset': key[1], 'value': facts['locations'][key][1],
            'stage': facts['writers'][key]} for key in outputs]
    out.sort(key=lambda o: o['stage'])
    return {'family': FAMILY, 'count': count, 'rows': rows, 'cols': cols, 'n': rows * cols,
            'written_storages': sorted(facts['written']),
            'loads': [{'storage': k[0], 'offset': k[1], 'strides': list(k[3]),
                       'words': 1 + (rows - 1) * k[3][0] + (cols - 1) * k[3][1]} for k in loads],
            'ops': ops, 'outputs': out}


def renamed(lines, constants, prefix, operands):
    names = {name: f'%w{word:08x}' for name, word in constants.items()}

    def sub(match):
        token = match.group(0)
        if token in names:
            return names[token]
        if token in operands:
            return operands[token]
        return f'%{prefix}{token[1:]}'
    return [re.sub(r'%[A-Za-z_][A-Za-z0-9_]*', sub, line) for line in lines], \
        {f'%w{word:08x}': word for word in constants.values()}


def source(cell):
    n, cols = cell['n'], cell['cols']
    constants, words = set(), {}

    def c(value):
        constants.add(value)
        return f'%c{value}'
    args = [f'%buf{j}: memref<{load["words"]}xf32>' for j, load in enumerate(cell['loads'])]
    outs = [f'%out{j}' for j in range(len(cell['outputs']))]
    args += [f'{o}: memref<{n}xf32>' for o in outs]
    body = [f'%row = arith.divui %i, {c(cols)} : index', f'%col = arith.remui %i, {c(cols)} : index']
    for j, load in enumerate(cell['loads']):
        s0, s1 = load['strides']
        terms = []
        if s0:
            body.append(f'%l{j}_r = arith.muli %row, {c(s0)} : index')
            terms.append(f'%l{j}_r')
        if s1 == 1:
            terms.append('%col')
        elif s1:
            body.append(f'%l{j}_c = arith.muli %col, {c(s1)} : index')
            terms.append(f'%l{j}_c')
        if len(terms) == 2:
            body.append(f'%l{j}_a = arith.addi {terms[0]}, {terms[1]} : index')
            index = f'%l{j}_a'
        else:
            index = terms[0] if terms else '%zero'
        body.append(f'%ld{j} = memref.load %buf{j}[{index}] : memref<{load["words"]}xf32>')
    for k, op in enumerate(cell['ops']):
        operands = {f'%x{q}': (f'%ld{ref[1]}' if ref[0] == 'load' else f'%o{ref[1]}_r')
                    for q, ref in enumerate(op['operands'])}
        lines, named = renamed(op['body'], op['constants'], f'o{k}_', operands)
        words.update(named)
        body += lines
    for o, out in zip(outs, cell['outputs']):
        body.append(f'memref.store %o{out["value"]}_r, {o}[%i] : memref<{n}xf32>')
    root = ['%zero = arith.constant 0 : index', '%one = arith.constant 1 : index']
    root += [f'%c{v} = arith.constant {v} : index' for v in sorted(constants)]
    root += [f'{name} = arith.constant 0x{word:08X} : f32' for name, word in sorted(words.items())]
    text = ('module attributes {gpu.container_module} {\n  gpu.module @device {\n'
            f'    gpu.func @cell({", ".join(args)}, %count: index) kernel {{\n'
            + ''.join(f'      {line}\n' for line in root) + '      scf.for %i = %zero to %count step %one {\n'
            + ''.join(f'        {line}\n' for line in body) + '      }\n      gpu.return\n    }\n  }\n}\n')
    return text.encode(), len(root)


def pass_for(outputs):
    return 'loop.parallelize'


def cell_kernels(cell, plan):
    text, site = source(cell)
    n = cell['n']
    sizes = [load['words'] for load in cell['loads']] + [n] * len(cell['outputs'])
    written = set(range(len(cell['loads']), len(sizes)))
    buffers = [{'argument': j, 'alignment': 4, 'readable': j not in written, 'writable': j in written,
                'initialized': [] if j in written else
                [{'start': ['view_offset', j], 'length': ['constant', 4 * words]}]}
               for j, words in enumerate(sizes)]
    contract = {'schema': 'kcert.source-contract/v1', 'buffers': buffers,
                'scalars': [{'argument': len(sizes), 'lower': 0, 'upper': n}],
                'separations': sorted({tuple(sorted([j, w])) for w in written for j in range(len(sizes)) if j != w})}
    contract['separations'] = [list(s) for s in contract['separations']]
    arguments = [('buffer', load['storage'], load['offset']) for load in cell['loads']] + \
        [('buffer', out['storage'], out['offset']) for out in cell['outputs']] + [('integer', n)]
    return [lower.Kernel(family=FAMILY, source=text, contract=contract,
                         witness=lower.witness([(4 * w, j in written) for j, w in enumerate(sizes)], [n]),
                         steps=[(pass_for(cell['outputs']), [site], [plan['grid'], plan['block']], [])],
                         arguments=arguments,
                         notes={'op': 'cell', 'ops': [op['kind'] for op in cell['ops']], 'n': n,
                                'outputs': len(cell['outputs'])})], {}


# ---------------------------------------------------------------- extensions.py interface

def kernels(info, plan, tail, out):
    cell = info.get('cell')
    if cell is None:
        raise lower.Unsupported(FAMILY, 'no cell starts at this stage')
    return cell_kernels(cell, plan)


def info(kernel):
    raise ValueError('cells are group plans; no stage lowers to family cell')


def baseline(cell):
    return {'kind': 'cell', 'block': 256, 'grid': max(1, min(65535, math.ceil(cell['n'] / 256)))}


def numerics(plan):
    return 'ordered'


def moves(info, plan, tf32):
    n = info['cell']['n']
    return [{'kind': 'cell', 'block': b, 'grid': max(1, min(65535, math.ceil(n / b)))} for b in BLOCKS
            if b != plan['block']]
