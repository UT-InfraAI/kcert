"""Producer inlining in the Level 3 tuner (#1419): text generation (untrusted; the core checks its output).

A flat elementwise producer A (one loop over i, a straight-line body of index arithmetic, loads of views A does not
write and scalar operations, ending in its only store `store r, T[i]`) is inlined into a consumer B that reads T:
every `x = load T[e]` of B is replaced by a copy of A's body with i := e whose last value is x. The fused source F
no longer touches T. Its parameters are A's followed by B's and its bindings are A's followed by B's (the F1
convention, fusion_f1); its schedule is B's, with the loop sites moved past A's prefix.

Unlike same-index fusion (F1), B may read T at any index and any number of times, and B may be any loop form
(a flat loop, an output-fold nest): the NetVLAD chain reads the transposed views of #46/#47 stages 7 and 12
(`a = a_sum * clusters2` read across the transpose by stage 9; the division read across the transpose by the
`clone` of stage 13) and the split norm's partial kernel reads stage 9's output inside its fold.
"""
from __future__ import annotations

import copy
import os
import re

import lower

_NAME = re.compile(r'%([A-Za-z0-9_]+)')
# A declared-arithmetic attribute on a software unary (`math.exp %x {kcert.arithmetic = "fp32-exp-approx/v1"}`, likewise
# erf, log, tanh): an attribute dictionary, not a region. The core admits such a producer (a declared unary is a
# FloatingInstruction under fusion_primitiveb); reading the braces as a region was a false refusal (#1445 E1).
_ARITHMETIC = re.compile(r'\{kcert\.arithmetic = "[^"{}]*"\}')


def _header(lines):
    head = next(i for i, line in enumerate(lines) if 'gpu.func' in line)
    if lines[head].rstrip().endswith('{'):
        return lines, head
    for end in range(head + 1, len(lines)):
        if lines[end].rstrip().endswith('{'):
            declaration = lines[head] + ' ' + ' '.join(line.strip() for line in lines[head + 1:end + 1])
            return lines[:head] + [declaration] + lines[end + 1:], head
    raise ValueError('the GPU function declaration has no body')


def _split(source):
    text = source.decode() if isinstance(source, bytes) else source
    lines, head = _header(text.splitlines())
    loop = next(i for i, line in enumerate(lines) if line.strip().startswith('scf.for'))
    close = next(i for i in range(loop + 1, len(lines)) if lines[i].strip() == '}')
    header = lines[head]
    parameters = header[header.index('(') + 1:header.rindex(')')]
    body = [line.strip() for line in lines[loop + 1:close]]
    if not body or not body[-1].startswith('memref.store'):
        raise ValueError('the loop body does not end in its store')
    return lines, head, parameters, [line.strip() for line in lines[head + 1:loop]], lines[loop].strip(), body[:-1], body[-1]


def producer_parts(producer):
    """(parameter text, prefix lines, induction name, body lines, stored value name, T parameter name) of a flat
    producer whose body is straight-line and ends in its only store at the induction index."""
    try:
        _, _, params, prefix, for_line, body, store = _split(producer)
    except (ValueError, StopIteration) as error:
        raise lower.Unsupported('inline', f'the producer is not one flat loop: {error}')
    index = _NAME.search(for_line).group(1)
    names = _NAME.findall(store)
    if len(names) != 3 or names[2] != index:
        raise lower.Unsupported('inline', 'the producer does not store at its induction index')
    for line in body:
        bare = _ARITHMETIC.sub('', line)
        if not re.match(r'^%[A-Za-z0-9_]+ = ', line) or 'memref.store' in line or '{' in bare or '}' in bare:
            raise lower.Unsupported('inline', f'the producer body is not straight-line: {line}')
        if re.search(r'memref\.load\s+%' + re.escape(names[1]) + r'\[', line):
            raise lower.Unsupported('inline', 'the producer reads its output')
    return params, prefix, index, body, names[0], names[1]


def _header_unused(lines):
    pass


def inline_source(producer, consumer, intermediate):
    """The source of `consumer` with `producer` inlined at every load of the consumer's parameter `intermediate`
    (the parameter name in the consumer's header, without '%'); returns (text, number of prefix lines added,
    number of inlined sites)."""
    params, prefix, index, body, stored, _ = producer_parts(producer)
    text = consumer.decode() if isinstance(consumer, bytes) else consumer
    lines, head = _header(text.splitlines())
    taken = set(_NAME.findall(text))
    suffix = next(s for s in ('_in',) + tuple(f'_in{k}' for k in range(2, 1000))
                  if not any(name + s in taken for name in _NAME.findall(producer.decode())))
    load = re.compile(r'^(\s*)%([A-Za-z0-9_]+) = memref\.load %' + re.escape(intermediate) +
                      r'\[%([A-Za-z0-9_]+)\]\s*:.*$')
    out, sites = [], 0
    for n, line in enumerate(lines):
        m = load.match(line)
        if n <= head or not m:
            if n > head and re.search(r'%' + re.escape(intermediate) + r'\b', line):
                raise lower.Unsupported('inline', f'the consumer uses the intermediate other than by a load: {line.strip()}')
            out.append(line)
            continue
        indent, loaded, at = m.group(1), m.group(2), m.group(3)
        site = f'{suffix}_s{sites}'
        sites += 1

        def rename(t):
            def one(match):
                name = match.group(1)
                if name == index:
                    return '%' + at
                if name == stored:
                    return '%' + loaded
                if any(re.match(r'^\s*%' + re.escape(name) + r' = ', p) for p in prefix) or \
                        any(p.strip().lstrip('%').split(':')[0].strip() == name for p in params.split(', ')):
                    return '%' + name + suffix            # A's parameters and prefix constants: shared by the sites
                return '%' + name + site
            return _NAME.sub(one, t)
        out += [indent + rename(b) for b in body]
    if sites == 0:
        raise lower.Unsupported('inline', 'the consumer does not load the intermediate')

    def rename_shared(t):
        return _NAME.sub(lambda m: '%' + m.group(1) + suffix, t)
    header = out[head]
    a_params = rename_shared(params)
    header = header[:header.index('(') + 1] + a_params + ', ' + header[header.index('(') + 1:]
    added = ['      ' + rename_shared(p) for p in prefix]
    out = out[:head] + [header] + added + out[head + 1:]
    return ('\n'.join(out) + '\n').encode(), len(added), sites


def _bindings(producer_kernel, consumer_kernel):
    return list(producer_kernel.arguments) + list(consumer_kernel.arguments)


def inline_kernel(producer, consumer, intermediate):
    """The unchecked fused Kernel of a flat producer inlined into a consumer reading `intermediate` = (storage,
    offset) through one buffer parameter (every one of its loads replaced)."""
    from fusion_f1 import _param_names, _sizes, _witness
    try:
        b_names = _param_names(consumer.source)
    except ValueError:
        raise lower.Unsupported('inline', f'the consumer ({consumer.family}) has no one-line kernel header')
    t_b = [i for i, a in enumerate(consumer.arguments) if a[0] == 'buffer' and tuple(a[1:]) == tuple(intermediate)]
    if len(t_b) != 1:
        raise lower.Unsupported('inline', 'the consumer reads the intermediate through one parameter')
    t_b = t_b[0]
    t_a = [i for i, a in enumerate(producer.arguments) if a[0] == 'buffer' and tuple(a[1:]) == tuple(intermediate)]
    if len(t_a) != 1:
        raise lower.Unsupported('inline', 'the producer stores the intermediate through one parameter')
    t_a = t_a[0]
    text, added, sites = inline_source(producer.source, consumer.source, b_names[t_b])
    a_n = len(producer.arguments)
    arguments = _bindings(producer, consumer)
    buffers = [copy.deepcopy(b) for b in producer.contract['buffers']]
    for b in consumer.contract['buffers']:
        c = copy.deepcopy(b)
        c['argument'] += a_n
        c['initialized'] = [dict(r, start=['view_offset', c['argument']]) for r in c['initialized']]
        buffers.append(c)
    by_argument = {b['argument']: b for b in buffers}
    for t in (t_a, a_n + t_b):                       # F does not touch T
        by_argument[t].update(readable=False, writable=False, initialized=[])
    scalars = [copy.deepcopy(s) for s in producer.contract['scalars']] + \
        [dict(copy.deepcopy(s), argument=s['argument'] + a_n) for s in consumer.contract['scalars']]
    buffer_args = sorted(by_argument)
    # separated from every other view: the intermediate (both parameters) and every view F writes
    special = {t_a, a_n + t_b} | {b['argument'] for b in buffers if b['writable']}
    storages = {i: arguments[i][1] for i in buffer_args}
    for i in special:
        for j in buffer_args:
            if j != i and tuple(arguments[j][1:]) != tuple(arguments[i][1:]) and storages[j] == storages[i]:
                raise lower.Unsupported('inline', 'a separated view shares a storage')
    separations = sorted({tuple(sorted((i, j))) for i in special for j in buffer_args
                          if j != i and tuple(arguments[j][1:]) != tuple(arguments[i][1:])})
    contract = {'schema': 'kcert.source-contract/v1', 'buffers': [by_argument[i] for i in buffer_args],
                'scalars': scalars, 'separations': [list(p) for p in separations]}
    witness = _witness(arguments, _sizes(producer) + _sizes(consumer))
    steps = [(name, [sites_[0] + added] + list(sites_[1:]) if sites_ else list(sites_), list(integers), list(strings))
             for name, sites_, integers, strings in consumer.steps]
    notes = dict(consumer.notes, inline=list(consumer.notes.get('inline', [])) + [{'sites': sites}])
    return lower.Kernel(family=consumer.family, source=text, contract=contract, witness=witness, steps=steps,
                        arguments=arguments, policy='exact', notes=notes)


# ---------------------------------------------------------------- the checked relation (pipeline-fusion-check, drop)
ENABLED = os.environ.get('KCERT_L3_INLINE', '0') == '1'      # opt-in: the beam offers inline groups only when set
_CHECKS = {}


def _flat(kernel):
    text = kernel.source.decode()
    return text.count('scf.for') == 1 and kernel.steps and \
        all(s[0] in ('loop.parallelize', 'loop.vectorize') for s in kernel.steps)


def check(producer, consumer, fused):
    """Retired legacy SameIndexFusion check (use kcert.Session.fuse())."""
    raise RuntimeError('fusion_inline.check is retired; use kcert.Session.fuse()')


def _storages(kernel, writable):
    buffers = {b['argument']: b for b in kernel.contract['buffers']}
    return {a[1] for i, a in enumerate(kernel.arguments) if a[0] == 'buffer' and i in buffers and
            bool(buffers[i]['writable' if writable else 'readable'])}


def group_kernels(ex, group):
    """The kernels of an 'inline' group {'kind': 'inline', 'plans': [one plan per stage], 'producers': [stages]}:
    each member stage's kernels for its plan, then, producer by producer in stage order, the producer's one flat
    kernel inlined into every kernel of a later member that reads its output, each link checked by
    pipeline-fusion-check (form F3, mode drop); the producers' kernels are dropped. Returns (kernels, workspaces).

    The composition rests on the record, as F1's dead intermediates do (fusion_f1): a producer's output is read by
    no stage after the group and is not returned, is written by no other member, and no member between the
    producer and its last consumer writes a storage the producer reads, so each consumer recomputes the words the
    producer would have stored (the pipeline with the producer repeated before each consumer has the same
    outcome); each repeated pair [producer; consumer] is then the checked link."""
    import plans
    first, count, plan = group['first'], group['count'], group['plan']
    counts = plan.get('counts') or [1] * len(plan['plans'])     # #1445 E2-LN: a joined member counts its stages
    members = [first + sum(counts[:m]) for m in range(len(counts))]
    last = first + count - 1
    if len(plan['plans']) != len(counts) or sum(counts) != count:
        raise lower.Unsupported('inline', 'one plan per member stage')
    kernels, workspaces, writes = {}, {}, {}
    for s, c, p in zip(members, counts, plan['plans']):
        if c == 1:
            ks, ws = plans.kernels(ex.infos[s], p, [], ex.infos[s]['out'])
        else:                        # a joined node (softmax_row, layernorm_row): its whole kernels, as a consumer
            ks, ws = ex.group_lowering({'first': s, 'count': c, 'plan': p})
        kernels[s] = list(ks)
        workspaces.update(ws)
        writes[s] = set().union(*[_storages(k, True) for k in ks]) if ks else set()
    protected = ex.protected_storages()
    links = []
    for p in sorted(plan['producers']):
        if p not in kernels or p == last:
            raise lower.Unsupported('inline', f'producer {p} is not an inner member')
        ks = kernels.pop(p)
        if len(ks) != 1 or not _flat(ks[0]):
            raise lower.Unsupported('inline', f'producer {p} is not one flat loop')
        producer = ks[0]
        out = tuple(ex.infos[p]['out'])
        if out[0] in protected or ex.last_reader(out[0]) > last:
            raise lower.Unsupported('inline', f'the output of producer {p} is read after the group or returned')
        if any(out[0] in writes[s] for s in members if s != p):
            raise lower.Unsupported('inline', f'another member writes the output storage of producer {p}')
        inputs = _storages(producer, False) - {out[0]}
        consumers = [s for s in sorted(kernels) if any(a[0] == 'buffer' and a[1] == out[0]
                                                       for k in kernels[s] for a in k.arguments)]
        if not consumers or consumers[0] < p:
            raise lower.Unsupported('inline', f'producer {p} has no later consumer')
        if any(inputs & writes[s] for s in members if p < s < consumers[-1]):
            raise lower.Unsupported('inline', f'a member between producer {p} and its consumers writes its input')
        for s in consumers:
            fused_list = []
            for k in kernels[s]:
                if any(a[0] == 'buffer' and a[1] == out[0] for a in k.arguments):
                    fused = inline_kernel(producer, k, out)
                    accepted, reason, relation = check(producer, k, fused)
                    if not accepted:
                        raise lower.Unsupported('inline', f'pipeline-fusion-check refused {p}->{s}: {reason}')
                    links.append((p, s, relation))
                    fused_list.append(fused)
                else:
                    fused_list.append(k)
            kernels[s] = fused_list
    result = [k for s in sorted(kernels) for k in kernels[s]]
    for k in result:
        k.notes = dict(k.notes, inline_links=[list(map(str, link)) for link in links])
    return result, workspaces


def numerics(plan):
    import plans
    order = {'ordered': 0, 'reordered': 1, 'tf32': 2}
    return max((plans.numerics(p) for p in plan['plans']), key=order.__getitem__)


def ranges(ex, config, gi, limit=10):
    """Candidate inline groups starting at group gi (an elementwise stage): the range grows to the last reader of
    each elementwise member's output until no member's output is read later (at most `limit` stages); every
    growth step is one candidate, with every elementwise member whose output is read only inside it a producer."""
    group = config[gi]
    first = group['first']
    if group['count'] != 1 or group['plan'].get('kind') == 'inline' or ex.infos[first]['family'] != 'elementwise':
        return []
    ends = {}
    j, stage = gi, first
    while j < len(config):
        ends[config[j]['first'] + config[j]['count'] - 1] = j
        j += 1
    protected = ex.protected_storages()

    def eligible(s):
        info = ex.infos[s]
        return info['family'] == 'elementwise' and info['out'][0] not in protected and \
            not info.get('in_place') and ex.last_reader(info['out'][0]) > s

    result, end = [], first
    while True:
        reach = max([ex.last_reader(ex.infos[s]['out'][0]) for s in range(first, end + 1) if eligible(s)] + [end])
        while reach not in ends and reach < len(ex.infos):
            reach += 1
        if reach <= end or reach - first + 1 > limit or reach not in ends:
            break
        end = reach
        span = config[gi:ends[end] + 1]
        joined_last = joined_consumer(ex, span[-1])
        if any(g['count'] != 1 or g['plan'].get('kind') == 'inline' or engine_cell(g)
               for g in (span[:-1] if joined_last else span)):
            break
        producers = [s for s in range(first, end + 1) if eligible(s) and ex.last_reader(ex.infos[s]['out'][0]) <= end]
        if producers:
            plan = {'kind': 'inline', 'plans': [g['plan'] for g in span], 'producers': producers}
            if joined_last:
                plan['counts'] = [g['count'] for g in span]
            result.append((ends[end], {'first': first, 'count': end - first + 1, 'plan': plan}))
        if joined_last:
            break
    return result


RESIDUAL = os.environ.get('KCERT_L3_RESIDUAL_ONEPASS', '0') == '1'    # #1522, opt-in (with lower.sink_residual_applies)


def residual_ranges(ex, config, gi):
    """#1522 (opt-in, KCERT_L3_RESIDUAL_ONEPASS=1): the one-pass residual apply relu_(add_(bn2(y2), bnD(yD))).
    lower.sink_residual_applies moved bn2's normalization stage next to the add_, so the stages are [bnD's
    normalization P, bn2's normalization, add_, relu_]. When group gi is P alone (one stage, a flat `bn_apply` plan) and
    the next group starts right after it, contains the in-place residual add_ and is the last reader of P's output (the
    F1 group [bn2's normalization, add_, relu_], each link checked by fusion_f1), the candidate is the inline group of
    both: P recomputed inside the consumer group's fused kernel (its output never stored), the link checked by
    pipeline-fusion-check form F3 (group_kernels, which re-checks the liveness conditions). Returns [(index of the
    last group replaced, candidate group)]."""
    import engine
    if gi + 1 >= len(config):
        return []
    group, nxt = config[gi], config[gi + 1]
    first = group['first']
    info = ex.infos[first]
    if group['count'] != 1 or group['plan'].get('kind') != 'bn_apply' or info.get('family') != 'bn' or \
            info.get('role') != 'apply':
        return []
    if nxt['first'] != first + 1 or nxt['plan'].get('kind') == 'inline' or engine_cell(nxt) or \
            engine.is_persistent(nxt) or ex.whole_info(nxt) is not None:
        return []
    last = nxt['first'] + nxt['count'] - 1
    out = tuple(info['out'])
    if out[0] in ex.protected_storages() or not nxt['first'] <= ex.last_reader(out[0]) <= last:
        return []
    if not any(ex.nodes[s]['op'] in lower.RESIDUAL_ADD_OPS for s in range(nxt['first'], last + 1)):
        return []
    plan = {'kind': 'inline', 'plans': [group['plan'], nxt['plan']], 'producers': [first]}
    if nxt['count'] > 1:
        plan['counts'] = [1, nxt['count']]
    return [(gi + 1, {'first': first, 'count': 1 + nxt['count'], 'plan': plan})]


def joined_consumer(ex, group):
    """#1445 E2-LN: the last member of an inline range may be a joined LayerNorm node whose one-pass plan reads its
    input in the raw mean order (#34's gathered order, `WarpRowLayerNormGather*`), or its serial stats + apply
    fallback. `loop.warp_row_layernorm` refuses an inlined source in the default 'shifted' order.
    The public exporter applies gathered softmax through three checked Session.fuse operations, followed by
    `loop.warp_row_softmax` in single order (bench/export/l3.py and bench/export/materialize.py).
    The raw order itself is offered only with KCERT_LAYERNORM_RAW=1 (family_layernorm); a saved raw-order plan
    decodes without it."""
    if group['count'] == 1 or engine_cell(group) or ex.whole_info(group) is None:
        return False
    plan = group['plan']
    return (plan.get('kind') == 'layernorm_row' and plan.get('mean_order', 'raw') == 'raw') or \
        plan.get('kind') == 'layernorm_whole'


def engine_cell(group):
    return group['plan'].get('kind') == 'cell'


def member_moves(ex, group, tf32):
    """Inline groups one member-plan move away: each consumer member's plan moves (the stages that received an
    inlined producer), and for a split reduction also C = 8 (the inlined partial reads fewer words per fold)."""
    import plans
    import family_reduce
    first, plan = group['first'], group['plan']
    producers = set(plan['producers'])
    out = []
    counts = plan.get('counts') or [1] * len(plan['plans'])
    for m, p in enumerate(plan['plans']):
        s = first + sum(counts[:m])
        if s in producers:
            continue
        reads = {ex.infos[q]['out'][0] for q in producers}
        sub = {'first': s, 'count': counts[m], 'plan': p}
        try:
            ks = plans.kernels(ex.infos[s], p, [], ex.infos[s]['out'])[0] if counts[m] == 1 else \
                ex.group_lowering(sub)[0]
        except lower.Unsupported:
            continue
        if not any(a[0] == 'buffer' and a[1] in reads for k in ks for a in k.arguments):
            continue
        moves = plans.plan_moves(ex.infos[s] if counts[m] == 1 else ex.group_info(sub), p, tf32=tf32)
        if p.get('kind') == 'reduce' and ex.infos[s].get('family') == 'reduce':
            info = ex.infos[s]
            notes = {k: info[k] for k in ('op', 'outer', 'inner', 'k', 'od', 'id', 'sk', 'extent')}
            moves += [q for q in (family_reduce.split_plan(notes, 8, b) for b in family_reduce.SPLIT_BLOCKS) if q]
        for q in moves:
            if q == p:
                continue
            plans_ = list(plan['plans'])
            plans_[m] = q
            out.append(dict(group, plan=dict(plan, plans=plans_)))
    return out
