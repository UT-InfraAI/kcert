"""Checked same-index fusion in the Level 3 tuner (generic-fusion F1, `pipeline-fusion-check`).

A group whose anchor plan ends in one flat loop (a batch-norm apply, an elementwise `pointwise` stage, a convolution's
flat bias epilogue) or (M2) in a row/column output-fold nest (a split-K reduce, `conv_folds`, a convolution's slice
reduce), and whose tail stages are out-of-place flat elementwise stages, is lowered, when `KCERT_L3_F1` is not '0', through the sealed core's
`pipeline-fusion-check` (runtime/compiler/fusion.py, `SameIndexFusion`, theorem `pipeline_fusion_check_sound`):

1. A = the anchor's kernel for the group's plan without a tail; B_j = the j-th tail stage's baseline kernel;
2. F = fuse_flat_sources(F_{j-1}, B_j) (untrusted text), with the fused contract: every
   parameter of both kernels, the intermediate T not readable (and written only under 'keep'), the consumer's
   output U and T separated from every other pipeline argument;
3. the request decides that F's serial outcomes are the two-stage pipeline's outcomes, bit for bit ('keep',
   `bitwise/v1`) or bit for bit outside T's allocation ('drop', `bitwise-outside/v1`); F is then mapped by the
   anchor's own steps (`loop.parallelize`, optionally `loop.vectorize`) as any flat source.

The mode of each link is chosen by liveness: 'drop' when no later stage reads T and the model does not return it
(engine.Executor.last_reader, the protected storages), 'keep' otherwise. The request only knows the later stages it
is sent; the tuner sends none, so the deadness of a dropped T rests on the record (as for M0's fusions).

An in-place tail (U = T: `relu_`, `hardtanh_`, `add_` on the anchor's output) is fused in mode 'inplace'
(`pipeline_fusion_inplace_check3_sound`, `bitwise/v1`): F stores only the tail's result, through the producer's
parameter of T (one parameter for T: the mapping must see one view). A chain (`add_` then `relu_`) is fused pairwise, the previous fused kernel as the producer; each link
is checked against its two-stage pipeline, and a chain of keep/inplace links refines the whole group's pipeline
(`same_index_chain_refines`, framework/SourcePipelineChain.v; record field 'whole').
Refused and therefore left to M0's text fusion (checked word for word
only, 'ordered'): a tail that reads the intermediate twice, an anchor that is not one flat loop. A body that reads
its own output at its own index (an in-place `add_` anchor; `add_` into the residual's storage) is the fourth
relation (`pipeline_fusion_inplace_check3_sound`, `pipeline_fusion_check2_sound`). `classify` names
the reason for every fused group.
"""
from __future__ import annotations

import copy
import os
import re

import lower
import plans

ENABLED = os.environ.get('KCERT_L3_F1', '1') != '0'
_CHECKS = {}          # fused source key -> (accepted, reason, relation)


def _param_names(source):
    text = source.decode() if isinstance(source, bytes) else source
    header = next(line for line in text.splitlines() if 'gpu.func' in line)
    params = header[header.index('(') + 1:header.rindex(')')]
    return [p.split(':')[0].strip().lstrip('%') for p in params.split(', ')]


def _loop_site(source):
    lines = (source.decode() if isinstance(source, bytes) else source).splitlines()
    head = next(i for i, line in enumerate(lines) if 'gpu.func' in line)
    loop = next(i for i, line in enumerate(lines) if line.strip().startswith('scf.for'))
    return loop - head - 1


def _flat(kernel):
    """Whether a kernel is one flat loop with the loop.parallelize step first."""
    text = kernel.source.decode()
    return (text.count('scf.for') == 1 and kernel.steps and kernel.steps[0][0] == 'loop.parallelize'
            and all(s[0] in ('loop.parallelize', 'loop.vectorize') for s in kernel.steps))


NEST_STEPS = ('loop.map_output_folds', 'loop.map_output_folds_tiled', 'loop.map_output_folds_lanes',
              'index.narrow_readonly', 'loop.unroll_hint')


def _split_nest(source: str):
    lines = source.splitlines()
    head = next(i for i, line in enumerate(lines) if 'gpu.func' in line)
    if not lines[head].rstrip().endswith('{'):
        for end in range(head + 1, len(lines)):
            if lines[end].rstrip().endswith('{'):
                declaration = lines[head] + ' ' + ' '.join(line.strip() for line in lines[head + 1:end + 1])
                lines = lines[:head] + [declaration] + lines[end + 1:]
                break
    row = next(i for i, line in enumerate(lines) if line.strip().startswith('scf.for'))
    column = next(i for i in range(row + 1, len(lines)) if lines[i].strip().startswith('scf.for'))
    def _end(idx):
        depth = 0
        for i in range(idx, len(lines)):
            depth += lines[i].count('{') - lines[i].count('}')
            if depth == 0:
                return i
        raise ValueError('unclosed block')
    column_end = _end(column)
    if _end(row) != column_end + 1:
        raise ValueError('the row body does not end in the column loop')
    header = lines[head]
    parameters = header[header.index('(') + 1:header.rindex(')')]
    body = [line.strip() for line in lines[column + 1:column_end]]
    if not body or not body[-1].startswith('memref.store'):
        raise ValueError('the column body does not end in its store')
    return (lines, head, parameters, [line.strip() for line in lines[head + 1:row]], lines[row].strip(),
            [line.strip() for line in lines[row + 1:column]], lines[column].strip(), body[:-1], body[-1])


def _nest(kernel):
    """Whether a kernel is a row/column output-fold nest (M2) mapped by the output-fold passes."""
    if not kernel.steps or not any(s[0].startswith('loop.map_output_folds') for s in kernel.steps) or \
            not all(s[0] in NEST_STEPS for s in kernel.steps):
        return False
    try:
        _split_nest(kernel.source.decode())
    except (ValueError, StopIteration):
        return False
    return True


def classify(ex, group):
    """[(tail stage index, 'f1' | reason)] for every tail stage of the group (no compiler call)."""
    result = []
    first, last = group['first'], group['first'] + group['count'] - 1
    value = tuple(ex.infos[first]['out'])
    for j in range(first + 1, last + 1):
        info = ex.infos[j]
        if info.get('in_place') or tuple(info['out']) == value:
            if tuple(info['out']) != value:
                # writes into another input (add_ into the residual): it reads its output at its index (fourth relation)
                result.append((j, 'f1') if sum(1 for a in info['kernel'].arguments if a[0] == 'buffer'
                                               and tuple(a[1:]) == value) == 1 else
                              (j, 'the tail reads the intermediate twice'))
            elif sum(1 for a in info['kernel'].arguments if a[0] == 'buffer' and tuple(a[1:]) == value) != 1:
                result.append((j, 'the tail reads the intermediate twice'))
            else:
                result.append((j, 'f1'))
        elif any(a[0] == 'buffer' and a[1] == info['out'][0] and tuple(a[1:]) != tuple(info['out'])
                 for a in info['kernel'].arguments) or \
                sum(1 for a in info['kernel'].arguments if a[0] == 'buffer' and tuple(a[1:]) == value) != 1:
            result.append((j, 'the tail reads its output storage, or the intermediate twice'))
        else:
            result.append((j, 'f1'))
        value = tuple(info['out'])
    return result


def needs_keep(ex, group):
    """Per tail link, whether the intermediate is live after the tail stage (then only F1 'keep' fuses it)."""
    first, last = group['first'], group['first'] + group['count'] - 1
    protected = ex.protected_storages()
    keeps, value = [], tuple(ex.infos[first]['out'])
    for j in range(first + 1, last + 1):
        info = ex.infos[j]
        live = tuple(info['out']) != value and (ex.last_reader(value[0]) > j or value[0] in protected)
        keeps.append(live)
        value = tuple(info['out'])
    return keeps


def _witness(arguments, sizes):
    """One allocation per distinct pipeline buffer (shared by every parameter bound to it), then the integers."""
    order, slots = [], []
    for a, size in zip(arguments, sizes):
        if a[0] != 'buffer':
            continue
        key = tuple(a[1:])
        if key not in order:
            order.append(key)
    biggest = {}
    for a, size in zip(arguments, sizes):
        if a[0] == 'buffer':
            biggest[tuple(a[1:])] = max(biggest.get(tuple(a[1:]), 0), size)
    base = lower.witness([(biggest[k], True) for k in order], [])
    for a in arguments:
        slots.append({'allocation': order.index(tuple(a[1:]))} if a[0] == 'buffer' else {'integer': a[1]})
    return {'arguments': slots, 'allocations': base['allocations']}


def _sizes(kernel):
    """Bytes per argument (buffers from the kernel's witness, integers 0)."""
    out, allocations = [], kernel.witness['allocations']
    for slot in kernel.witness['arguments']:
        out.append(allocations[slot['allocation']]['size'] - 16 if 'allocation' in slot else 0)
    return out


def _bindings(arguments, pipeline):
    result = []
    for a in arguments:
        if a[0] == 'buffer':
            key = tuple(a[1:])
            if key not in pipeline:
                pipeline.append(key)
            result.append({'argument': pipeline.index(key)})
        else:
            result.append({'index': a[1]})
    return result


def fuse_pair(producer, consumer, intermediate, mode):
    """Retired legacy text fusion helper (use kcert.Session.fuse())."""
    raise RuntimeError('fusion_f1.fuse_pair is retired; use kcert.Session.fuse()')


def check(stages, fused_kernel, mode):
    """Retired legacy SameIndexFusion check (use kcert.Session.fuse())."""
    raise RuntimeError('fusion_f1.check is retired; use kcert.Session.fuse()')


def maps(kernel):
    """Retired legacy Compiler mapping check (use kcert.Session)."""
    raise RuntimeError('fusion_f1.maps is retired; use kcert.Session')


def _tile_group(ex, group, info, plan, out, producer):
    """Retired legacy tile-anchor check (use kcert.Session)."""
    raise RuntimeError('fusion_f1._tile_group is retired; use kcert.Session')


def group_kernels(ex, group, info, plan, out):
    """The F1 kernels of a group ([kernel], workspaces, record) or None when a link is outside M1 or refused;
    record = {'links': [(mode, relation)], 'whole': theorem covering the whole group or None, 'reason': ...}."""
    if not ENABLED or group['count'] < 2:
        return None
    reasons = classify(ex, group)
    if any(r != 'f1' for _, r in reasons):
        return None, {'reason': '; '.join(sorted({r for _, r in reasons if r != 'f1'}))}
    anchor, workspaces = plans.kernels(info, plan, [], info['out'])
    if len(anchor) == 1 and anchor[0].steps and anchor[0].steps[0][0] in (
            'contraction.ordered_fp32_tiles_epilogue', 'contraction.tf32_mma_gemm_epilogue'):
        return _tile_group(ex, group, info, plan, out, anchor[0])
    # The tail fuses into the anchor plan's last kernel, which writes the anchor's output: one flat loop (M1) or a
    # row/column output-fold nest (M2: split-K reduces, conv_folds, conv reduces); the earlier kernels are kept.
    if not anchor or not (_flat(anchor[-1]) or _nest(anchor[-1])) or \
            not any(a[0] == 'buffer' and tuple(a[1:]) == tuple(info['out']) for a in anchor[-1].arguments):
        return None, {'reason': 'the anchor plan does not end in one flat loop or an output-fold nest writing its output'}
    head, producer = list(anchor[:-1]), anchor[-1]
    nest = _nest(producer)
    keeps = needs_keep(ex, group)
    links = []
    for (j, _), keep in zip(reasons, keeps):
        tail_info = ex.infos[j]
        consumer, _ = plans.kernels(tail_info, plans.baseline(tail_info), [], tail_info['out'])
        if len(consumer) != 1 or not _flat(consumer[0]):
            return None, {'reason': 'the tail stage is not one flat loop'}
        consumer = consumer[0]
        in_place = tuple(tail_info['out']) == (tuple(ex.infos[j - 1]['out']) if j - 1 > group['first'] else tuple(info['out']))
        mode = 'inplace' if in_place else ('keep' if keep else 'drop')
        intermediate = tuple(ex.infos[j - 1]['out']) if j - 1 > group['first'] else tuple(info['out'])
        try:
            fused = fuse_pair(producer, consumer, intermediate, mode)
        except (lower.Unsupported, ValueError) as error:
            return None, {'reason': f'fused text: {error}'[:200]}
        accepted, reason, relation = check([(producer, None), (consumer, None)], fused, mode)
        if not accepted:
            return None, {'reason': f'pipeline-fusion-check refused: {reason}'}
        links.append((mode, relation))
        producer = fused
    mapped, why = maps(producer)
    if not mapped:
        return None, {'reason': f"the fused source's mapping is refused: {why}"}
    # A chain of keep/inplace links is one theorem about the whole group: same_index_chain_refines
    # (framework/SourcePipelineChain.v); a single link is its pairwise theorem. The request's non-in-place answer
    # is pipeline_fusion_check3_sound (M1's checks, then the output-fold nest check of M2).
    if len(links) == 1:
        whole = 'pipeline_fusion_inplace_check3_sound' if links[0][0] == 'inplace' else 'pipeline_fusion_check3_sound'
    elif all(mode in ('keep', 'inplace') for mode, _ in links) and not nest:
        whole = 'same_index_chain_refines'
    else:
        whole = None                     # a dropped intermediate inside a chain (or an M2 chain): each link is credited
    return (head + [producer], workspaces), {'links': links, 'whole': whole, 'form': 'nest' if nest else 'flat'}
