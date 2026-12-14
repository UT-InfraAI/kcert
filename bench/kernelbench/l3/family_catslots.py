"""Convolutions stored straight into their slots of a channel `cat` (issue #1366).

On by default; KCERT_L3_CAT_SLOTS=0 turns off the search move (a saved group is still decoded).

A channel cat (dim 1 of NCHW: outer = batch, inner = OH*OW) whose every input is the output of a convolution
(with in-place elementwise tails such as `relu_`) that no other stage reads is one *group* over the stages from
the first branch's convolution to the cat:

  {'kind': 'cat_slots', 'branches': [plan_0, plan_1, ...], 'others': [plan, ...]}
      one family_conv plan per cat input (cat order) and one plan per other unit (span order)

Branch p's convolution runs once per image b at batch 1, with the family's own kernels for plan_p and the
branch's tail fused as usual (plans.kernels), reading image b of its input (the buffer argument's offset
b*IC*H*W) and writing its OC_p*inner contiguous words at (b*C + lo_p)*inner of the cat output: the slot,
carried by the buffer argument's offset, with the store at %i as every family already emits. So no new kernel
shape and no compiler change: the same per-(batch, ...) launches family_conv's grouped plans and family_cat's
'copies' mode use. The convolution outputs and the cat stage are never written or run; the record proves them
dead (engine.Executor.cat_slots_info: each is read only by its tail and the cat, and is not a model output).

Each branch has a mode ('modes', default 'image'; issue #1408):
  'image'   - the convolution once per image at batch 1 into the image's slot (above);
  'pitched' - the whole-batch plan with the cat's image pitch (family_conv.image_out): only a plan whose every
              store is one launch per image takes it (#6's chunked TF32 3x3 copy-back, one copy per image and chunk),
              so the convolution keeps its whole-batch launches and only its copy-back's offsets change;
  'copy'    - the whole-batch plan into the branch's own output, then one flat copy per image into the slot (the
              cat's 'copies' mode for this input alone).
Whatever the modes, every store of the group into the cat output is checked against the slots
(`branch_slots`: each store inside one slot of its own branch, every slot covered) and the slots tile the output
exactly once (`tiles`), from the kernels' writable buffer arguments and their memref extents; other units must not
store into it.

Other stages may sit inside the span (#6, issue #1408: the 1x1 reduce convolutions before the 3x3 and 5x5
branches, and the max pool before the pool branch's 1x1): each is an *other* unit, a stage and its in-place unary
tail, run whole-batch with its own plan ('others', in span order), in the span's stage order with the branches.
They write no cat input, and read or write neither a branch output nor the cat output's storage.

Each output word is the branch plan's word for that image (the per-image kernels are the plan's kernels at batch
1), so the group's numerics are its branches' (the furthest of them) and the engine checks the group's cat
output against the cat's reference as for any group.

Measured on #17 (SqueezeNet Fire, batch 128, 4 GiB cat output; A100, issue #1366): the strict route's two
expand convolutions and the gather cat took 19.78 ms, the slot group 13.67 ms, bit for bit the same output.
"""
from __future__ import annotations

import math

import family_cat
import family_conv
import lower
import plans

FAMILY = 'cat_slots'
KINDS = {'cat_slots'}
LOWERINGS = {}
TAIL_OPS = set()
MAX_LAUNCHES = 4096            # per-image launches over all branches


def image_info(branch, b, out):
    """Branch info at batch 1 for image b, writing at `out` (storage, element offset)."""
    info = branch['info']
    a = (info['a'][0], info['a'][1] + b * branch['in_words'])
    return dict(info, batch=1, a=a, out=tuple(out), out_elements=branch['out_words'])


def slot(info, branch, b):
    storage, offset = info['out']
    return storage, offset + (b * info['channels'] + branch['lo']) * info['inner']


def baseline(info):
    return {'kind': 'cat_slots',
            'branches': [plans.baseline(image_info(br, 0, slot(info, br, 0))) for br in info['branches']],
            'others': [plans.baseline(o['info']) for o in info.get('others', [])]}


def tiles(info, written):
    """Whether the (offset, words) regions the branch launches write tile the cat output exactly once."""
    at = info['out'][1]
    for offset, words in sorted(written):
        if offset != at:
            return False
        at += words
    return at == info['out'][1] + info['out_elements']


MODES = ('image', 'pitched', 'copy')


def branch_kernels(info, branch, bplan, mode):
    """(kernels, workspaces, [(slot offset, words)]) of one branch in one mode:
    'image'   - its convolution once per image at batch 1, stored into the image's slot;
    'pitched' - the whole-batch plan with the output pitch of the cat (family_conv.image_out): only plans that
                store each image in its own launch (#6's chunked TF32 3x3 copy-back) write their slots this way;
    'copy'    - the whole-batch plan into the branch's own output, then one flat copy per image into its slot (the
                cat's 'copies' mode for this input alone)."""
    binfo, storage, offset = branch['info'], info['out'][0], info['out'][1]
    written, ks, ws = [], [], {}
    if mode == 'image':
        for b in range(info['batch']):
            image = image_info(branch, b, slot(info, branch, b))
            kb, wb = plans.kernels(image, bplan, list(branch['tail']), image['out'])
            ks += kb
            ws.update(wb)                  # per image the same workspaces: the launches run in order
        return ks, ws, None
    if mode == 'pitched':
        target = slot(info, branch, 0)
        ks, ws = plans.kernels(dict(binfo, out_pitch=info['channels'] * info['inner']), bplan, list(branch['tail']),
                               target)
        return ks, ws, None
    if mode == 'copy':
        ks, ws = plans.kernels(binfo, bplan, list(branch['tail']), binfo['out'])
        n = branch['out_words']
        source, site = family_cat.copy_source(n)
        roles = [(n, 'in'), (n, 'out')]
        for b in range(info['batch']):
            ks.append(lower.Kernel(
                family='cat_copy', source=source, contract=family_conv.flat_contract(roles, n),
                witness=family_conv.flat_witness(roles),
                steps=[('loop.parallelize', [site], [min(65535, math.ceil(n / COPY_BLOCK)), COPY_BLOCK], [])],
                arguments=[('buffer', binfo['out'][0], binfo['out'][1] + b * n), ('buffer', *slot(info, branch, b)),
                           ('integer', n)], notes={'n': n}))
        return ks, ws, None
    raise ValueError(f'branch mode {mode}')


COPY_BLOCK = 512


def branch_slots(info, branch, regions):
    """The branch's slots (offset, words), one per image, when every region its kernels store into the cat output
    lies inside one of them and together they cover each slot (an in-place epilogue rewrites its conv's slot);
    raises ValueError otherwise: a store across slots, into another branch's slot, or a slot left unwritten."""
    slots = [(slot(info, branch, b)[1], branch['out_words']) for b in range(info['batch'])]
    cover = {s: [] for s in slots}
    for offset, words in regions:
        owner = next((s for s in slots if s[0] <= offset and offset + words <= s[0] + s[1]), None)
        if owner is None:
            raise ValueError(f'a store at {offset} (+{words}) outside the slots of the branch at stage {branch["stage"]}')
        cover[owner].append((offset, offset + words))
    for (start, words), spans in cover.items():
        at = start
        for lo, hi in sorted(spans):
            if lo > at:
                break
            at = max(at, hi)
        if at != start + words:
            raise ValueError(f'a slot of the branch at stage {branch["stage"]} is not written')
    return slots


def pitched_ok(info, branch, bplan):
    """Whether the branch's whole-batch plan stores each image straight into its slot under the cat's pitch."""
    try:
        ks, _, _ = branch_kernels(info, branch, bplan, 'pitched')
    except Exception:
        return False
    try:
        branch_slots(info, branch, written_slots(info, ks))
    except ValueError:
        return False
    return True


def written_slots(info, kernels):
    """(offset, words) of every store of these kernels into the cat output's storage: each writable buffer argument
    (the contract's buffers) bound to that storage, with the extent of its memref parameter in the source (the
    words the kernel may store; premise_check.memref_parameters)."""
    import premise_check
    storage, regions = info['out'][0], []
    for k in kernels:
        writable = {b['argument'] for b in k.contract.get('buffers', []) if b.get('writable')}
        memrefs = premise_check.memref_parameters(k.source)
        for i, argument in enumerate(k.arguments):
            if argument[0] == 'buffer' and argument[1] == storage and i in writable:
                if i not in memrefs:
                    raise ValueError(f'no memref extent for argument {i} of {k.family}')
                regions.append((argument[2], memrefs[i][0]))
    return regions


def kernels(info, plan, tail, out):
    if tail:
        raise ValueError('a cat_slots group has no tail')
    others = info.get('others', [])
    modes = plan.get('modes') or ['image'] * len(info['branches'])
    if len(plan['branches']) != len(info['branches']) or len(plan.get('others', [])) != len(others) or \
            len(modes) != len(info['branches']):
        raise ValueError('one plan per cat input and per other unit')
    result, workspaces, covered = [], {}, []
    order = info.get('order') or [['branch', p] for p in range(len(info['branches']))]
    for role, index in order:           # the span's stage order: an other unit may feed a later branch (#6)
        if role == 'other':
            unit = others[index]
            ks, ws = plans.kernels(unit['info'], plan['others'][index], list(unit['tail']), unit['info']['out'])
            if written_slots(info, ks):
                raise ValueError('an other unit stores into the cat output')
        else:
            branch = info['branches'][index]
            ks, ws, _ = branch_kernels(info, branch, plan['branches'][index], modes[index])
            covered += branch_slots(info, branch, written_slots(info, ks))
        result += ks
        workspaces.update(ws)
    if not tiles(info, covered):
        raise ValueError('the stores into the cat output do not tile it exactly once')
    if len(result) > MAX_LAUNCHES:
        raise ValueError(f'{len(result)} launches')
    return result, workspaces


def moves(info, plan, tf32):
    """One branch's plan moved one step (family_conv.moves at batch 1 for an 'image' branch, at the whole batch
    otherwise), one branch's mode changed, or one other unit's plan moved."""
    result = []
    modes = plan.get('modes') or ['image'] * len(info['branches'])
    for p, branch in enumerate(info['branches']):
        image = image_info(branch, 0, slot(info, branch, 0)) if modes[p] == 'image' else branch['info']
        for m in plans.plan_moves(image, plan['branches'][p], tf32=tf32):
            branches = list(plan['branches'])
            branches[p] = m
            result.append(dict(plan, branches=branches, modes=list(modes)))
        for mode in MODES:
            if mode != modes[p]:
                changed = list(modes)
                changed[p] = mode
                result.append(dict(plan, modes=changed))
    for q, unit in enumerate(info.get('others', [])):
        for m in plans.plan_moves(unit['info'], plan['others'][q], tf32=tf32):
            others = list(plan['others'])
            others[q] = m
            result.append(dict(plan, others=others))
    return result


ORDER = {'ordered': 0, 'reordered': 1, 'tf32': 2}


def numerics(plan):
    return max((plans.numerics(p) for p in plan['branches'] + plan.get('others', [])), key=ORDER.__getitem__)
