"""Confirmation-time check of the declared TF32 value premise (#1404).

Every readable f32 buffer of a TF32 stage is declared, in its kcert.source-contract/v2 value premise, finite with
|x| < 2^54 and without subnormal words (lower.tf32_premised). For model inputs and weights the premise is a fact
about the data; for intermediate activations it is declared, not proved. beam.py's confirmation therefore launches
the configuration one kernel at a time on every confirmed seed and, just before each premised kernel, checks the
words of every premised buffer argument: the whole declared view, [offset, offset + extent) of its storage, with
the extent of the argument's memref type. A violation raises PremiseViolation, which fails the confirmation.

The word test is on the IEEE-754 binary32 bits: magnitude bits m = w & 0x7fffffff; non-finite when
m >= 0x7f800000; subnormal when 0 < m < 0x00800000; out of range when |x| >= 2^power (power 54: m >= 0x5a800000).
"""
import re
import struct

SUBNORMAL_LIMIT = 0x00800000        # the least normal magnitude
# The flagged premise of the pre-rounded G2 convolution (bench/kernelbench/l1/conv/conv_standard/prerounded.py,
# spec/problem/ValuePremise.v `flag_premise_valid`): when the view's flag word (at flag_index) is 1.0, every data
# word before it is a tf32-rna/v1 fixed point (its 13 low mantissa bits zero) with |x| < 2^56. A clear flag makes
# the premise vacuous: the kernel then runs its guarded tiles.
FLAGGED = 'tf32-flagged'
FLAG_SET = 0x3F800000
FLAGGED_POWER = 56
TF32_DROPPED_BITS = 0x1FFF
INFINITY_BITS = 0x7F800000
CHUNK = 1 << 26


class PremiseViolation(RuntimeError):
    """A premised TF32 stage read a word outside its declared value premise."""


def memref_parameters(source):
    """{parameter index: (elements, element type)} of the memref parameters of the source's gpu.func."""
    text = source.decode() if isinstance(source, bytes) else source
    start = text.find('gpu.func @')
    if start < 0:
        return {}
    header = text[text.index('(', start) + 1:]
    depth, end = 1, 0
    for end, ch in enumerate(header):
        depth += {'(': 1, ')': -1}.get(ch, 0)
        if depth == 0:
            break
    result = {}
    for i, p in enumerate(re.split(r',\s*(?=%)', header[:end])):
        m = re.search(r':\s*memref<(\d+)x(\w+)', p)
        if m:
            result[i] = (int(m.group(1)), m.group(2))
    return result


def premised_views(kernel):
    """The premised buffer arguments of a kernel: [{argument, storage, offset, extent, kinds, power}], from its
    contract's value premises, the premises it declares to this check only (lower.Kernel.premise_values, #1489:
    conv_wgmma's conv stage, whose compiler contract stays v1) and its source's memref extents. Empty for a kernel
    without value premises."""
    values = list(kernel.contract.get('values') or []) + list(getattr(kernel, 'premise_values', None) or [])
    if not values:
        return []
    by_argument = {}
    for v in values:
        by_argument.setdefault(v['argument'], []).append(v)
    memrefs = memref_parameters(kernel.source)
    views = []
    for argument, premises in sorted(by_argument.items()):
        bound = kernel.arguments[argument]
        if bound[0] != 'buffer':
            raise PremiseViolation(f'value premise on non-buffer argument {argument} of {kernel.family}')
        if argument not in memrefs or memrefs[argument][1] != 'f32':
            raise PremiseViolation(f'value premise on argument {argument} of {kernel.family}, not an f32 memref')
        kinds = sorted({p['kind'] for p in premises})
        unknown = set(kinds) - {'finite-magnitude', 'no-subnormal', FLAGGED}
        if unknown:
            raise PremiseViolation(f'unchecked value premise kinds {sorted(unknown)} on {kernel.family}')
        if FLAGGED in kinds and len(premises) != 1:
            raise PremiseViolation(f'a flagged premise with other premises on argument {argument} of {kernel.family}')
        powers = [p['magnitude_below_power'] for p in premises if p['kind'] == 'finite-magnitude']
        view = {'argument': argument, 'storage': bound[1], 'offset': bound[2], 'extent': memrefs[argument][0],
                'kinds': kinds, 'power': min(powers) if powers else None}
        if FLAGGED in kinds:
            view['flag_index'] = premises[0]['flag_index']
            if not 0 <= view['flag_index'] < view['extent']:
                raise PremiseViolation(f'flag index outside the view of argument {argument} of {kernel.family}')
        views.append(view)
    return views


def check_words(torch, words, *, power=None, no_subnormal=True):
    """Counts of the words of a 1-D float32 tensor outside the premise: non-finite, |x| >= 2^power (finite words
    only), subnormal; and the largest finite magnitude. Chunked, so the temporaries stay bounded."""
    if words.dtype != torch.float32 or words.dim() != 1:
        raise ValueError('check_words takes a 1-D float32 tensor')
    bits = words.view(torch.int32)
    counts = {'nonfinite': 0, 'magnitude': 0, 'subnormal': 0}
    first, largest = None, 0.0
    limit = None if power is None else int((127 + power) << 23)      # bits of 2^power
    for at in range(0, bits.numel(), CHUNK):
        m = bits[at:at + CHUNK] & 0x7FFFFFFF
        bad = {}
        if limit is not None:                     # finite-magnitude: finite and |x| < 2^power
            bad['nonfinite'] = m >= INFINITY_BITS
            bad['magnitude'] = (m >= limit) & (m < INFINITY_BITS)
        if no_subnormal:
            bad['subnormal'] = (m > 0) & (m < SUBNORMAL_LIMIT)
        for name, mask in bad.items():
            n = int(mask.sum())
            if n:
                counts[name] += n
                if first is None:
                    i = int(mask.nonzero()[0])
                    first = {'kind': name, 'index': at + i, 'bits': f'{int(bits[at + i]) & 0xFFFFFFFF:#010x}'}
        finite = m[m < INFINITY_BITS]
        if finite.numel():               # magnitude bits order as the magnitudes do
            largest = max(largest, struct.unpack('<f', struct.pack('<I', int(finite.max())))[0])
    return {'words': int(bits.numel()), **counts, 'max_abs': largest, 'first': first}


def check_flagged(torch, words, flag_index):
    """The flagged premise on a view: vacuous when words[flag_index] is not 1.0; otherwise counts of the data
    words [0, flag_index) that are not finite with |x| < 2^56 ('nonfinite', 'magnitude') or not tf32-rna/v1 fixed
    points ('not_tf32')."""
    flag = int(words[flag_index:flag_index + 1].view(torch.int32)[0]) & 0xFFFFFFFF
    if flag != FLAG_SET:
        return {'words': int(words.numel()), 'flag_set': False, 'nonfinite': 0, 'magnitude': 0, 'subnormal': 0,
                'not_tf32': 0, 'max_abs': None, 'first': None}
    result = check_words(torch, words[:flag_index], power=FLAGGED_POWER, no_subnormal=False)
    bits = words[:flag_index].view(torch.int32)
    not_tf32 = 0
    for at in range(0, bits.numel(), CHUNK):
        chunk = bits[at:at + CHUNK]
        mask = ((chunk & TF32_DROPPED_BITS) != 0) & ((chunk & 0x7FFFFFFF) < INFINITY_BITS)
        n = int(mask.sum())
        if n and result['first'] is None:
            i = int(mask.nonzero()[0])
            result['first'] = {'kind': 'not_tf32', 'index': at + i, 'bits': f'{int(chunk[i]) & 0xFFFFFFFF:#010x}'}
        not_tf32 += n
    return {**result, 'words': int(words.numel()), 'flag_set': True, 'not_tf32': not_tf32}


def check_view(torch, storage, view):
    """check_words on the declared view of a 1-D storage tensor (any dtype of width 4 is read as float32);
    check_flagged for a flagged view."""
    flat = storage if storage.dtype == torch.float32 else storage.view(torch.float32)
    words = flat[view['offset']:view['offset'] + view['extent']]
    if words.numel() != view['extent']:
        raise PremiseViolation(f"premised view [{view['offset']}, +{view['extent']}) exceeds storage "
                               f"{view['storage']} ({flat.numel()} words)")
    if FLAGGED in view['kinds']:
        return check_flagged(torch, words, view['flag_index'])
    return check_words(torch, words, power=view['power'], no_subnormal='no-subnormal' in view['kinds'])


def violations(result):
    return result['nonfinite'] + result['magnitude'] + result['subnormal'] + result.get('not_tf32', 0)
