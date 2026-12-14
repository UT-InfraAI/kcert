"""Half-tile fragment moments for #988 (moments part): the restated source order, the fused store's emission and the
stats combine. The definitions follow analyses/numerics/WgmmaFoldFragments.v.

Layout: `y` is the conv's NCHW output viewed as (images, oc, plane), row `g = b*oc + c`. The im2col consumers hold
64 consecutive linear pixels `b*plane + p` each (global half-tile `H`). Fragment `j` of image `b` is the part of
half-tile `b*plane//64 + j` inside image `b`. Each row folds each fragment in increasing position order from (+0, +0):
`d = y - anchor[g]`, `s1 += d`, `s2 += d*d`, every operation an FP32 round to nearest even, NaN results canonical.
Slot `j` of row `g` is stored at `g*slots + j` (#17's layout). Stats folds the `slots` pairs of a row in increasing
`j` from +0 (norms.stats with count = slots).
"""
from __future__ import annotations

import numpy as np

HALF = 64
CANONICAL_NAN = np.uint32(0x7FC00000)
_ZERO = np.float32(0.0)


def first(plane, b):
    return (b * plane) // HALF


def last(plane, b):
    return ((b + 1) * plane - 1) // HALF


def fragment(plane, b, j):
    """The local positions of fragment j of image b (WgmmaFoldFragments.wmf_frag); empty past the image."""
    h = first(plane, b) + j
    lo = max(HALF * h, b * plane) - b * plane
    hi = min(HALF * h + HALF, (b + 1) * plane) - b * plane
    return range(lo, max(lo, hi))


def slots_ok(plane, slots, b):
    return (b + 1) * plane <= HALF * (first(plane, b) + slots)


def slots_for(plane, images):
    """The fewest slots that cover every image (each image's half-tile count)."""
    return max(last(plane, b) - first(plane, b) + 1 for b in range(images))


def general_slots(plane):
    """ceil(plane/64) + 1: enough for any image (WgmmaFoldFragments.wmf_slots_sufficient)."""
    return (plane + 63) // 64 + 1


def emitter(plane, b, j):
    """The half-tile that writes slot j of image b (WgmmaFoldFragments.wmf_emitter)."""
    return min(first(plane, b) + j, last(plane, b))


def path_additions(slots):
    """Roundings on a term's path: at most 64 in its fragment, then `slots` in the stats fold."""
    return HALF + slots


def _canon(x):
    x = np.asarray(x, dtype=np.float32)
    bits = x.view(np.uint32).copy()
    bits[np.isnan(x)] = CANONICAL_NAN
    return bits.view(np.float32)


def _step(s1, s2, z, a):
    with np.errstate(all='ignore'):
        d = _canon(np.float32(z) - np.float32(a))
        q = _canon(d * d)
        return _canon(s1 + d), _canon(s2 + q)


def _check(y, anchor):
    if y.ndim != 3 or y.dtype != np.float32:
        raise ValueError('expected y as a float32 (images, oc, plane) array')
    images, oc, _ = y.shape
    anchor = np.asarray(anchor, dtype=np.float32).reshape(-1)
    if anchor.shape != (images * oc,):
        raise ValueError('expected one anchor word per row')
    return anchor.reshape(images, oc)


def source_trace(y, anchor, b, c, slots):
    """The restated source order for one row, scalar by scalar: [(slot, events, (s1, s2))], events being the
    (local position, raw word) pairs in fold order."""
    a = _check(y, anchor)[b, c]
    plane = y.shape[2]
    out = []
    for j in range(slots):
        s1 = s2 = np.array([_ZERO], dtype=np.float32)
        events = []
        for p in fragment(plane, b, j):
            events.append((p, int(y[b, c, p].view(np.uint32))))
            s1, s2 = _step(s1, s2, y[b, c, p], a)
        out.append((j, tuple(events), (int(s1.view(np.uint32)[0]), int(s2.view(np.uint32)[0]))))
    return out


def source_partials(y, anchor, slots):
    """The restated source order for every row, vectorized over rows and slots: t1, t2 of shape
    (images, oc, slots)."""
    a = _check(y, anchor)
    images, oc, plane = y.shape
    if not all(slots_ok(plane, slots, b) for b in range(images)):
        raise ValueError(f'{slots} slots do not cover every image of plane {plane}')
    lo = np.zeros((images, slots), dtype=np.int64)
    size = np.zeros((images, slots), dtype=np.int64)
    for b in range(images):
        for j in range(slots):
            r = fragment(plane, b, j)
            lo[b, j], size[b, j] = r.start, len(r)
    s1 = np.zeros((images, oc, slots), dtype=np.float32)
    s2 = np.zeros((images, oc, slots), dtype=np.float32)
    rows = np.arange(images)[:, None, None]
    chans = np.arange(oc)[None, :, None]
    for k in range(HALF):
        live = (k < size)[:, None, :]
        if not live.any():
            break
        p = np.minimum(lo + k, plane - 1)[:, None, :]
        z = y[rows, chans, p]
        n1, n2 = _step(s1, s2, z, a[:, :, None])
        s1 = np.where(live, n1, s1)
        s2 = np.where(live, n2, s2)
    return s1, s2


def tile_emission(y, anchor, slots, *, rows_per_pass=16):
    """What the fused store writes, half-tile by half-tile, as the printer design does it: the consumer stages its
    64 rows in passes of `rows_per_pass`; thread c folds its channel's staged pixels in row order, continuing the
    carry across passes, closes a fragment at an image boundary and at the end of the half-tile, and the half-tile
    holding an image's last pixel writes the image's empty slots past it as (+0, +0).

    Returns {(b, c, j): (half_tile, s1_bits, s2_bits)}; raises if a slot is written twice. This does not use
    `fragment`: it follows the linear pixels of the staged tile."""
    a = _check(y, anchor)
    images, oc, plane = y.shape
    total = images * plane
    out = {}

    def emit(b, c, h, s1, s2, j=None):
        j = h - first(plane, b) if j is None else j
        if not 0 <= j < slots:
            raise ValueError(f'image {b} needs slot {j} of {slots}')
        if (b, c, j) in out:
            raise ValueError(f'slot {(b, c, j)} written twice')
        out[(b, c, j)] = (h, int(np.asarray(s1).view(np.uint32)), int(np.asarray(s2).view(np.uint32)))

    for h in range((total + HALF - 1) // HALF):
        for c in range(oc):
            image, s1, s2 = None, _ZERO, _ZERO
            for start in range(0, HALF, rows_per_pass):
                for m in range(start, start + rows_per_pass):
                    q = HALF * h + m
                    if q >= total:
                        break
                    b = q // plane
                    if b != image:
                        if image is not None:
                            emit(image, c, h, s1, s2)
                        image, s1, s2 = b, _ZERO, _ZERO
                    s1, s2 = (v[()] for v in _step(s1, s2, y[b, c, q - b * plane], a[b, c]))
            if image is not None:
                emit(image, c, h, s1, s2)
            for b in range(images):
                if last(plane, b) == h:
                    for j in range(last(plane, b) - first(plane, b) + 1, slots):
                        emit(b, c, h, _ZERO, _ZERO, j)
    return out


def emission_arrays(emission, images, oc, slots):
    """The emission as t1, t2 arrays; raises if a slot is missing."""
    missing = [(b, c, j) for b in range(images) for c in range(oc) for j in range(slots) if (b, c, j) not in emission]
    if missing:
        raise ValueError(f'slots never written: {missing[:4]}')
    t = np.zeros((2, images, oc, slots), dtype=np.uint32)
    for (b, c, j), (_, w1, w2) in emission.items():
        t[0, b, c, j], t[1, b, c, j] = w1, w2
    return t[0].view(np.float32), t[1].view(np.float32)


def stats_combine(t1, t2):
    """Stats' fold of each row's slots in increasing order from +0 (WgmmaFoldFragments.wmf_combine)."""
    u1 = np.zeros(t1.shape[:-1], dtype=np.float32)
    u2 = np.zeros(t2.shape[:-1], dtype=np.float32)
    with np.errstate(all='ignore'):
        for j in range(t1.shape[-1]):
            u1 = _canon(u1 + t1[..., j])
            u2 = _canon(u2 + t2[..., j])
    return u1, u2


def column_partials(y, anchor):
    """Today's order for comparison (moments_fold raw, (b, c, column) owners over the rows from +0) with the same
    anchor words: t1, t2 of shape (images, oc, width) for a square plane."""
    a = _check(y, anchor)
    images, oc, plane = y.shape
    width = int(round(plane ** 0.5))
    if width * width != plane:
        raise ValueError('column order needs a square plane')
    grid = y.reshape(images, oc, width, width)
    s1 = np.zeros((images, oc, width), dtype=np.float32)
    s2 = np.zeros((images, oc, width), dtype=np.float32)
    for h in range(width):
        s1, s2 = _step(s1, s2, grid[:, :, h, :], a[:, :, None])
    return s1, s2


def check(y, anchor, t1, t2, slots):
    """The fused route's gate: every slot bitwise the restated source order. Returns the mismatch count."""
    r1, r2 = source_partials(y, anchor, slots)
    bits = lambda v: np.asarray(v, dtype=np.float32).view(np.uint32)
    return int(np.count_nonzero(bits(t1) != bits(r1)) + np.count_nonzero(bits(t2) != bits(r2)))
