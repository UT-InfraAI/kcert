"""Runtime selection on the actual packed post-projection FP32 words."""
from __future__ import annotations

import struct
from functools import lru_cache

from kcert.launch import PreparedLaunch


def prepared_group(prepared, start, stop):
    """Select a contiguous interval of the already prepared original launches."""
    if not 0 <= start <= stop <= len(prepared._stages):
        raise ValueError('the requested stage interval is outside the original pipeline')
    return PreparedLaunch(prepared._pipeline, prepared._stages[start:stop])


def root_tensor(torch, pipeline, buffers, name):
    """Borrow the original FP32 storage on the current CUDA device while its pipeline lives."""
    for pub in pipeline.plan.public_params:
        if pub.name == name:
            value = buffers[name] if name in buffers else buffers[pub.param]
            if value.dtype != torch.float32 or not value.is_contiguous() or value.numel() != pub.extent:
                raise ValueError(f'incompatible public FP32 storage {name}')
            return value.view(-1)
    for item in pipeline.plan.internal_buffers:
        if item.name == name:
            if item.elem != 'f32' or not pipeline._loaded:
                raise ValueError(f'inaccessible internal FP32 storage {name}')
            class Borrowed:
                __cuda_array_interface__ = dict(version=3, shape=(item.extent,), typestr='<f4',
                                                data=(pipeline._internal_addrs[item.alloc_id], False), strides=None)
            view = torch.as_tensor(Borrowed(), device=torch.device('cuda', torch.cuda.current_device()))
            if view.data_ptr() != pipeline._internal_addrs[item.alloc_id]:
                raise RuntimeError(f'the runtime copied internal storage {name}')
            return view
    raise ValueError(f'missing original storage {name}')


def squared_bin_max(torch, rows):
    """Maximum per-row fixed-point squared magnitude, in units of 1/65536."""
    magnitude = rows.view(torch.int32).bitwise_and(0x7fffffff)
    exponent = magnitude >> 23
    # The caller separately rejects exponent >= 129. Clamping also keeps
    # speculative arithmetic on every rejected encoding inside signed int32.
    shift = (142 - exponent).clamp(min=14, max=23)
    mantissa = (magnitude & 0x007fffff) + 0x00800000
    bins = torch.where(exponent < 119, 1, 1 + (mantissa >> shift))
    return (bins * bins).sum(dim=-1, dtype=torch.int32).amax()


@lru_cache(maxsize=1)
def compiled_squared_bin_max():
    import torch
    return torch.compile(lambda rows: squared_bin_max(torch, rows), fullgraph=True, dynamic=False)


def norm_rows(torch, q, k, model):
    length, depth = 512, 96
    if model not in (43, 44) or q.numel() != k.numel() or q.numel() % (length * depth):
        raise ValueError('unsupported packed tensor geometry for the norm guard')
    if not q.is_contiguous() or not k.is_contiguous():
        raise ValueError('expected contiguous row-major Q and depth-major packed K')
    query = q.view(-1, length, depth)
    key = k.view(-1, depth, length).transpose(-1,-2)
    reduction = compiled_squared_bin_max() if q.is_cuda else lambda rows: squared_bin_max(torch, rows)
    return reduction(query), reduction(key)


def guarded_words(torch, q, k, v, mask, *, qk_bound, native_mma, norm_model=None):
    """Test finite-magnitude and no-subnormal premises on raw FP32 representations."""
    def threshold(f):
        return struct.unpack('>I', struct.pack('>f', f))[0]

    if norm_model is not None and (norm_model not in (43,44) or qk_bound != 4.0):
        raise ValueError('unsupported norm domain')
    v_bound = 4.0 if norm_model is not None else 1.0
    tests = []
    for i, tensor in enumerate((q, k, v)):
        if tensor.dtype != torch.float32 or not tensor.numel():
            raise ValueError('the attention boundary must be nonempty binary32')
        magnitude = tensor.view(torch.int32).bitwise_and(0x7fffffff)
        tests.append(magnitude.amax() < threshold(qk_bound if i < 2 else v_bound))
        if native_mma and i < 2:
            tests.append(((magnitude == 0) | (magnitude >= 0x00800000)).all())
    if norm_model is not None:
        qsum, ksum = norm_rows(torch, q, k, norm_model)
        tests.extend((qsum <= 128 * 65536, ksum <= 128 * 65536))
    if mask is not None:
        if mask.dtype != torch.float32 or mask.shape != (512, 512) or mask.stride() != (1024, 1):
            raise ValueError('expected a 512 by 512 FP32 view with the original 1024-word row pitch')
        position = torch.arange(512, device=mask.device)
        inside = position[:, None] >= position[None, :]
        raw = mask.view(torch.int32)
        tests.append(torch.where(inside, raw == 0x3f800000, raw.bitwise_and(0x7fffffff) == 0).all())
    return bool(torch.stack(tests).all().item())


class GuardedAttentionLaunch:
    """Evaluate the checked packed-input domain after the original prefix at each invocation."""

    def __init__(self, prefix, fused, fallback, suffix, q, k, v, mask=None, *, qk_bound, native_mma, norm_model=None):
        self.norm_model = norm_model
        self.prefix, self.fused, self.fallback, self.suffix = prefix, fused, fallback, suffix
        self.q, self.k, self.v, self.mask = q, k, v, mask
        self.qk_bound, self.native_mma = qk_bound, native_mma

    def launch(self, *, stream=None):
        import torch
        current = torch.cuda.current_stream(self.q.device)
        if stream is None or stream == current.cuda_stream:
            selected = current
        elif isinstance(stream, torch.cuda.Stream):
            selected = stream
        else:
            selected = torch.cuda.ExternalStream(stream, device=self.q.device)
        with torch.cuda.stream(selected):
            handle = selected.cuda_stream
            self.prefix.launch(stream=handle)
            admitted = guarded_words(torch, self.q, self.k, self.v, self.mask,
                                     qk_bound=self.qk_bound, native_mma=self.native_mma, norm_model=self.norm_model)
            (self.fused if admitted else self.fallback).launch(stream=handle)
            self.suffix.launch(stream=handle)
        return 'fused' if admitted else 'original'
