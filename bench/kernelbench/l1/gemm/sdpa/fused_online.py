"""Strict FP32 word program of numerics/attention/Tile64.v, as a KCert stage."""
from __future__ import annotations

import math
import struct

from bench.export.l1 import export_l1_kernel
from bench.kernelbench.l1.norm.softmax.online.workload import EXP
from kcert import Session


def scale_word(scale: float | None) -> int | None:
    if scale is None:
        return None
    if not math.isfinite(scale) or abs(scale) > 1:
        raise ValueError('expected a finite FP32 scale with magnitude at most one')
    return struct.unpack('>I', struct.pack('>f', scale))[0]


def source(pairs: int, length: int, dim: int, *, scale: float | None, causal: bool) -> str:
    if min(pairs, length, dim) < 1 or length > 16384 or dim > 128 or pairs * length * dim >= 2**31:
        raise ValueError('unsupported contiguous self-attention shape')
    bits = scale_word(scale)
    mem = f'memref<{pairs * length * dim}xf32>'
    # The two score loops execute identical QK FMA chains. This scalar schedule
    # needs no global workspace, including for a partial last tile.
    def dot(tag: str, key: str) -> str:
        scale_op = (f'%{tag}_score = arith.mulf %{tag}_dot, %scale : f32' if bits is not None else '')
        return f'''%{tag}_key = arith.remui %{key}, %len : index
          %{tag}_row = arith.addi %first, %{tag}_key : index
          %{tag}_base = arith.muli %{tag}_row, %depth : index
          %{tag}_dot = scf.for %{tag}_d = %c0 to %depth step %c1 iter_args(%{tag}_acc = %zero) -> (f32) {{
            %{tag}_qi = arith.addi %qbase, %{tag}_d : index
            %{tag}_ki = arith.addi %{tag}_base, %{tag}_d : index
            %{tag}_q = memref.load %q[%{tag}_qi] : {mem}
            %{tag}_k = memref.load %k[%{tag}_ki] : {mem}
            %{tag}_a = math.fma %{tag}_q, %{tag}_k, %{tag}_acc : f32
            scf.yield %{tag}_a : f32
          }}
          {scale_op}'''

    suffix = 'score' if bits is not None else 'dot'
    live_ops = '''%position = arith.remui %row, %len : index
        %live = arith.addi %position, %c1 : index''' if causal else ''
    live = 'live' if causal else 'len'
    return f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @fused_online_sdpa(%q: {mem}, %k: {mem}, %v: {mem}, %out: {mem}, %active: index) kernel {{
      %c0 = arith.constant 0 : index
      %c1 = arith.constant 1 : index
      %len = arith.constant {length} : index
      %depth = arith.constant {dim} : index
      %tile = arith.constant 64 : index
      %zero = arith.constant 0.0 : f32
      %unit = arith.constant 1.0 : f32
      {f'%scale = arith.constant 0x{bits:08X} : f32' if bits is not None else ''}
      scf.for %row = %c0 to %active step %c1 {{
        %qbase = arith.muli %row, %depth : index
        %pair = arith.divui %row, %len : index
        %first = arith.muli %pair, %len : index
        {live_ops}
        scf.for %col = %c0 to %depth step %c1 {{
          {dot('first', 'c0')}
          %final_m, %final_l, %final_o = scf.for %base = %c0 to %{live} step %tile iter_args(%old_m = %first_{suffix}, %old_l = %zero, %old_o = %zero) -> (f32, f32, f32) {{
            %next = arith.addi %base, %tile : index
            %tail = arith.cmpi ult, %{live}, %next : index
            %end = arith.select %tail, %{live}, %next : index
            %m = scf.for %max_j = %base to %end step %c1 iter_args(%mx = %old_m) -> (f32) {{
              {dot('max', 'max_j')}
              %higher = arith.cmpf ogt, %max_{suffix}, %mx : f32
              %new_m = arith.select %higher, %max_{suffix}, %mx : f32
              scf.yield %new_m : f32
            }}
            %change = arith.subf %old_m, %m : f32
            %f = math.exp %change {EXP} : f32
            %den = arith.mulf %old_l, %f : f32
            %num = arith.mulf %old_o, %f : f32
            %l, %o = scf.for %acc_j = %base to %end step %c1 iter_args(%s = %den, %a = %num) -> (f32, f32) {{
              {dot('term', 'acc_j')}
              %shift = arith.subf %term_{suffix}, %m : f32
              %w = math.exp %shift {EXP} : f32
              %sv = math.fma %w, %unit, %s : f32
              %vi = arith.addi %term_base, %col : index
              %val = memref.load %v[%vi] : {mem}
              %av = math.fma %w, %val, %a : f32
              scf.yield %sv, %av : f32, f32
            }}
            scf.yield %m, %l, %o : f32, f32, f32
          }}
          %result = arith.divf %final_o, %final_l : f32
          %dst = arith.addi %qbase, %col : index
          memref.store %result, %out[%dst] : {mem}
        }}
      }}
      gpu.return
    }}
  }}
}}
'''


def scalar_program(pairs: int, length: int, dim: int, *, scale: float | None, causal: bool, wide_inputs=False, native_mma=False):
    from bench.kernelbench.l1.gemm.sdpa.materialized import input_contract

    text = source(pairs, length, dim, scale=scale, causal=causal)
    rows = pairs * length
    contract = {'schema': 'kcert.source-contract/v2',
                'scalars': [{'argument': 4, 'lower': 0, 'upper': rows}],
                'buffers': [{'argument': i, 'alignment': 4, 'readable': i < 3, 'writable': i == 3,
                             'initialized': [{'start': ['view_offset', i], 'length': ['constant', rows*dim*4]}]
                             if i < 3 else []} for i in range(4)],
                'separations': [[i, 3] for i in range(3)],
                'values': input_contract(dim, scale, wide_inputs, native_mma)}
    return export_l1_kernel(text, contract, name='fused_online_sdpa', stage_id='attention')


def session(pairs: int, length: int, dim: int, *, scale: float | None, causal: bool, cooperative=False, tf32=False, wide_inputs=False, native_mma=False, pruned=False, **session_options) -> Session:
    if (native_mma or wide_inputs) and not cooperative:
        raise ValueError('the selected attention schedule requires cooperative lowering')
    program = scalar_program(pairs, length, dim, scale=scale, causal=causal, wide_inputs=wide_inputs, native_mma=native_mma)
    rows = pairs * length
    if cooperative:
        from bench.kernelbench.l1.gemm.sdpa.materialized import schedule
        variant, policy = schedule(tf32, native_mma, wide_inputs, pruned)
        s = Session(program.mlir, program.contract, target='h100@v0', request_timeout=600,
                    allowed_policies=('exact', policy), **session_options)
        params = dict(pairs=pairs, length=length, dim=dim, causal=causal, variant=variant, wide_inputs=wide_inputs)
        if scale is not None:
            params['scale_word'] = scale_word(scale)
        return s.lower('attention', 'attention.fused_online_sdpa', names=['attention'], **params)
    s = Session(program.mlir, program.contract, target='h100@v0', request_timeout=600, **session_options)
    site = s.labels('attention')['loop0']
    return s.lower('attention', 'loop.map_output_folds', at=site, groups=min(rows, 2048), block=dim)


def check_inputs(q, k, v, *, power=-2, no_subnormal=False):
    """Check the actual contiguous CUDA operands against the strict score theorem."""
    import torch

    if q.ndim != 4 or min(q.shape) < 1 or q.shape[-2] > 16384 or q.shape[-1] > 128 or q.numel() >= 2**31:
        raise ValueError('expected [batch, heads, sequence, head_dim] in the proved shape range')
    for name, tensor, limit in (('Q', q, 2.0**power), ('K', k, 2.0**power), ('V', v, 1.0)):
        if (tensor.shape != q.shape or tensor.device != q.device or not tensor.is_cuda
                or tensor.dtype != torch.float32 or not tensor.is_contiguous()):
            raise ValueError(f'{name} must be contiguous CUDA FP32 with the same shape and device as Q')
        lower, upper = torch.aminmax(tensor)
        if not (-limit < lower.item() and upper.item() < limit):
            raise ValueError(f'{name} falls outside the finite-magnitude contract (< {limit})')
        if no_subnormal and name in ('Q', 'K'):
            magnitude = tensor.abs()
            if ((magnitude > 0) & (magnitude < torch.finfo(torch.float32).tiny)).any().item():
                raise ValueError(f'{name} contains a subnormal operand')


def check_structural_mask(mask, length, *, canonical=False):
    """Validate the L3 eq(0) mask against the live prefix used by the source."""
    import torch

    if mask.dtype != torch.float32 or tuple(mask.shape[-2:]) != (length, length) or mask.numel() != length * length:
        raise ValueError('expected one floating-point L by L attention mask')
    positions = torch.arange(length, device=mask.device)
    forbidden = positions[:, None] < positions[None, :]
    if not torch.equal(mask.reshape(length, length).eq(0), forbidden):
        raise ValueError('the supplied mask differs from the structural causal prefix')
    if canonical and not torch.equal(mask.reshape(length, length), (~forbidden).to(dtype=mask.dtype)):
        raise ValueError('the specialized GPT caller requires unit words throughout the live prefix')
