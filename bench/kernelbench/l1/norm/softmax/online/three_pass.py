"""The plain three-pass row softmax reference ``three-pass-softmax/v1`` (#1061) and its NumPy trace.

A shape is ``(rows, width)``. Every row is reduced independently by three ordinary KDSL sources:

1. ``rowmax``: ``M = max(...max(max(-inf, x_0), x_1)..., x_{W-1})`` by the ordered NaN-propagating max of
   the online source (the first strictly greater value, else the latest NaN). Stores ``maximum``.
2. ``rowsum``: ``S = ((+0 + exp(x_0 - M)) + exp(x_1 - M)) + ...`` over increasing columns, then the strict
   division ``inverse = 1 / S``. Stores ``inverse``.
3. ``normalize``: ``y[i] = exp(x[i] - M[r]) * inverse[r]``, ``r = i / width``. This stage is the online
   package's ``normalize`` source byte for byte.

``exp`` is one declared exponential throughout: ``fp32-exp-approx/v1`` or ``fp32-exp-software/v2``. The Rocq
model is ``three_output`` in numerics/online/ThreePass.v; ``three_softmax_bound`` is its bound against the exact
softmax. ``loop.online_softmax`` (online_pass.py, numerics/registry/OnlineSoftmaxRegisteredPass.v) rewrites the
pipeline into the six-stage ``online-partials-approx/v1`` form of workload.py.

The log-softmax and logsumexp variants (``rowsum`` ending in ``L = log(S)``, then ``(x - M) - L`` or
``L + M``) and the constant-shift form of #542 (a ``rowsum`` and ``normalize`` that read a constant shift
instead of the row maximum) are rendered here too. The pass rewrites both logarithmic variants and
refuses the constant shift with a typed reason.
"""
from __future__ import annotations

import copy

from bench.kernelbench.l1.norm.softmax.online import workload

ALGORITHM = 'three-pass-softmax/v1'
EXPS = {'fp32-exp-approx/v1': '{kcert.arithmetic = "fp32-exp-approx/v1"}',
        'fp32-exp-software/v2': '{kcert.arithmetic = "fp32-exp-software/v2"}'}
LOG = '{kcert.arithmetic = "fp32-log-approx/v1"}'
KINDS = ('softmax', 'logsumexp', 'log_softmax')
HEADER, FOOTER, NEG_INF = workload.HEADER, workload.FOOTER, workload.NEG_INF
STAGES = {'softmax': ('rowmax', 'rowsum', 'normalize'), 'logsumexp': ('rowmax', 'rowsum'),
          'log_softmax': ('rowmax', 'rowsum', 'normalize')}
# Shared caller: x, maximum, statistic (inverse / logsum / lse), y, then active rows and active elements.
NAMES = ('x', 'maximum', 'statistic', 'y')
ROWS_ARGUMENT, COUNT_ARGUMENT = 4, 5
BINDINGS = {'softmax': ([0, 1, 4], [0, 1, 2, 4], [0, 1, 2, 3, 5]),
            'log_softmax': ([0, 1, 4], [0, 1, 2, 4], [0, 1, 2, 3, 5]),
            'logsumexp': ([0, 1, 3], [0, 1, 2, 3])}
WRITES = {'softmax': ((1,), (2,), (3,)), 'log_softmax': ((1,), (2,), (3,)), 'logsumexp': ((1,), (2,))}
PATTERNS = ([0], [0x5a], [0x3c], [0xa5])
GUARD = workload.GUARD


def rowmax_source(rows, width):
    inputs = rows * width
    steps = '\n'.join('  ' + line for line in workload.max_step('%next', '%acc', '%value', ''))
    return (HEADER + f'''    gpu.func @softmax_rowmax(%x: memref<{inputs}xf32>, %maximum: memref<{rows}xf32>, %rows: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %width = arith.constant {width} : index
      %row_pitch = arith.constant {width} : index
      %initial = arith.constant {NEG_INF} : f32
      scf.for %row = %zero to %rows step %one {{
        %base = arith.muli %row, %row_pitch : index
        %folded = scf.for %column = %zero to %width step %one iter_args(%acc = %initial) -> (f32) {{
          %index = arith.addi %base, %column : index
          %value = memref.load %x[%index] : memref<{inputs}xf32>
{steps}
          scf.yield %next : f32
        }}
        memref.store %folded, %maximum[%row] : memref<{rows}xf32>
      }}
''' + FOOTER).encode()


def rowsum_source(rows, width, exp, kind='softmax', shift=None):
    """``shift=None`` reads the row maximum; a float word string reads a constant shift (#542)."""
    inputs = rows * width
    arguments = (f'%x: memref<{inputs}xf32>, %maximum: memref<{rows}xf32>, %statistic: memref<{rows}xf32>'
                 if shift is None else f'%x: memref<{inputs}xf32>, %statistic: memref<{rows}xf32>')
    load = ('        %shift = memref.load %maximum[%row] : memref<{rows}xf32>\n'.format(rows=rows) if shift is None
            else f'        %shift = arith.constant {shift} : f32\n')
    finish = {'softmax': '        %result = arith.divf %unit, %folded : f32\n',
              'log_softmax': f'        %result = math.log %folded {LOG} : f32\n',
              'logsumexp': f'        %logarithm = math.log %folded {LOG} : f32\n'
                           '        %result = arith.addf %logarithm, %shift : f32\n'}[kind]
    return (HEADER + f'''    gpu.func @softmax_rowsum({arguments}, %rows: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %width = arith.constant {width} : index
      %row_pitch = arith.constant {width} : index
      %initial = arith.constant 0.0 : f32
      %unit = arith.constant 1.0 : f32
      scf.for %row = %zero to %rows step %one {{
        %base = arith.muli %row, %row_pitch : index
{load}        %folded = scf.for %column = %zero to %width step %one iter_args(%acc = %initial) -> (f32) {{
          %index = arith.addi %base, %column : index
          %value = memref.load %x[%index] : memref<{inputs}xf32>
          %difference = arith.subf %value, %shift : f32
          %term = math.exp %difference {EXPS[exp]} : f32
          %next = arith.addf %acc, %term : f32
          scf.yield %next : f32
        }}
{finish}        memref.store %result, %statistic[%row] : memref<{rows}xf32>
      }}
''' + FOOTER).encode()


def normalize_source(rows, width, exp, kind='softmax', shift=None):
    """Softmax with the row maximum: the online package's normalize stage byte for byte (with the declared
    exponential's attribute); log-softmax: the L1 #24 package's normalize stage byte for byte."""
    if kind == 'softmax' and shift is None:
        return workload.normalize_source(rows, width, 1, 1, 1).replace(workload.EXP.encode(), EXPS[exp].encode())
    if kind == 'log_softmax' and shift is None:
        from bench.kernelbench.l1.norm.logsoftmax import workload as logsoftmax
        return logsoftmax.normalize_source(rows, width, 1, 1, 1)
    inputs = rows * width
    maximum = (f'%maximum: memref<{rows}xf32>, ' if shift is None else '')
    load = (f'        %shift = memref.load %maximum[%row] : memref<{rows}xf32>\n' if shift is None
            else f'        %shift = arith.constant {shift} : f32\n')
    body = ({'softmax': f'''        %e = math.exp %difference {EXPS[exp]} : f32
        %value = arith.mulf %e, %scale : f32
''', 'log_softmax': '''        %value = arith.subf %difference, %scale : f32
'''})[kind]
    return (HEADER + f'''    gpu.func @softmax_normalize(%x: memref<{inputs}xf32>, {maximum}%statistic: memref<{rows}xf32>, %y: memref<{inputs}xf32>, %count: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %row_pitch = arith.constant {width} : index
      scf.for %index = %zero to %count step %one {{
        %row = arith.divui %index, %row_pitch : index
{load}        %scale = memref.load %statistic[%row] : memref<{rows}xf32>
        %v = memref.load %x[%index] : memref<{inputs}xf32>
        %difference = arith.subf %v, %shift : f32
{body}        memref.store %value, %y[%index] : memref<{inputs}xf32>
      }}
''' + FOOTER).encode()


def sources(rows, width, exp='fp32-exp-approx/v1', kind='softmax'):
    if exp not in EXPS or kind not in KINDS:
        raise ValueError('declared exp and kind required')
    stages = [rowmax_source(rows, width), rowsum_source(rows, width, exp, kind)]
    if kind != 'logsumexp':
        stages.append(normalize_source(rows, width, exp, kind))
    return tuple(stages)


def constant_shift_sources(rows, width, exp='fp32-exp-approx/v1', shift='1.0'):
    """#542's form: no maximum pass; both stages subtract a constant bound that the row need not attain."""
    return (rowsum_source(rows, width, exp, 'softmax', shift), normalize_source(rows, width, exp, 'softmax', shift))


def allocation_sizes(rows, width):
    return [rows * width * 4, rows * 4, rows * 4, rows * width * 4]


def contracts(rows, width, kind='softmax'):
    sizes = allocation_sizes(rows, width)
    result = []
    for stage, (binding, writes) in enumerate(zip(BINDINGS[kind], WRITES[kind])):
        allocations = binding[:-1]
        buffers = []
        for position, allocation in enumerate(allocations):
            readable = allocation not in writes
            buffers.append({'argument': position, 'alignment': 4, 'readable': readable, 'writable': not readable,
                            'initialized': [{'start': ['view_offset', position],
                                             'length': ['constant', sizes[allocation]]}] if readable else []})
        separations = [[i, j] for i in range(len(allocations)) for j in range(i + 1, len(allocations))
                       if allocations[i] in writes or allocations[j] in writes]
        upper = rows * width if COUNT_ARGUMENT in binding else rows
        result.append({'schema': 'kcert.source-contract/v1',
                       'scalars': [{'argument': len(allocations), 'lower': 0, 'upper': upper}],
                       'buffers': buffers, 'separations': separations})
    return tuple(result)


def shared_caller(rows, width, active=0, *, kind='softmax'):
    sizes = allocation_sizes(rows, width)
    if kind == 'logsumexp':
        sizes = sizes[:3]
    scalars = [{'integer': active}]
    if kind != 'logsumexp':
        scalars.append({'integer': active * width})
    allocations = []
    for identity, size in enumerate(sizes):
        allocations.append({'identity': identity, 'base': (identity + 1) << 36,
            'virtual_base': (identity + 1) << 36, 'size': size + GUARD, 'live': True,
            'readable': True, 'writable': identity > 0,
            'buffer': {'kind': 'segments', 'segments': [
                {'size': size, 'buffer': {'kind': 'pattern', 'bytes': PATTERNS[identity]}},
                {'size': GUARD, 'buffer': {'kind': 'pattern', 'bytes': [0xd0 + identity]}}]}})
    return {'arguments': [{'allocation': i} for i in range(len(sizes))]
            + scalars,
            'allocations': allocations}


def stage_witness(caller, stage, kind='softmax'):
    return {'arguments': [copy.deepcopy(caller['arguments'][i]) for i in BINDINGS[kind][stage]],
            'allocations': copy.deepcopy(caller['allocations'])}


bytes_caller = workload.bytes_caller


def oracle(words, rows, width, exp='fp32-exp-approx/v1', active=None):
    """NumPy trace of the softmax reference: maximum, inverse and y for the active rows."""
    import numpy as np
    from bench.kernelbench.l1.norm.softmax.online import software_exp
    active = rows if active is None else active
    x = np.asarray(words, dtype=np.uint32).view(np.float32).reshape(rows, width)[:active]
    expf = workload._exp if exp == 'fp32-exp-approx/v1' else software_exp.exp_values
    with np.errstate(all='ignore'):
        m = np.full(active, -np.inf, dtype=np.float32)
        for column in range(width):
            m = workload._max(m, x[:, column])
        s = np.zeros(active, dtype=np.float32)
        for column in range(width):
            s = (s + expf((x[:, column] - m).astype(np.float32))).astype(np.float32)
        inverse = (np.float32(1) / s).astype(np.float32)
        y = (expf((x - m[:, None]).astype(np.float32)) * inverse[:, None]).astype(np.float32)
    return m, inverse, y
