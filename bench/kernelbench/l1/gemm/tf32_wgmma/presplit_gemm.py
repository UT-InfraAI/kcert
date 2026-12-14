"""Pre-split split-TF32 GEMM sources (#798, part B2) for contraction.tf32_wgmma [grid] ["presplit"].

The source reads the two workspaces the pre-split stage writes (presplit.py, #798 part A): for an operand of R rows
(A: the M rows of C; B: the N columns of C, K-major) and the pitch Kp = 16 * ceil(K / 16), word r*Kp + k is the hi
word rna(x) of row r and term k (the hi plane) and word R*Kp + r*Kp + k its lo word rna(x - rna(x)) (the lo plane).

    for r < active_m, c < N:  acc = +0
      for k < active_k:
        ah = rna(A[r*Kp + k]);  al = rna(A[M*Kp + r*Kp + k]);  bh = rna(B[c*Kp + k]);  bl = rna(B[N*Kp + c*Kp + k])
        acc = fma(al, bh, acc);  acc = fma(ah, bl, acc);  acc = fma(ah, bh, acc)
      C[r*N + c] = acc

rna is the declared tf32-rna/v1 rounding (the integer graph of kernelbench_split_tf32/workload.py). It is idempotent
on every word the pre-split stage writes, so on such a workspace the chain is the split chain of the caller's A and B
(analyses/wgmma/WgmmaPresplitWords.v: gps_step_split); the rounding makes the source meaning exact for any words.
This is the template of analyses/ordered_gemm/GemmPresplitTemplate.v: one Kp constant is the pitch of both workspaces.

Batched (L1 #3, `batch_rows` = RB > 0): the rows of C, and so of the A workspace, are flattened over the batches;
row r reads the B workspace of batch r / RB, SB = N*Kp words per batch (the batched B index of the ordered GEMM
template, #425):

    bq = r / RB;  bbat = bq * SB;  ...  bidx = bbat + (c*Kp + k)

The B workspace then holds (M / RB) * N rows (presplit.py, the operand of all the batches).
"""
from dataclasses import dataclass
import struct

from bench.kernelbench.l1.gemm.split_tf32.workload import CONSTANTS, rna_lines, split_words

CHUNK = 16


def pitch(k: int) -> int:
    """Kp: K rounded up to a multiple of 16 (presplit.pitch)."""
    return CHUNK * -(-k // CHUNK)


PRESPLIT_BODY = (rna_lines('ahv', 'ah') + rna_lines('alv', 'al') + rna_lines('bhv', 'bh') + rna_lines('blv', 'bl') +
                 ['%t1 = math.fma %al, %bh, %carry : f32', '%t2 = math.fma %ah, %bl, %t1 : f32',
                  '%next = math.fma %ah, %bh, %t2 : f32'])


@dataclass(frozen=True)
class PresplitGemmShape:
    """A pre-split GEMM of M x N outputs over K terms, reading the workspaces of Presplit(M, K) and Presplit(N, K);
    batched (`batch_rows` = RB > 0, L1 #3): M flattened rows, M / RB batches, the B workspace of Presplit(M/RB*N, K)."""
    m: int
    n: int
    k: int
    name: str = 'kernelbench_tf32_wgmma_presplit'
    batch_rows: int = 0

    def __post_init__(self):
        if any(type(x) is not int or x <= 0 for x in (self.m, self.n, self.k)):
            raise ValueError('positive integer dimensions required')
        if type(self.batch_rows) is not int or self.batch_rows < 0 or (self.batch_rows and self.m % self.batch_rows):
            raise ValueError('the batch rows must divide the rows')

    @property
    def batches(self):
        return self.m // self.batch_rows if self.batch_rows else 1

    @property
    def b_rows(self):
        """Rows of the B workspace: N per batch."""
        return self.batches * self.n

    @property
    def pitch(self):
        return pitch(self.k)

    @property
    def sizes(self):
        """Bytes of the A workspace, the B workspace and C."""
        kp = self.pitch
        return (8 * self.m * kp, 8 * self.b_rows * kp, 4 * self.m * self.n)

    def source(self, *, pitch_constant=None, a_lo=None, b_lo=None, b_pitch=None):
        """The source; the keyword arguments spell malformed variants (another pitch, lo planes, a second B pitch)."""
        kp = self.pitch if pitch_constant is None else pitch_constant
        sa, sb, sc = (s // 4 for s in self.sizes)
        constants = [f'%kp = arith.constant {kp} : index', f'%n = arith.constant {self.n} : index',
                     f'%alo = arith.constant {self.m * kp if a_lo is None else a_lo} : index',
                     f'%blo = arith.constant {self.b_rows * kp if b_lo is None else b_lo} : index']
        if self.batch_rows:
            constants += [f'%brows = arith.constant {self.batch_rows} : index',
                          f'%bstride = arith.constant {self.n * kp} : index']
        b_scale = '%kp'
        if b_pitch is not None:
            constants.append(f'%kpb = arith.constant {b_pitch} : index')
            b_scale = '%kpb'
        b_index = (['%b_inner = arith.addi %b_base, %inner : index', '%b_index = arith.addi %bbat, %b_inner : index']
                   if self.batch_rows else ['%b_index = arith.addi %b_base, %inner : index'])
        row_prefix = (['%bq = arith.divui %row, %brows : index', '%bbat = arith.muli %bq, %bstride : index']
                      if self.batch_rows else [])
        body = ['%a_index = arith.addi %a_base, %inner : index',
                f'%b_base = arith.muli %column, {b_scale} : index'] + b_index + [
                '%a_lo_index = arith.addi %a_index, %alo : index', '%b_lo_index = arith.addi %b_index, %blo : index',
                f'%ahv = memref.load %a[%a_index] : memref<{sa}xf32>',
                f'%alv = memref.load %a[%a_lo_index] : memref<{sa}xf32>',
                f'%bhv = memref.load %b[%b_index] : memref<{sb}xf32>',
                f'%blv = memref.load %b[%b_lo_index] : memref<{sb}xf32>'] + PRESPLIT_BODY
        indent = lambda lines, spaces: ''.join(' ' * spaces + line + '\n' for line in lines)
        return (f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @{self.name}(%a: memref<{sa}xf32>,
        %b: memref<{sb}xf32>, %c: memref<{sc}xf32>,
        %active_m: index, %active_n: index, %active_k: index) kernel
        attributes {{known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>}} {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
''' + indent(constants + CONSTANTS, 6) + '''      %initial = arith.constant 0.0 : f32
      scf.for %row = %zero to %active_m step %one {
''' + indent(row_prefix, 8) + '''        %a_base = arith.muli %row, %kp : index
        %c_base = arith.muli %row, %n : index
        scf.for %column = %zero to %n step %one {
          %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
''' + indent(body, 12) + f'''            scf.yield %next : f32
          }}
          %c_index = arith.addi %c_base, %column : index
          memref.store %dot, %c[%c_index] : memref<{sc}xf32>
        }}
      }}
      gpu.return
    }}
  }}
}}
''').encode()

    def contract(self, *, k_upper=None):
        """The workspaces are 16-byte aligned for the TMA boxes. C is 16-byte aligned too: with an even N, that
        alignment fact (contract_native_alignment_plan) selects the paired 8-byte epilogue stores of the wgmma
        kernel (emit/WgmmaPresplitGemmPrinter.v wp_c_pairsb, wp_pair_store_aligned)."""
        return {'schema': 'kcert.source-contract/v1',
                'scalars': [{'argument': 3, 'lower': 0, 'upper': self.m}, {'argument': 4, 'lower': self.n, 'upper': self.n},
                            {'argument': 5, 'lower': 0, 'upper': self.k if k_upper is None else k_upper}],
                'buffers': [{'argument': i, 'alignment': 16, 'readable': i < 2, 'writable': i == 2,
                             'initialized': [{'start': ['view_offset', i], 'length': ['constant', size]}] if i < 2 else []}
                            for i, size in enumerate(self.sizes)],
                'separations': [[0, 2], [1, 2]]}

    def caller(self, m=None, k=None, *, words=None):
        """A caller with pattern workspaces, or with the explicit u32 workspace words [WA, WB] when [words] is given."""
        m = self.m if m is None else m
        k = self.k if k is None else k
        if not (0 <= m <= self.m and 0 <= k <= self.k):
            raise ValueError('active dimensions outside capacity')
        allocations = []
        for i, size in enumerate(self.sizes):
            entry = {'identity': i, 'base': (i + 1) * (1 << 36), 'virtual_base': (i + 1) * (1 << 36),
                     'size': size + 16, 'live': True, 'readable': True, 'writable': i == 2}
            if words is not None:
                payload = struct.pack('<%dI' % (size // 4), *words[i]) if i < 2 else bytes([0xa5]) * size
                entry['bytes'] = list(payload + bytes([0xd0 + i]) * 16)
            else:
                entry['buffer'] = {'kind': 'segments', 'segments': [
                    {'size': size, 'buffer': {'kind': 'pattern', 'bytes': list(struct.pack('<f', 0.5 if i == 0 else 0.25))}
                     if i < 2 else {'kind': 'holes'}},
                    {'size': 16, 'buffer': {'kind': 'pattern', 'bytes': [0xd0 + i]}}]}
            allocations.append(entry)
        result = {'arguments': [{'allocation': i} for i in range(3)] + [{'integer': v} for v in (m, self.n, k)],
                  'allocations': allocations}
        if words is None:
            result['windows'] = [{'identity': i, 'start': 0, 'count': min(16, size)} for i, size in enumerate(self.sizes)]
        return result

    def workspace(self, values, rows):
        """The workspace words (u32) of an operand given as float32 rows x K values (row-major, K inner)."""
        import numpy as np
        values = np.asarray(values, dtype=np.float32).reshape(rows, self.k)
        hi, lo = split_words(values)
        kp = self.pitch
        planes = np.zeros((2, rows, kp), dtype=np.float32)
        planes[0, :, :self.k], planes[1, :, :self.k] = hi, lo
        return [int(w) for w in planes.reshape(-1).view(np.uint32)]
