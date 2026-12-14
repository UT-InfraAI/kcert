"""Pinned KernelBench FP32 matvec; strict separate multiply/add, ordered K fold.

The immutable source trace is deliberately serial in K. Changed trees/FMA are
experimental until a registered source-bound numerical transformation exists.
"""
from dataclasses import dataclass
import json
from pathlib import Path
import struct
from bench.common import target as bench_target

REVISION = '423217d9fda91e0c2d67e4a43bf62f96f6d104f1'
SOURCE_SHA256 = '5f1476dfcbd291f393d469a2645ff628f1e393bd720c2fe36d5fa4f9181dd8a1'
EVALUATOR_SHA256 = 'b42ce1268ec64ee7274db307ab98945c1e868792b54689554014b28c41787ee6'
GPU = bench_target.DEVICE

@dataclass(frozen=True)
class Shape:
    m: int = 2048
    k: int = 1048576

    def __post_init__(self):
        if any(type(x) is not int or x <= 0 for x in (self.m,self.k)):
            raise ValueError('positive integer dimensions required')
        if max(self.sizes) >= 2**63:
            raise ValueError('storage size exceeds index contract')

    @property
    def sizes(self): return (self.m*self.k*4,self.k*4,self.m*4)

    def source(self):
        return f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @kernelbench_matvec(%a: memref<{self.m*self.k}xf32>,
        %b: memref<{self.k}xf32>, %c: memref<{self.m}xf32>,
        %active_rows: index, %active_k: index) kernel
        attributes {{known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>}} {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %k = arith.constant {self.k} : index
      %initial = arith.constant 0.0 : f32
      scf.for %row = %zero to %active_rows step %one {{
        %base = arith.muli %row, %k : index
        scf.for %single = %zero to %one step %one {{
        %sum = scf.for %column = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {{
          %index = arith.addi %base, %column : index
          %av = memref.load %a[%index] : memref<{self.m*self.k}xf32>
          %bv = memref.load %b[%column] : memref<{self.k}xf32>
          %product = arith.mulf %av, %bv : f32
          %next = arith.addf %carry, %product : f32
          scf.yield %next : f32
        }}
        %output_index = arith.addi %row, %single : index
        memref.store %sum, %c[%output_index] : memref<{self.m}xf32>
        }}
      }}
      gpu.return
    }}
  }}
}}
'''.encode()

    def contract(self):
        return {'schema':'kcert.source-contract/v1',
            'scalars':[{'argument':3,'lower':0,'upper':self.m},
                       {'argument':4,'lower':0,'upper':self.k}],
            'buffers':[{'argument':i,'alignment':4,'readable':i<2,'writable':i==2,
                        'initialized':[{'start':['view_offset',i],'length':['constant',size]}] if i<2 else []}
                       for i,size in enumerate(self.sizes)],
            'separations':[[0,2],[1,2]]}

    def caller(self, rows=0, k=None, *, dense=False):
        if k is None:k=self.k
        if not (0<=rows<=self.m and 0<=k<=self.k):raise ValueError('active range outside shape')
        entries=[]
        for i,size in enumerate(self.sizes):
            entry={'identity':i,'base':(i+1)*(1<<36),'virtual_base':(i+1)*(1<<36),
                   'size':size+16,'live':True,'readable':True,'writable':i==2}
            if dense:
                entry['bytes']=list((struct.pack('<f',0.5 if i==0 else 0.25)*(size//4) if i<2 else bytes([0xa5])*size)+bytes([0xd0+i])*16)
            else:
                entry['buffer']={'kind':'segments','segments':[
                    {'size':size,'buffer':{'kind':'pattern','bytes':list(struct.pack('<f',0.5 if i==0 else 0.25))} if i<2 else {'kind':'holes'}},
                    {'size':16,'buffer':{'kind':'pattern','bytes':[0xd0+i]}}]}
            entries.append(entry)
        result={'arguments':[{'allocation':i} for i in range(3)]+[{'integer':rows},{'integer':k}],
                'allocations':entries}
        if not dense:
            result['windows']=[{'identity':i,'start':0,'count':16 if size>=16 else size}for i,size in enumerate(self.sizes)]
        return result

    def save(self,directory):
        directory=Path(directory);directory.mkdir(parents=True,exist_ok=True)
        (directory/'source.mlir').write_bytes(self.source())
        for name,data in [('contract.json',self.contract()),('witness.json',self.caller())]:
            (directory/name).write_text(json.dumps(data,indent=2)+'\n')


def tree_partials_source(m: int = 2048, k: int = 1048576, chunks: int = 64, lanes: int = 4) -> bytes:
    """Warp-fold-tree stage 1 (`q<chunks>-l<lanes>`) for FP32 matvec."""
    width = 32
    step_pitch = width * lanes
    if k % (chunks * step_pitch) != 0:
        raise ValueError(f"k={k} must be divisible by chunks*32*lanes={chunks * step_pitch}")
    row_pitch = k // chunks
    steps = row_pitch // step_pitch
    a_elems = m * k
    p_elems = chunks * m
    col_consts = "\n".join(f"      %column{i} = arith.constant {i} : index" for i in range(step_pitch))
    res_list = ", ".join(f"%res{j}" for j in range(width))
    iter_args = ", ".join(f"%acc{j} = %initial" for j in range(width))
    f32_types = ", ".join(["f32"] * width)
    body_lines: list[str] = [
        "            %offset = arith.muli %step, %step_pitch : index",
        "            %index_base = arith.addi %row_base, %offset : index",
        "            %vector_base = arith.addi %base, %offset : index",
    ]
    for j in range(width):
        for l in range(lanes):
            c = j * lanes + l
            prev = f"%acc{j}" if l == 0 else f"%sum{c - 1}"
            body_lines.extend([
                f"            %index{c} = arith.addi %index_base, %column{c} : index",
                f"            %vindex{c} = arith.addi %vector_base, %column{c} : index",
                f"            %av{c} = memref.load %a[%index{c}] : memref<{a_elems}xf32>",
                f"            %bv{c} = memref.load %b[%vindex{c}] : memref<{k}xf32>",
                f"            %product{c} = arith.mulf %av{c}, %bv{c} : f32",
                f"            %sum{c} = arith.addf {prev}, %product{c} : f32",
            ])
    yields = ", ".join(f"%sum{(j + 1) * lanes - 1}" for j in range(width))
    body_lines.append(f"            scf.yield {yields} : {f32_types}")
    tree_lines: list[str] = []
    half = width // 2
    level = 0
    prev_prefix = "res"
    while half >= 1:
        for i in range(half):
            tree_lines.append(
                f"          %tree{level}_{i} = arith.addf %{prev_prefix}{i}, %{prev_prefix}{i + half} : f32"
            )
        prev_prefix = f"tree{level}_"
        half //= 2
        level += 1
    final_sum = f"%tree{level - 1}_0"
    return (
        "module attributes {gpu.container_module} {\n"
        "  gpu.module @device {\n"
        f"    gpu.func @matvec_partials(%a: memref<{a_elems}xf32>, %b: memref<{k}xf32>, %partials: memref<{p_elems}xf32>, %chunks: index) kernel {{\n"
        "      %zero = arith.constant 0 : index\n"
        "      %one = arith.constant 1 : index\n"
        f"      %columns = arith.constant {m} : index\n"
        f"      %steps = arith.constant {steps} : index\n"
        f"      %step_pitch = arith.constant {step_pitch} : index\n"
        f"      %row_pitch = arith.constant {row_pitch} : index\n"
        f"      %output_pitch = arith.constant {k} : index\n"
        f"{col_consts}\n"
        "      %initial = arith.constant 0.0 : f32\n"
        "      scf.for %row = %zero to %chunks step %one {\n"
        "        %base = arith.muli %row, %row_pitch : index\n"
        "        %out_base = arith.muli %row, %columns : index\n"
        "        scf.for %col = %zero to %columns step %one {\n"
        "          %col_offset = arith.muli %col, %output_pitch : index\n"
        "          %row_base = arith.addi %base, %col_offset : index\n"
        f"          {res_list} = scf.for %step = %zero to %steps step %one iter_args({iter_args}) -> ({f32_types}) {{\n"
        + "\n".join(body_lines)
        + "\n          }\n"
        + "\n".join(tree_lines)
        + "\n"
        "          %out_index = arith.addi %out_base, %col : index\n"
        f"          memref.store {final_sum}, %partials[%out_index] : memref<{p_elems}xf32>\n"
        "        }\n"
        "      }\n"
        "      gpu.return\n"
        "    }\n"
        "  }\n"
        "}\n"
    ).encode()


def tree_partials_contract(m: int = 2048, k: int = 1048576, chunks: int = 64) -> dict:
    return {
        "schema": "kcert.source-contract/v1",
        "scalars": [{"argument": 3, "lower": 0, "upper": chunks}],
        "buffers": [
            {
                "argument": 0,
                "alignment": 16,
                "readable": True,
                "writable": False,
                "initialized": [{"start": ["view_offset", 0], "length": ["constant", m * k * 4]}],
            },
            {
                "argument": 1,
                "alignment": 16,
                "readable": True,
                "writable": False,
                "initialized": [{"start": ["view_offset", 1], "length": ["constant", k * 4]}],
            },
            {
                "argument": 2,
                "alignment": 4,
                "readable": False,
                "writable": True,
                "initialized": [],
            },
        ],
        "separations": [[0, 2], [1, 2]],
    }


def tree_rows_source(m: int = 2048, chunks: int = 64) -> bytes:
    p_elems = chunks * m
    return (
        "module attributes {gpu.container_module} {\n"
        "  gpu.module @device {\n"
        f"    gpu.func @sum_reduction(%input: memref<{p_elems}xf32>, %output: memref<{m}xf32>, %batches: index) kernel {{\n"
        "      %zero = arith.constant 0 : index\n"
        "      %one = arith.constant 1 : index\n"
        f"      %rows = arith.constant {chunks} : index\n"
        f"      %columns = arith.constant {m} : index\n"
        f"      %batch_pitch = arith.constant {p_elems} : index\n"
        "      %initial = arith.constant 0.0 : f32\n"
        "      scf.for %batch = %zero to %batches step %one {\n"
        "        %base = arith.muli %batch, %batch_pitch : index\n"
        "        %out_base = arith.muli %batch, %columns : index\n"
        "        scf.for %column = %zero to %columns step %one {\n"
        "          %total = scf.for %row = %zero to %rows step %one iter_args(%acc = %initial) -> (f32) {\n"
        "            %offset = arith.muli %row, %columns : index\n"
        "            %row_base = arith.addi %base, %offset : index\n"
        "            %index = arith.addi %row_base, %column : index\n"
        f"            %x = memref.load %input[%index] : memref<{p_elems}xf32>\n"
        "            %next = arith.addf %acc, %x : f32\n"
        "            scf.yield %next : f32\n"
        "          }\n"
        "          %out_index = arith.addi %out_base, %column : index\n"
        f"          memref.store %total, %output[%out_index] : memref<{m}xf32>\n"
        "        }\n"
        "      }\n"
        "      gpu.return\n"
        "    }\n"
        "  }\n"
        "}\n"
    ).encode()


def tree_rows_contract(m: int = 2048, chunks: int = 64) -> dict:
    return {
        "schema": "kcert.source-contract/v1",
        "scalars": [{"argument": 2, "lower": 0, "upper": 1}],
        "buffers": [
            {
                "argument": 0,
                "alignment": 4,
                "readable": True,
                "writable": False,
                "initialized": [{"start": ["view_offset", 0], "length": ["constant", chunks * m * 4]}],
            },
            {
                "argument": 1,
                "alignment": 4,
                "readable": False,
                "writable": True,
                "initialized": [],
            },
        ],
        "separations": [[0, 1]],
    }
