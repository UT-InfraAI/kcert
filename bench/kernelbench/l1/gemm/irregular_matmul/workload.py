"""Irregular FP32 GEMM: explicitly ordered nearest-even FP32 FMA trace."""
from dataclasses import dataclass
import json
from pathlib import Path
import struct
from bench.common import target as bench_target

GPU=bench_target.DEVICE

@dataclass(frozen=True)
class Shape:
    m:int=8205
    n:int=5921
    k:int=2949
    name:str='kernelbench_irregular_matmul'

    def __post_init__(self):
        if any(type(x)is not int or x<=0 for x in (self.m,self.n,self.k)):
            raise ValueError('positive integer dimensions required')
        if max(self.sizes)>=2**63:raise ValueError('storage size exceeds index contract')

    @property
    def sizes(self):return(self.m*self.k*4,self.k*self.n*4,self.m*self.n*4)

    def source(self,*,partial_columns=False):
        return f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @{self.name}(%a: memref<{self.m*self.k}xf32>,
        %b: memref<{self.k*self.n}xf32>, %c: memref<{self.m*self.n}xf32>,
        %active_m: index, %active_n: index, %active_k: index) kernel
        attributes {{known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>}} {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %k = arith.constant {self.k} : index
      %n = arith.constant {self.n} : index
      %initial = arith.constant 0.0 : f32
      scf.for %row = %zero to %active_m step %one {{
        %a_base = arith.muli %row, %k : index
        %c_base = arith.muli %row, %n : index
        scf.for %column = %zero to {'%active_n'if partial_columns else '%n'} step %one {{
          %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {{
            %a_index = arith.addi %a_base, %inner : index
            %b_base = arith.muli %inner, %n : index
            %b_index = arith.addi %b_base, %column : index
            %av = memref.load %a[%a_index] : memref<{self.m*self.k}xf32>
            %bv = memref.load %b[%b_index] : memref<{self.k*self.n}xf32>
            %next = math.fma %av, %bv, %carry : f32
            scf.yield %next : f32
          }}
          %c_index = arith.addi %c_base, %column : index
          memref.store %dot, %c[%c_index] : memref<{self.m*self.n}xf32>
        }}
      }}
      gpu.return
    }}
  }}
}}
'''.encode()

    def contract(self,*,partial_columns=False):
        return {'schema':'kcert.source-contract/v1',
            'scalars':[{'argument':i,'lower':self.n if i==4 and not partial_columns else 0,'upper':x}for i,x in enumerate((self.m,self.n,self.k),3)],
            'buffers':[{'argument':i,'alignment':4,'readable':i<2,'writable':i==2,
                'initialized':[{'start':['view_offset',i],'length':['constant',size]}]if i<2 else []}
                for i,size in enumerate(self.sizes)],'separations':[[0,2],[1,2]]}

    def caller(self,m=0,n=None,k=None,*,dense=False):
        if n is None:n=self.n
        if k is None:k=self.k
        if not(0<=m<=self.m and 0<=n<=self.n and 0<=k<=self.k):raise ValueError('active dimensions outside capacity')
        allocations=[]
        for i,size in enumerate(self.sizes):
            entry={'identity':i,'base':(i+1)*(1<<36),'virtual_base':(i+1)*(1<<36),
                   'size':size+16,'live':True,'readable':True,'writable':i==2}
            if dense:
                entry['bytes']=list((struct.pack('<f',0.5 if i==0 else 0.25)*(size//4)if i<2 else bytes([0xa5])*size)+bytes([0xd0+i])*16)
            else:
                entry['buffer']={'kind':'segments','segments':[
                    {'size':size,'buffer':{'kind':'pattern','bytes':list(struct.pack('<f',0.5 if i==0 else 0.25))}if i<2 else {'kind':'holes'}},
                    {'size':16,'buffer':{'kind':'pattern','bytes':[0xd0+i]}}]}
            allocations.append(entry)
        result={'arguments':[{'allocation':i}for i in range(3)]+[{'integer':v}for v in (m,n,k)],'allocations':allocations}
        if not dense:result['windows']=[{'identity':i,'start':0,'count':min(16,size)}for i,size in enumerate(self.sizes)]
        return result

    def save(self,directory,*,partial_columns=False):
        directory=Path(directory);directory.mkdir(parents=True,exist_ok=True)
        (directory/'source.mlir').write_bytes(self.source(partial_columns=partial_columns))
        for name,data in [('contract.json',self.contract(partial_columns=partial_columns)),('witness.json',self.caller())]:
            (directory/name).write_text(json.dumps(data,indent=2)+'\n')
