"""Ordinary two-pass FP32 LayerNorm source; sqrt support must be admitted, never bypassed."""
import json
from pathlib import Path

BATCHES, FEATURES, DIM1, DIM2 = 16,64,256,256
NORMALIZED = FEATURES*DIM1*DIM2
PACKAGE=Path(__file__).resolve().parent


def fixture(batches=2,columns=5):
    if min(batches,columns)<1: raise ValueError('positive capacities required')
    count=batches*columns
    source=f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @layernorm(%input: memref<{count}xf32>, %gamma: memref<{columns}xf32>, %beta: memref<{columns}xf32>, %output: memref<{count}xf32>, %batches: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %columns = arith.constant {columns} : index
      %initial = arith.constant 0.0 : f32
      %count_float = arith.constant {float(columns):.9e} : f32
      %one_float = arith.constant 1.0 : f32
      %minus_one = arith.constant -1.0 : f32
      %epsilon = arith.constant 1.000000e-05 : f32
      scf.for %batch = %zero to %batches step %one {{
        %base = arith.muli %batch, %columns : index
        %sum = scf.for %r1 = %zero to %columns step %one iter_args(%mean_acc = %initial) -> (f32) {{
          %idx1 = arith.addi %base, %r1 : index
          %x1 = memref.load %input[%idx1] : memref<{count}xf32>
          %mean_next = arith.addf %mean_acc, %x1 : f32
          scf.yield %mean_next : f32
        }}
        %mean = arith.divf %sum, %count_float : f32
        %negative_mean = arith.mulf %mean, %minus_one : f32
        %variance_sum = scf.for %r2 = %zero to %columns step %one iter_args(%variance_acc = %initial) -> (f32) {{
          %idx2 = arith.addi %base, %r2 : index
          %x2 = memref.load %input[%idx2] : memref<{count}xf32>
          %delta2 = arith.addf %x2, %negative_mean : f32
          %square = arith.mulf %delta2, %delta2 : f32
          %variance_next = arith.addf %variance_acc, %square : f32
          scf.yield %variance_next : f32
        }}
        %variance = arith.divf %variance_sum, %count_float : f32
        %variance_epsilon = arith.addf %variance, %epsilon : f32
        %stddev = math.sqrt %variance_epsilon : f32
        %inverse_stddev = arith.divf %one_float, %stddev : f32
        scf.for %column = %zero to %columns step %one {{
          %idx3 = arith.addi %base, %column : index
          %x3 = memref.load %input[%idx3] : memref<{count}xf32>
          %g = memref.load %gamma[%column] : memref<{columns}xf32>
          %b = memref.load %beta[%column] : memref<{columns}xf32>
          %delta3 = arith.addf %x3, %negative_mean : f32
          %normalized = arith.mulf %delta3, %inverse_stddev : f32
          %scaled = arith.mulf %normalized, %g : f32
          %shifted = arith.addf %scaled, %b : f32
          memref.store %shifted, %output[%idx3] : memref<{count}xf32>
        }}
      }}
      gpu.return
    }}
  }}
}}
'''.encode()
    contract={'schema':'kcert.source-contract/v1','scalars':[{'argument':4,'lower':0,'upper':batches}],
       'buffers':[],'separations':[[i,3] for i in range(3)]}
    witness={'arguments':[],'allocations':[],'windows':[]}
    for i,elements in enumerate((count,columns,columns,count)):
        contract['buffers'].append({'argument':i,'alignment':4,'readable':i<3,'writable':i==3,
           'initialized':[{'start':['view_offset',i],'length':['constant',elements*4]}] if i<3 else []})
        pattern=[0,0,128,63] if i in (0,1) else [0] if i==2 else [165]
        witness['arguments'].append({'allocation':i,'extent':elements})
        witness['allocations'].append({'identity':i,'base':(i+1)*0x1000000000,'virtual_base':(i+1)*0x1000000000,
          'size':elements*4+16,'live':True,'readable':i<3,'writable':i==3,
          'buffer':{'kind':'segments','segments':[{'size':elements*4,'buffer':{'kind':'pattern','bytes':pattern}},
             {'size':16,'buffer':{'kind':'pattern','bytes':[165]}}]}})
        witness['windows'].extend({'identity':i,'start':offset,'count':16} for offset in (0,elements*4))
    witness['arguments'].append({'integer':0})
    return source,contract,witness


def save(directory,shape):
    directory.mkdir(parents=True,exist_ok=True)
    source,contract,witness=fixture(*shape)
    (directory/'source.mlir').write_bytes(source)
    for name,value in [('contract.json',contract),('witness.json',witness)]:
        (directory/name).write_text(json.dumps(value,indent=2)+'\n')
    return source,contract,witness



def pointwise_sqrt_fixture():
    """Second real source body isolates unary sqrt from LayerNorm's reductions."""
    source=b'''module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @pointwise_sqrt(%input: memref<8xf32>, %output: memref<8xf32>, %count: index) kernel {
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %initial = arith.constant 0.0 : f32
      scf.for %i = %zero to %count step %one {
        %x = memref.load %input[%i] : memref<8xf32>
        %root = math.sqrt %x : f32
        memref.store %root, %output[%i] : memref<8xf32>
      }
      gpu.return
    }
  }
}
'''
    _,original_contract,original_witness=fixture(1,8)
    contract={'schema':'kcert.source-contract/v1','scalars':[{'argument':2,'lower':0,'upper':8}],
      'buffers':[original_contract['buffers'][0],dict(original_contract['buffers'][3],argument=1)],'separations':[[0,1]]}
    allocation=original_witness['allocations'][3]
    allocation['identity']=1;allocation['base']=allocation['virtual_base']=0x2000000000
    witness={'arguments':[{'allocation':0,'extent':8},{'allocation':1,'extent':8},{'integer':0}],
      'allocations':[original_witness['allocations'][0],allocation],
      'windows':[{'identity':i,'start':offset,'count':16} for i in (0,1) for offset in (0,32)]}
    return source,contract,witness


if __name__=='__main__': save(PACKAGE,(2,5))
