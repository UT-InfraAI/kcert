"""Pinned middle-dimension mean: strict increasing-row FP32 sum, then one strict FP32 division."""
from __future__ import annotations
import copy
import hashlib
import json
from pathlib import Path
import struct

BATCHES, ROWS, COLUMNS = 128, 4096, 4095
PACKAGE = Path(__file__).resolve().parent
UPSTREAM = '48_Mean_reduction_over_a_dimension.py'


def fixture(batches=2, rows=4, columns=5):
    """Compact witness permits zero activity; contract still allows all batches."""
    if min(batches, rows, columns) < 1:
        raise ValueError("positive static capacities required")
    inputs, outputs = batches*rows*columns, batches*columns
    source = f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @mean_reduction(%input: memref<{inputs}xf32>, %output: memref<{outputs}xf32>, %batches: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %rows = arith.constant {rows} : index
      %columns = arith.constant {columns} : index
      %batch_pitch = arith.constant {rows*columns} : index
      %initial = arith.constant 0.0 : f32
      %count = arith.constant {float(rows)!r} : f32
      scf.for %batch = %zero to %batches step %one {{
        %base = arith.muli %batch, %batch_pitch : index
        %out_base = arith.muli %batch, %columns : index
        scf.for %column = %zero to %columns step %one {{
          %total = scf.for %row = %zero to %rows step %one iter_args(%acc = %initial) -> (f32) {{
            %offset = arith.muli %row, %columns : index
            %row_base = arith.addi %base, %offset : index
            %index = arith.addi %row_base, %column : index
            %x = memref.load %input[%index] : memref<{inputs}xf32>
            %next = arith.addf %acc, %x : f32
            scf.yield %next : f32
          }}
          %mean = arith.divf %total, %count : f32
          %out_index = arith.addi %out_base, %column : index
          memref.store %mean, %output[%out_index] : memref<{outputs}xf32>
        }}
      }}
      gpu.return
    }}
  }}
}}
'''.encode()
    contract = {"schema":"kcert.source-contract/v1",
                "scalars":[{"argument":2,"lower":0,"upper":batches}],
                "buffers":[{"argument":0,"alignment":4,"readable":True,"writable":False,
                            "initialized":[{"start":["view_offset",0],"length":["constant",inputs*4]}]},
                           {"argument":1,"alignment":4,"readable":False,"writable":True,"initialized":[]}],
                "separations":[[0,1]]}
    witness = {"arguments":[{"allocation":0,"extent":inputs},{"allocation":1,"extent":outputs},{"integer":0}],
               "allocations":[],"windows":[]}
    for identity, elements in enumerate((inputs,outputs)):
        size = elements*4
        witness["allocations"].append({"identity":identity,"base":(identity+1)*0x1000000000,
            "virtual_base":(identity+1)*0x1000000000,"size":size+16,"live":True,
            "readable":identity==0,"writable":identity==1,
            "buffer":{"kind":"segments","segments":[
                {"size":size,"buffer":{"kind":"pattern","bytes":[0 if identity==0 else 165]}},
                {"size":16,"buffer":{"kind":"pattern","bytes":[165]}}]}})
        witness["windows"].extend({"identity":identity,"start":start,"count":16}
                                  for start in (0,max(0,size)))
    return source,contract,witness


def small_caller(witness, values, batches):
    caller = copy.deepcopy(witness)
    caller.pop("windows",None)
    caller["arguments"][-1]["integer"] = batches
    for identity,allocation in enumerate(caller["allocations"]):
        allocation.pop("buffer")
        allocation["bytes"] = list(struct.pack('<'+str(len(values))+'f',*values)+bytes([165])*16) if identity==0 else [165]*allocation["size"]
    return caller


def ordered_mean(values, batches, rows, columns):
    """Independent NumPy FP32 ufuncs: one rounded add per increasing row, then one rounded divide."""
    import numpy as np
    data=np.asarray(values,dtype='<f4').reshape(-1,rows,columns)
    result=np.zeros((batches,columns),dtype='<f4')
    with np.errstate(over='ignore',invalid='ignore',under='ignore',divide='ignore'):
        for row in range(rows):
            np.add(result,data[:batches,row,:],out=result)
        np.divide(result,np.float32(rows),out=result)
    return result


def save_fixture(directory, shape=(BATCHES,ROWS,COLUMNS)):
    source,contract,witness=fixture(*shape)
    directory.mkdir(parents=True,exist_ok=True)
    (directory/'source.mlir').write_bytes(source)
    for name,value in [('contract.json',contract),('witness.json',witness)]:
        (directory/name).write_text(json.dumps(value,indent=2)+'\n')
    return source,contract,witness


def pinned_problem():
    source=PACKAGE/'upstream'/UPSTREAM
    return {'schema':'kcert.kernelbench-problem/v1','problem_id':'kernelbench/level1/48_Mean_reduction_over_a_dimension',
       'upstream':{'repository':'https://github.com/ScalingIntelligence/KernelBench',
         'commit':'423217d9fda91e0c2d67e4a43bf62f96f6d104f1',
         'source_path':'KernelBench/level1/'+source.name,'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
         'license':'MIT','license_sha256':hashlib.sha256((PACKAGE/'upstream/LICENSE').read_bytes()).hexdigest(),
         'evaluator_path':'src/kernelbench/eval.py','evaluator_sha256':hashlib.sha256((PACKAGE/'upstream/eval.py').read_bytes()).hexdigest()},
       'benchmark':{'dtype':'float32','shape':[BATCHES,ROWS,COLUMNS],'reduction_dimension':1,
         'keepdim':False,'output_shape':[BATCHES,COLUMNS],'input_bytes':BATCHES*ROWS*COLUMNS*4},
       'numerical_contract':{'source':'zero-initialized FP32 additions in increasing row index, then one strict FP32 division by the row count; no reassociation, reciprocal substitution or fast-math',
         'upstream_criterion':{'rtol':1e-4,'atol':1e-4,'equal_nan':False},
         'boundary':'The upstream Python operator does not specify a CUDA addition tree. Finite comparison to the actual pinned Model is separate from the KDSL exact source-refinement proof; no universal PyTorch implementation equivalence is claimed.'},
       'formal_scope':{'small_source_capacity':[2,4,5],'full_fixture_generator':'workload.fixture',
         'source':'source.mlir','contract':'contract.json','kernel_specific_production_proofs':False},
       'starting_revision':'56af9fe77d77508f1bc65398b0af0a6eda5c4cd8'}


if __name__=='__main__':
    save_fixture(PACKAGE,(2,4,5))
    (PACKAGE/'problem.json').write_text(json.dumps(pinned_problem(),indent=2)+'\n')
