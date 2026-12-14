"""Validate FP32 MMA instruction outcomes against the approved integer envelope.

This probe is outside the compiler backend. It supplies finite diagnostic
results and fragment-layout checks; native conformance remains an explicit premise.
"""
import argparse,ctypes,hashlib,json,os,random,subprocess,sys
from datetime import datetime,timezone
from fractions import Fraction
from pathlib import Path
import numpy as np
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT))
from runtime.numerics.mma_single_contract import A100_SINGLE_MMA_NAME,decode_dot,error_budget,guard,output_in_envelope
from runtime.numerics.dot_contract import finite_units
from bench.quant.awq_gemv.reference import round_bits

def constant(value,rows,columns,fmt='f16'):
 return np.full((rows,columns),value,dtype=np.uint16 if fmt=='f16' else np.uint32)

def cases(random_tiles,seed):
 def h(v,rows=16,cols=16):return constant(v,rows,cols)
 def b(v):return h(v,16,8)
 def c(v):return constant(v,16,8,'f32')
 zero=c(0)
 result=[('zero',h(0),b(0),zero,True),('negative-zero',h(0x8000),b(0),c(0x80000000),True),
  ('ones',h(0x3c00),b(0x3c00),zero,True),('seeded-ones',h(0x3c00),b(0x3c00),c(0xbf800000),True),
  ('tiny-products',h(0x400),b(0x400),zero,True),('minimum-single-seed',h(0),b(0),c(0x800000),False),
  ('largest-half-products',h(0x7bff),b(0x7bff),zero,False)]
 cancel=np.tile(np.array([0x7bff,0xfbff]*8,dtype=np.uint16),(16,1))
 result.append(('large-cancellation',cancel,b(0x7bff),zero,False))
 for k in range(16):
  a,bb=h(0),b(0)
  for row in range(16):a[row,k]=round_bits(Fraction(row+1,4),'f16')
  for col in range(8):bb[k,col]=round_bits(Fraction(col+1,8),'f16')
  result.append((f'fragment-basis-{k}',a,bb,zero,True))
 seed_bits=np.array([round_bits(Fraction(i-64,16),'f32') for i in range(128)],dtype=np.uint32).reshape(16,8)
 result.append(('distinct-seeds',h(0),b(0),seed_bits,True))
 rng=random.Random(seed)
 def normal_half():return (rng.randrange(2)<<15)|(rng.randrange(1,31)<<10)|rng.randrange(1024)
 def normal_single():return (rng.randrange(2)<<31)|(rng.randrange(1,254)<<23)|rng.randrange(1<<23)
 for i in range(random_tiles):
  a=np.array([normal_half() for _ in range(256)],dtype=np.uint16).reshape(16,16)
  bb=np.array([normal_half() for _ in range(128)],dtype=np.uint16).reshape(16,8)
  cc=np.array([normal_single() for _ in range(128)],dtype=np.uint32).reshape(16,8) if i%2 else zero
  result.append((f'normal-random-{i}',a,bb,cc,False))
 for label,bits in [('subnormal',1),('infinity',0x7c00),('nan',0x7e00)]:
  result.append((label,h(bits),b(0x3c00),zero,False))
 for label,bits in [('seed-subnormal',1),('seed-infinity',0x7f800000),('seed-nan',0x7fc00000),('largest-seed',0x7f7fffff)]:
  result.append((label,h(0),b(0),c(bits),False))
 return result

def run(args):
 args.output.mkdir(parents=True,exist_ok=True);source=Path(__file__).with_name('a100_mma_single_envelope.cu');library=args.output/'probe.so'
 command=[args.nvcc,'-std=c++17','-O2','-arch=sm_80','-shared','-Xcompiler','-fPIC',str(source),'-o',str(library)]
 subprocess.run(command,check=True)
 sass=subprocess.check_output([str(Path(args.nvcc).with_name('cuobjdump')),'--dump-sass',str(library)],text=True)
 assert 'HMMA.16816.F32' in sass,'FP32 MMA native instruction missing';(args.output/'probe.sass').write_text(sass)
 lib=ctypes.CDLL(str(library.resolve()));p16=ctypes.POINTER(ctypes.c_uint16);p32=ctypes.POINTER(ctypes.c_uint32)
 lib.kdsl_mma_single_probe.argtypes=[p16,p16,p32,p32,ctypes.c_int,ctypes.c_int];lib.kdsl_mma_single_probe.restype=ctypes.c_int
 lib.kdsl_mma_single_device.argtypes=[ctypes.c_int,ctypes.c_void_p,ctypes.c_void_p,ctypes.POINTER(ctypes.c_int),ctypes.POINTER(ctypes.c_int)]
 name,uuid=ctypes.create_string_buffer(256),ctypes.create_string_buffer(16);major,minor=ctypes.c_int(),ctypes.c_int()
 status=lib.kdsl_mma_single_device(args.device,name,uuid,ctypes.byref(major),ctypes.byref(minor));assert status==0,status
 supported,rejected=[],[]
 for case in cases(args.random_tiles,args.seed):
  label,a,b,c,exact=case
  accepted=all(guard([int(v) for v in a[r]],[int(v) for v in b[:,col]],int(c[r,col])) for r in range(16) for col in range(8))
  if accepted:supported.append(case)
  else:rejected.append(label)
 a=np.stack([case[1] for case in supported]);b=np.stack([case[2] for case in supported]);c=np.stack([case[3] for case in supported]);d=np.empty_like(c)
 status=lib.kdsl_mma_single_probe(a.ctypes.data_as(p16),b.ctypes.data_as(p16),c.ctypes.data_as(p32),d.ctypes.data_as(p32),len(supported),args.device);assert status==0,status
 summaries=[];worst_ratio=Fraction(-1);worst=None;exact_count=0
 for i,(label,_,_,_,exact) in enumerate(supported):
  maximum_error=0;maximum_ratio=Fraction(0)
  for row in range(16):
   for col in range(8):
    left=[int(v) for v in a[i,row]];right=[int(v) for v in b[i,:,col]];initial=int(c[i,row,col]);actual=int(d[i,row,col]);ideal,norm=decode_dot(left,right,initial);budget=error_budget(norm)
    assert output_in_envelope(left,right,initial,actual),(label,row,col,hex(actual),ideal,budget)
    error=abs(finite_units(actual,'f32')-ideal);ratio=Fraction(error,budget)
    if exact:
     expected=round_bits(Fraction(ideal,1<<149),'f32');assert finite_units(expected,'f32')==finite_units(actual,'f32'),(label,row,col,hex(expected),hex(actual));exact_count+=1
    if ratio>worst_ratio:worst_ratio=ratio;worst={'case':label,'row':row,'column':col,'actual_bits':f'{actual:08x}','error_units':str(error),'budget_units':str(budget),'norm_units':str(norm)}
    maximum_error=max(maximum_error,error);maximum_ratio=max(maximum_ratio,ratio)
  summaries.append({'case':label,'outputs':128,'max_absolute_error':maximum_error/(1<<149),'max_error_to_envelope':float(maximum_ratio),'exact_layout_case':exact})
 sources=[source,Path(__file__),ROOT/'runtime/numerics/mma_single_contract.py',ROOT/'runtime/numerics/mma_contract.py',ROOT/'runtime/numerics/dot_contract.py',ROOT/'bench/quant/awq_gemv/reference.py',ROOT/'src/spec/target/MmaSingleNumerics.v',ROOT/'src/spec/profiles/a100_v0/MmaSingleNumerics.v']
 report={'schema':'kcert.a100-single-mma-probe/v1','envelope':A100_SINGLE_MMA_NAME,'created_utc':datetime.now(timezone.utc).isoformat(),'scope':'instruction diagnostics; explicit universal target conformance remains a premise','compiler_pass':None,'source_sha256':{str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sources},'library_sha256':hashlib.sha256(library.read_bytes()).hexdigest(),'sass_sha256':hashlib.sha256(sass.encode()).hexdigest(),'compile_command':command,
  'gpu':{'name':name.value.decode(),'uuid':uuid.raw.hex(),'major':major.value,'minor':minor.value},'cuda_visible_devices':os.environ.get('CUDA_VISIBLE_DEVICES'),'nvcc':subprocess.check_output([args.nvcc,'--version'],text=True),'driver':subprocess.check_output(['nvidia-smi','--query-gpu=driver_version','--format=csv,noheader'],text=True).splitlines()[0],
  'seed':args.seed,'random_tiles':args.random_tiles,'admitted_tiles':len(supported),'checked_outputs':len(supported)*128,'exact_layout_outputs':exact_count,'violations':0,'guard_rejected_tiles':rejected,'worst_error_to_envelope':float(worst_ratio),'worst_output':worst,'cases':summaries}
 (args.output/'report.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({k:report[k] for k in ('admitted_tiles','checked_outputs','exact_layout_outputs','violations','worst_error_to_envelope')}))

if __name__=='__main__':
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--output',type=Path,default=ROOT/'outputs/mma-single-envelope');p.add_argument('--nvcc',default='/usr/local/cuda-12.3/bin/nvcc');p.add_argument('--device',type=int,default=0);p.add_argument('--random-tiles',type=int,default=512);p.add_argument('--seed',type=int,default=20261015);args=p.parse_args()
 if not 0<=args.random_tiles<=100000:p.error('random-tiles must be between 0 and 100000')
 run(args)
