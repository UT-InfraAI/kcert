"""Fast independent byte/FMA oracle for finite native benchmark observations."""
import ctypes,hashlib,shutil,subprocess
from pathlib import Path
import numpy as np
class NativeOracle:
 def __init__(self,destination):
  destination=Path(destination);destination.mkdir(parents=True,exist_ok=True)
  source=Path(__file__).with_name('host_oracle.cpp');compiler_path=shutil.which('g++')
  if compiler_path is None:raise RuntimeError('g++ is required for the independent benchmark oracle')
  compiler=Path(compiler_path).resolve()
  library=destination/'host_oracle.so'
  command=[str(compiler),'-O3','-fno-fast-math','-ffp-contract=off','-shared','-fPIC',str(source),'-o',str(library)]
  subprocess.run(command,check=True,capture_output=True)
  self.identity={'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
   'compiler':str(compiler),'compiler_sha256':hashlib.sha256(compiler.read_bytes()).hexdigest(),
   'library_sha256':hashlib.sha256(library.read_bytes()).hexdigest(),'command':command}
  self.library=ctypes.CDLL(str(library.resolve()));self.function=self.library.nf4_oracle
  self.function.argtypes=[ctypes.c_int,ctypes.c_int]+[ctypes.c_void_p]*4;self.function.restype=None
 def __call__(self,n,k,weights,scales,activation):
  if type(n)is not int or type(k)is not int or not 0<n<=2**20 or not 0<k<=2**20 or k%64:raise ValueError('oracle dimensions outside its bounded domain')
  for array,dtype,size in [(weights,np.dtype('u1'),n*k//2),(scales,np.dtype('<f4'),n*k//64),(activation,np.dtype('<f4'),k)]:
   if array.dtype!=dtype or array.size!=size or not array.flags.c_contiguous:raise ValueError('oracle storage differs')
  result=np.empty(n,dtype='<f4');self.function(n,k,*(int(array.ctypes.data)for array in (weights,scales,activation,result)));return result
