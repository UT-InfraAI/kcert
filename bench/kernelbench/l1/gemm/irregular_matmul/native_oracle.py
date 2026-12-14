"""Build independent ordered-FMA CPU oracle; no KDSL/MLIR code is reused."""
import ctypes
import hashlib
from pathlib import Path
import subprocess
import numpy as np

class NativeOracle:
    def __init__(self,directory):
        directory=Path(directory).resolve();directory.mkdir(parents=True,exist_ok=True)
        source=Path(__file__).with_name('native_reference.cpp')
        library=directory/'ordered_fma.so'
        command=['g++','-std=c++17','-O3',('-march=x86-64-v3' if __import__('platform').machine() == 'x86_64' else '-mcpu=native'),'-ffp-contract=off','-fno-fast-math',
                 '-fno-math-errno','-fopenmp','-shared','-fPIC',str(source),'-o',str(library)]
        subprocess.run(command,check=True)
        self.library=ctypes.CDLL(str(library))
        self.function=self.library.ordered_fma_gemm
        self.function.argtypes=[ctypes.c_int64]*3+[ctypes.c_void_p]*3
        self.function.restype=None
        self.identity={'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
            'binary_sha256':hashlib.sha256(library.read_bytes()).hexdigest(),
            'command':command,'compiler_version':subprocess.check_output(['g++','--version'],text=True).splitlines()[0],
            'semantics':'each output starts at +0 and receives one IEEE FP32 std::fma per increasing K; only distinct output columns/rows are parallelized'}

    def __call__(self,shape,a,b,output):
        a=np.asarray(a,dtype='<f4');b=np.asarray(b,dtype='<f4')
        if a.shape!=(shape.m,shape.k)or b.shape!=(shape.k,shape.n):raise ValueError('oracle shape differs')
        if output.shape!=(shape.m,shape.n)or output.dtype!=np.dtype('<f4'):raise ValueError('oracle output type/shape differs')
        if not all(value.flags.c_contiguous for value in (a,b,output)) or not output.flags.writeable:
            raise ValueError('oracle requires contiguous inputs and writable contiguous output')
        if np.shares_memory(output,a)or np.shares_memory(output,b):raise ValueError('oracle output must be separated from inputs')
        self.function(shape.m,shape.n,shape.k,a.ctypes.data,b.ctypes.data,output.ctypes.data)
