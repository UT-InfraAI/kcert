"""Independent small-caller IEEE FP32 FMA reference using the host libm."""
import ctypes
import ctypes.util
import struct

_libm=ctypes.CDLL(ctypes.util.find_library('m')or None)
_fmaf=_libm.fmaf
_fmaf.argtypes=[ctypes.c_float]*3
_fmaf.restype=ctypes.c_float


def expected(shape,caller):
    allocations=[{'identity':e['identity'],'bytes':list(e['bytes'])}for e in caller['allocations']]
    a=struct.unpack('<'+'f'*(shape.m*shape.k),bytes(allocations[0]['bytes'][:shape.sizes[0]]))
    b=struct.unpack('<'+'f'*(shape.k*shape.n),bytes(allocations[1]['bytes'][:shape.sizes[1]]))
    active_m,active_n,active_k=(arg['integer']for arg in caller['arguments'][3:])
    for row in range(active_m):
        for column in range(active_n):
            value=0.0
            for inner in range(active_k):value=_fmaf(a[row*shape.k+inner],b[inner*shape.n+column],value)
            offset=(row*shape.n+column)*4
            allocations[2]['bytes'][offset:offset+4]=struct.pack('<f',value)
    return {'allocations':allocations}
