"""Independent byte-decoding NF4 oracle with the production FP32 FMA trace."""
import ctypes
import ctypes.util
import random
import struct

from bench.quant.torque_nf4.suite import CODEBOOK

_libm = ctypes.CDLL(ctypes.util.find_library('m') or None)
_fma = _libm.fmaf
_fma.argtypes = [ctypes.c_float]*3
_fma.restype = ctypes.c_float


def f32(value):
    return ctypes.c_float(value).value


def finite_caller(shape, seed=731, *, vectors=1):
    rng=random.Random(seed)
    payloads=(bytes(rng.getrandbits(8) for _ in range(shape.sizes[0])),
              b''.join(struct.pack('<f',rng.randrange(4001)/2000) for _ in range(shape.sizes[1]//4)),
              b''.join(struct.pack('<f',rng.randrange(-1000,1001)/1000) for _ in range(shape.k)))
    caller=shape.caller(vectors=vectors,undefined_output=False)
    for i,payload in enumerate(payloads):
        del caller['allocations'][i]['buffer']
        caller['allocations'][i]['bytes']=list(payload+bytes([0xd0+i])*16)
    return caller


def trace_callers(shape):
    """Finite witnesses that distinguish the required order and FMA rounding."""
    cases=[]
    for name,scale,first,fourth,second,value in (
            ('interleaved-order',1.0,2**24,1.0,-2**24,0.0),
            ('fused-rounding',1+2**-23,-(1+2**-23),1+2**-23,0.0,2**-46)):
        x=[0.0]*shape.k
        x[0],x[4],x[1]=first,fourth,second
        payloads=(bytes([0xff])*shape.sizes[0],
                  struct.pack('<f',scale)*(shape.sizes[1]//4),
                  struct.pack('<'+'f'*shape.k,*x))
        caller=shape.caller(undefined_output=False)
        for i,payload in enumerate(payloads):
            del caller['allocations'][i]['buffer']
            caller['allocations'][i]['bytes']=list(payload+bytes([0xd0+i])*16)
        cases.append((name,caller,struct.pack('<f',value)*shape.columns))
    return cases


def output_bytes(shape, weights, scales, activation):
    x=struct.unpack_from('<'+'f'*shape.k,activation)
    s=struct.unpack_from('<'+'f'*(shape.columns*shape.k//64),scales)
    result=bytearray()
    for row in range(shape.columns):
        partial=[0.0]*32
        for lane in range(32):
            for base in range(lane*32,shape.k,1024):
                for sub in range(4):
                    for offset in (0,4,1,5,2,6,3,7):
                        k=base+sub*8+offset
                        packed=weights[row*(shape.k//2)+k//2]
                        code=packed & 15 if k%2 else packed >> 4
                        dequant=f32(CODEBOOK[code]*s[row*(shape.k//64)+k//64])
                        partial[lane]=_fma(x[k],dequant,partial[lane])
        for distance in (16,8,4,2,1):
            partial=[f32(partial[i]+partial[i+distance]) for i in range(distance)]
        result.extend(struct.pack('<f',partial[0]))
    return bytes(result)


def serial_output_bytes(shape, weights, scales, activation):
    x=struct.unpack_from('<'+'f'*shape.k,activation)
    s=struct.unpack_from('<'+'f'*(shape.columns*shape.k//64),scales)
    result=bytearray()
    for row in range(shape.columns):
        acc=0.0
        for block in range(shape.k//32):
            base=block*32
            scale=s[row*(shape.k//64)+base//64]
            for sub in range(4):
                for offset in (0,4,1,5,2,6,3,7):
                    k=base+sub*8+offset
                    packed=weights[row*(shape.k//2)+k//2]
                    code=packed & 15 if k%2 else packed >> 4
                    dequant=f32(CODEBOOK[code]*scale)
                    acc=_fma(x[k],dequant,acc)
        result.extend(struct.pack('<f',acc))
    return bytes(result)


def serial_output_budgets(shape, weights, scales, activation):
    """Per-row proved fp32-reassociated-fma/v1 budget in units of 2^-149."""
    from runtime.numerics.dot_contract import finite_units, reassociated_fma_budget
    x=struct.unpack_from('<'+'f'*shape.k,activation)
    s=struct.unpack_from('<'+'f'*(shape.columns*shape.k//64),scales)
    budgets=[]
    for row in range(shape.columns):
        norm=0
        for block in range(shape.k//32):
            base=block*32
            scale=s[row*(shape.k//64)+base//64]
            for sub in range(4):
                for offset in (0,4,1,5,2,6,3,7):
                    k=base+sub*8+offset
                    packed=weights[row*(shape.k//2)+k//2]
                    code=packed & 15 if k%2 else packed >> 4
                    dequant=f32(CODEBOOK[code]*scale)
                    ux=finite_units(struct.unpack('<I',struct.pack('<f',x[k]))[0],"f32")
                    ud=finite_units(struct.unpack('<I',struct.pack('<f',dequant))[0],"f32")
                    norm+=abs(ux*ud)
        budgets.append(reassociated_fma_budget(shape.k, norm))
    return budgets


def expected(shape, caller):
    from runtime.launch.caller_buffers import buffer_bytes
    def cells(buffer,size):
        if buffer['kind']=='holes':return [None]*size
        if buffer['kind']=='segments':
            return [v for segment in buffer['segments'] for v in cells(segment['buffer'],segment['size'])]
        return list(buffer_bytes(buffer,size,0,size))
    allocations=[]
    for allocation in caller['allocations']:
        data=list(allocation['bytes']) if 'bytes' in allocation else cells(allocation['buffer'],allocation['size'])
        allocations.append({'identity':allocation['identity'],'bytes':data})
    if caller['arguments'][4]['integer']:
        payloads=[bytes(item['bytes']) for item in allocations[:3]]
        allocations[3]['bytes'][:4*shape.columns]=output_bytes(shape,*payloads)
    return {'allocations':allocations}
