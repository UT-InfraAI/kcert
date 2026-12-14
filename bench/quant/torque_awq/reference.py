"""Independent finite-input oracle for Torque's ordered FP32 lane trace."""
import ctypes
import ctypes.util
import math
import random
import struct

_libm=ctypes.CDLL(ctypes.util.find_library('m') or None)
_fma=_libm.fmaf
_fma.argtypes=[ctypes.c_float]*3
_fma.restype=ctypes.c_float

def f32(value):return struct.unpack('<f',struct.pack('<f',value))[0]
def half(value):
    try:return struct.pack('<e',value)
    except OverflowError:return struct.pack('<e',math.copysign(math.inf,value))

def finite_caller(shape,seed=731,*,vectors=1):
    """Vary all code bits, zero points, signed activations, and FP16 scales."""
    rng=random.Random(seed)
    payloads=(b''.join(struct.pack('<I',rng.getrandbits(32)) for _ in range(shape.columns*shape.k//8)),
              b''.join(struct.pack('<I',rng.getrandbits(32)) for _ in range(shape.columns*shape.zero_width)),
              b''.join(half(rng.choice((-1,1))*rng.randrange(1,33)/1024) for _ in range(shape.columns*shape.scale_width)),
              b''.join(half(rng.randrange(-1024,1025)/1024) for _ in range(shape.k)))
    caller=shape.caller(vectors=vectors,undefined_output=False)
    for i,payload in enumerate(payloads):
        del caller['allocations'][i]['buffer']
        caller['allocations'][i]['bytes']=list(payload+bytes([0xd0+i])*16)
    return caller

def output_bytes(shape,payloads):
    weights,zeros,scales,activation=payloads
    x=struct.unpack('<'+'e'*shape.k,activation[:2*shape.k])
    result=bytearray()
    for column in range(shape.columns):
        acc=[0.0]*32
        for lane in range(32):
            for base in range(lane*32,shape.k,1024):
                for k in range(base,min(base+32,shape.k)):
                    group=k//128
                    wi=4*(column*(shape.k//8)+k//8)
                    zi=4*(column*shape.zero_width+group//8)
                    q=(int.from_bytes(weights[wi:wi+4],'little')>>(4*(k%8)))&15
                    z=(int.from_bytes(zeros[zi:zi+4],'little')>>(4*(group%8)))&15
                    s=struct.unpack_from('<e',scales,2*(column*shape.scale_width+group))[0]
                    dq=f32(s*(q-z))
                    acc[lane]=_fma(dq,x[k],acc[lane])
        for distance in (16,8,4,2,1):
            acc=[f32(acc[i]+acc[i+distance]) for i in range(distance)]
        result.extend(half(acc[0]))
    return bytes(result)

def expected(shape,caller):
    from runtime.launch.caller_buffers import buffer_bytes
    def cells(buffer,size):
        if buffer['kind']=='holes':return [None]*size
        if buffer['kind']=='segments':
            return [value for segment in buffer['segments'] for value in cells(segment['buffer'],segment['size'])]
        return list(buffer_bytes(buffer,size,0,size))
    allocations=[]
    for allocation in caller['allocations']:
        data=list(allocation['bytes']) if 'bytes' in allocation else cells(allocation['buffer'],allocation['size'])
        allocations.append({'identity':allocation['identity'],'bytes':data})
    if caller['arguments'][5]['integer']:
        payloads=[bytes(item['bytes']) for item in allocations[:4]]
        allocations[4]['bytes'][:2*shape.columns]=output_bytes(shape,payloads)
    return {'allocations':allocations}

def serial_output_bytes(shape,payloads):
    """Independent serial single-accumulator FP32 FMA oracle over k = 0..K-1."""
    weights,zeros,scales,activation=payloads
    x=struct.unpack('<'+'e'*shape.k,activation[:2*shape.k])
    result=bytearray()
    for column in range(shape.columns):
        acc=0.0
        for k in range(shape.k):
            group=k//128
            wi=4*(column*(shape.k//8)+k//8)
            zi=4*(column*shape.zero_width+group//8)
            q=(int.from_bytes(weights[wi:wi+4],'little')>>(4*(k%8)))&15
            z=(int.from_bytes(zeros[zi:zi+4],'little')>>(4*(group%8)))&15
            s=struct.unpack_from('<e',scales,2*(column*shape.scale_width+group))[0]
            dq=f32(s*(q-z))
            acc=_fma(dq,x[k],acc)
        result.extend(half(acc))
    return bytes(result)

def serial_expected(shape,caller):
    from runtime.launch.caller_buffers import buffer_bytes
    def cells(buffer,size):
        if buffer['kind']=='holes':return [None]*size
        if buffer['kind']=='segments':
            return [value for segment in buffer['segments'] for value in cells(segment['buffer'],segment['size'])]
        return list(buffer_bytes(buffer,size,0,size))
    allocations=[]
    for allocation in caller['allocations']:
        data=list(allocation['bytes']) if 'bytes' in allocation else cells(allocation['buffer'],allocation['size'])
        allocations.append({'identity':allocation['identity'],'bytes':data})
    if caller['arguments'][5]['integer']:
        payloads=[bytes(item['bytes']) for item in allocations[:4]]
        allocations[4]['bytes'][:2*shape.columns]=serial_output_bytes(shape,payloads)
    return {'allocations':allocations}

def serial_output_budgets(shape,payloads):
    """Per-column proved FP16 output budget (units of 2^-24) for fp16-reassociated-fma/v1."""
    from runtime.numerics.dot_contract import finite_units, reassociated_fma_fp16_budget
    weights,zeros,scales,activation=payloads
    x=struct.unpack('<'+'e'*shape.k,activation[:2*shape.k])
    budgets=[]
    for column in range(shape.columns):
        norm=0
        all_finite=True
        for k in range(shape.k):
            group=k//128
            wi=4*(column*(shape.k//8)+k//8)
            zi=4*(column*shape.zero_width+group//8)
            q=(int.from_bytes(weights[wi:wi+4],'little')>>(4*(k%8)))&15
            z=(int.from_bytes(zeros[zi:zi+4],'little')>>(4*(group%8)))&15
            s=struct.unpack_from('<e',scales,2*(column*shape.scale_width+group))[0]
            dq=f32(s*(q-z))
            dq_bits=struct.unpack('<I',struct.pack('<f',dq))[0]
            x_bits=struct.unpack('<I',struct.pack('<f',x[k]))[0]
            ua=finite_units(dq_bits,'f32')
            ub=finite_units(x_bits,'f32')
            if ua is None or ub is None:
                all_finite=False
                break
            norm+=abs(ua*ub)
        budgets.append(reassociated_fma_fp16_budget(shape.k,norm) if all_finite else 0)
    return budgets
