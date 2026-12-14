"""Independent scalar FP32 oracle for the finite-input Torque GPTQ trace."""
import ctypes
import ctypes.util
import struct
import random

_libm=ctypes.CDLL(ctypes.util.find_library('m') or None)
_fma=_libm.fmaf
_fma.argtypes=[ctypes.c_float]*3
_fma.restype=ctypes.c_float

def f32(x): return ctypes.c_float(x).value

def partial_bytes(shape,weights,scales,zeros,activation):
    n,k=shape.columns,shape.k
    w=struct.unpack('<'+'I'*(n*k//8),weights)
    s=struct.unpack('<'+'e'*n,scales)
    z=struct.unpack('<'+'e'*n,zeros)
    x=struct.unpack('<'+'e'*k,activation)
    result=bytearray()
    for tile in range(shape.tiles):
        for col in range(n):
            acc=0.0
            for row in range(tile*128,(tile+1)*128):
                nib=(w[(row//8)*n+col]>>(4*(row%8)))&15
                dequant=f32(f32(s[col]*nib)-z[col])
                acc=_fma(dequant,x[row],acc)
            result.extend(struct.pack('<f',acc))
    return bytes(result)

def output_bytes(shape,partial):
    values=struct.unpack('<'+'f'*(shape.tiles*shape.columns),partial)
    result=bytearray()
    for col in range(shape.columns):
        acc=0.0
        for tile in range(shape.tiles):
            acc=f32(acc+values[tile*shape.columns+col])
        result.extend(struct.pack('<f',acc))
    return bytes(result)

def finite_caller(shape,stage,seed):
    rng=random.Random(seed)
    caller=shape.caller(stage)
    if stage!='reduce':
        payloads=[b''.join(struct.pack('<I',rng.getrandbits(32))
                           for _ in range(shape.k*shape.columns//8)),
                  b''.join(struct.pack('<e',rng.randrange(-32,33)/1024)
                           for _ in range(shape.columns)),
                  b''.join(struct.pack('<e',rng.randrange(-32,33)/128)
                           for _ in range(shape.columns)),
                  b''.join(struct.pack('<e',rng.randrange(-1024,1025)/1024)
                           for _ in range(shape.k))]
    else:
        payloads=[b''.join(struct.pack('<f',rng.randrange(-4096,4097)/1024)
                           for _ in range(shape.tiles*shape.columns))]
    for i,payload in enumerate(payloads):
        del caller['allocations'][i]['buffer']
        caller['allocations'][i]['bytes']=list(payload+bytes([0xd0+i])*16)
    return caller

def rounding_caller(shape,stage='single'):
    """A subnormal FP16 scale makes a fused/split FP32 accumulation disagree."""
    if stage=='reduce': raise ValueError('rounding caller requires dequantization')
    caller=shape.caller(stage)
    words=[0]*(shape.k*shape.columns//8)
    words[:shape.columns]=[0x10]*shape.columns
    payloads=[struct.pack('<'+'I'*len(words),*words),
              struct.pack('<'+'e'*shape.columns,*([2**-23]*shape.columns)),
              struct.pack('<'+'e'*shape.columns,*([-1]*shape.columns)),
              struct.pack('<'+'e'*shape.k,-1,1+2**-10,*([0]*(shape.k-2)))]
    for i,payload in enumerate(payloads):
        del caller['allocations'][i]['buffer']
        caller['allocations'][i]['bytes']=list(payload+bytes([0xd0+i])*16)
    return caller

def expected(shape,stage,caller):
    from runtime.launch.caller_buffers import buffer_bytes
    def cells(buffer,size):
        if buffer['kind']=='holes': return [None]*size
        if buffer['kind']=='segments':
            return [value for segment in buffer['segments']
                    for value in cells(segment['buffer'],segment['size'])]
        return list(buffer_bytes(buffer,size,0,size))
    sizes=shape.stage_sizes(stage)
    allocations=[]
    payloads=[]
    for i,(allocation,size) in enumerate(zip(caller['allocations'],sizes)):
        data=(list(allocation['bytes']) if 'bytes' in allocation else
              cells(allocation['buffer'],allocation['size']))
        if i<len(sizes)-1:
            payloads.append(bytes(data[:size]))
            allocations.append({'identity':allocation['identity'],'bytes':list(data)})
        else:
            count=caller['arguments'][len(sizes)]['integer']
            written=4*shape.columns*(count if stage=='pass1' else bool(count))
            if written:
                if stage=='pass1': result=partial_bytes(shape,*payloads)
                elif stage=='single': result=output_bytes(shape,partial_bytes(shape,*payloads))
                else: result=output_bytes(shape,*payloads)
                data[:written]=result[:written]
            allocations.append({'identity':allocation['identity'],'bytes':data})
    return {'allocations':allocations}
