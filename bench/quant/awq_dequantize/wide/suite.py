"""Source package and bounded independent FP16 AWQ matrix comparisons."""
from __future__ import annotations
import copy
import json
from pathlib import Path
import struct
from bench.quant.awq_dequantize.suite import unpack_lanes
from runtime.launch.caller_buffers import CHUNK_BYTES,buffer_bytes
PACKAGE=Path(__file__).resolve().parent
K,N,GROUP_SIZE=4096,4096,128
PACKED_COLUMNS=N//8
WORDS=K*PACKED_COLUMNS
SIZES=(WORDS*4,(K//GROUP_SIZE)*PACKED_COLUMNS*4,(K//GROUP_SIZE)*N*2,K*N*2)


def load():
    return ((PACKAGE/'source.mlir').read_bytes(),json.loads((PACKAGE/'contract.json').read_text()),
            json.loads((PACKAGE/'witness.json').read_text()))


def small_expected(caller):
    """Compact complete output for a short traversal of the pattern witness."""
    count=caller['arguments'][4]['integer']
    if not 0<=count<=2:raise ValueError('small comparison accepts at most two words')
    expected=copy.deepcopy(caller)
    payload=bytearray()
    for word in range(count):
        zero_index=(word//(GROUP_SIZE*PACKED_COLUMNS))*PACKED_COLUMNS+word%PACKED_COLUMNS
        w=unpack_lanes(int.from_bytes(buffer_bytes(caller['allocations'][0]['buffer'],SIZES[0]+16,word*4,4),'little'))
        z=unpack_lanes(int.from_bytes(buffer_bytes(caller['allocations'][1]['buffer'],SIZES[1]+16,zero_index*4,4),'little'))
        for lane in range(8):
            scale=struct.unpack('<e',buffer_bytes(caller['allocations'][2]['buffer'],SIZES[2]+16,(zero_index*8+lane)*2,2))[0]
            payload.extend(struct.pack('<e',(w[lane]-z[lane])*scale))
    output=expected['allocations'][3]
    if count:
        output['buffer']={'kind':'segments','segments':[{'size':len(payload),'buffer':{'kind':'pattern','bytes':list(payload)}},
            {'size':SIZES[3]-len(payload),'buffer':{'kind':'pattern','bytes':[0xa5]}},
            {'size':16,'buffer':{'kind':'pattern','bytes':[0xd3]}}]}
    result=[]
    for window in caller['windows']:
        e=expected['allocations'][window['identity']]
        result.append({'identity':window['identity'],'start':window['start'],
            'bytes':list(buffer_bytes(e['buffer'],e['size'],window['start'],window['count']))})
    return {'windows':result}


def file_caller(directory,words=WORDS):
    """Make independent seeded data and store compact immutable file inputs."""
    if type(words) is not int or not 0<=words<=WORDS:raise ValueError('word count outside contract')
    import numpy as np
    directory=Path(directory);directory.mkdir(parents=True,exist_ok=True)
    rng=np.random.default_rng(20261011)
    weights=rng.integers(0,2**32,size=WORDS,dtype=np.uint32)
    zeros=rng.integers(0,2**32,size=(K//GROUP_SIZE)*PACKED_COLUMNS,dtype=np.uint32)
    # Every scale is finite in its stored format. Signed zeros, subnormals,
    # maximum finite scales, and overflow products are in the test domain.
    bits=rng.integers(0,0x7c00,size=(K//GROUP_SIZE)*N,dtype=np.uint16)
    bits|=rng.integers(0,2,size=len(bits),dtype=np.uint16)<<15
    bits[:8]=[0,0x8000,1,0x8001,0x7bff,0xfbff,0x3c00,0xbc00]
    _,_,caller=load();caller['arguments'][4]['integer']=words
    for i,array in enumerate((weights,zeros,bits)):
        path=directory/f'input-{i}.bin';path.write_bytes(array.astype('<u4' if i<2 else '<u2').tobytes()+bytes([0xd0+i])*16)
        caller['allocations'][i]['buffer']={'kind':'file','path':str(path.resolve()),'offset':0}
    return caller


def finite_output(caller):
    """Compare all bytes with a finite oracle in bounded transfer chunks.

    Decode each nibble from numeric base-16 digits. Each small integer times
    a stored half scale is exact in binary64, before final half rounding.
    """
    import numpy as np
    paths=[Path(caller['allocations'][i]['buffer']['path']) for i in range(3)]
    weight=np.fromfile(paths[0],dtype='<u4',count=WORDS)
    zero=np.fromfile(paths[1],dtype='<u4',count=(K//GROUP_SIZE)*PACKED_COLUMNS)
    scales=np.fromfile(paths[2],dtype='<f2',count=(K//GROUP_SIZE)*N)
    expected=bytearray([0xa5])*SIZES[3]+bytearray([0xd3])*16
    count=caller['arguments'][4]['integer']
    shifts=(0,16,4,20,8,24,12,28)
    # Bounded CPU working sets keep a large source fixture practical.
    for first in range(0,count,65536):
        last=min(count,first+65536);indices=np.arange(first,last,dtype=np.int64)
        zi=(indices//(GROUP_SIZE*PACKED_COLUMNS))*PACKED_COLUMNS+indices%PACKED_COLUMNS
        lanes=[]
        for lane,shift in enumerate(shifts):
            w=((weight[first:last].astype(np.uint64)//(2**shift))%16).astype(np.int32)
            z=((zero[zi].astype(np.uint64)//(2**shift))%16).astype(np.int32)
            values=(w-z).astype(np.float64)*scales[zi*8+lane].astype(np.float64)
            with np.errstate(over='ignore',invalid='raise'):lanes.append(values.astype('<f2'))
        expected[first*16:last*16]=np.stack(lanes,axis=1).tobytes()
    return bytes(expected)


def comparator(caller):
    """Compare every input, output, inactive cell, and allocation guard byte."""
    expected=finite_output(caller)
    count=caller['arguments'][4]['integer']
    def compare(read,frozen):
        from runtime.launch.caller_buffers import allocation_chunks
        for entry in frozen['allocations']:
            chunks=((start,expected[start:start+CHUNK_BYTES]) for start in range(0,entry['size'],CHUNK_BYTES)) if entry['identity']==3 else allocation_chunks(entry)
            for start,data in chunks:
                actual=read(entry['identity'],start,len(data))
                if actual!=data:
                    offset=next(i for i,(a,b) in enumerate(zip(actual,data)) if a!=b)
                    raise AssertionError(f'byte mismatch: allocation {entry["identity"]}, byte {start+offset}')
        return {'passed':True,'scope':'all allocation bytes; finite independent base-16 decode and binary64 product; inactive output and guards exact','active_words':count}
    return compare
