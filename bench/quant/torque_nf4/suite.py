"""Torque NF4 storage and ordered FP32 trace as ordinary source MLIR.

The scalar codebook is expressed with selects so intake does not assume a new
lookup instruction. A later checked lookup pass can replace this exact form.
"""
from dataclasses import dataclass
import struct

TORQUE_REVISION = "ddb650c91af2b004a1c0741410c60bd2136e51fd"
CODEBOOK = (
    -1.0, -0.6961928009986877, -0.5250730514526367, -0.39491748809814453,
    -0.28444138169288635, -0.18477343022823334, -0.09105003625154495, 0.0,
    0.07958029955625534, 0.16093020141124725, 0.24611230194568634, 0.33791524171829224,
    0.44070982933044434, 0.5626170039176941, 0.7229568362236023, 1.0,
)
REPORT_SHAPES = ((4096,4096), (11008,4096), (4096,11008), (12288,4096),
                 (5120,5120), (13824,5120), (5120,13824))  # K, N


@dataclass(frozen=True)
class Shape:
    k: int = 64
    columns: int = 2

    def __post_init__(self):
        if type(self.k) is not int or self.k <= 0 or self.k % 64:
            raise ValueError("K must be positive and divisible by 64")
        if type(self.columns) is not int or self.columns <= 0:
            raise ValueError("N must be positive")
        if max(self.sizes) >= 2**63:
            raise ValueError("storage sizes exceed the index contract")

    @property
    def sizes(self):
        return (self.columns*self.k//2, self.columns*(self.k//64)*4,
                self.k*4, self.columns*4)

    def contract(self):
        return {"schema":"kcert.source-contract/v1",
                "scalars":[{"argument":4,"lower":0,"upper":1}],
                "buffers":[{"argument":i,"alignment":16 if i in (0,2) else 4,
                            "readable":i<3,"writable":i==3,
                            "initialized":[{"start":["view_offset",i],
                                            "length":["constant",size]}] if i<3 else []}
                           for i,size in enumerate(self.sizes)],
                "separations":[[i,3] for i in range(3)]}

    def serial_contract(self, *, scale_power=16, activation_power=16):
        contract=self.contract()
        contract["schema"]="kcert.source-contract/v2"
        contract["values"]=[
            {"argument":1,"kind":"finite-magnitude","format":"f32","magnitude_below_power":scale_power},
            {"argument":2,"kind":"finite-magnitude","format":"f32","magnitude_below_power":activation_power},
        ]
        return contract

    def caller(self, *, vectors=1, undefined_output=True):
        if type(vectors) is not int or vectors not in (0,1):
            raise ValueError("vectors must be zero or one")
        patterns = ([0x77], list(struct.pack('<f',1.0)), list(struct.pack('<f',0.5)), [0xa5])
        allocations=[]
        for i,size in enumerate(self.sizes):
            data={"kind":"holes"} if i==3 and undefined_output else {"kind":"pattern","bytes":patterns[i]}
            allocations.append({"identity":i,"base":(i+1)*(1<<36),"virtual_base":(i+1)*(1<<36),
                "size":size+16,"live":True,"readable":True,"writable":i==3,
                "buffer":{"kind":"segments","segments":[{"size":size,"buffer":data},
                    {"size":16,"buffer":{"kind":"pattern","bytes":[0xd0+i]}}]}})
        return {"arguments":[{"allocation":i} for i in range(4)]+[{"integer":vectors}],
                "allocations":allocations}

    def source(self):
        K,N=self.k,self.columns
        full,tail=divmod(K,1024)
        lines=['module attributes {gpu.container_module} {','  gpu.module @device {']
        def put(text,level=3): lines.append('  '*level+text)
        put(f'gpu.func @torque_nf4(%weights: memref<{N*K//8}xi32>, '
            f'%scales: memref<{N*K//64}xf32>, %activation: memref<{K}xf32>, '
            f'%output: memref<{N}xf32>, %vectors: index) kernel '
            'attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {',2)
        for name,value in [('zero',0),('one',1),('four',4),('eight',8),('sixteen',16),('sixtyfour',64),
                           ('tile_k',1024),('columns',N),('weight_width',K//8),
                           ('scale_width',K//64),('full_tiles',full)]:
            put(f'%{name} = arith.constant {value} : index')
        put('%initial = arith.constant 0.0 : f32')
        put('%mask = arith.constant 15 : i32')
        for j in range(16):
            put(f'%code{j} = arith.constant {j} : i32')
            bits=struct.unpack('<I',struct.pack('<f',CODEBOOK[j]))[0]
            put(f'%lut{j} = arith.constant 0x{bits:08X} : f32')
        for j,shift in enumerate((4,0,12,8,20,16,28,24)):
            put(f'%shift{j} = arith.constant {shift} : i32')
        for lane in range(32):
            put(f'%lane_k{lane} = arith.constant {lane*32} : index')
            put(f'%lane_group{lane} = arith.constant {lane//2} : index')
        put('scf.for %vector = %zero to %vectors step %one {')
        put('%output_base = arith.muli %vector, %columns : index',4)
        put('scf.for %column = %zero to %columns step %one {',4)
        put('%weight_base = arith.muli %column, %weight_width : index',5)
        put('%scale_base = arith.muli %column, %scale_width : index',5)

        def lane_fold(lane,chunk,initial,result,tag,level):
            def out(s): put(s,level)
            out(f'%{tag}_tile = arith.muli {chunk}, %tile_k : index')
            out(f'%{tag}_base = arith.addi %{tag}_tile, %lane_k{lane} : index')
            out(f'%{tag}_group = arith.divui %{tag}_base, %sixtyfour : index')
            out(f'%{tag}_scale_index = arith.addi %scale_base, %{tag}_group : index')
            out(f'%{tag}_scale = memref.load %scales[%{tag}_scale_index] : memref<{N*K//64}xf32>')
            out(f'%{result} = scf.for %{tag}_sub = %zero to %four step %one iter_args(%{tag}_acc = {initial}) -> (f32) {{')
            def body(s): put(s,level+1)
            body(f'%{tag}_sub_k = arith.muli %{tag}_sub, %eight : index')
            body(f'%{tag}_k = arith.addi %{tag}_base, %{tag}_sub_k : index')
            body(f'%{tag}_word_k = arith.divui %{tag}_k, %eight : index')
            body(f'%{tag}_wi = arith.addi %weight_base, %{tag}_word_k : index')
            body(f'%{tag}_packed = memref.load %weights[%{tag}_wi] : memref<{N*K//8}xi32>')
            for j in range(8):
                body(f'%{tag}_shifted{j} = arith.shrui %{tag}_packed, %shift{j} : i32')
                body(f'%{tag}_code{j} = arith.andi %{tag}_shifted{j}, %mask : i32')
                selected='%lut15'
                for c in reversed(range(15)):
                    body(f'%{tag}_is{j}_{c} = arith.cmpi eq, %{tag}_code{j}, %code{c} : i32')
                    name=f'%{tag}_lut{j}_{c}'
                    body(f'{name} = arith.select %{tag}_is{j}_{c}, %lut{c}, {selected} : f32')
                    selected=name
                body(f'%{tag}_dq{j} = arith.mulf {selected}, %{tag}_scale : f32')
                body(f'%{tag}_off{j} = arith.constant {j} : index')
                body(f'%{tag}_idx{j} = arith.addi %{tag}_k, %{tag}_off{j} : index')
                body(f'%{tag}_x{j} = memref.load %activation[%{tag}_idx{j}] : memref<{K}xf32>')
            acc=f'%{tag}_acc'
            for j in (0,4,1,5,2,6,3,7):
                body(f'%{tag}_sum{j} = math.fma %{tag}_x{j}, %{tag}_dq{j}, {acc} : f32')
                acc=f'%{tag}_sum{j}'
            body(f'scf.yield {acc} : f32')
            out('}')

        if full:
            types=', '.join(['f32']*32)
            results=', '.join(f'%partial{i}' for i in range(32))
            args=', '.join(f'%carry{i} = %initial' for i in range(32))
            put(f'{results} = scf.for %chunk = %zero to %full_tiles step %one iter_args({args}) -> ({types}) {{',5)
            for lane in range(32): lane_fold(lane,'%chunk',f'%carry{lane}',f'next{lane}',f'l{lane}',6)
            put('scf.yield '+', '.join(f'%next{i}' for i in range(32))+' : '+types,6)
            put('}',5)
            values=[f'%partial{i}' for i in range(32)]
        else:
            values=['%initial']*32
        for lane in range(tail//32):
            lane_fold(lane,'%full_tiles',values[lane],f'tail{lane}',f't{lane}',5)
            values[lane]=f'%tail{lane}'
        for distance in (16,8,4,2,1):
            following=[]
            for lane in range(distance):
                result=f'%reduce{distance}_{lane}'
                put(f'{result} = arith.addf {values[lane]}, {values[lane+distance]} : f32',5)
                following.append(result)
            values=following
        put('%output_index = arith.addi %output_base, %column : index',5)
        put(f'memref.store {values[0]}, %output[%output_index] : memref<{N}xf32>',5)
        put('}',4); put('}'); put('gpu.return'); put('}',2)
        lines.extend(['  }','}'])
        return ('\n'.join(lines)+'\n').encode()

    def serial_source(self):
        K,N=self.k,self.columns
        blocks=K//32
        lines=['module attributes {gpu.container_module} {','  gpu.module @device {']
        def put(text,level=3): lines.append('  '*level+text)
        put(f'gpu.func @torque_nf4(%weights: memref<{N*K//8}xi32>, '
            f'%scales: memref<{N*K//64}xf32>, %activation: memref<{K}xf32>, '
            f'%output: memref<{N}xf32>, %vectors: index) kernel '
            'attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {',2)
        for name,value in [('zero',0),('one',1),('four',4),('eight',8),('thirtytwo',32),('sixtyfour',64),
                           ('blocks',blocks),('columns',N),('weight_width',K//8),('scale_width',K//64)]:
            put(f'%{name} = arith.constant {value} : index')
        put('%initial = arith.constant 0.0 : f32')
        put('%mask = arith.constant 15 : i32')
        for j in range(16):
            put(f'%code{j} = arith.constant {j} : i32')
            bits=struct.unpack('<I',struct.pack('<f',CODEBOOK[j]))[0]
            put(f'%lut{j} = arith.constant 0x{bits:08X} : f32')
        for j,shift in enumerate((4,0,12,8,20,16,28,24)):
            put(f'%shift{j} = arith.constant {shift} : i32')
        put('scf.for %vector = %zero to %vectors step %one {')
        put('%output_base = arith.muli %vector, %columns : index',4)
        put('scf.for %column = %zero to %columns step %one {',4)
        put('%weight_base = arith.muli %column, %weight_width : index',5)
        put('%scale_base = arith.muli %column, %scale_width : index',5)
        put('%sum = scf.for %b = %zero to %blocks step %one iter_args(%carry = %initial) -> (f32) {',5)
        put('%base = arith.muli %b, %thirtytwo : index',6)
        put('%group = arith.divui %base, %sixtyfour : index',6)
        put('%scale_index = arith.addi %scale_base, %group : index',6)
        put(f'%scale = memref.load %scales[%scale_index] : memref<{N*K//64}xf32>',6)
        put('%sub_sum = scf.for %sub = %zero to %four step %one iter_args(%acc = %carry) -> (f32) {',6)
        put('%sub_k = arith.muli %sub, %eight : index',7)
        put('%k = arith.addi %base, %sub_k : index',7)
        put('%word_k = arith.divui %k, %eight : index',7)
        put('%wi = arith.addi %weight_base, %word_k : index',7)
        put(f'%packed = memref.load %weights[%wi] : memref<{N*K//8}xi32>',7)
        for j in range(8):
            put(f'%shifted{j} = arith.shrui %packed, %shift{j} : i32',7)
            put(f'%nib{j} = arith.andi %shifted{j}, %mask : i32',7)
            selected='%lut15'
            for c in reversed(range(15)):
                put(f'%is{j}_{c} = arith.cmpi eq, %nib{j}, %code{c} : i32',7)
                name=f'%lut{j}_{c}'
                put(f'{name} = arith.select %is{j}_{c}, %lut{c}, {selected} : f32',7)
                selected=name
            put(f'%dq{j} = arith.mulf {selected}, %scale : f32',7)
            put(f'%off{j} = arith.constant {j} : index',7)
            put(f'%idx{j} = arith.addi %k, %off{j} : index',7)
            put(f'%x{j} = memref.load %activation[%idx{j}] : memref<{K}xf32>',7)
        acc='%acc'
        for j in (0,4,1,5,2,6,3,7):
            put(f'%sum{j} = math.fma %x{j}, %dq{j}, {acc} : f32',7)
            acc=f'%sum{j}'
        put(f'scf.yield {acc} : f32',7)
        put('}',6)
        put('scf.yield %sub_sum : f32',6)
        put('}',5)
        put('%output_index = arith.addi %output_base, %column : index',5)
        put(f'memref.store %sum, %output[%output_index] : memref<{N}xf32>',5)
        put('}',4); put('}'); put('gpu.return'); put('}',2)
        lines.extend(['  }','}'])
        return ('\n'.join(lines)+'\n').encode()
