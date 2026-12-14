"""Torque packing and its exact strided FP32 trace as ordinary source MLIR.

Each output has 32 explicit independent carries. Full 1024-element tiles
precede a statically bounded tail. Every carry visits the same K indices as
the audited warp lane; the final 31 additions retain its descending tree.
"""
from dataclasses import dataclass
from pathlib import Path

@dataclass(frozen=True)
class Shape:
    k:int=128
    columns:int=2

    def __post_init__(self):
        if type(self.k) is not int or self.k<=0 or self.k%128:
            raise ValueError("K must be positive and divisible by 128")
        if type(self.columns) is not int or self.columns<=0:
            raise ValueError("N must be positive")
        if max(self.sizes)>=2**63:
            raise ValueError("storage sizes exceed the index contract")

    @property
    def zero_width(self):return (self.k//128+7)//8
    @property
    def scale_width(self):return self.zero_width*8
    @property
    def sizes(self):
        return (self.columns*self.k//2,self.columns*self.zero_width*4,
                self.columns*self.scale_width*2,self.k*2,self.columns*2)

    def contract(self):
        return {"schema":"kcert.source-contract/v1","scalars":[{"argument":5,"lower":0,"upper":1}],
            "buffers":[{"argument":i,"alignment":16 if i in (0,3) else 4 if i==1 else 2,
                        "readable":i<4,"writable":i==4,
                        "initialized":[{"start":["view_offset",i],"length":["constant",size]}] if i<4 else []}
                       for i,size in enumerate(self.sizes)],"separations":[[i,4] for i in range(4)]}

    def serial_contract(self, *, scale_power=-4, activation_power=1):
        base=self.contract()
        base["schema"]="kcert.source-contract/v2"
        base["values"]=[
            {"argument":2,"kind":"finite-magnitude","format":"f16","magnitude_below_power":scale_power},
            {"argument":3,"kind":"finite-magnitude","format":"f16","magnitude_below_power":activation_power},
        ]
        return base

    def caller(self, *, vectors=1, undefined_output=True):
        if vectors not in (0,1):raise ValueError("vectors must be zero or one")
        patterns=([0x77],[0x33],[0,0x24],[0,0x38],[0xa5])
        allocations=[]
        for i,size in enumerate(self.sizes):
            data={"kind":"holes"} if i==4 and undefined_output else {"kind":"pattern","bytes":patterns[i]}
            allocations.append({"identity":i,"base":(i+1)*(1<<36),"virtual_base":(i+1)*(1<<36),
                "size":size+16,"live":True,"readable":True,"writable":i==4,
                "buffer":{"kind":"segments","segments":[{"size":size,"buffer":data},
                    {"size":16,"buffer":{"kind":"pattern","bytes":[0xd0+i]}}]}})
        return {"arguments":[{"allocation":i} for i in range(5)]+[{"integer":vectors}],"allocations":allocations}

    def file_caller(self,directory,*,vectors=1,seed=731):
        import numpy as np
        directory=Path(directory);directory.mkdir(parents=True,exist_ok=True)
        rng=np.random.default_rng(seed)
        arrays=(rng.integers(0,2**32,(self.columns,self.k//8),dtype=np.uint32),
                rng.integers(0,2**32,(self.columns,self.zero_width),dtype=np.uint32),
                rng.uniform(.01,.02,(self.columns,self.scale_width)).astype('<f2'),
                rng.uniform(-1,1,self.k).astype('<f2'))
        caller=self.caller(vectors=vectors)
        for i,array in enumerate(arrays):
            path=(directory/f"input-{i}.bin").resolve()
            path.write_bytes(array.astype('<u4' if i<2 else '<f2').tobytes()+bytes([0xd0+i])*16)
            caller['allocations'][i]['buffer']={"kind":"file","path":str(path),"offset":0}
        return caller

    def source(self, *, guarded_tiles=False):
        K,N=self.k,self.columns
        full,tail=divmod(K,1024)
        lines=[]
        def put(text,level=3):lines.append('  '*level+text)
        lines.extend(['module attributes {gpu.container_module} {','  gpu.module @device {'])
        put(f'gpu.func @torque_awq(%qweight: memref<{N*K//8}xi32>, %qzeros: memref<{N*self.zero_width}xi32>, '
            f'%scales: memref<{N*self.scale_width}xf16>, %activation: memref<{K}xf16>, %output: memref<{N}xf16>, %vectors: index) kernel '
            'attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {',2)
        for label,value in [('zero',0),('one',1),('four',4),('eight',8),('tile_k',1024),('tile_words',128),
                            ('columns',N),('weight_width',K//8),('zero_width',self.zero_width),('scale_width',self.scale_width),('full_tiles',(full+bool(tail)) if guarded_tiles else full)]:
            put(f'%{label} = arith.constant {value} : index')
        if guarded_tiles:
            put('%lane_width = arith.constant 32 : index')
            put(f'%lane_count = arith.constant {K//32} : index')
        put('%mask = arith.constant 15 : i32')
        for j in range(8):put(f'%shift{j} = arith.constant {4*j} : i32')
        for lane in range(32):
            put(f'%lane_k{lane} = arith.constant {lane*32} : index')
            put(f'%lane_group{lane} = arith.constant {lane//4} : index')
            put(f'%zero_shift{lane} = arith.constant {4*(lane//4)} : i32')
        put('%initial = arith.constant 0.0 : f32')
        put('%negative_one = arith.constant -1.0 : f32')
        put('scf.for %vector = %zero to %vectors step %one {')
        put('%output_base = arith.muli %vector, %columns : index',4)
        put('scf.for %column = %zero to %columns step %one {',4)
        put('%weight_base = arith.muli %column, %weight_width : index',5)
        put('%zero_base = arith.muli %column, %zero_width : index',5)
        put('%scale_base = arith.muli %column, %scale_width : index',5)

        def lane_fold(lane,chunk,initial,result,tag,level,guard_lane=None):
            def out(s):put(s,level)
            if guard_lane is None:
                out(f'%{tag}_tile_k = arith.muli {chunk}, %tile_k : index')
                out(f'%{tag}_lane_k = arith.addi %{tag}_tile_k, %lane_k{lane} : index')
            else:
                out(f'%{tag}_safe_lane = arith.remui {guard_lane}, %lane_count : index')
                out(f'%{tag}_lane_k = arith.muli %{tag}_safe_lane, %lane_width : index')
            out(f'%{tag}_zero_index = arith.addi %zero_base, {chunk} : index')
            out(f'%{tag}_zero_word = memref.load %qzeros[%{tag}_zero_index] : memref<{N*self.zero_width}xi32>')
            out(f'%{tag}_zp_shifted = arith.shrui %{tag}_zero_word, %zero_shift{lane} : i32')
            out(f'%{tag}_zp = arith.andi %{tag}_zp_shifted, %mask : i32')
            out(f'%{tag}_zp32 = arith.sitofp %{tag}_zp : i32 to f32')
            out(f'%{tag}_negative_zp = arith.mulf %{tag}_zp32, %negative_one : f32')
            out(f'%{tag}_group_base = arith.muli {chunk}, %eight : index')
            out(f'%{tag}_group = arith.addi %{tag}_group_base, %lane_group{lane} : index')
            out(f'%{tag}_scale_index = arith.addi %scale_base, %{tag}_group : index')
            out(f'%{tag}_scale16 = memref.load %scales[%{tag}_scale_index] : memref<{N*self.scale_width}xf16>')
            out(f'%{tag}_scale = arith.extf %{tag}_scale16 : f16 to f32')
            out(f'%{result} = scf.for %{tag}_word = %zero to %four step %one iter_args(%{tag}_acc = {initial}) -> (f32) {{')
            def body(s):put(s,level+1)
            body(f'%{tag}_word_k = arith.muli %{tag}_word, %eight : index')
            body(f'%{tag}_k = arith.addi %{tag}_lane_k, %{tag}_word_k : index')
            body(f'%{tag}_packed_k = arith.divui %{tag}_k, %eight : index')
            body(f'%{tag}_weight_index = arith.addi %weight_base, %{tag}_packed_k : index')
            body(f'%{tag}_packed = memref.load %qweight[%{tag}_weight_index] : memref<{N*K//8}xi32>')
            for j in range(8):
                body(f'%{tag}_shifted{j} = arith.shrui %{tag}_packed, %shift{j} : i32')
                body(f'%{tag}_nibble{j} = arith.andi %{tag}_shifted{j}, %mask : i32')
            # Pair order changes only independent conversions. FMA order stays 0..7.
            for j in (0,4,1,5,2,6,3,7):body(f'%{tag}_q{j} = arith.sitofp %{tag}_nibble{j} : i32 to f32')
            acc=f'%{tag}_acc'
            for j in range(8):
                body(f'%{tag}_difference{j} = arith.addf %{tag}_q{j}, %{tag}_negative_zp : f32')
                body(f'%{tag}_dequant{j} = arith.mulf %{tag}_scale, %{tag}_difference{j} : f32')
                if j:
                    body(f'%{tag}_offset{j} = arith.constant {j} : index')
                    body(f'%{tag}_index{j} = arith.addi %{tag}_k, %{tag}_offset{j} : index')
                idx=f'%{tag}_index{j}' if j else f'%{tag}_k'
                body(f'%{tag}_x16_{j} = memref.load %activation[{idx}] : memref<{K}xf16>')
                body(f'%{tag}_x{j} = arith.extf %{tag}_x16_{j} : f16 to f32')
                body(f'%{tag}_sum{j} = math.fma %{tag}_dequant{j}, %{tag}_x{j}, {acc} : f32')
                acc=f'%{tag}_sum{j}'
            body(f'scf.yield {acc} : f32')
            out('}')

        if full or guarded_tiles:
            results=', '.join(f'%partial{i}' for i in range(32))
            args=', '.join(f'%carry{i} = %initial' for i in range(32))
            types=', '.join(['f32']*32)
            put(f'{results} = scf.for %chunk = %zero to %full_tiles step %one iter_args({args}) -> ({types}) {{',5)
            for lane in range(32):
                if guarded_tiles:
                    put(f'%g{lane}_tile = arith.muli %chunk, %tile_k : index',6)
                    put(f'%g{lane}_base = arith.addi %g{lane}_tile, %lane_k{lane} : index',6)
                    put(f'%g{lane}_index = arith.divui %g{lane}_base, %lane_width : index',6)
                    put(f'%g{lane}_active = arith.cmpi ult, %g{lane}_index, %lane_count : index',6)
                    put(f'%next{lane} = scf.if %g{lane}_active -> (f32) {{',6)
                    lane_fold(lane,'%chunk',f'%carry{lane}',f'guarded{lane}',f'l{lane}',7,f'%g{lane}_index')
                    put(f'scf.yield %guarded{lane} : f32',7)
                    put('} else {',6)
                    put(f'scf.yield %carry{lane} : f32',7)
                    put('}',6)
                else:
                    lane_fold(lane,'%chunk',f'%carry{lane}',f'next{lane}',f'l{lane}',6)
            put('scf.yield '+', '.join(f'%next{i}' for i in range(32))+' : '+types,6)
            put('}',5)
            values=[f'%partial{i}' for i in range(32)]
        else:
            values=["%initial"]*32
        for lane in range(0 if guarded_tiles else tail//32):
            lane_fold(lane,'%full_tiles',values[lane],f'tail{lane}',f't{lane}',5)
            values[lane]=f'%tail{lane}'
        for distance in (16,8,4,2,1):
            following=[]
            for lane in range(distance):
                result=f'%reduce{distance}_{lane}'
                put(f'{result} = arith.addf {values[lane]}, {values[lane+distance]} : f32',5)
                following.append(result)
            values=following
        put(f'%result = arith.truncf {values[0]} : f32 to f16',5)
        put('%output_index = arith.addi %output_base, %column : index',5)
        put(f'memref.store %result, %output[%output_index] : memref<{N}xf16>',5)
        put('}',4);put('}');put('gpu.return');put('}',2)
        lines.extend(['  }','}'])
        return ('\n'.join(lines)+'\n').encode()

    def serial_source(self):
        """Fully serial, single-accumulator FP32 FMA reference over k per output column."""
        K,N=self.k,self.columns
        lines=[]
        def put(text,level=3):lines.append('  '*level+text)
        lines.extend(['module attributes {gpu.container_module} {','  gpu.module @device {'])
        put(f'gpu.func @torque_awq(%qweight: memref<{N*K//8}xi32>, %qzeros: memref<{N*self.zero_width}xi32>, '
            f'%scales: memref<{N*self.scale_width}xf16>, %activation: memref<{K}xf16>, %output: memref<{N}xf16>, %vectors: index) kernel '
            'attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {',2)
        for label,value in [('zero',0),('one',1),('four',4),('eight',8),('sixteen',16),
                            ('columns',N),('weight_width',K//8),('zero_width',self.zero_width),('scale_width',self.scale_width)]:
            put(f'%{label} = arith.constant {value} : index')
        put('%mask = arith.constant 15 : i32')
        for j in range(8):put(f'%shift{j} = arith.constant {4*j} : i32')
        put('%initial = arith.constant 0.0 : f32')
        put('%negative_one = arith.constant -1.0 : f32')
        put('scf.for %vector = %zero to %vectors step %one {')
        put('%output_base = arith.muli %vector, %columns : index',4)
        put('scf.for %column = %zero to %columns step %one {',4)
        put('%weight_base = arith.muli %column, %weight_width : index',5)
        put('%zero_base = arith.muli %column, %zero_width : index',5)
        put('%scale_base = arith.muli %column, %scale_width : index',5)
        put('%acc_final = scf.for %word = %zero to %weight_width step %one iter_args(%acc = %initial) -> (f32) {',5)
        def body(s):put(s,6)
        body('%k = arith.muli %word, %eight : index')
        body('%group = arith.divui %word, %sixteen : index')
        body('%zero_chunk = arith.divui %group, %eight : index')
        body('%zero_index = arith.addi %zero_base, %zero_chunk : index')
        body(f'%zero_word = memref.load %qzeros[%zero_index] : memref<{N*self.zero_width}xi32>')
        body('%zero_lane = arith.remui %group, %eight : index')
        body('%zero_shift_idx = arith.muli %zero_lane, %four : index')
        body('%zero_shift = arith.index_castui %zero_shift_idx : index to i32')
        body('%zp_shifted = arith.shrui %zero_word, %zero_shift : i32')
        body('%zp = arith.andi %zp_shifted, %mask : i32')
        body('%zp32 = arith.sitofp %zp : i32 to f32')
        body('%negative_zp = arith.mulf %zp32, %negative_one : f32')
        body('%scale_index = arith.addi %scale_base, %group : index')
        body(f'%scale16 = memref.load %scales[%scale_index] : memref<{N*self.scale_width}xf16>')
        body('%scale = arith.extf %scale16 : f16 to f32')
        body('%weight_index = arith.addi %weight_base, %word : index')
        body(f'%packed = memref.load %qweight[%weight_index] : memref<{N*K//8}xi32>')
        for j in range(8):
            body(f'%shifted{j} = arith.shrui %packed, %shift{j} : i32')
            body(f'%nibble{j} = arith.andi %shifted{j}, %mask : i32')
        for j in (0,4,1,5,2,6,3,7):body(f'%q{j} = arith.sitofp %nibble{j} : i32 to f32')
        acc='%acc'
        for j in range(8):
            body(f'%difference{j} = arith.addf %q{j}, %negative_zp : f32')
            body(f'%dequant{j} = arith.mulf %scale, %difference{j} : f32')
            if j:
                body(f'%offset{j} = arith.constant {j} : index')
                body(f'%index{j} = arith.addi %k, %offset{j} : index')
            idx=f'%index{j}' if j else '%k'
            body(f'%x16_{j} = memref.load %activation[{idx}] : memref<{K}xf16>')
            body(f'%x{j} = arith.extf %x16_{j} : f16 to f32')
            body(f'%sum{j} = math.fma %dequant{j}, %x{j}, {acc} : f32')
            acc=f'%sum{j}'
        body(f'scf.yield {acc} : f32')
        put('}',5)
        put('%result = arith.truncf %acc_final : f32 to f16',5)
        put('%output_index = arith.addi %output_base, %column : index',5)
        put(f'memref.store %result, %output[%output_index] : memref<{N}xf16>',5)
        put('}',4);put('}');put('gpu.return');put('}',2)
        lines.extend(['  }','}'])
        return ('\n'.join(lines)+'\n').encode()
