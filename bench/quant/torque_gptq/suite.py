"""Pinned Torque GPTQ layout and ordered two-pass source components."""
from dataclasses import dataclass

TORQUE_REVISION = 'ddb650c91af2b004a1c0741410c60bd2136e51fd'
TORQUE_SOURCE_SHA256 = 'adfbbe0d4a40f0cf102b4c0ea6042a56756fab92b81d51d3b1a514af4b54b286'
SHAPES = ((4096,4096),(4096,11008),(11008,4096),(4096,12288),
          (5120,5120),(5120,13824),(13824,5120))  # N, K


@dataclass(frozen=True)
class Shape:
    k: int = 128
    columns: int = 2

    def __post_init__(self):
        if type(self.k) is not int or self.k <= 0 or self.k % 128:
            raise ValueError('initial checked domain requires positive K divisible by 128')
        if type(self.columns) is not int or self.columns <= 0:
            raise ValueError('N must be positive')
        if max(self.sizes) >= 2**63:
            raise ValueError('storage exceeds signed 64-bit index domain')

    @property
    def tiles(self): return self.k // 128

    @property
    def sizes(self):
        return (self.k*self.columns//2, self.columns*2, self.columns*2,
                self.k*2, self.tiles*self.columns*4, self.columns*4)

    def stage_sizes(self, stage):
        if stage == 'pass1': return self.sizes[:5]
        if stage == 'reduce': return self.sizes[4:]
        if stage == 'single': return self.sizes[:4]+self.sizes[-1:]
        raise ValueError('unknown stage')

    def contract(self, stage):
        sizes = self.stage_sizes(stage)
        out = len(sizes)-1
        return {'schema':'kcert.source-contract/v1',
                'scalars':[{'argument':len(sizes),'lower':0,
                            'upper':self.tiles if stage=='pass1' else 1}],
                'buffers':[{'argument':i,'alignment':4 if stage=='reduce' or i in (0,4) else 2,
                            'readable':i<out,'writable':i==out,
                            'initialized':[{'start':['view_offset',i], 'length':['constant',size]}]
                                          if i<out else []}
                           for i,size in enumerate(sizes)],
                'separations':[[i,out] for i in range(out)]}

    def caller(self, stage):
        sizes=self.stage_sizes(stage)
        out=len(sizes)-1
        patterns=([0x10,0x32,0x54,0x76],[0,0x24],[0,0x30],[0,0x38]) if stage!='reduce' else ([0,0,0x80,0x3f],)
        return {'arguments':[{'allocation':i} for i in range(len(sizes))]+
                            [{'integer':self.tiles if stage=='pass1' else 1}],
                'allocations':[{'identity':i,'base':(i+1)*(1<<36),'virtual_base':(i+1)*(1<<36),
                                'size':size+16,'live':True,'readable':True,'writable':i==out,
                                'buffer':{'kind':'segments','segments':[
                                    {'size':size,'buffer':{'kind':'holes'} if i==out else
                                     {'kind':'pattern','bytes':patterns[i]}},
                                    {'size':16,'buffer':{'kind':'pattern','bytes':[0xd0+i]}}]}}
                               for i,size in enumerate(sizes)]}

    def source(self, stage):
        self.stage_sizes(stage)
        n,k,t=self.columns,self.k,self.tiles
        if stage=='single':
            # Retain each tile reset and add its finished sum in tile order.
            source=self.source('pass1').decode().replace('@gptq_pass1','@gptq_single')
            source=source.replace(f'%partial: memref<{n*t}xf32>',f'%output: memref<{n}xf32>')
            source=source.replace('scf.for %tile = %zero to %count step %one {',
                                  'scf.for %batch = %zero to %count step %one {')
            source=source.replace('%output_base = arith.muli %tile, %columns',
                                  '%output_base = arith.muli %batch, %columns')
            source=source.replace('        %row_base = arith.muli %tile, %sixteen : index\n','')
            start=source.index('          %sum = scf.for')
            end=source.index('          %output_index =',start)
            fold=source[start:end]
            source=source[:start]+(
                '          %total = scf.for %tile = %zero to %tiles step %one iter_args(%tile_acc = %initial) -> (f32) {\n'
                '            %row_base = arith.muli %tile, %sixteen : index\n'+
                ''.join('  '+line+'\n' for line in fold.splitlines())+
                '            %tile_next = arith.addf %tile_acc, %sum : f32\n'
                '            scf.yield %tile_next : f32\n'
                '          }\n')+source[end:]
            source=source.replace(f'memref.store %sum, %partial[%output_index] : memref<{n*t}xf32>',
                                  f'memref.store %total, %output[%output_index] : memref<{n}xf32>')
            return source.encode()
        types=([f'memref<{n*k//8}xi32>',f'memref<{n}xf16>',f'memref<{n}xf16>',
                f'memref<{k}xf16>',f'memref<{n*t}xf32>'] if stage=='pass1' else
               [f'memref<{n*t}xf32>',f'memref<{n}xf32>'])
        names=['weights','scales','zeros','activation','partial'] if stage=='pass1' else ['partial','output']
        ty=dict(zip(names,types))
        lines=['module attributes {gpu.container_module} {','  gpu.module @device {',
               '    gpu.func @gptq_'+stage+'('+', '.join('%'+a+': '+b for a,b in zip(names,types))+', %count: index) kernel '+
               'attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {']
        def put(s,level=3): lines.append('  '*level+s)
        constants=[('zero',0),('one',1),('columns',n),('tiles',t)]
        if stage=='pass1': constants += [('eight',8),('sixteen',16)]
        for name,value in constants:
            put(f'%{name} = arith.constant {value} : index')
        put('%initial = arith.constant 0.0 : f32')
        if stage=='pass1':
            put('%negative_one = arith.constant -1.0 : f32')
            put('%mask = arith.constant 15 : i32')
            for j in range(8):
                put(f'%shift{j} = arith.constant {4*j} : i32')
                put(f'%offset{j} = arith.constant {j} : index')
            put('scf.for %tile = %zero to %count step %one {')
            put('%output_base = arith.muli %tile, %columns : index',4)
            put('%row_base = arith.muli %tile, %sixteen : index',4)
            put('scf.for %column = %zero to %columns step %one {',4)
            for name in ('scales','zeros'):
                put(f'%{name}16 = memref.load %{name}[%column] : {ty[name]}',5)
                put(f'%{name}32 = arith.extf %{name}16 : f16 to f32',5)
            put('%negative_zero = arith.mulf %zeros32, %negative_one : f32',5)
            put('%sum = scf.for %row = %zero to %sixteen step %one iter_args(%acc = %initial) -> (f32) {',5)
            put('%packed_row = arith.addi %row_base, %row : index',6)
            put('%weight_base = arith.muli %packed_row, %columns : index',6)
            put('%weight_index = arith.addi %weight_base, %column : index',6)
            put(f'%word = memref.load %weights[%weight_index] : {ty["weights"]}',6)
            put('%k_base = arith.muli %packed_row, %eight : index',6)
            for j in range(8):
                put(f'%shifted{j} = arith.shrui %word, %shift{j} : i32',6)
                put(f'%nibble{j} = arith.andi %shifted{j}, %mask : i32',6)
            for j in (0,4,1,5,2,6,3,7):
                put(f'%q{j} = arith.sitofp %nibble{j} : i32 to f32',6)
            for j in range(8):
                put(f'%scaled{j} = arith.mulf %scales32, %q{j} : f32',6)
                put(f'%dequant{j} = arith.addf %scaled{j}, %negative_zero : f32',6)
                put(f'%k{j} = arith.addi %k_base, %offset{j} : index',6)
                put(f'%x16_{j} = memref.load %activation[%k{j}] : {ty["activation"]}',6)
                put(f'%x{j} = arith.extf %x16_{j} : f16 to f32',6)
                carry='%acc' if j==0 else f'%acc{j-1}'
                put(f'%acc{j} = math.fma %dequant{j}, %x{j}, {carry} : f32',6)
            put('scf.yield %acc7 : f32',6)
            put('}',5)
            put('%output_index = arith.addi %output_base, %column : index',5)
            put(f'memref.store %sum, %partial[%output_index] : {ty["partial"]}',5)
            put('}',4)
        else:
            put('scf.for %batch = %zero to %count step %one {')
            put('%output_base = arith.muli %batch, %columns : index',4)
            put('scf.for %column = %zero to %columns step %one {',4)
            put('%sum = scf.for %tile = %zero to %tiles step %one iter_args(%acc = %initial) -> (f32) {',5)
            put('%base = arith.muli %tile, %columns : index',6)
            put('%index = arith.addi %base, %column : index',6)
            put(f'%value = memref.load %partial[%index] : {ty["partial"]}',6)
            put('%next = arith.addf %acc, %value : f32',6)
            put('scf.yield %next : f32',6)
            put('}',5)
            put('%output_index = arith.addi %output_base, %column : index',5)
            put(f'memref.store %sum, %output[%output_index] : {ty["output"]}',5)
            put('}',4)
        put('}')
        put('gpu.return')
        lines.extend(['    }','  }','}'])
        return ('\n'.join(lines)+'\n').encode()
