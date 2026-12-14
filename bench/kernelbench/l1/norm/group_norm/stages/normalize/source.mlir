module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @group_normalize(%x: memref<256xf32>, %w: memref<4xf32>, %b: memref<4xf32>, %mean: memref<4xf32>, %denom: memref<4xf32>, %y: memref<256xf32>, %count: index) kernel {
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %slice_pitch = arith.constant 64 : index
      %plane_pitch = arith.constant 32 : index
      %channels = arith.constant 4 : index
      scf.for %index = %zero to %count step %one {
        %slice = arith.divui %index, %slice_pitch : index
        %plane = arith.divui %index, %plane_pitch : index
        %channel = arith.remui %plane, %channels : index
        %center = memref.load %mean[%slice] : memref<4xf32>
        %scale = memref.load %denom[%slice] : memref<4xf32>
        %gain = memref.load %w[%channel] : memref<4xf32>
        %offset = memref.load %b[%channel] : memref<4xf32>
        %v = memref.load %x[%index] : memref<256xf32>
        %difference = arith.subf %v, %center : f32
        %normalized = arith.divf %difference, %scale : f32
        %scaled = arith.mulf %normalized, %gain : f32
        %shifted = arith.addf %scaled, %offset : f32
        memref.store %shifted, %y[%index] : memref<256xf32>
      }
      gpu.return
    }
  }
}
