module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @batch_normalize(%x: memref<192xf32>, %mean: memref<3xf32>, %denom: memref<3xf32>, %y: memref<192xf32>, %count: index) kernel {
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %plane_pitch = arith.constant 32 : index
      %channel_count = arith.constant 3 : index
      scf.for %index = %zero to %count step %one {
        %plane = arith.divui %index, %plane_pitch : index
        %channel = arith.remui %plane, %channel_count : index
        %center = memref.load %mean[%channel] : memref<3xf32>
        %scale = memref.load %denom[%channel] : memref<3xf32>
        %v = memref.load %x[%index] : memref<192xf32>
        %difference = arith.subf %v, %center : f32
        %normalized = arith.divf %difference, %scale : f32
        memref.store %normalized, %y[%index] : memref<192xf32>
      }
      gpu.return
    }
  }
}
