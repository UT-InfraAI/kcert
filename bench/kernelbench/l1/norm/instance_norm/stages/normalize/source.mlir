module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @instance_normalize(%x: memref<96xf32>, %mean: memref<3xf32>, %denom: memref<3xf32>, %y: memref<96xf32>, %count: index) kernel {
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %plane_pitch = arith.constant 32 : index
      %negative_unit = arith.constant -1.0 : f32
      scf.for %index = %zero to %count step %one {
        %plane = arith.divui %index, %plane_pitch : index
        %center = memref.load %mean[%plane] : memref<3xf32>
        %scale = memref.load %denom[%plane] : memref<3xf32>
        %v = memref.load %x[%index] : memref<96xf32>
        %negated = arith.mulf %center, %negative_unit : f32
        %difference = arith.addf %v, %negated : f32
        %normalized = arith.divf %difference, %scale : f32
        memref.store %normalized, %y[%index] : memref<96xf32>
      }
      gpu.return
    }
  }
}
