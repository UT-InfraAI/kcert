module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @l1_normalize(%input: memref<60xf32>, %mean: memref<3xf32>, %output: memref<60xf32>, %count: index) kernel {
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %width = arith.constant 20 : index
      scf.for %index = %zero to %count step %one {
        %row = arith.divui %index, %width : index
        %scale = memref.load %mean[%row] : memref<3xf32>
        %x = memref.load %input[%index] : memref<60xf32>
        %y = arith.divf %x, %scale : f32
        memref.store %y, %output[%index] : memref<60xf32>
      }
      gpu.return
    }
  }
}
