module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @pointwise_add(%left: memref<256xf32>, %right: memref<256xf32>, %output: memref<256xf32>, %n: index) kernel {
      %lower = arith.constant 0 : index
      %step = arith.constant 1 : index
      scf.for %i = %lower to %n step %step {
        %x = memref.load %left[%i] : memref<256xf32>
        %y = memref.load %right[%i] : memref<256xf32>
        %sum = arith.addf %x, %y : f32
        memref.store %sum, %output[%i] : memref<256xf32>
      }
      gpu.return
    }
  }
}
