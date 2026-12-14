module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @relu_serial(%input: memref<256xf32>, %output: memref<256xf32>, %n: index) kernel {
      %lower = arith.constant 0 : index
      %step = arith.constant 1 : index
      %zero = arith.constant 0.0 : f32
      scf.for %i = %lower to %n step %step {
        %x = memref.load %input[%i] : memref<256xf32>
        %nonpositive = arith.cmpf ole, %x, %zero : f32
        %y = arith.select %nonpositive, %zero, %x : f32
        memref.store %y, %output[%i] : memref<256xf32>
      }
      gpu.return
    }
  }
}
