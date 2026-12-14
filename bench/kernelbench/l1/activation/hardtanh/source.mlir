module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @hardtanh(%input: memref<64xf32>, %output: memref<64xf32>, %n: index) kernel {
      %lower = arith.constant 0 : index
      %step = arith.constant 1 : index
      %minimum = arith.constant 0xBF800000 : f32
      %maximum = arith.constant 0x3F800000 : f32
      scf.for %i = %lower to %n step %step {
        %x = memref.load %input[%i] : memref<64xf32>
        %below = arith.cmpf ole, %x, %minimum : f32
        %lo = arith.select %below, %minimum, %x : f32
        %above = arith.cmpf ole, %maximum, %lo : f32
        %y = arith.select %above, %maximum, %lo : f32
        memref.store %y, %output[%i] : memref<64xf32>
      }
      gpu.return
    }
  }
}
