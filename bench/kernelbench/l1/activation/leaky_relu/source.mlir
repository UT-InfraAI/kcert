module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @leaky_relu(%input: memref<64xf32>, %output: memref<64xf32>, %n: index) kernel {
      %lower = arith.constant 0 : index
      %step = arith.constant 1 : index
      %zero = arith.constant 0.0 : f32
      %slope = arith.constant 0x3C23D70A : f32
      scf.for %i = %lower to %n step %step {
        %x = memref.load %input[%i] : memref<64xf32>
        %nonpositive = arith.cmpf ole, %x, %zero : f32
        %scaled = arith.mulf %x, %slope : f32
        %y = arith.select %nonpositive, %scaled, %x : f32
        memref.store %y, %output[%i] : memref<64xf32>
      }
      gpu.return
    }
  }
}
