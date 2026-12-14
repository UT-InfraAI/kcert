module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @softsign(%input: memref<64xf32>, %output: memref<64xf32>, %n: index) kernel {
      %lower = arith.constant 0 : index
      %step = arith.constant 1 : index
      %zero = arith.constant 0.0 : f32
      %one = arith.constant 1.0 : f32
      %minus_one = arith.constant -1.0 : f32
      scf.for %i = %lower to %n step %step {
        %x = memref.load %input[%i] : memref<64xf32>
        %nonpositive = arith.cmpf ole, %x, %zero : f32
        %negated = arith.mulf %x, %minus_one : f32
        %magnitude = arith.select %nonpositive, %negated, %x : f32
        %denominator = arith.addf %one, %magnitude : f32
        %y = arith.divf %x, %denominator : f32
        memref.store %y, %output[%i] : memref<64xf32>
      }
      gpu.return
    }
  }
}
