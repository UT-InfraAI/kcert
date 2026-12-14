module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @tanh(%input: memref<64xf32>, %output: memref<64xf32>, %n: index) kernel {
      %lower = arith.constant 0 : index
      %step = arith.constant 1 : index
      %one = arith.constant 1.0 : f32
      %two = arith.constant 2.0 : f32
      scf.for %i = %lower to %n step %step {
        %x = memref.load %input[%i] : memref<64xf32>
        %twice = arith.mulf %x, %two : f32
        %e = math.exp %twice {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
        %denominator = arith.addf %e, %one : f32
        %quotient = arith.divf %two, %denominator {kcert.arithmetic = "fp32-div-hw/v1"} : f32
        %y = arith.subf %one, %quotient : f32
        memref.store %y, %output[%i] : memref<64xf32>
      }
      gpu.return
    }
  }
}
