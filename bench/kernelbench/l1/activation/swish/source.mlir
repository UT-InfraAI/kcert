module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @swish(%input: memref<64xf32>, %output: memref<64xf32>, %n: index) kernel {
      %lower = arith.constant 0 : index
      %step = arith.constant 1 : index
      %one = arith.constant 1.0 : f32
      %minus_one = arith.constant -1.0 : f32
      scf.for %i = %lower to %n step %step {
        %x = memref.load %input[%i] : memref<64xf32>
        %negated = arith.mulf %x, %minus_one : f32
        %e = math.exp %negated {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %denominator = arith.addf %one, %e : f32
        %sigmoid = arith.divf %one, %denominator {kcert.arithmetic = "fp32-div-approx/v1"} : f32
        %y = arith.mulf %x, %sigmoid : f32
        memref.store %y, %output[%i] : memref<64xf32>
      }
      gpu.return
    }
  }
}
