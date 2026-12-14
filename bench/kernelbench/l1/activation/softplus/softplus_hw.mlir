module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @softplus(%input: memref<64xf32>, %output: memref<64xf32>, %n: index) kernel {
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %threshold = arith.constant 2.000000e+01 : f32
      %limit = arith.constant 3.125000e-02 : f32
      %unit = arith.constant 1.000000e+00 : f32
      %minus_half = arith.constant -5.000000e-01 : f32
      %third = arith.constant 0.333333343 : f32
      scf.for %i = %zero to %n step %one {
        %x = memref.load %input[%i] : memref<64xf32>
        %large = arith.cmpf ogt, %x, %threshold : f32
        %e = math.exp %x {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
        %d = arith.addf %unit, %e : f32
        %l = math.log %d {kcert.arithmetic = "fp32-log-hw/v1"} : f32
        %q1 = arith.mulf %e, %third : f32
        %q2 = arith.addf %q1, %minus_half : f32
        %q3 = arith.mulf %e, %q2 : f32
        %q4 = arith.addf %unit, %q3 : f32
        %s = arith.mulf %e, %q4 : f32
        %moderate = arith.cmpf ogt, %e, %limit : f32
        %z = arith.select %moderate, %l, %s : f32
        %y = arith.select %large, %x, %z : f32
        memref.store %y, %output[%i] : memref<64xf32>
      }
      gpu.return
    }
  }
}
