module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @softplus(%input: memref<64xf32>, %output: memref<64xf32>, %n: index) kernel {
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %threshold = arith.constant 2.000000e+01 : f32
      scf.for %i = %zero to %n step %one {
        %x = memref.load %input[%i] : memref<64xf32>
        %large = arith.cmpf ogt, %x, %threshold : f32
        %e = math.exp %x {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %l = math.log1p %e {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
        %y = arith.select %large, %x, %l : f32
        memref.store %y, %output[%i] : memref<64xf32>
      }
      gpu.return
    }
  }
}
