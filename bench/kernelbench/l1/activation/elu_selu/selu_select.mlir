module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @selu(%input: memref<64xf32>, %output: memref<64xf32>, %n: index) kernel {
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %fzero = arith.constant 0.0 : f32
      %fone = arith.constant 1.0 : f32
      %scale = arith.constant 0x3F867D5F : f32
      %negcoef = arith.constant 0x3FE10966 : f32
      scf.for %i = %zero to %n step %one {
        %x = memref.load %input[%i] : memref<64xf32>
        %positive = arith.cmpf ogt, %x, %fzero : f32
        %e = math.exp %x {kcert.arithmetic = "fp32-exp-software/v2"} : f32
        %expm1 = arith.subf %e, %fone : f32
        %negative = arith.mulf %expm1, %negcoef : f32
        %scaled = arith.mulf %x, %scale : f32
        %y = arith.select %positive, %scaled, %negative : f32
        memref.store %y, %output[%i] : memref<64xf32>
      }
      gpu.return
    }
  }
}
