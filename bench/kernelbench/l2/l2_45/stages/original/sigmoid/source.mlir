module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @sigmoid(%gemm: memref<67108864xf32>, %bias: memref<4096xf32>, %hidden: memref<67108864xf32>, %count: index) kernel {
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %c4096 = arith.constant 4096 : index
      %f3f800000 = arith.constant 0x3F800000 : f32
      %f00000000 = arith.constant 0x00000000 : f32
      %fbf800000 = arith.constant 0xBF800000 : f32
      scf.for %i = %zero to %count step %one {
        %w1 = memref.load %gemm[%i] : memref<67108864xf32>
        %col2 = arith.remui %i, %c4096 : index
        %w3 = memref.load %bias[%col2] : memref<4096xf32>
        %v4 = arith.addf %w1, %w3 : f32
        %neg5 = arith.cmpf ogt, %f00000000, %v4 : f32
        %m6 = arith.mulf %v4, %fbf800000 : f32
        %t7 = arith.select %neg5, %v4, %m6 : f32
        %s8 = math.exp %t7 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %d9 = arith.addf %f3f800000, %s8 : f32
        %num10 = arith.select %neg5, %s8, %f3f800000 : f32
        %sg11 = arith.divf %num10, %d9 : f32
        memref.store %sg11, %hidden[%i] : memref<67108864xf32>
      }
      gpu.return
    }
  }
}
