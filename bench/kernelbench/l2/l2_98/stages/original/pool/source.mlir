module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @pool(%gemm: memref<8388608xf32>, %bias: memref<8192xf32>, %pooled: memref<524288xf32>, %outer: index) kernel {
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %c8192 = arith.constant 8192 : index
      %c16 = arith.constant 16 : index
      %c512 = arith.constant 512 : index
      %f00000000 = arith.constant 0x00000000 : f32
      %f41800000 = arith.constant 0x41800000 : f32
      %f3f3504f3 = arith.constant 0x3F3504F3 : f32
      %f3f000000 = arith.constant 0x3F000000 : f32
      %f3f800000 = arith.constant 0x3F800000 : f32
      %f40000000 = arith.constant 0x40000000 : f32
      scf.for %o = %zero to %outer step %one {
        %base = arith.muli %o, %c8192 : index
        %out_base = arith.muli %o, %c512 : index
        scf.for %j = %zero to %c512 step %one {
          %jq = arith.muli %j, %c16 : index
          %first = arith.addi %base, %jq : index
          %total = scf.for %k = %zero to %c16 step %one iter_args(%acc = %f00000000) -> (f32) {
            %kq = arith.muli %k, %one : index
            %element = arith.addi %first, %kq : index
            %w1 = memref.load %gemm[%element] : memref<8388608xf32>
            %col2 = arith.remui %element, %c8192 : index
            %w3 = memref.load %bias[%col2] : memref<8192xf32>
            %v4 = arith.addf %w1, %w3 : f32
            %next = arith.addf %acc, %v4 : f32
            scf.yield %next : f32
          }
          %out_index = arith.addi %out_base, %j : index
          %v5 = arith.divf %total, %f41800000 : f32
          %z7 = arith.mulf %v5, %f3f3504f3 : f32
          %erf8 = math.erf %z7 {kcert.arithmetic = "fp32-erf-approx/v1"} : f32
          %h9 = arith.mulf %v5, %f3f000000 : f32
          %w10 = arith.addf %f3f800000, %erf8 : f32
          %g11 = arith.mulf %h9, %w10 : f32
          %v6 = arith.mulf %g11, %f40000000 : f32
          memref.store %v6, %pooled[%out_index] : memref<524288xf32>
        }
      }
      gpu.return
    }
  }
}
