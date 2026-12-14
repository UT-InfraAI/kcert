module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @rowsum_partial(%gemm2: memref<16777216xf32>, %bias2: memref<1024xf32>, %rowmax: memref<16384xf32>, %rowsum_p: memref<4194304xf32>, %outer: index) kernel {
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %c1024 = arith.constant 1024 : index
      %c256 = arith.constant 256 : index
      %c4 = arith.constant 4 : index
      %f00000000 = arith.constant 0x00000000 : f32
      scf.for %o = %zero to %outer step %one {
        %base = arith.muli %o, %c1024 : index
        %out_base = arith.muli %o, %c256 : index
        scf.for %j = %zero to %c256 step %one {
          %jq = arith.muli %j, %one : index
          %first = arith.addi %base, %jq : index
          %total = scf.for %k = %zero to %c4 step %one iter_args(%acc = %f00000000) -> (f32) {
            %kq = arith.muli %k, %c256 : index
            %element = arith.addi %first, %kq : index
            %w1 = memref.load %gemm2[%element] : memref<16777216xf32>
            %col2 = arith.remui %element, %c1024 : index
            %w3 = memref.load %bias2[%col2] : memref<1024xf32>
            %v4 = arith.addf %w1, %w3 : f32
            %grp5 = arith.divui %element, %c1024 : index
            %w6 = memref.load %rowmax[%grp5] : memref<16384xf32>
            %v7 = arith.subf %v4, %w6 : f32
            %exp8 = math.exp %v7 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
            %next = arith.addf %acc, %exp8 : f32
            scf.yield %next : f32
          }
          %out_index = arith.addi %out_base, %j : index
          memref.store %total, %rowsum_p[%out_index] : memref<4194304xf32>
        }
      }
      gpu.return
    }
  }
}
