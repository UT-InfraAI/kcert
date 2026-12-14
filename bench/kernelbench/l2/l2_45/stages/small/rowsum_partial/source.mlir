module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @rowsum_partial(%gemm2: memref<512xf32>, %bias2: memref<32xf32>, %rowmax: memref<16xf32>, %rowsum_p: memref<128xf32>, %outer: index) kernel {
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %c32 = arith.constant 32 : index
      %c8 = arith.constant 8 : index
      %c4 = arith.constant 4 : index
      %f00000000 = arith.constant 0x00000000 : f32
      scf.for %o = %zero to %outer step %one {
        %base = arith.muli %o, %c32 : index
        %out_base = arith.muli %o, %c8 : index
        scf.for %j = %zero to %c8 step %one {
          %jq = arith.muli %j, %one : index
          %first = arith.addi %base, %jq : index
          %total = scf.for %k = %zero to %c4 step %one iter_args(%acc = %f00000000) -> (f32) {
            %kq = arith.muli %k, %c8 : index
            %element = arith.addi %first, %kq : index
            %w1 = memref.load %gemm2[%element] : memref<512xf32>
            %col2 = arith.remui %element, %c32 : index
            %w3 = memref.load %bias2[%col2] : memref<32xf32>
            %v4 = arith.addf %w1, %w3 : f32
            %grp5 = arith.divui %element, %c32 : index
            %w6 = memref.load %rowmax[%grp5] : memref<16xf32>
            %v7 = arith.subf %v4, %w6 : f32
            %exp8 = math.exp %v7 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
            %next = arith.addf %acc, %exp8 : f32
            scf.yield %next : f32
          }
          %out_index = arith.addi %out_base, %j : index
          memref.store %total, %rowsum_p[%out_index] : memref<128xf32>
        }
      }
      gpu.return
    }
  }
}
