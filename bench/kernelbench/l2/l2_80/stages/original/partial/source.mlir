module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @partial(%gemm: memref<8388608xf32>, %bias: memref<8192xf32>, %partial: memref<262144xf32>, %outer: index) kernel {
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %c8192 = arith.constant 8192 : index
      %c256 = arith.constant 256 : index
      %c32 = arith.constant 32 : index
      %fff800000 = arith.constant 0xFF800000 : f32
      scf.for %o = %zero to %outer step %one {
        %base = arith.muli %o, %c8192 : index
        %out_base = arith.muli %o, %c256 : index
        scf.for %j = %zero to %c256 step %one {
          %jq = arith.muli %j, %one : index
          %first = arith.addi %base, %jq : index
          %total = scf.for %k = %zero to %c32 step %one iter_args(%acc = %fff800000) -> (f32) {
            %kq = arith.muli %k, %c256 : index
            %element = arith.addi %first, %kq : index
            %w1 = memref.load %gemm[%element] : memref<8388608xf32>
            %col2 = arith.remui %element, %c8192 : index
            %w3 = memref.load %bias[%col2] : memref<8192xf32>
            %v4 = arith.addf %w1, %w3 : f32
            %keep = arith.cmpf ole, %v4, %acc : f32
            %next = arith.select %keep, %acc, %v4 : f32
            scf.yield %next : f32
          }
          %out_index = arith.addi %out_base, %j : index
          memref.store %total, %partial[%out_index] : memref<262144xf32>
        }
      }
      gpu.return
    }
  }
}
