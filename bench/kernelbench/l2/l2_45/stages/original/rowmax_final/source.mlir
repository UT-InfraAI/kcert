module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @rowmax_final(%rowmax_p: memref<4194304xf32>, %rowmax: memref<16384xf32>, %outer: index) kernel {
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %c8192 = arith.constant 8192 : index
      %c256 = arith.constant 256 : index
      %c32 = arith.constant 32 : index
      %fff800000 = arith.constant 0xFF800000 : f32
      scf.for %o = %zero to %outer step %one {
        %base = arith.muli %o, %c8192 : index
        %out_base = arith.muli %o, %c32 : index
        scf.for %j = %zero to %c32 step %one {
          %jq = arith.muli %j, %c256 : index
          %first = arith.addi %base, %jq : index
          %total = scf.for %k = %zero to %c256 step %one iter_args(%acc = %fff800000) -> (f32) {
            %kq = arith.muli %k, %one : index
            %element = arith.addi %first, %kq : index
            %x1 = memref.load %rowmax_p[%element] : memref<4194304xf32>
            %keep = arith.cmpf ole, %x1, %acc : f32
            %next = arith.select %keep, %acc, %x1 : f32
            scf.yield %next : f32
          }
          %out_index = arith.addi %out_base, %j : index
          memref.store %total, %rowmax[%out_index] : memref<16384xf32>
        }
      }
      gpu.return
    }
  }
}
