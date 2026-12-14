module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @rowmax_final(%rowmax_p: memref<128xf32>, %rowmax: memref<16xf32>, %outer: index) kernel {
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %c128 = arith.constant 128 : index
      %c8 = arith.constant 8 : index
      %c16 = arith.constant 16 : index
      %fff800000 = arith.constant 0xFF800000 : f32
      scf.for %o = %zero to %outer step %one {
        %base = arith.muli %o, %c128 : index
        %out_base = arith.muli %o, %c16 : index
        scf.for %j = %zero to %c16 step %one {
          %jq = arith.muli %j, %c8 : index
          %first = arith.addi %base, %jq : index
          %total = scf.for %k = %zero to %c8 step %one iter_args(%acc = %fff800000) -> (f32) {
            %kq = arith.muli %k, %one : index
            %element = arith.addi %first, %kq : index
            %x1 = memref.load %rowmax_p[%element] : memref<128xf32>
            %keep = arith.cmpf ole, %x1, %acc : f32
            %next = arith.select %keep, %acc, %x1 : f32
            scf.yield %next : f32
          }
          %out_index = arith.addi %out_base, %j : index
          memref.store %total, %rowmax[%out_index] : memref<16xf32>
        }
      }
      gpu.return
    }
  }
}
