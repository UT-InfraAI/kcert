module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @diagonal_matmul(%a: memref<4xf32>, %b: memref<16xf32>, %c: memref<16xf32>, %rows: index) kernel {
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %width = arith.constant 4 : index
      scf.for %i = %zero to %rows step %one {
        %row_value = memref.load %a[%i] : memref<4xf32>
        %row = arith.muli %i, %width : index
        scf.for %j = %zero to %width step %one {
          %k = arith.addi %row, %j : index
          %x = memref.load %b[%k] : memref<16xf32>
          %y = arith.mulf %row_value, %x : f32
          memref.store %y, %c[%k] : memref<16xf32>
        }
      }
      gpu.return
    }
  }
}
