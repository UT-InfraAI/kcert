module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @kernelbench_matvec(%a: memref<2147483648xf32>,
        %b: memref<1048576xf32>, %c: memref<2048xf32>,
        %active_rows: index, %active_k: index) kernel
        attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %k = arith.constant 1048576 : index
      %initial = arith.constant 0.0 : f32
      scf.for %row = %zero to %active_rows step %one {
        %base = arith.muli %row, %k : index
        scf.for %single = %zero to %one step %one {
        %sum = scf.for %column = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %index = arith.addi %base, %column : index
          %av = memref.load %a[%index] : memref<2147483648xf32>
          %bv = memref.load %b[%column] : memref<1048576xf32>
          %product = arith.mulf %av, %bv : f32
          %next = arith.addf %carry, %product : f32
          scf.yield %next : f32
        }
        %output_index = arith.addi %row, %single : index
        memref.store %sum, %c[%output_index] : memref<2048xf32>
        }
      }
      gpu.return
    }
  }
}
