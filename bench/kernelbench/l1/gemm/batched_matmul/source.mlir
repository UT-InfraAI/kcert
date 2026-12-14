module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @kernelbench_batched_matmul(%a: memref<30xf32>,
        %b: memref<45xf32>, %c: memref<18xf32>,
        %active_m: index, %active_n: index, %active_k: index) kernel
        attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %k = arith.constant 5 : index
      %n = arith.constant 3 : index
      %rb = arith.constant 2 : index
      %sb = arith.constant 15 : index
      %initial = arith.constant 0.0 : f32
      scf.for %row = %zero to %active_m step %one {
        %bq = arith.divui %row, %rb : index
        %bbat = arith.muli %bq, %sb : index
        %a_base = arith.muli %row, %k : index
        %c_base = arith.muli %row, %n : index
        scf.for %column = %zero to %n step %one {
          %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
            %a_index = arith.addi %a_base, %inner : index
            %b_base = arith.muli %inner, %n : index
            %b_in = arith.addi %b_base, %column : index
            %b_index = arith.addi %bbat, %b_in : index
            %av = memref.load %a[%a_index] : memref<30xf32>
            %bv = memref.load %b[%b_index] : memref<45xf32>
            %next = math.fma %av, %bv, %carry : f32
            scf.yield %next : f32
          }
          %c_index = arith.addi %c_base, %column : index
          memref.store %dot, %c[%c_index] : memref<18xf32>
        }
      }
      gpu.return
    }
  }
}
