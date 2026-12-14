module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @l1_partial(%input: memref<60xf32>, %partial: memref<15xf32>, %rows: index) kernel {
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %folds = arith.constant 4 : index
      %columns = arith.constant 5 : index
      %row_pitch = arith.constant 20 : index
      %initial = arith.constant 0.0 : f32
      %fzero = arith.constant 0.0 : f32
      %minus_one = arith.constant -1.0 : f32
      scf.for %row = %zero to %rows step %one {
        %base = arith.muli %row, %row_pitch : index
        %out_base = arith.muli %row, %columns : index
        scf.for %column = %zero to %columns step %one {
          %total = scf.for %fold = %zero to %folds step %one iter_args(%acc = %initial) -> (f32) {
            %offset = arith.muli %fold, %columns : index
            %fold_base = arith.addi %base, %offset : index
            %index = arith.addi %fold_base, %column : index
            %x = memref.load %input[%index] : memref<60xf32>
            %nonpositive = arith.cmpf ole, %x, %fzero : f32
            %negated = arith.mulf %x, %minus_one : f32
            %magnitude = arith.select %nonpositive, %negated, %x : f32
            %next = arith.addf %acc, %magnitude : f32
            scf.yield %next : f32
          }
          %out_index = arith.addi %out_base, %column : index
          memref.store %total, %partial[%out_index] : memref<15xf32>
        }
      }
      gpu.return
    }
  }
}
