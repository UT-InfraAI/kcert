module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @argmax(%input: memref<40xf32>, %output: memref<10xi64>, %batches: index) kernel {
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %rows = arith.constant 4 : index
      %columns = arith.constant 5 : index
      %batch_pitch = arith.constant 20 : index
      %zero64 = arith.constant 0 : i64
      %true = arith.constant true
      scf.for %batch = %zero to %batches step %one {
        %base = arith.muli %batch, %batch_pitch : index
        %out_base = arith.muli %batch, %columns : index
        scf.for %column = %zero to %columns step %one {
          %first_index = arith.addi %base, %column : index
          %first = memref.load %input[%first_index] : memref<40xf32>
          %maximum, %winner = scf.for %row = %one to %rows step %one
              iter_args(%acc = %first, %best = %zero64) -> (f32, i64) {
            %offset = arith.muli %row, %columns : index
            %row_base = arith.addi %base, %offset : index
            %index = arith.addi %row_base, %column : index
            %x = memref.load %input[%index] : memref<40xf32>
            %acc_ordered = arith.cmpf ole, %acc, %acc : f32
            %keep_numeric = arith.cmpf ole, %x, %acc : f32
            %keep = arith.select %acc_ordered, %keep_numeric, %true : i1
            %row64 = arith.index_castui %row : index to i64
            %next_max = arith.select %keep, %acc, %x : f32
            %next_index = arith.select %keep, %best, %row64 : i64
            scf.yield %next_max, %next_index : f32, i64
          }
          %out_index = arith.addi %out_base, %column : index
          memref.store %winner, %output[%out_index] : memref<10xi64>
        }
      }
      gpu.return
    }
  }
}
