module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @masked_cumsum(%input: memref<12xf32>, %output: memref<12xf32>, %rows: index, %mask: memref<3xi32>) kernel {
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %columns = arith.constant 4 : index
      %initial = arith.constant -0.0 : f32
      scf.for %row = %zero to %rows step %one {
        %base = arith.muli %row, %columns : index
        %last = scf.for %column = %zero to %columns step %one iter_args(%acc = %initial) -> (f32) {
          %index = arith.addi %base, %column : index
          %x = memref.load %input[%index] : memref<12xf32>
          %four = arith.constant 4 : index
          %word_index = arith.divui %index, %four : index
          %lane = arith.remui %index, %four : index
          %word = memref.load %mask[%word_index] : memref<3xi32>
          %eight = arith.constant 8 : index
          %shift_index = arith.muli %lane, %eight : index
          %shift = arith.index_castui %shift_index : index to i32
          %shifted = arith.shrui %word, %shift : i32
          %byte_mask = arith.constant 255 : i32
          %byte = arith.andi %shifted, %byte_mask : i32
          %w = arith.uitofp %byte : i32 to f32
          %y = arith.mulf %x, %w : f32
          %next = arith.addf %acc, %y : f32
          memref.store %next, %output[%index] : memref<12xf32>
          scf.yield %next : f32
        }
      }
      gpu.return
    }
  }
}
