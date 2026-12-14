module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%input: memref<1073741824xf32>, %output: memref<1073741824xf32>, %rows: index, %mask: memref<268435456xi32>) {
    func.call @masked_cumsum(%input, %output, %rows, %mask) {kcert.stage = "masked_cumsum"} : (memref<1073741824xf32>, memref<1073741824xf32>, index, memref<268435456xi32>) -> ()
    return
  }

  func.func @masked_cumsum(%input: memref<1073741824xf32>, %output: memref<1073741824xf32>, %rows: index, %mask: memref<268435456xi32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 32768 : index
    %initial = arith.constant -0.0 : f32
    scf.for %row = %zero to %rows step %one {
      %base = arith.muli %row, %columns : index
      %last = scf.for %column = %zero to %columns step %one iter_args(%acc = %initial) -> (f32) {
        %index = arith.addi %base, %column : index
        %x = memref.load %input[%index] : memref<1073741824xf32>
        %four = arith.constant 4 : index
        %word_index = arith.divui %index, %four : index
        %lane = arith.remui %index, %four : index
        %word = memref.load %mask[%word_index] : memref<268435456xi32>
        %eight = arith.constant 8 : index
        %shift_index = arith.muli %lane, %eight : index
        %shift = arith.index_castui %shift_index : index to i32
        %shifted = arith.shrui %word, %shift : i32
        %byte_mask = arith.constant 255 : i32
        %byte = arith.andi %shifted, %byte_mask : i32
        %w = arith.uitofp %byte : i32 to f32
        %y = arith.mulf %x, %w : f32
        %next = arith.addf %acc, %y : f32
        memref.store %next, %output[%index] : memref<1073741824xf32>
        scf.yield %next : f32
      } {kcert.id = "k"}
    } {kcert.id = "row"}
    return
  }
}
