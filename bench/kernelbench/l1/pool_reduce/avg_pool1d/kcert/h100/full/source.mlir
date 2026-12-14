module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%input: memref<536870912xf32>, %output: memref<536879104xf32>, %channels: index) {
    func.call @avg_pool1d(%input, %output, %channels) {kcert.stage = "avg_pool1d"} : (memref<536870912xf32>, memref<536879104xf32>, index) -> ()
    return
  }

  func.func @avg_pool1d(%input: memref<536870912xf32>, %output: memref<536879104xf32>, %channels: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %length = arith.constant 65536 : index
    %outputs = arith.constant 65537 : index
    %window = arith.constant 8 : index
    %bias = arith.constant 65532 : index
    %twice_length = arith.constant 131072 : index
    %zero_float = arith.constant 0.0 : f32
    %reciprocal = arith.constant 0.125 : f32
    scf.for %channel = %zero to %channels step %one {
      %base = arith.muli %channel, %length : index
      %out_base = arith.muli %channel, %outputs : index
      scf.for %position = %zero to %outputs step %one {
        %sum = scf.for %lane = %zero to %window step %one iter_args(%acc = %zero_float) -> (f32) {
          %unbiased = arith.addi %position, %lane : index
          %biased = arith.addi %unbiased, %bias : index
          %local = arith.remui %biased, %length : index
          %address = arith.addi %base, %local : index
          %loaded = memref.load %input[%address] : memref<536870912xf32>
          %left_pad = arith.cmpi ult, %biased, %length : index
          %right_pad = arith.cmpi uge, %biased, %twice_length : index
          %invalid = arith.ori %left_pad, %right_pad : i1
          %x = arith.select %invalid, %zero_float, %loaded : f32
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %result = arith.mulf %sum, %reciprocal : f32
        %out_index = arith.addi %out_base, %position : index
        memref.store %result, %output[%out_index] : memref<536879104xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
