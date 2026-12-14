module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%input: memref<48xf32>, %output: memref<22xf32>, %channels: index) {
    func.call @max_pool1d(%input, %output, %channels) {kcert.stage = "max_pool1d"} : (memref<48xf32>, memref<22xf32>, index) -> ()
    return
  }

  func.func @max_pool1d(%input: memref<48xf32>, %output: memref<22xf32>, %channels: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %length = arith.constant 24 : index
    %outputs = arith.constant 11 : index
    %window = arith.constant 8 : index
    %stride = arith.constant 1 : index
    %dilation = arith.constant 3 : index
    %bias = arith.constant 20 : index
    %twice_length = arith.constant 48 : index
    %padding = arith.constant 0xFF800000 : f32
    scf.for %channel = %zero to %channels step %one {
      %base = arith.muli %channel, %length : index
      %out_base = arith.muli %channel, %outputs : index
      scf.for %position = %zero to %outputs step %one {
        %result = scf.for %lane = %zero to %window step %one iter_args(%acc = %padding) -> (f32) {
          %start = arith.muli %position, %stride : index
          %offset = arith.muli %lane, %dilation : index
          %unbiased = arith.addi %start, %offset : index
          %biased = arith.addi %unbiased, %bias : index
          %local = arith.remui %biased, %length : index
          %address = arith.addi %base, %local : index
          %loaded = memref.load %input[%address] : memref<48xf32>
          %left_pad = arith.cmpi ult, %biased, %length : index
          %right_pad = arith.cmpi uge, %biased, %twice_length : index
          %invalid = arith.ori %left_pad, %right_pad : i1
          %x = arith.select %invalid, %padding, %loaded : f32
          %acc_ordered = arith.cmpf ole, %acc, %acc : f32
          %keep_acc = arith.cmpf ole, %x, %acc : f32
          %picked = arith.select %keep_acc, %acc, %x : f32
          %retain_nan = arith.select %acc_ordered, %picked, %acc : f32
          %x_ordered = arith.cmpf ole, %x, %x : f32
          %next = arith.select %x_ordered, %retain_nan, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %result, %output[%out_index] : memref<22xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
