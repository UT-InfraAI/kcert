module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%input: memref<268435456xf32>, %weight: memref<24576xf32>, %output: memref<536862720xf32>, %rows: index) {
    func.call @conv1d(%input, %weight, %output, %rows) {kcert.stage = "conv1d"} : (memref<268435456xf32>, memref<24576xf32>, memref<536862720xf32>, index) -> ()
    return
  }

  func.func @conv1d(%input: memref<268435456xf32>, %weight: memref<24576xf32>, %output: memref<536862720xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %length = arith.constant 131072 : index
    %batch_stride = arith.constant 8388608 : index
    %out_length = arith.constant 131070 : index
    %terms = arith.constant 192 : index
    %kernel_width = arith.constant 3 : index
    %zero_float = arith.constant 0.0 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %out_channels : index
      %channel = arith.remui %r, %out_channels : index
      %base = arith.muli %batch, %batch_stride : index
      %weight_base = arith.muli %channel, %terms : index
      %out_base = arith.muli %r, %out_length : index
      scf.for %position = %zero to %out_length step %one {
        %sum = scf.for %t = %zero to %terms step %one iter_args(%acc = %zero_float) -> (f32) {
          %ic = arith.divui %t, %kernel_width : index
          %tap = arith.remui %t, %kernel_width : index
          %row = arith.muli %ic, %length : index
          %column = arith.addi %position, %tap : index
          %local = arith.addi %row, %column : index
          %address = arith.addi %base, %local : index
          %x = memref.load %input[%address] : memref<268435456xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<24576xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<536862720xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
