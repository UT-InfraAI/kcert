module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%input: memref<134217728xf32>, %weight: memref<24xf32>, %output: memref<133693440xf32>, %planes: index) {
    func.call @depthwise_conv2d(%input, %weight, %output, %planes) {kcert.stage = "depthwise_conv2d"} : (memref<134217728xf32>, memref<24xf32>, memref<133693440xf32>, index) -> ()
    return
  }

  func.func @depthwise_conv2d(%input: memref<134217728xf32>, %weight: memref<24xf32>, %output: memref<133693440xf32>, %planes: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %channels = arith.constant 8 : index
    %width = arith.constant 512 : index
    %plane = arith.constant 262144 : index
    %outputs = arith.constant 261120 : index
    %output_width = arith.constant 512 : index
    %taps = arith.constant 3 : index
    %kernel_width = arith.constant 1 : index
    %zero_float = arith.constant 0.0 : f32
    scf.for %p = %zero to %planes step %one {
      %base = arith.muli %p, %plane : index
      %out_base = arith.muli %p, %outputs : index
      %channel = arith.remui %p, %channels : index
      %weight_base = arith.muli %channel, %taps : index
      scf.for %position = %zero to %outputs step %one {
        %sum = scf.for %tap = %zero to %taps step %one iter_args(%acc = %zero_float) -> (f32) {
          %out_h = arith.divui %position, %output_width : index
          %out_w = arith.remui %position, %output_width : index
          %kh = arith.divui %tap, %kernel_width : index
          %kw = arith.remui %tap, %kernel_width : index
          %row = arith.addi %out_h, %kh : index
          %column = arith.addi %out_w, %kw : index
          %row_base = arith.muli %row, %width : index
          %local = arith.addi %row_base, %column : index
          %address = arith.addi %base, %local : index
          %x = memref.load %input[%address] : memref<134217728xf32>
          %weight_index = arith.addi %weight_base, %tap : index
          %w = memref.load %weight[%weight_index] : memref<24xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<133693440xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
