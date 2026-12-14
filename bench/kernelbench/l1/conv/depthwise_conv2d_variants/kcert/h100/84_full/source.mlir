module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%input: memref<1073741824xf32>, %weight: memref<1152xf32>, %output: memref<1061191680xf32>, %planes: index) {
    func.call @depthwise_conv2d(%input, %weight, %output, %planes) {kcert.stage = "depthwise_conv2d"} : (memref<1073741824xf32>, memref<1152xf32>, memref<1061191680xf32>, index) -> ()
    return
  }

  func.func @depthwise_conv2d(%input: memref<1073741824xf32>, %weight: memref<1152xf32>, %output: memref<1061191680xf32>, %planes: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %channels = arith.constant 128 : index
    %width = arith.constant 512 : index
    %plane = arith.constant 131072 : index
    %outputs = arith.constant 129540 : index
    %output_width = arith.constant 510 : index
    %taps = arith.constant 9 : index
    %kernel_width = arith.constant 3 : index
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
          %x = memref.load %input[%address] : memref<1073741824xf32>
          %weight_index = arith.addi %weight_base, %tap : index
          %w = memref.load %weight[%weight_index] : memref<1152xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<1061191680xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
