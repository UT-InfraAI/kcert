module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%input: memref<16777216xf32>, %weight: memref<7680xf32>, %output: memref<201586688xf32>, %rows: index) {
    func.call @conv_transpose2d(%input, %weight, %output, %rows) {kcert.stage = "conv_transpose2d"} : (memref<16777216xf32>, memref<7680xf32>, memref<201586688xf32>, index) -> ()
    return
  }

  func.func @conv_transpose2d(%input: memref<16777216xf32>, %weight: memref<7680xf32>, %output: memref<201586688xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 32768 : index
    %batch_stride = arith.constant 1048576 : index
    %out_length = arith.constant 196862 : index
    %terms = arith.constant 120 : index
    %taps = arith.constant 15 : index
    %kernel_w = arith.constant 5 : index
    %out_w = arith.constant 766 : index
    %stride_h = arith.constant 256 : index
    %dilation_h = arith.constant 2 : index
    %pad_h = arith.constant 3 : index
    %limit_h = arith.constant 257 : index
    %extent_h = arith.constant 256 : index
    %shift_h = arith.constant 253 : index
    %step_h = arith.constant 2 : index
    %pad_w = arith.constant 2 : index
    %limit_w = arith.constant 767 : index
    %extent_w = arith.constant 768 : index
    %shift_w = arith.constant 766 : index
    %step_w = arith.constant 3 : index
    %last_tap = arith.constant 14 : index
    %weight_stride = arith.constant 240 : index
    %group_channels = arith.constant 16 : index
    %group_stride = arith.constant 262144 : index
    %group_weights = arith.constant 1920 : index
    %zero_float = arith.constant 0.0 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %out_channels : index
      %channel = arith.remui %r, %out_channels : index
      %group = arith.divui %channel, %group_channels : index
      %group_local = arith.remui %channel, %group_channels : index
      %batch_base = arith.muli %batch, %batch_stride : index
      %group_base = arith.muli %group, %group_stride : index
      %base = arith.addi %batch_base, %group_base : index
      %group_weight = arith.muli %group, %group_weights : index
      %local_weight = arith.muli %group_local, %taps : index
      %weight_base = arith.addi %group_weight, %local_weight : index
      %out_base = arith.muli %r, %out_length : index
      scf.for %position = %zero to %out_length step %one {
        %sum = scf.for %t = %zero to %terms step %one iter_args(%acc = %zero_float) -> (f32) {
          %ic = arith.divui %t, %taps : index
          %tap = arith.remui %t, %taps : index
          %row = arith.muli %ic, %plane : index
          %kw = arith.remui %tap, %kernel_w : index
          %kh = arith.divui %tap, %kernel_w : index
          %ow = arith.remui %position, %out_w : index
          %oh = arith.divui %position, %out_w : index
          %spread_h = arith.muli %kh, %dilation_h : index
          %padded_h = arith.addi %oh, %spread_h : index
          %low_h = arith.cmpi uge, %padded_h, %pad_h : index
          %high_h = arith.cmpi ule, %padded_h, %limit_h : index
          %inside_h = arith.andi %low_h, %high_h : i1
          %shifted_h = arith.addi %padded_h, %shift_h : index
          %dilated_h = arith.remui %shifted_h, %extent_h : index
          %phase_h = arith.remui %dilated_h, %step_h : index
          %aligned_h = arith.cmpi eq, %phase_h, %zero : index
          %ch = arith.divui %dilated_h, %step_h : index
          %padded_w = arith.addi %ow, %kw : index
          %low_w = arith.cmpi uge, %padded_w, %pad_w : index
          %high_w = arith.cmpi ule, %padded_w, %limit_w : index
          %inside_w = arith.andi %low_w, %high_w : i1
          %shifted_w = arith.addi %padded_w, %shift_w : index
          %dilated_w = arith.remui %shifted_w, %extent_w : index
          %phase_w = arith.remui %dilated_w, %step_w : index
          %aligned_w = arith.cmpi eq, %phase_w, %zero : index
          %cw = arith.divui %dilated_w, %step_w : index
          %inside_4 = arith.andi %inside_h, %aligned_h : i1
          %inside_3 = arith.andi %inside_4, %inside_w : i1
          %inside = arith.andi %inside_3, %aligned_w : i1
          %offset_h = arith.muli %ch, %stride_h : index
          %column = arith.addi %offset_h, %cw : index
          %local = arith.addi %row, %column : index
          %address = arith.addi %base, %local : index
          %x = memref.load %input[%address] : memref<16777216xf32>
          %weight_row = arith.muli %ic, %weight_stride : index
          %tap_next = arith.addi %tap, %one : index
          %flip_product = arith.muli %tap_next, %last_tap : index
          %flipped = arith.remui %flip_product, %taps : index
          %weight_local = arith.addi %weight_row, %flipped : index
          %weight_index = arith.addi %weight_base, %weight_local : index
          %w = memref.load %weight[%weight_index] : memref<7680xf32>
          %product = math.fma %w, %x, %acc : f32
          %next = arith.select %inside, %product, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<201586688xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
