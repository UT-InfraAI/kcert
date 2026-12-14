module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<6291456xf32>, %w: memref<1296xf32>, %conv_bias: memref<16xf32>, %bias: memref<1xf32>, %out: memref<15748992xf32>, %rows: index, %batches: index) {
    %y = memref.alloc() : memref<251983872xf32>
    func.call @conv_transpose3d(%x, %w, %y, %rows) {kcert.stage = "conv"} : (memref<6291456xf32>, memref<1296xf32>, memref<251983872xf32>, index) -> ()
    func.call @conv_channel_lse(%y, %conv_bias, %bias, %out, %batches) {kcert.stage = "lse"} : (memref<251983872xf32>, memref<16xf32>, memref<1xf32>, memref<15748992xf32>, index) -> ()
    return
  }

  func.func @conv_transpose3d(%input: memref<6291456xf32>, %weight: memref<1296xf32>, %output: memref<251983872xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 16 : index
    %plane = arith.constant 16384 : index
    %batch_stride = arith.constant 49152 : index
    %out_length = arith.constant 123039 : index
    %terms = arith.constant 81 : index
    %taps = arith.constant 27 : index
    %kernel_h = arith.constant 3 : index
    %kernel_w = arith.constant 3 : index
    %out_h = arith.constant 63 : index
    %out_w = arith.constant 63 : index
    %stride_d = arith.constant 1024 : index
    %stride_h = arith.constant 32 : index
    %pad_d = arith.constant 1 : index
    %limit_d = arith.constant 31 : index
    %extent_d = arith.constant 32 : index
    %shift_d = arith.constant 31 : index
    %step_d = arith.constant 2 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 63 : index
    %extent_h = arith.constant 64 : index
    %shift_h = arith.constant 63 : index
    %step_h = arith.constant 2 : index
    %pad_w = arith.constant 1 : index
    %limit_w = arith.constant 63 : index
    %extent_w = arith.constant 64 : index
    %shift_w = arith.constant 63 : index
    %step_w = arith.constant 2 : index
    %last_tap = arith.constant 26 : index
    %weight_stride = arith.constant 432 : index
    %group_channels = arith.constant 16 : index
    %group_stride = arith.constant 49152 : index
    %group_weights = arith.constant 1296 : index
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
          %kw_rest = arith.divui %tap, %kernel_w : index
          %kh = arith.remui %kw_rest, %kernel_h : index
          %kd = arith.divui %kw_rest, %kernel_h : index
          %ow = arith.remui %position, %out_w : index
          %ow_rest = arith.divui %position, %out_w : index
          %oh = arith.remui %ow_rest, %out_h : index
          %od = arith.divui %ow_rest, %out_h : index
          %padded_d = arith.addi %od, %kd : index
          %low_d = arith.cmpi uge, %padded_d, %pad_d : index
          %high_d = arith.cmpi ule, %padded_d, %limit_d : index
          %inside_d = arith.andi %low_d, %high_d : i1
          %shifted_d = arith.addi %padded_d, %shift_d : index
          %dilated_d = arith.remui %shifted_d, %extent_d : index
          %phase_d = arith.remui %dilated_d, %step_d : index
          %aligned_d = arith.cmpi eq, %phase_d, %zero : index
          %cd = arith.divui %dilated_d, %step_d : index
          %padded_h = arith.addi %oh, %kh : index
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
          %inside_6 = arith.andi %inside_d, %aligned_d : i1
          %inside_5 = arith.andi %inside_6, %inside_h : i1
          %inside_4 = arith.andi %inside_5, %aligned_h : i1
          %inside_3 = arith.andi %inside_4, %inside_w : i1
          %inside = arith.andi %inside_3, %aligned_w : i1
          %offset_d = arith.muli %cd, %stride_d : index
          %offset_h = arith.muli %ch, %stride_h : index
          %partial_0 = arith.addi %offset_d, %offset_h : index
          %column = arith.addi %partial_0, %cw : index
          %local = arith.addi %row, %column : index
          %address = arith.addi %base, %local : index
          %x = memref.load %input[%address] : memref<6291456xf32>
          %weight_row = arith.muli %ic, %weight_stride : index
          %tap_next = arith.addi %tap, %one : index
          %flip_product = arith.muli %tap_next, %last_tap : index
          %flipped = arith.remui %flip_product, %taps : index
          %weight_local = arith.addi %weight_row, %flipped : index
          %weight_index = arith.addi %weight_base, %weight_local : index
          %w = memref.load %weight[%weight_index] : memref<1296xf32>
          %product = math.fma %w, %x, %acc : f32
          %next = arith.select %inside, %product, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<251983872xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_channel_lse(%input: memref<251983872xf32>, %conv_bias: memref<16xf32>, %bias: memref<1xf32>, %output: memref<15748992xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %channels = arith.constant 16 : index
    %plane = arith.constant 123039 : index
    %row_stride = arith.constant 1968624 : index
    %c_zero = arith.constant 0.0 : f32
    %c_one = arith.constant 1.0 : f32
    %c_minus_one = arith.constant -1.0 : f32
    %c_three = arith.constant 3.0 : f32
    %c_six = arith.constant 6.0 : f32
    %c_low = arith.constant -1.0 : f32
    %c_high = arith.constant 1.0 : f32
    %zero_float = arith.constant 0.0 : f32
    %negative_infinity = arith.constant 0xFF800000 : f32
    scf.for %r = %zero to %rows step %one {
      %base = arith.muli %r, %row_stride : index
      %out_base = arith.muli %r, %plane : index
      scf.for %s = %zero to %plane step %one {
        %column_base = arith.addi %base, %s : index
        %bias_value = memref.load %bias[%zero] : memref<1xf32>
        %maximum = scf.for %c = %zero to %channels step %one iter_args(%running_max = %negative_infinity) -> (f32) {
          %offset_max = arith.muli %c, %plane : index
          %index_max = arith.addi %column_base, %offset_max : index
          %conv_bias_max = memref.load %conv_bias[%c] : memref<16xf32>
          %x_max = memref.load %input[%index_max] : memref<251983872xf32>
          %pre_max_0 = arith.addf %x_max, %conv_bias_max : f32
          %greater = arith.cmpf ogt, %pre_max_0, %running_max : f32
          %unordered = arith.cmpf uno, %pre_max_0, %pre_max_0 : f32
          %ordered_max = arith.select %greater, %pre_max_0, %running_max : f32
          %next_max = arith.select %unordered, %pre_max_0, %ordered_max : f32
          scf.yield %next_max : f32
        } {kcert.id = "loop0.0.0"}
        %sum = scf.for %c = %zero to %channels step %one iter_args(%running_sum = %zero_float) -> (f32) {
          %offset_sum = arith.muli %c, %plane : index
          %index_sum = arith.addi %column_base, %offset_sum : index
          %conv_bias_sum = memref.load %conv_bias[%c] : memref<16xf32>
          %x_sum = memref.load %input[%index_sum] : memref<251983872xf32>
          %pre_sum_0 = arith.addf %x_sum, %conv_bias_sum : f32
          %shifted = arith.subf %pre_sum_0, %maximum : f32
          %exponential = math.exp %shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %next_sum = arith.addf %running_sum, %exponential : f32
          scf.yield %next_sum : f32
        } {kcert.id = "loop0.0.1"}
        %logarithm = math.log %sum {kcert.arithmetic = "fp32-log-approx/v1"} : f32
        %lse = arith.addf %logarithm, %maximum : f32
        %post1 = arith.addf %lse, %c_three : f32
        %post2_negative = arith.cmpf ogt, %c_zero, %post1 : f32
        %post2_negated = arith.mulf %post1, %c_minus_one : f32
        %post2_argument = arith.select %post2_negative, %post1, %post2_negated : f32
        %post2_exp = math.exp %post2_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %post2_denominator = arith.addf %c_one, %post2_exp : f32
        %post2_numerator = arith.select %post2_negative, %post2_exp, %c_one : f32
        %post2 = arith.divf %post2_numerator, %post2_denominator : f32
        %post3 = arith.mulf %post2, %lse : f32
        %post4 = arith.divf %post3, %c_six : f32
        %post5 = arith.subf %post4, %bias_value : f32
        %post6_below = arith.cmpf ogt, %c_low, %post5 : f32
        %post6_raised = arith.select %post6_below, %c_low, %post5 : f32
        %post6_above = arith.cmpf ogt, %post6_raised, %c_high : f32
        %post6 = arith.select %post6_above, %c_high, %post6_raised : f32
        %out_index = arith.addi %out_base, %s : index
        memref.store %post6, %output[%out_index] : memref<15748992xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }
}
