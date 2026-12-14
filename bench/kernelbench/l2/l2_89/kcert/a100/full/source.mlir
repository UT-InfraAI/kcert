module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<6291456xf32>, %w: memref<1296xf32>, %conv_bias: memref<16xf32>, %subtract: memref<16xf32>, %out: memref<2097152xf32>, %rows: index, %batches: index) {
    %y = memref.alloc() : memref<268435456xf32>
    %pooled = memref.alloc() : memref<33554432xf32>
    func.call @conv_transpose3d(%x, %w, %y, %rows) {kcert.stage = "conv"} : (memref<6291456xf32>, memref<1296xf32>, memref<268435456xf32>, index) -> ()
    func.call @conv_max_pool(%y, %conv_bias, %pooled, %rows) {kcert.stage = "pool"} : (memref<268435456xf32>, memref<16xf32>, memref<33554432xf32>, index) -> ()
    func.call @channel_softmax_swish_max(%pooled, %subtract, %out, %batches) {kcert.stage = "softmax"} : (memref<33554432xf32>, memref<16xf32>, memref<2097152xf32>, index) -> ()
    return
  }

  func.func @conv_transpose3d(%input: memref<6291456xf32>, %weight: memref<1296xf32>, %output: memref<268435456xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 16 : index
    %plane = arith.constant 16384 : index
    %batch_stride = arith.constant 49152 : index
    %out_length = arith.constant 131072 : index
    %terms = arith.constant 81 : index
    %taps = arith.constant 27 : index
    %kernel_h = arith.constant 3 : index
    %kernel_w = arith.constant 3 : index
    %out_h = arith.constant 64 : index
    %out_w = arith.constant 64 : index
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
        memref.store %sum, %output[%out_index] : memref<268435456xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_max_pool(%input: memref<268435456xf32>, %conv_bias: memref<16xf32>, %output: memref<33554432xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %channels = arith.constant 16 : index
    %plane = arith.constant 131072 : index
    %positions = arith.constant 16384 : index
    %lanes = arith.constant 8 : index
    %pooled_h = arith.constant 1024 : index
    %window_h = arith.constant 4 : index
    %pitch_h = arith.constant 4096 : index
    %pooled_w = arith.constant 32 : index
    %window_w = arith.constant 2 : index
    %pitch_w = arith.constant 64 : index
    %step_d = arith.constant 2 : index
    %step_h = arith.constant 2 : index
    %step_w = arith.constant 2 : index
    %initial = arith.constant 0xFF800000 : f32
    scf.for %r = %zero to %rows step %one {
      %channel = arith.remui %r, %channels : index
      %base = arith.muli %r, %plane : index
      %out_base = arith.muli %r, %positions : index
      scf.for %position = %zero to %positions step %one {
        %conv_bias_value = memref.load %conv_bias[%channel] : memref<16xf32>
        %folded = scf.for %lane = %zero to %lanes step %one iter_args(%acc = %initial) -> (f32) {
          %out_d = arith.divui %position, %pooled_h : index
          %out_rest_d = arith.remui %position, %pooled_h : index
          %lane_d = arith.divui %lane, %window_h : index
          %lane_rest_d = arith.remui %lane, %window_h : index
          %start_d = arith.muli %out_d, %step_d : index
          %in_d = arith.addi %start_d, %lane_d : index
          %out_h = arith.divui %out_rest_d, %pooled_w : index
          %out_rest_h = arith.remui %out_rest_d, %pooled_w : index
          %lane_h = arith.divui %lane_rest_d, %window_w : index
          %lane_rest_h = arith.remui %lane_rest_d, %window_w : index
          %start_h = arith.muli %out_h, %step_h : index
          %in_h = arith.addi %start_h, %lane_h : index
          %start_w = arith.muli %out_rest_h, %step_w : index
          %in_w = arith.addi %start_w, %lane_rest_h : index
          %off_d = arith.muli %in_d, %pitch_h : index
          %off_h = arith.muli %in_h, %pitch_w : index
          %sum_h = arith.addi %off_d, %off_h : index
          %sum_w = arith.addi %sum_h, %in_w : index
          %address = arith.addi %base, %sum_w : index
          %loaded = memref.load %input[%address] : memref<268435456xf32>
          %pre0 = arith.addf %loaded, %conv_bias_value : f32
          %acc_ordered = arith.cmpf ole, %acc, %acc : f32
          %keep_acc = arith.cmpf ole, %pre0, %acc : f32
          %picked = arith.select %keep_acc, %acc, %pre0 : f32
          %retain_nan = arith.select %acc_ordered, %picked, %acc : f32
          %x_ordered = arith.cmpf ole, %pre0, %pre0 : f32
          %next = arith.select %x_ordered, %retain_nan, %pre0 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %folded, %output[%out_index] : memref<33554432xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @channel_softmax_swish_max(%input: memref<33554432xf32>, %subtract: memref<16xf32>, %output: memref<2097152xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %width = arith.constant 16 : index
    %columns = arith.constant 16384 : index
    %row_stride = arith.constant 262144 : index
    %zero_float = arith.constant 0.0 : f32
    %negative_infinity = arith.constant 0xFF800000 : f32
    %c_zero = arith.constant 0.0 : f32
    %c_one = arith.constant 1.0 : f32
    %c_minus_one = arith.constant -1.0 : f32
    scf.for %r = %zero to %rows step %one {
      %base = arith.muli %r, %row_stride : index
      scf.for %column = %zero to %columns step %one {
        %column_base = arith.addi %base, %column : index
        %maximum = scf.for %k = %zero to %width step %one iter_args(%running_max = %negative_infinity) -> (f32) {
          %subtract_value = memref.load %subtract[%k] : memref<16xf32>
          %offset = arith.muli %k, %columns : index
          %index = arith.addi %column_base, %offset : index
          %x = memref.load %input[%index] : memref<33554432xf32>
          %greater = arith.cmpf ogt, %x, %running_max : f32
          %unordered = arith.cmpf uno, %x, %x : f32
          %ordered_max = arith.select %greater, %x, %running_max : f32
          %next_max = arith.select %unordered, %x, %ordered_max : f32
          scf.yield %next_max : f32
        } {kcert.id = "loop0.0.0"}
        %sum = scf.for %k = %zero to %width step %one iter_args(%running_sum = %zero_float) -> (f32) {
          %subtract_value = memref.load %subtract[%k] : memref<16xf32>
          %offset = arith.muli %k, %columns : index
          %index = arith.addi %column_base, %offset : index
          %x = memref.load %input[%index] : memref<33554432xf32>
          %shifted = arith.subf %x, %maximum : f32
          %exponential = math.exp %shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %next_sum = arith.addf %running_sum, %exponential : f32
          scf.yield %next_sum : f32
        } {kcert.id = "loop0.0.1"}
        %reduced = scf.for %k = %zero to %width step %one iter_args(%running_out = %negative_infinity) -> (f32) {
          %subtract_value = memref.load %subtract[%k] : memref<16xf32>
          %offset = arith.muli %k, %columns : index
          %index = arith.addi %column_base, %offset : index
          %x = memref.load %input[%index] : memref<33554432xf32>
          %shifted = arith.subf %x, %maximum : f32
          %e = math.exp %shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %y = arith.divf %e, %sum : f32
          %post0 = arith.subf %y, %subtract_value : f32
          %post1_s0_negative = arith.cmpf ogt, %c_zero, %post0 : f32
          %post1_s0_negated = arith.mulf %post0, %c_minus_one : f32
          %post1_s0_argument = arith.select %post1_s0_negative, %post0, %post1_s0_negated : f32
          %post1_s0_exp = math.exp %post1_s0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %post1_s0_denominator = arith.addf %c_one, %post1_s0_exp : f32
          %post1_s0_numerator = arith.select %post1_s0_negative, %post1_s0_exp, %c_one : f32
          %post1_s0 = arith.divf %post1_s0_numerator, %post1_s0_denominator : f32
          %post1 = arith.mulf %post1_s0, %post0 : f32
          %greater_out = arith.cmpf ogt, %post1, %running_out : f32
          %unordered_out = arith.cmpf uno, %post1, %post1 : f32
          %ordered_out = arith.select %greater_out, %post1, %running_out : f32
          %next_out = arith.select %unordered_out, %post1, %ordered_out : f32
          scf.yield %next_out : f32
        } {kcert.id = "loop0.0.2"}
        %out_base = arith.muli %r, %columns : index
        %out_index = arith.addi %out_base, %column : index
        memref.store %reduced, %output[%out_index] : memref<2097152xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }
}
