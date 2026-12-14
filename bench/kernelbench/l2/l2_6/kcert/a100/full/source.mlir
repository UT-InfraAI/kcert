module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<6291456xf32>, %w: memref<1296xf32>, %conv_bias: memref<16xf32>, %out: memref<301056xf32>, %rows: index, %batches: index, %rows_pool1: index, %rows_pool2: index) {
    %y = memref.alloc() : memref<25804800xf32>
    %s = memref.alloc() : memref<25804800xf32>
    %p = memref.alloc() : memref<3225600xf32>
    func.call @conv3d(%x, %w, %y, %rows) {kcert.stage = "conv"} : (memref<6291456xf32>, memref<1296xf32>, memref<25804800xf32>, index) -> ()
    func.call @channel_softmax(%y, %conv_bias, %s, %batches) {kcert.stage = "softmax"} : (memref<25804800xf32>, memref<16xf32>, memref<25804800xf32>, index) -> ()
    func.call @softmax_pool1(%s, %p, %rows_pool1) {kcert.stage = "pool1"} : (memref<25804800xf32>, memref<3225600xf32>, index) -> ()
    func.call @softmax_pool2(%p, %out, %rows_pool2) {kcert.stage = "pool2"} : (memref<3225600xf32>, memref<301056xf32>, index) -> ()
    return
  }

  func.func @conv3d(%input: memref<6291456xf32>, %weight: memref<1296xf32>, %output: memref<25804800xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 16 : index
    %plane = arith.constant 16384 : index
    %batch_stride = arith.constant 49152 : index
    %out_length = arith.constant 12600 : index
    %terms = arith.constant 81 : index
    %taps = arith.constant 27 : index
    %kernel_h = arith.constant 3 : index
    %kernel_w = arith.constant 3 : index
    %out_h = arith.constant 30 : index
    %out_w = arith.constant 30 : index
    %stride_d = arith.constant 1024 : index
    %stride_h = arith.constant 32 : index
    %zero_float = arith.constant 0.0 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %out_channels : index
      %channel = arith.remui %r, %out_channels : index
      %base = arith.muli %batch, %batch_stride : index
      %weight_base = arith.muli %channel, %terms : index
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
          %cd = arith.addi %od, %kd : index
          %ch = arith.addi %oh, %kh : index
          %cw = arith.addi %ow, %kw : index
          %offset_d = arith.muli %cd, %stride_d : index
          %offset_h = arith.muli %ch, %stride_h : index
          %partial_0 = arith.addi %offset_d, %offset_h : index
          %column = arith.addi %partial_0, %cw : index
          %local = arith.addi %row, %column : index
          %address = arith.addi %base, %local : index
          %x = memref.load %input[%address] : memref<6291456xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<1296xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<25804800xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @channel_softmax(%input: memref<25804800xf32>, %conv_bias: memref<16xf32>, %output: memref<25804800xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %width = arith.constant 16 : index
    %columns = arith.constant 12600 : index
    %row_stride = arith.constant 201600 : index
    %channel_0 = arith.constant 0 : index
    %channel_1 = arith.constant 1 : index
    %channel_2 = arith.constant 2 : index
    %channel_3 = arith.constant 3 : index
    %channel_4 = arith.constant 4 : index
    %channel_5 = arith.constant 5 : index
    %channel_6 = arith.constant 6 : index
    %channel_7 = arith.constant 7 : index
    %channel_8 = arith.constant 8 : index
    %channel_9 = arith.constant 9 : index
    %channel_10 = arith.constant 10 : index
    %channel_11 = arith.constant 11 : index
    %channel_12 = arith.constant 12 : index
    %channel_13 = arith.constant 13 : index
    %channel_14 = arith.constant 14 : index
    %channel_15 = arith.constant 15 : index
    %zero_float = arith.constant 0.0 : f32
    %negative_infinity = arith.constant 0xFF800000 : f32
    scf.for %r = %zero to %rows step %one {
      %base = arith.muli %r, %row_stride : index
      scf.for %column = %zero to %columns step %one {
        %column_base = arith.addi %base, %column : index
        %maximum = scf.for %k = %zero to %width step %one iter_args(%running_max = %negative_infinity) -> (f32) {
          %conv_bias_value = memref.load %conv_bias[%k] : memref<16xf32>
          %offset = arith.muli %k, %columns : index
          %index = arith.addi %column_base, %offset : index
          %x = memref.load %input[%index] : memref<25804800xf32>
          %pre0 = arith.addf %x, %conv_bias_value : f32
          %greater = arith.cmpf ogt, %pre0, %running_max : f32
          %unordered = arith.cmpf uno, %pre0, %pre0 : f32
          %ordered_max = arith.select %greater, %pre0, %running_max : f32
          %next_max = arith.select %unordered, %pre0, %ordered_max : f32
          scf.yield %next_max : f32
        } {kcert.id = "loop0.0.0"}
        %sum = scf.for %k = %zero to %width step %one iter_args(%running_sum = %zero_float) -> (f32) {
          %conv_bias_value = memref.load %conv_bias[%k] : memref<16xf32>
          %offset = arith.muli %k, %columns : index
          %index = arith.addi %column_base, %offset : index
          %x = memref.load %input[%index] : memref<25804800xf32>
          %pre0 = arith.addf %x, %conv_bias_value : f32
          %shifted = arith.subf %pre0, %maximum : f32
          %exponential = math.exp %shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %next_sum = arith.addf %running_sum, %exponential : f32
          scf.yield %next_sum : f32
        } {kcert.id = "loop0.0.1"}
        %s0_conv_bias_value = memref.load %conv_bias[%channel_0] : memref<16xf32>
        %s0_offset = arith.muli %channel_0, %columns : index
        %s0_index = arith.addi %column_base, %s0_offset : index
        %s0_x = memref.load %input[%s0_index] : memref<25804800xf32>
        %s0_pre0 = arith.addf %s0_x, %s0_conv_bias_value : f32
        %s0_shifted = arith.subf %s0_pre0, %maximum : f32
        %s0_e = math.exp %s0_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s0_y = arith.divf %s0_e, %sum : f32
        memref.store %s0_y, %output[%s0_index] : memref<25804800xf32>
        %s1_conv_bias_value = memref.load %conv_bias[%channel_1] : memref<16xf32>
        %s1_offset = arith.muli %channel_1, %columns : index
        %s1_index = arith.addi %column_base, %s1_offset : index
        %s1_x = memref.load %input[%s1_index] : memref<25804800xf32>
        %s1_pre0 = arith.addf %s1_x, %s1_conv_bias_value : f32
        %s1_shifted = arith.subf %s1_pre0, %maximum : f32
        %s1_e = math.exp %s1_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s1_y = arith.divf %s1_e, %sum : f32
        memref.store %s1_y, %output[%s1_index] : memref<25804800xf32>
        %s2_conv_bias_value = memref.load %conv_bias[%channel_2] : memref<16xf32>
        %s2_offset = arith.muli %channel_2, %columns : index
        %s2_index = arith.addi %column_base, %s2_offset : index
        %s2_x = memref.load %input[%s2_index] : memref<25804800xf32>
        %s2_pre0 = arith.addf %s2_x, %s2_conv_bias_value : f32
        %s2_shifted = arith.subf %s2_pre0, %maximum : f32
        %s2_e = math.exp %s2_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s2_y = arith.divf %s2_e, %sum : f32
        memref.store %s2_y, %output[%s2_index] : memref<25804800xf32>
        %s3_conv_bias_value = memref.load %conv_bias[%channel_3] : memref<16xf32>
        %s3_offset = arith.muli %channel_3, %columns : index
        %s3_index = arith.addi %column_base, %s3_offset : index
        %s3_x = memref.load %input[%s3_index] : memref<25804800xf32>
        %s3_pre0 = arith.addf %s3_x, %s3_conv_bias_value : f32
        %s3_shifted = arith.subf %s3_pre0, %maximum : f32
        %s3_e = math.exp %s3_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s3_y = arith.divf %s3_e, %sum : f32
        memref.store %s3_y, %output[%s3_index] : memref<25804800xf32>
        %s4_conv_bias_value = memref.load %conv_bias[%channel_4] : memref<16xf32>
        %s4_offset = arith.muli %channel_4, %columns : index
        %s4_index = arith.addi %column_base, %s4_offset : index
        %s4_x = memref.load %input[%s4_index] : memref<25804800xf32>
        %s4_pre0 = arith.addf %s4_x, %s4_conv_bias_value : f32
        %s4_shifted = arith.subf %s4_pre0, %maximum : f32
        %s4_e = math.exp %s4_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s4_y = arith.divf %s4_e, %sum : f32
        memref.store %s4_y, %output[%s4_index] : memref<25804800xf32>
        %s5_conv_bias_value = memref.load %conv_bias[%channel_5] : memref<16xf32>
        %s5_offset = arith.muli %channel_5, %columns : index
        %s5_index = arith.addi %column_base, %s5_offset : index
        %s5_x = memref.load %input[%s5_index] : memref<25804800xf32>
        %s5_pre0 = arith.addf %s5_x, %s5_conv_bias_value : f32
        %s5_shifted = arith.subf %s5_pre0, %maximum : f32
        %s5_e = math.exp %s5_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s5_y = arith.divf %s5_e, %sum : f32
        memref.store %s5_y, %output[%s5_index] : memref<25804800xf32>
        %s6_conv_bias_value = memref.load %conv_bias[%channel_6] : memref<16xf32>
        %s6_offset = arith.muli %channel_6, %columns : index
        %s6_index = arith.addi %column_base, %s6_offset : index
        %s6_x = memref.load %input[%s6_index] : memref<25804800xf32>
        %s6_pre0 = arith.addf %s6_x, %s6_conv_bias_value : f32
        %s6_shifted = arith.subf %s6_pre0, %maximum : f32
        %s6_e = math.exp %s6_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s6_y = arith.divf %s6_e, %sum : f32
        memref.store %s6_y, %output[%s6_index] : memref<25804800xf32>
        %s7_conv_bias_value = memref.load %conv_bias[%channel_7] : memref<16xf32>
        %s7_offset = arith.muli %channel_7, %columns : index
        %s7_index = arith.addi %column_base, %s7_offset : index
        %s7_x = memref.load %input[%s7_index] : memref<25804800xf32>
        %s7_pre0 = arith.addf %s7_x, %s7_conv_bias_value : f32
        %s7_shifted = arith.subf %s7_pre0, %maximum : f32
        %s7_e = math.exp %s7_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s7_y = arith.divf %s7_e, %sum : f32
        memref.store %s7_y, %output[%s7_index] : memref<25804800xf32>
        %s8_conv_bias_value = memref.load %conv_bias[%channel_8] : memref<16xf32>
        %s8_offset = arith.muli %channel_8, %columns : index
        %s8_index = arith.addi %column_base, %s8_offset : index
        %s8_x = memref.load %input[%s8_index] : memref<25804800xf32>
        %s8_pre0 = arith.addf %s8_x, %s8_conv_bias_value : f32
        %s8_shifted = arith.subf %s8_pre0, %maximum : f32
        %s8_e = math.exp %s8_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s8_y = arith.divf %s8_e, %sum : f32
        memref.store %s8_y, %output[%s8_index] : memref<25804800xf32>
        %s9_conv_bias_value = memref.load %conv_bias[%channel_9] : memref<16xf32>
        %s9_offset = arith.muli %channel_9, %columns : index
        %s9_index = arith.addi %column_base, %s9_offset : index
        %s9_x = memref.load %input[%s9_index] : memref<25804800xf32>
        %s9_pre0 = arith.addf %s9_x, %s9_conv_bias_value : f32
        %s9_shifted = arith.subf %s9_pre0, %maximum : f32
        %s9_e = math.exp %s9_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s9_y = arith.divf %s9_e, %sum : f32
        memref.store %s9_y, %output[%s9_index] : memref<25804800xf32>
        %s10_conv_bias_value = memref.load %conv_bias[%channel_10] : memref<16xf32>
        %s10_offset = arith.muli %channel_10, %columns : index
        %s10_index = arith.addi %column_base, %s10_offset : index
        %s10_x = memref.load %input[%s10_index] : memref<25804800xf32>
        %s10_pre0 = arith.addf %s10_x, %s10_conv_bias_value : f32
        %s10_shifted = arith.subf %s10_pre0, %maximum : f32
        %s10_e = math.exp %s10_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s10_y = arith.divf %s10_e, %sum : f32
        memref.store %s10_y, %output[%s10_index] : memref<25804800xf32>
        %s11_conv_bias_value = memref.load %conv_bias[%channel_11] : memref<16xf32>
        %s11_offset = arith.muli %channel_11, %columns : index
        %s11_index = arith.addi %column_base, %s11_offset : index
        %s11_x = memref.load %input[%s11_index] : memref<25804800xf32>
        %s11_pre0 = arith.addf %s11_x, %s11_conv_bias_value : f32
        %s11_shifted = arith.subf %s11_pre0, %maximum : f32
        %s11_e = math.exp %s11_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s11_y = arith.divf %s11_e, %sum : f32
        memref.store %s11_y, %output[%s11_index] : memref<25804800xf32>
        %s12_conv_bias_value = memref.load %conv_bias[%channel_12] : memref<16xf32>
        %s12_offset = arith.muli %channel_12, %columns : index
        %s12_index = arith.addi %column_base, %s12_offset : index
        %s12_x = memref.load %input[%s12_index] : memref<25804800xf32>
        %s12_pre0 = arith.addf %s12_x, %s12_conv_bias_value : f32
        %s12_shifted = arith.subf %s12_pre0, %maximum : f32
        %s12_e = math.exp %s12_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s12_y = arith.divf %s12_e, %sum : f32
        memref.store %s12_y, %output[%s12_index] : memref<25804800xf32>
        %s13_conv_bias_value = memref.load %conv_bias[%channel_13] : memref<16xf32>
        %s13_offset = arith.muli %channel_13, %columns : index
        %s13_index = arith.addi %column_base, %s13_offset : index
        %s13_x = memref.load %input[%s13_index] : memref<25804800xf32>
        %s13_pre0 = arith.addf %s13_x, %s13_conv_bias_value : f32
        %s13_shifted = arith.subf %s13_pre0, %maximum : f32
        %s13_e = math.exp %s13_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s13_y = arith.divf %s13_e, %sum : f32
        memref.store %s13_y, %output[%s13_index] : memref<25804800xf32>
        %s14_conv_bias_value = memref.load %conv_bias[%channel_14] : memref<16xf32>
        %s14_offset = arith.muli %channel_14, %columns : index
        %s14_index = arith.addi %column_base, %s14_offset : index
        %s14_x = memref.load %input[%s14_index] : memref<25804800xf32>
        %s14_pre0 = arith.addf %s14_x, %s14_conv_bias_value : f32
        %s14_shifted = arith.subf %s14_pre0, %maximum : f32
        %s14_e = math.exp %s14_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s14_y = arith.divf %s14_e, %sum : f32
        memref.store %s14_y, %output[%s14_index] : memref<25804800xf32>
        %s15_conv_bias_value = memref.load %conv_bias[%channel_15] : memref<16xf32>
        %s15_offset = arith.muli %channel_15, %columns : index
        %s15_index = arith.addi %column_base, %s15_offset : index
        %s15_x = memref.load %input[%s15_index] : memref<25804800xf32>
        %s15_pre0 = arith.addf %s15_x, %s15_conv_bias_value : f32
        %s15_shifted = arith.subf %s15_pre0, %maximum : f32
        %s15_e = math.exp %s15_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s15_y = arith.divf %s15_e, %sum : f32
        memref.store %s15_y, %output[%s15_index] : memref<25804800xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @softmax_pool1(%input: memref<25804800xf32>, %output: memref<3225600xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %channels = arith.constant 16 : index
    %plane = arith.constant 12600 : index
    %positions = arith.constant 1575 : index
    %lanes = arith.constant 8 : index
    %pooled_h = arith.constant 225 : index
    %window_h = arith.constant 4 : index
    %pitch_h = arith.constant 900 : index
    %pooled_w = arith.constant 15 : index
    %window_w = arith.constant 2 : index
    %pitch_w = arith.constant 30 : index
    %step_d = arith.constant 2 : index
    %step_h = arith.constant 2 : index
    %step_w = arith.constant 2 : index
    %initial = arith.constant 0xFF800000 : f32
    scf.for %r = %zero to %rows step %one {
      %channel = arith.remui %r, %channels : index
      %base = arith.muli %r, %plane : index
      %out_base = arith.muli %r, %positions : index
      scf.for %position = %zero to %positions step %one {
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
          %loaded = memref.load %input[%address] : memref<25804800xf32>
          %acc_ordered = arith.cmpf ole, %acc, %acc : f32
          %keep_acc = arith.cmpf ole, %loaded, %acc : f32
          %picked = arith.select %keep_acc, %acc, %loaded : f32
          %retain_nan = arith.select %acc_ordered, %picked, %acc : f32
          %x_ordered = arith.cmpf ole, %loaded, %loaded : f32
          %next = arith.select %x_ordered, %retain_nan, %loaded : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %folded, %output[%out_index] : memref<3225600xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @softmax_pool2(%input: memref<3225600xf32>, %output: memref<301056xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %channels = arith.constant 16 : index
    %plane = arith.constant 1575 : index
    %positions = arith.constant 147 : index
    %lanes = arith.constant 8 : index
    %pooled_h = arith.constant 49 : index
    %window_h = arith.constant 4 : index
    %pitch_h = arith.constant 225 : index
    %pooled_w = arith.constant 7 : index
    %window_w = arith.constant 2 : index
    %pitch_w = arith.constant 15 : index
    %step_d = arith.constant 2 : index
    %step_h = arith.constant 2 : index
    %step_w = arith.constant 2 : index
    %initial = arith.constant 0xFF800000 : f32
    scf.for %r = %zero to %rows step %one {
      %channel = arith.remui %r, %channels : index
      %base = arith.muli %r, %plane : index
      %out_base = arith.muli %r, %positions : index
      scf.for %position = %zero to %positions step %one {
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
          %loaded = memref.load %input[%address] : memref<3225600xf32>
          %acc_ordered = arith.cmpf ole, %acc, %acc : f32
          %keep_acc = arith.cmpf ole, %loaded, %acc : f32
          %picked = arith.select %keep_acc, %acc, %loaded : f32
          %retain_nan = arith.select %acc_ordered, %picked, %acc : f32
          %x_ordered = arith.cmpf ole, %loaded, %loaded : f32
          %next = arith.select %x_ordered, %retain_nan, %loaded : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %folded, %output[%out_index] : memref<301056xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
