module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<134217728xf32>, %w: memref<27648xf32>, %conv_bias: memref<64xf32>, %bias: memref<64xf32>, %out: memref<16777216xf32>, %rows: index, %rows_total: index, %weights: index, %batches: index) {
    %c12675 = arith.constant 12675 : index
    %scaled_rows_12675 = arith.muli %rows, %c12675 : index
    %total = memref.alloc() : memref<4194304xf32>
    %planes = memref.alloc() : memref<12979200xf32>
    %wp = memref.alloc() : memref<27648xf32>
    %y = memref.alloc() : memref<16777216xf32>
    func.call @depth_total(%x, %total, %rows_total) {kcert.stage = "total"} : (memref<134217728xf32>, memref<4194304xf32>, index) -> ()
    func.call @depth_planes(%total, %x, %planes, %scaled_rows_12675) {kcert.stage = "planes"} : (memref<4194304xf32>, memref<134217728xf32>, memref<12979200xf32>, index) -> ()
    func.call @prelay(%w, %wp, %weights) {kcert.stage = "prelay"} : (memref<27648xf32>, memref<27648xf32>, index) -> ()
    func.call @conv3d(%planes, %wp, %y, %rows) {kcert.stage = "conv"} : (memref<12979200xf32>, memref<27648xf32>, memref<16777216xf32>, index) -> ()
    func.call @channel_softmax_tanh(%y, %conv_bias, %bias, %out, %batches) {kcert.stage = "softmax"} : (memref<16777216xf32>, memref<64xf32>, memref<64xf32>, memref<16777216xf32>, index) -> ()
    return
  }

  func.func @depth_total(%input: memref<134217728xf32>, %output: memref<4194304xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 16384 : index
    %count = arith.constant 32 : index
    %pitch = arith.constant 16384 : index
    %row_stride = arith.constant 524288 : index
    %initial = arith.constant 0.0 : f32
    scf.for %r = %zero to %rows step %one {
      %base = arith.muli %r, %row_stride : index
      %out_base = arith.muli %r, %columns : index
      scf.for %column = %zero to %columns step %one {
        %folded = scf.for %k = %zero to %count step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %k, %pitch : index
          %row_index = arith.addi %base, %offset : index
          %index = arith.addi %row_index, %column : index
          %x = memref.load %input[%index] : memref<134217728xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %column : index
        memref.store %folded, %output[%out_index] : memref<4194304xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @depth_planes(%total: memref<4194304xf32>, %x: memref<134217728xf32>, %planes: memref<12979200xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %two = arith.constant 2 : index
    %three = arith.constant 3 : index
    %padded_plane = arith.constant 16900 : index
    %padded_width = arith.constant 130 : index
    %height = arith.constant 128 : index
    %width = arith.constant 128 : index
    %height_less = arith.constant 127 : index
    %width_less = arith.constant 127 : index
    %plane = arith.constant 16384 : index
    %depth_stride = arith.constant 524288 : index
    %last = arith.constant 507904 : index
    %fzero = arith.constant 0.0 : f32
    scf.for %i = %zero to %count step %one {
      %pcol = arith.remui %i, %padded_plane : index
      %q = arith.divui %i, %padded_plane : index
      %hp = arith.divui %pcol, %padded_width : index
      %wp = arith.remui %pcol, %padded_width : index
      %hs = arith.addi %hp, %height_less : index
      %h = arith.remui %hs, %height : index
      %ws = arith.addi %wp, %width_less : index
      %w = arith.remui %ws, %width : index
      %h_low = arith.cmpi uge, %hp, %one : index
      %h_high = arith.cmpi ule, %hp, %height : index
      %w_low = arith.cmpi uge, %wp, %one : index
      %w_high = arith.cmpi ule, %wp, %width : index
      %in_h = arith.andi %h_low, %h_high : i1
      %in_w = arith.andi %w_low, %w_high : i1
      %inside = arith.andi %in_h, %in_w : i1
      %k = arith.remui %q, %three : index
      %row = arith.divui %q, %three : index
      %hrow = arith.muli %h, %width : index
      %col = arith.addi %hrow, %w : index
      %tbase = arith.muli %row, %plane : index
      %tindex = arith.addi %tbase, %col : index
      %t = memref.load %total[%tindex] : memref<4194304xf32>
      %half = arith.divui %k, %two : index
      %edge = arith.muli %half, %last : index
      %xbase = arith.muli %row, %depth_stride : index
      %xrow = arith.addi %xbase, %edge : index
      %xindex = arith.addi %xrow, %col : index
      %e = memref.load %x[%xindex] : memref<134217728xf32>
      %d = arith.subf %t, %e : f32
      %middle = arith.cmpi eq, %k, %one : index
      %sum = arith.select %middle, %t, %d : f32
      %v = arith.select %inside, %sum, %fzero : f32
      memref.store %v, %planes[%i] : memref<12979200xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @prelay(%w: memref<27648xf32>, %wp: memref<27648xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %two = arith.constant 2 : index
    %three = arith.constant 3 : index
    %nine = arith.constant 9 : index
    %taps = arith.constant 27 : index
    %in_channels = arith.constant 16 : index
    %out_channels = arith.constant 64 : index
    scf.for %i = %zero to %count step %one {
      %tap = arith.remui %i, %taps : index
      %rest = arith.divui %i, %taps : index
      %ic = arith.remui %rest, %in_channels : index
      %oc = arith.divui %rest, %in_channels : index
      %kd = arith.divui %tap, %nine : index
      %hw = arith.remui %tap, %nine : index
      %a = arith.divui %hw, %three : index
      %c = arith.remui %hw, %three : index
      %a2 = arith.muli %a, %two : index
      %a22 = arith.addi %a2, %two : index
      %kh = arith.remui %a22, %three : index
      %c2 = arith.muli %c, %two : index
      %c22 = arith.addi %c2, %two : index
      %kw = arith.remui %c22, %three : index
      %row0 = arith.muli %ic, %out_channels : index
      %row = arith.addi %row0, %oc : index
      %base = arith.muli %row, %taps : index
      %kd9 = arith.muli %kd, %nine : index
      %kh3 = arith.muli %kh, %three : index
      %kdh = arith.addi %kd9, %kh3 : index
      %kdhw = arith.addi %kdh, %kw : index
      %index = arith.addi %base, %kdhw : index
      %wv = memref.load %w[%index] : memref<27648xf32>
      memref.store %wv, %wp[%i] : memref<27648xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv3d(%input: memref<12979200xf32>, %weight: memref<27648xf32>, %output: memref<16777216xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 50700 : index
    %batch_stride = arith.constant 811200 : index
    %out_length = arith.constant 16384 : index
    %terms = arith.constant 432 : index
    %taps = arith.constant 27 : index
    %kernel_h = arith.constant 3 : index
    %kernel_w = arith.constant 3 : index
    %out_h = arith.constant 128 : index
    %out_w = arith.constant 128 : index
    %stride_d = arith.constant 16900 : index
    %stride_h = arith.constant 130 : index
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
          %x = memref.load %input[%address] : memref<12979200xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<27648xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<16777216xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @channel_softmax_tanh(%input: memref<16777216xf32>, %conv_bias: memref<64xf32>, %bias: memref<64xf32>, %output: memref<16777216xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %width = arith.constant 64 : index
    %columns = arith.constant 16384 : index
    %row_stride = arith.constant 1048576 : index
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
    %channel_16 = arith.constant 16 : index
    %channel_17 = arith.constant 17 : index
    %channel_18 = arith.constant 18 : index
    %channel_19 = arith.constant 19 : index
    %channel_20 = arith.constant 20 : index
    %channel_21 = arith.constant 21 : index
    %channel_22 = arith.constant 22 : index
    %channel_23 = arith.constant 23 : index
    %channel_24 = arith.constant 24 : index
    %channel_25 = arith.constant 25 : index
    %channel_26 = arith.constant 26 : index
    %channel_27 = arith.constant 27 : index
    %channel_28 = arith.constant 28 : index
    %channel_29 = arith.constant 29 : index
    %channel_30 = arith.constant 30 : index
    %channel_31 = arith.constant 31 : index
    %channel_32 = arith.constant 32 : index
    %channel_33 = arith.constant 33 : index
    %channel_34 = arith.constant 34 : index
    %channel_35 = arith.constant 35 : index
    %channel_36 = arith.constant 36 : index
    %channel_37 = arith.constant 37 : index
    %channel_38 = arith.constant 38 : index
    %channel_39 = arith.constant 39 : index
    %channel_40 = arith.constant 40 : index
    %channel_41 = arith.constant 41 : index
    %channel_42 = arith.constant 42 : index
    %channel_43 = arith.constant 43 : index
    %channel_44 = arith.constant 44 : index
    %channel_45 = arith.constant 45 : index
    %channel_46 = arith.constant 46 : index
    %channel_47 = arith.constant 47 : index
    %channel_48 = arith.constant 48 : index
    %channel_49 = arith.constant 49 : index
    %channel_50 = arith.constant 50 : index
    %channel_51 = arith.constant 51 : index
    %channel_52 = arith.constant 52 : index
    %channel_53 = arith.constant 53 : index
    %channel_54 = arith.constant 54 : index
    %channel_55 = arith.constant 55 : index
    %channel_56 = arith.constant 56 : index
    %channel_57 = arith.constant 57 : index
    %channel_58 = arith.constant 58 : index
    %channel_59 = arith.constant 59 : index
    %channel_60 = arith.constant 60 : index
    %channel_61 = arith.constant 61 : index
    %channel_62 = arith.constant 62 : index
    %channel_63 = arith.constant 63 : index
    %zero_float = arith.constant 0.0 : f32
    %negative_infinity = arith.constant 0xFF800000 : f32
    %c_n32 = arith.constant 32.0 : f32
    %c_zero = arith.constant 0.0 : f32
    %c_one = arith.constant 1.0 : f32
    %c_two = arith.constant 2.0 : f32
    %c_minus_two = arith.constant -2.0 : f32
    %c_minus_one = arith.constant -1.0 : f32
    scf.for %r = %zero to %rows step %one {
      %base = arith.muli %r, %row_stride : index
      scf.for %column = %zero to %columns step %one {
        %column_base = arith.addi %base, %column : index
        %maximum = scf.for %k = %zero to %width step %one iter_args(%running_max = %negative_infinity) -> (f32) {
          %conv_bias_value = memref.load %conv_bias[%k] : memref<64xf32>
          %bias_value = memref.load %bias[%k] : memref<64xf32>
          %offset = arith.muli %k, %columns : index
          %index = arith.addi %column_base, %offset : index
          %x = memref.load %input[%index] : memref<16777216xf32>
          %pre0 = arith.divf %x, %c_n32 : f32
          %pre1 = arith.addf %pre0, %conv_bias_value : f32
          %pre2 = arith.addf %pre1, %bias_value : f32
          %greater = arith.cmpf ogt, %pre2, %running_max : f32
          %unordered = arith.cmpf uno, %pre2, %pre2 : f32
          %ordered_max = arith.select %greater, %pre2, %running_max : f32
          %next_max = arith.select %unordered, %pre2, %ordered_max : f32
          scf.yield %next_max : f32
        } {kcert.id = "loop0.0.0"}
        %sum = scf.for %k = %zero to %width step %one iter_args(%running_sum = %zero_float) -> (f32) {
          %conv_bias_value = memref.load %conv_bias[%k] : memref<64xf32>
          %bias_value = memref.load %bias[%k] : memref<64xf32>
          %offset = arith.muli %k, %columns : index
          %index = arith.addi %column_base, %offset : index
          %x = memref.load %input[%index] : memref<16777216xf32>
          %pre0 = arith.divf %x, %c_n32 : f32
          %pre1 = arith.addf %pre0, %conv_bias_value : f32
          %pre2 = arith.addf %pre1, %bias_value : f32
          %shifted = arith.subf %pre2, %maximum : f32
          %exponential = math.exp %shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %next_sum = arith.addf %running_sum, %exponential : f32
          scf.yield %next_sum : f32
        } {kcert.id = "loop0.0.1"}
        %s0_conv_bias_value = memref.load %conv_bias[%channel_0] : memref<64xf32>
        %s0_bias_value = memref.load %bias[%channel_0] : memref<64xf32>
        %s0_offset = arith.muli %channel_0, %columns : index
        %s0_index = arith.addi %column_base, %s0_offset : index
        %s0_x = memref.load %input[%s0_index] : memref<16777216xf32>
        %s0_pre0 = arith.divf %s0_x, %c_n32 : f32
        %s0_pre1 = arith.addf %s0_pre0, %s0_conv_bias_value : f32
        %s0_pre2 = arith.addf %s0_pre1, %s0_bias_value : f32
        %s0_shifted = arith.subf %s0_pre2, %maximum : f32
        %s0_e = math.exp %s0_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s0_y = arith.divf %s0_e, %sum : f32
        %s0_post0_negative = arith.cmpf ogt, %c_zero, %s0_y : f32
        %s0_post0_doubled = arith.mulf %s0_y, %c_two : f32
        %s0_post0_negated = arith.mulf %s0_y, %c_minus_two : f32
        %s0_post0_argument = arith.select %s0_post0_negative, %s0_post0_doubled, %s0_post0_negated : f32
        %s0_post0_exp = math.exp %s0_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s0_post0_numerator = arith.subf %c_one, %s0_post0_exp : f32
        %s0_post0_denominator = arith.addf %c_one, %s0_post0_exp : f32
        %s0_post0_quotient = arith.divf %s0_post0_numerator, %s0_post0_denominator : f32
        %s0_post0_flipped = arith.mulf %s0_post0_quotient, %c_minus_one : f32
        %s0_post0 = arith.select %s0_post0_negative, %s0_post0_flipped, %s0_post0_quotient : f32
        %s0_post1 = arith.mulf %s0_post0, %c_two : f32
        memref.store %s0_post1, %output[%s0_index] : memref<16777216xf32>
        %s1_conv_bias_value = memref.load %conv_bias[%channel_1] : memref<64xf32>
        %s1_bias_value = memref.load %bias[%channel_1] : memref<64xf32>
        %s1_offset = arith.muli %channel_1, %columns : index
        %s1_index = arith.addi %column_base, %s1_offset : index
        %s1_x = memref.load %input[%s1_index] : memref<16777216xf32>
        %s1_pre0 = arith.divf %s1_x, %c_n32 : f32
        %s1_pre1 = arith.addf %s1_pre0, %s1_conv_bias_value : f32
        %s1_pre2 = arith.addf %s1_pre1, %s1_bias_value : f32
        %s1_shifted = arith.subf %s1_pre2, %maximum : f32
        %s1_e = math.exp %s1_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s1_y = arith.divf %s1_e, %sum : f32
        %s1_post0_negative = arith.cmpf ogt, %c_zero, %s1_y : f32
        %s1_post0_doubled = arith.mulf %s1_y, %c_two : f32
        %s1_post0_negated = arith.mulf %s1_y, %c_minus_two : f32
        %s1_post0_argument = arith.select %s1_post0_negative, %s1_post0_doubled, %s1_post0_negated : f32
        %s1_post0_exp = math.exp %s1_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s1_post0_numerator = arith.subf %c_one, %s1_post0_exp : f32
        %s1_post0_denominator = arith.addf %c_one, %s1_post0_exp : f32
        %s1_post0_quotient = arith.divf %s1_post0_numerator, %s1_post0_denominator : f32
        %s1_post0_flipped = arith.mulf %s1_post0_quotient, %c_minus_one : f32
        %s1_post0 = arith.select %s1_post0_negative, %s1_post0_flipped, %s1_post0_quotient : f32
        %s1_post1 = arith.mulf %s1_post0, %c_two : f32
        memref.store %s1_post1, %output[%s1_index] : memref<16777216xf32>
        %s2_conv_bias_value = memref.load %conv_bias[%channel_2] : memref<64xf32>
        %s2_bias_value = memref.load %bias[%channel_2] : memref<64xf32>
        %s2_offset = arith.muli %channel_2, %columns : index
        %s2_index = arith.addi %column_base, %s2_offset : index
        %s2_x = memref.load %input[%s2_index] : memref<16777216xf32>
        %s2_pre0 = arith.divf %s2_x, %c_n32 : f32
        %s2_pre1 = arith.addf %s2_pre0, %s2_conv_bias_value : f32
        %s2_pre2 = arith.addf %s2_pre1, %s2_bias_value : f32
        %s2_shifted = arith.subf %s2_pre2, %maximum : f32
        %s2_e = math.exp %s2_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s2_y = arith.divf %s2_e, %sum : f32
        %s2_post0_negative = arith.cmpf ogt, %c_zero, %s2_y : f32
        %s2_post0_doubled = arith.mulf %s2_y, %c_two : f32
        %s2_post0_negated = arith.mulf %s2_y, %c_minus_two : f32
        %s2_post0_argument = arith.select %s2_post0_negative, %s2_post0_doubled, %s2_post0_negated : f32
        %s2_post0_exp = math.exp %s2_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s2_post0_numerator = arith.subf %c_one, %s2_post0_exp : f32
        %s2_post0_denominator = arith.addf %c_one, %s2_post0_exp : f32
        %s2_post0_quotient = arith.divf %s2_post0_numerator, %s2_post0_denominator : f32
        %s2_post0_flipped = arith.mulf %s2_post0_quotient, %c_minus_one : f32
        %s2_post0 = arith.select %s2_post0_negative, %s2_post0_flipped, %s2_post0_quotient : f32
        %s2_post1 = arith.mulf %s2_post0, %c_two : f32
        memref.store %s2_post1, %output[%s2_index] : memref<16777216xf32>
        %s3_conv_bias_value = memref.load %conv_bias[%channel_3] : memref<64xf32>
        %s3_bias_value = memref.load %bias[%channel_3] : memref<64xf32>
        %s3_offset = arith.muli %channel_3, %columns : index
        %s3_index = arith.addi %column_base, %s3_offset : index
        %s3_x = memref.load %input[%s3_index] : memref<16777216xf32>
        %s3_pre0 = arith.divf %s3_x, %c_n32 : f32
        %s3_pre1 = arith.addf %s3_pre0, %s3_conv_bias_value : f32
        %s3_pre2 = arith.addf %s3_pre1, %s3_bias_value : f32
        %s3_shifted = arith.subf %s3_pre2, %maximum : f32
        %s3_e = math.exp %s3_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s3_y = arith.divf %s3_e, %sum : f32
        %s3_post0_negative = arith.cmpf ogt, %c_zero, %s3_y : f32
        %s3_post0_doubled = arith.mulf %s3_y, %c_two : f32
        %s3_post0_negated = arith.mulf %s3_y, %c_minus_two : f32
        %s3_post0_argument = arith.select %s3_post0_negative, %s3_post0_doubled, %s3_post0_negated : f32
        %s3_post0_exp = math.exp %s3_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s3_post0_numerator = arith.subf %c_one, %s3_post0_exp : f32
        %s3_post0_denominator = arith.addf %c_one, %s3_post0_exp : f32
        %s3_post0_quotient = arith.divf %s3_post0_numerator, %s3_post0_denominator : f32
        %s3_post0_flipped = arith.mulf %s3_post0_quotient, %c_minus_one : f32
        %s3_post0 = arith.select %s3_post0_negative, %s3_post0_flipped, %s3_post0_quotient : f32
        %s3_post1 = arith.mulf %s3_post0, %c_two : f32
        memref.store %s3_post1, %output[%s3_index] : memref<16777216xf32>
        %s4_conv_bias_value = memref.load %conv_bias[%channel_4] : memref<64xf32>
        %s4_bias_value = memref.load %bias[%channel_4] : memref<64xf32>
        %s4_offset = arith.muli %channel_4, %columns : index
        %s4_index = arith.addi %column_base, %s4_offset : index
        %s4_x = memref.load %input[%s4_index] : memref<16777216xf32>
        %s4_pre0 = arith.divf %s4_x, %c_n32 : f32
        %s4_pre1 = arith.addf %s4_pre0, %s4_conv_bias_value : f32
        %s4_pre2 = arith.addf %s4_pre1, %s4_bias_value : f32
        %s4_shifted = arith.subf %s4_pre2, %maximum : f32
        %s4_e = math.exp %s4_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s4_y = arith.divf %s4_e, %sum : f32
        %s4_post0_negative = arith.cmpf ogt, %c_zero, %s4_y : f32
        %s4_post0_doubled = arith.mulf %s4_y, %c_two : f32
        %s4_post0_negated = arith.mulf %s4_y, %c_minus_two : f32
        %s4_post0_argument = arith.select %s4_post0_negative, %s4_post0_doubled, %s4_post0_negated : f32
        %s4_post0_exp = math.exp %s4_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s4_post0_numerator = arith.subf %c_one, %s4_post0_exp : f32
        %s4_post0_denominator = arith.addf %c_one, %s4_post0_exp : f32
        %s4_post0_quotient = arith.divf %s4_post0_numerator, %s4_post0_denominator : f32
        %s4_post0_flipped = arith.mulf %s4_post0_quotient, %c_minus_one : f32
        %s4_post0 = arith.select %s4_post0_negative, %s4_post0_flipped, %s4_post0_quotient : f32
        %s4_post1 = arith.mulf %s4_post0, %c_two : f32
        memref.store %s4_post1, %output[%s4_index] : memref<16777216xf32>
        %s5_conv_bias_value = memref.load %conv_bias[%channel_5] : memref<64xf32>
        %s5_bias_value = memref.load %bias[%channel_5] : memref<64xf32>
        %s5_offset = arith.muli %channel_5, %columns : index
        %s5_index = arith.addi %column_base, %s5_offset : index
        %s5_x = memref.load %input[%s5_index] : memref<16777216xf32>
        %s5_pre0 = arith.divf %s5_x, %c_n32 : f32
        %s5_pre1 = arith.addf %s5_pre0, %s5_conv_bias_value : f32
        %s5_pre2 = arith.addf %s5_pre1, %s5_bias_value : f32
        %s5_shifted = arith.subf %s5_pre2, %maximum : f32
        %s5_e = math.exp %s5_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s5_y = arith.divf %s5_e, %sum : f32
        %s5_post0_negative = arith.cmpf ogt, %c_zero, %s5_y : f32
        %s5_post0_doubled = arith.mulf %s5_y, %c_two : f32
        %s5_post0_negated = arith.mulf %s5_y, %c_minus_two : f32
        %s5_post0_argument = arith.select %s5_post0_negative, %s5_post0_doubled, %s5_post0_negated : f32
        %s5_post0_exp = math.exp %s5_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s5_post0_numerator = arith.subf %c_one, %s5_post0_exp : f32
        %s5_post0_denominator = arith.addf %c_one, %s5_post0_exp : f32
        %s5_post0_quotient = arith.divf %s5_post0_numerator, %s5_post0_denominator : f32
        %s5_post0_flipped = arith.mulf %s5_post0_quotient, %c_minus_one : f32
        %s5_post0 = arith.select %s5_post0_negative, %s5_post0_flipped, %s5_post0_quotient : f32
        %s5_post1 = arith.mulf %s5_post0, %c_two : f32
        memref.store %s5_post1, %output[%s5_index] : memref<16777216xf32>
        %s6_conv_bias_value = memref.load %conv_bias[%channel_6] : memref<64xf32>
        %s6_bias_value = memref.load %bias[%channel_6] : memref<64xf32>
        %s6_offset = arith.muli %channel_6, %columns : index
        %s6_index = arith.addi %column_base, %s6_offset : index
        %s6_x = memref.load %input[%s6_index] : memref<16777216xf32>
        %s6_pre0 = arith.divf %s6_x, %c_n32 : f32
        %s6_pre1 = arith.addf %s6_pre0, %s6_conv_bias_value : f32
        %s6_pre2 = arith.addf %s6_pre1, %s6_bias_value : f32
        %s6_shifted = arith.subf %s6_pre2, %maximum : f32
        %s6_e = math.exp %s6_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s6_y = arith.divf %s6_e, %sum : f32
        %s6_post0_negative = arith.cmpf ogt, %c_zero, %s6_y : f32
        %s6_post0_doubled = arith.mulf %s6_y, %c_two : f32
        %s6_post0_negated = arith.mulf %s6_y, %c_minus_two : f32
        %s6_post0_argument = arith.select %s6_post0_negative, %s6_post0_doubled, %s6_post0_negated : f32
        %s6_post0_exp = math.exp %s6_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s6_post0_numerator = arith.subf %c_one, %s6_post0_exp : f32
        %s6_post0_denominator = arith.addf %c_one, %s6_post0_exp : f32
        %s6_post0_quotient = arith.divf %s6_post0_numerator, %s6_post0_denominator : f32
        %s6_post0_flipped = arith.mulf %s6_post0_quotient, %c_minus_one : f32
        %s6_post0 = arith.select %s6_post0_negative, %s6_post0_flipped, %s6_post0_quotient : f32
        %s6_post1 = arith.mulf %s6_post0, %c_two : f32
        memref.store %s6_post1, %output[%s6_index] : memref<16777216xf32>
        %s7_conv_bias_value = memref.load %conv_bias[%channel_7] : memref<64xf32>
        %s7_bias_value = memref.load %bias[%channel_7] : memref<64xf32>
        %s7_offset = arith.muli %channel_7, %columns : index
        %s7_index = arith.addi %column_base, %s7_offset : index
        %s7_x = memref.load %input[%s7_index] : memref<16777216xf32>
        %s7_pre0 = arith.divf %s7_x, %c_n32 : f32
        %s7_pre1 = arith.addf %s7_pre0, %s7_conv_bias_value : f32
        %s7_pre2 = arith.addf %s7_pre1, %s7_bias_value : f32
        %s7_shifted = arith.subf %s7_pre2, %maximum : f32
        %s7_e = math.exp %s7_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s7_y = arith.divf %s7_e, %sum : f32
        %s7_post0_negative = arith.cmpf ogt, %c_zero, %s7_y : f32
        %s7_post0_doubled = arith.mulf %s7_y, %c_two : f32
        %s7_post0_negated = arith.mulf %s7_y, %c_minus_two : f32
        %s7_post0_argument = arith.select %s7_post0_negative, %s7_post0_doubled, %s7_post0_negated : f32
        %s7_post0_exp = math.exp %s7_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s7_post0_numerator = arith.subf %c_one, %s7_post0_exp : f32
        %s7_post0_denominator = arith.addf %c_one, %s7_post0_exp : f32
        %s7_post0_quotient = arith.divf %s7_post0_numerator, %s7_post0_denominator : f32
        %s7_post0_flipped = arith.mulf %s7_post0_quotient, %c_minus_one : f32
        %s7_post0 = arith.select %s7_post0_negative, %s7_post0_flipped, %s7_post0_quotient : f32
        %s7_post1 = arith.mulf %s7_post0, %c_two : f32
        memref.store %s7_post1, %output[%s7_index] : memref<16777216xf32>
        %s8_conv_bias_value = memref.load %conv_bias[%channel_8] : memref<64xf32>
        %s8_bias_value = memref.load %bias[%channel_8] : memref<64xf32>
        %s8_offset = arith.muli %channel_8, %columns : index
        %s8_index = arith.addi %column_base, %s8_offset : index
        %s8_x = memref.load %input[%s8_index] : memref<16777216xf32>
        %s8_pre0 = arith.divf %s8_x, %c_n32 : f32
        %s8_pre1 = arith.addf %s8_pre0, %s8_conv_bias_value : f32
        %s8_pre2 = arith.addf %s8_pre1, %s8_bias_value : f32
        %s8_shifted = arith.subf %s8_pre2, %maximum : f32
        %s8_e = math.exp %s8_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s8_y = arith.divf %s8_e, %sum : f32
        %s8_post0_negative = arith.cmpf ogt, %c_zero, %s8_y : f32
        %s8_post0_doubled = arith.mulf %s8_y, %c_two : f32
        %s8_post0_negated = arith.mulf %s8_y, %c_minus_two : f32
        %s8_post0_argument = arith.select %s8_post0_negative, %s8_post0_doubled, %s8_post0_negated : f32
        %s8_post0_exp = math.exp %s8_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s8_post0_numerator = arith.subf %c_one, %s8_post0_exp : f32
        %s8_post0_denominator = arith.addf %c_one, %s8_post0_exp : f32
        %s8_post0_quotient = arith.divf %s8_post0_numerator, %s8_post0_denominator : f32
        %s8_post0_flipped = arith.mulf %s8_post0_quotient, %c_minus_one : f32
        %s8_post0 = arith.select %s8_post0_negative, %s8_post0_flipped, %s8_post0_quotient : f32
        %s8_post1 = arith.mulf %s8_post0, %c_two : f32
        memref.store %s8_post1, %output[%s8_index] : memref<16777216xf32>
        %s9_conv_bias_value = memref.load %conv_bias[%channel_9] : memref<64xf32>
        %s9_bias_value = memref.load %bias[%channel_9] : memref<64xf32>
        %s9_offset = arith.muli %channel_9, %columns : index
        %s9_index = arith.addi %column_base, %s9_offset : index
        %s9_x = memref.load %input[%s9_index] : memref<16777216xf32>
        %s9_pre0 = arith.divf %s9_x, %c_n32 : f32
        %s9_pre1 = arith.addf %s9_pre0, %s9_conv_bias_value : f32
        %s9_pre2 = arith.addf %s9_pre1, %s9_bias_value : f32
        %s9_shifted = arith.subf %s9_pre2, %maximum : f32
        %s9_e = math.exp %s9_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s9_y = arith.divf %s9_e, %sum : f32
        %s9_post0_negative = arith.cmpf ogt, %c_zero, %s9_y : f32
        %s9_post0_doubled = arith.mulf %s9_y, %c_two : f32
        %s9_post0_negated = arith.mulf %s9_y, %c_minus_two : f32
        %s9_post0_argument = arith.select %s9_post0_negative, %s9_post0_doubled, %s9_post0_negated : f32
        %s9_post0_exp = math.exp %s9_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s9_post0_numerator = arith.subf %c_one, %s9_post0_exp : f32
        %s9_post0_denominator = arith.addf %c_one, %s9_post0_exp : f32
        %s9_post0_quotient = arith.divf %s9_post0_numerator, %s9_post0_denominator : f32
        %s9_post0_flipped = arith.mulf %s9_post0_quotient, %c_minus_one : f32
        %s9_post0 = arith.select %s9_post0_negative, %s9_post0_flipped, %s9_post0_quotient : f32
        %s9_post1 = arith.mulf %s9_post0, %c_two : f32
        memref.store %s9_post1, %output[%s9_index] : memref<16777216xf32>
        %s10_conv_bias_value = memref.load %conv_bias[%channel_10] : memref<64xf32>
        %s10_bias_value = memref.load %bias[%channel_10] : memref<64xf32>
        %s10_offset = arith.muli %channel_10, %columns : index
        %s10_index = arith.addi %column_base, %s10_offset : index
        %s10_x = memref.load %input[%s10_index] : memref<16777216xf32>
        %s10_pre0 = arith.divf %s10_x, %c_n32 : f32
        %s10_pre1 = arith.addf %s10_pre0, %s10_conv_bias_value : f32
        %s10_pre2 = arith.addf %s10_pre1, %s10_bias_value : f32
        %s10_shifted = arith.subf %s10_pre2, %maximum : f32
        %s10_e = math.exp %s10_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s10_y = arith.divf %s10_e, %sum : f32
        %s10_post0_negative = arith.cmpf ogt, %c_zero, %s10_y : f32
        %s10_post0_doubled = arith.mulf %s10_y, %c_two : f32
        %s10_post0_negated = arith.mulf %s10_y, %c_minus_two : f32
        %s10_post0_argument = arith.select %s10_post0_negative, %s10_post0_doubled, %s10_post0_negated : f32
        %s10_post0_exp = math.exp %s10_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s10_post0_numerator = arith.subf %c_one, %s10_post0_exp : f32
        %s10_post0_denominator = arith.addf %c_one, %s10_post0_exp : f32
        %s10_post0_quotient = arith.divf %s10_post0_numerator, %s10_post0_denominator : f32
        %s10_post0_flipped = arith.mulf %s10_post0_quotient, %c_minus_one : f32
        %s10_post0 = arith.select %s10_post0_negative, %s10_post0_flipped, %s10_post0_quotient : f32
        %s10_post1 = arith.mulf %s10_post0, %c_two : f32
        memref.store %s10_post1, %output[%s10_index] : memref<16777216xf32>
        %s11_conv_bias_value = memref.load %conv_bias[%channel_11] : memref<64xf32>
        %s11_bias_value = memref.load %bias[%channel_11] : memref<64xf32>
        %s11_offset = arith.muli %channel_11, %columns : index
        %s11_index = arith.addi %column_base, %s11_offset : index
        %s11_x = memref.load %input[%s11_index] : memref<16777216xf32>
        %s11_pre0 = arith.divf %s11_x, %c_n32 : f32
        %s11_pre1 = arith.addf %s11_pre0, %s11_conv_bias_value : f32
        %s11_pre2 = arith.addf %s11_pre1, %s11_bias_value : f32
        %s11_shifted = arith.subf %s11_pre2, %maximum : f32
        %s11_e = math.exp %s11_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s11_y = arith.divf %s11_e, %sum : f32
        %s11_post0_negative = arith.cmpf ogt, %c_zero, %s11_y : f32
        %s11_post0_doubled = arith.mulf %s11_y, %c_two : f32
        %s11_post0_negated = arith.mulf %s11_y, %c_minus_two : f32
        %s11_post0_argument = arith.select %s11_post0_negative, %s11_post0_doubled, %s11_post0_negated : f32
        %s11_post0_exp = math.exp %s11_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s11_post0_numerator = arith.subf %c_one, %s11_post0_exp : f32
        %s11_post0_denominator = arith.addf %c_one, %s11_post0_exp : f32
        %s11_post0_quotient = arith.divf %s11_post0_numerator, %s11_post0_denominator : f32
        %s11_post0_flipped = arith.mulf %s11_post0_quotient, %c_minus_one : f32
        %s11_post0 = arith.select %s11_post0_negative, %s11_post0_flipped, %s11_post0_quotient : f32
        %s11_post1 = arith.mulf %s11_post0, %c_two : f32
        memref.store %s11_post1, %output[%s11_index] : memref<16777216xf32>
        %s12_conv_bias_value = memref.load %conv_bias[%channel_12] : memref<64xf32>
        %s12_bias_value = memref.load %bias[%channel_12] : memref<64xf32>
        %s12_offset = arith.muli %channel_12, %columns : index
        %s12_index = arith.addi %column_base, %s12_offset : index
        %s12_x = memref.load %input[%s12_index] : memref<16777216xf32>
        %s12_pre0 = arith.divf %s12_x, %c_n32 : f32
        %s12_pre1 = arith.addf %s12_pre0, %s12_conv_bias_value : f32
        %s12_pre2 = arith.addf %s12_pre1, %s12_bias_value : f32
        %s12_shifted = arith.subf %s12_pre2, %maximum : f32
        %s12_e = math.exp %s12_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s12_y = arith.divf %s12_e, %sum : f32
        %s12_post0_negative = arith.cmpf ogt, %c_zero, %s12_y : f32
        %s12_post0_doubled = arith.mulf %s12_y, %c_two : f32
        %s12_post0_negated = arith.mulf %s12_y, %c_minus_two : f32
        %s12_post0_argument = arith.select %s12_post0_negative, %s12_post0_doubled, %s12_post0_negated : f32
        %s12_post0_exp = math.exp %s12_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s12_post0_numerator = arith.subf %c_one, %s12_post0_exp : f32
        %s12_post0_denominator = arith.addf %c_one, %s12_post0_exp : f32
        %s12_post0_quotient = arith.divf %s12_post0_numerator, %s12_post0_denominator : f32
        %s12_post0_flipped = arith.mulf %s12_post0_quotient, %c_minus_one : f32
        %s12_post0 = arith.select %s12_post0_negative, %s12_post0_flipped, %s12_post0_quotient : f32
        %s12_post1 = arith.mulf %s12_post0, %c_two : f32
        memref.store %s12_post1, %output[%s12_index] : memref<16777216xf32>
        %s13_conv_bias_value = memref.load %conv_bias[%channel_13] : memref<64xf32>
        %s13_bias_value = memref.load %bias[%channel_13] : memref<64xf32>
        %s13_offset = arith.muli %channel_13, %columns : index
        %s13_index = arith.addi %column_base, %s13_offset : index
        %s13_x = memref.load %input[%s13_index] : memref<16777216xf32>
        %s13_pre0 = arith.divf %s13_x, %c_n32 : f32
        %s13_pre1 = arith.addf %s13_pre0, %s13_conv_bias_value : f32
        %s13_pre2 = arith.addf %s13_pre1, %s13_bias_value : f32
        %s13_shifted = arith.subf %s13_pre2, %maximum : f32
        %s13_e = math.exp %s13_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s13_y = arith.divf %s13_e, %sum : f32
        %s13_post0_negative = arith.cmpf ogt, %c_zero, %s13_y : f32
        %s13_post0_doubled = arith.mulf %s13_y, %c_two : f32
        %s13_post0_negated = arith.mulf %s13_y, %c_minus_two : f32
        %s13_post0_argument = arith.select %s13_post0_negative, %s13_post0_doubled, %s13_post0_negated : f32
        %s13_post0_exp = math.exp %s13_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s13_post0_numerator = arith.subf %c_one, %s13_post0_exp : f32
        %s13_post0_denominator = arith.addf %c_one, %s13_post0_exp : f32
        %s13_post0_quotient = arith.divf %s13_post0_numerator, %s13_post0_denominator : f32
        %s13_post0_flipped = arith.mulf %s13_post0_quotient, %c_minus_one : f32
        %s13_post0 = arith.select %s13_post0_negative, %s13_post0_flipped, %s13_post0_quotient : f32
        %s13_post1 = arith.mulf %s13_post0, %c_two : f32
        memref.store %s13_post1, %output[%s13_index] : memref<16777216xf32>
        %s14_conv_bias_value = memref.load %conv_bias[%channel_14] : memref<64xf32>
        %s14_bias_value = memref.load %bias[%channel_14] : memref<64xf32>
        %s14_offset = arith.muli %channel_14, %columns : index
        %s14_index = arith.addi %column_base, %s14_offset : index
        %s14_x = memref.load %input[%s14_index] : memref<16777216xf32>
        %s14_pre0 = arith.divf %s14_x, %c_n32 : f32
        %s14_pre1 = arith.addf %s14_pre0, %s14_conv_bias_value : f32
        %s14_pre2 = arith.addf %s14_pre1, %s14_bias_value : f32
        %s14_shifted = arith.subf %s14_pre2, %maximum : f32
        %s14_e = math.exp %s14_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s14_y = arith.divf %s14_e, %sum : f32
        %s14_post0_negative = arith.cmpf ogt, %c_zero, %s14_y : f32
        %s14_post0_doubled = arith.mulf %s14_y, %c_two : f32
        %s14_post0_negated = arith.mulf %s14_y, %c_minus_two : f32
        %s14_post0_argument = arith.select %s14_post0_negative, %s14_post0_doubled, %s14_post0_negated : f32
        %s14_post0_exp = math.exp %s14_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s14_post0_numerator = arith.subf %c_one, %s14_post0_exp : f32
        %s14_post0_denominator = arith.addf %c_one, %s14_post0_exp : f32
        %s14_post0_quotient = arith.divf %s14_post0_numerator, %s14_post0_denominator : f32
        %s14_post0_flipped = arith.mulf %s14_post0_quotient, %c_minus_one : f32
        %s14_post0 = arith.select %s14_post0_negative, %s14_post0_flipped, %s14_post0_quotient : f32
        %s14_post1 = arith.mulf %s14_post0, %c_two : f32
        memref.store %s14_post1, %output[%s14_index] : memref<16777216xf32>
        %s15_conv_bias_value = memref.load %conv_bias[%channel_15] : memref<64xf32>
        %s15_bias_value = memref.load %bias[%channel_15] : memref<64xf32>
        %s15_offset = arith.muli %channel_15, %columns : index
        %s15_index = arith.addi %column_base, %s15_offset : index
        %s15_x = memref.load %input[%s15_index] : memref<16777216xf32>
        %s15_pre0 = arith.divf %s15_x, %c_n32 : f32
        %s15_pre1 = arith.addf %s15_pre0, %s15_conv_bias_value : f32
        %s15_pre2 = arith.addf %s15_pre1, %s15_bias_value : f32
        %s15_shifted = arith.subf %s15_pre2, %maximum : f32
        %s15_e = math.exp %s15_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s15_y = arith.divf %s15_e, %sum : f32
        %s15_post0_negative = arith.cmpf ogt, %c_zero, %s15_y : f32
        %s15_post0_doubled = arith.mulf %s15_y, %c_two : f32
        %s15_post0_negated = arith.mulf %s15_y, %c_minus_two : f32
        %s15_post0_argument = arith.select %s15_post0_negative, %s15_post0_doubled, %s15_post0_negated : f32
        %s15_post0_exp = math.exp %s15_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s15_post0_numerator = arith.subf %c_one, %s15_post0_exp : f32
        %s15_post0_denominator = arith.addf %c_one, %s15_post0_exp : f32
        %s15_post0_quotient = arith.divf %s15_post0_numerator, %s15_post0_denominator : f32
        %s15_post0_flipped = arith.mulf %s15_post0_quotient, %c_minus_one : f32
        %s15_post0 = arith.select %s15_post0_negative, %s15_post0_flipped, %s15_post0_quotient : f32
        %s15_post1 = arith.mulf %s15_post0, %c_two : f32
        memref.store %s15_post1, %output[%s15_index] : memref<16777216xf32>
        %s16_conv_bias_value = memref.load %conv_bias[%channel_16] : memref<64xf32>
        %s16_bias_value = memref.load %bias[%channel_16] : memref<64xf32>
        %s16_offset = arith.muli %channel_16, %columns : index
        %s16_index = arith.addi %column_base, %s16_offset : index
        %s16_x = memref.load %input[%s16_index] : memref<16777216xf32>
        %s16_pre0 = arith.divf %s16_x, %c_n32 : f32
        %s16_pre1 = arith.addf %s16_pre0, %s16_conv_bias_value : f32
        %s16_pre2 = arith.addf %s16_pre1, %s16_bias_value : f32
        %s16_shifted = arith.subf %s16_pre2, %maximum : f32
        %s16_e = math.exp %s16_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s16_y = arith.divf %s16_e, %sum : f32
        %s16_post0_negative = arith.cmpf ogt, %c_zero, %s16_y : f32
        %s16_post0_doubled = arith.mulf %s16_y, %c_two : f32
        %s16_post0_negated = arith.mulf %s16_y, %c_minus_two : f32
        %s16_post0_argument = arith.select %s16_post0_negative, %s16_post0_doubled, %s16_post0_negated : f32
        %s16_post0_exp = math.exp %s16_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s16_post0_numerator = arith.subf %c_one, %s16_post0_exp : f32
        %s16_post0_denominator = arith.addf %c_one, %s16_post0_exp : f32
        %s16_post0_quotient = arith.divf %s16_post0_numerator, %s16_post0_denominator : f32
        %s16_post0_flipped = arith.mulf %s16_post0_quotient, %c_minus_one : f32
        %s16_post0 = arith.select %s16_post0_negative, %s16_post0_flipped, %s16_post0_quotient : f32
        %s16_post1 = arith.mulf %s16_post0, %c_two : f32
        memref.store %s16_post1, %output[%s16_index] : memref<16777216xf32>
        %s17_conv_bias_value = memref.load %conv_bias[%channel_17] : memref<64xf32>
        %s17_bias_value = memref.load %bias[%channel_17] : memref<64xf32>
        %s17_offset = arith.muli %channel_17, %columns : index
        %s17_index = arith.addi %column_base, %s17_offset : index
        %s17_x = memref.load %input[%s17_index] : memref<16777216xf32>
        %s17_pre0 = arith.divf %s17_x, %c_n32 : f32
        %s17_pre1 = arith.addf %s17_pre0, %s17_conv_bias_value : f32
        %s17_pre2 = arith.addf %s17_pre1, %s17_bias_value : f32
        %s17_shifted = arith.subf %s17_pre2, %maximum : f32
        %s17_e = math.exp %s17_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s17_y = arith.divf %s17_e, %sum : f32
        %s17_post0_negative = arith.cmpf ogt, %c_zero, %s17_y : f32
        %s17_post0_doubled = arith.mulf %s17_y, %c_two : f32
        %s17_post0_negated = arith.mulf %s17_y, %c_minus_two : f32
        %s17_post0_argument = arith.select %s17_post0_negative, %s17_post0_doubled, %s17_post0_negated : f32
        %s17_post0_exp = math.exp %s17_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s17_post0_numerator = arith.subf %c_one, %s17_post0_exp : f32
        %s17_post0_denominator = arith.addf %c_one, %s17_post0_exp : f32
        %s17_post0_quotient = arith.divf %s17_post0_numerator, %s17_post0_denominator : f32
        %s17_post0_flipped = arith.mulf %s17_post0_quotient, %c_minus_one : f32
        %s17_post0 = arith.select %s17_post0_negative, %s17_post0_flipped, %s17_post0_quotient : f32
        %s17_post1 = arith.mulf %s17_post0, %c_two : f32
        memref.store %s17_post1, %output[%s17_index] : memref<16777216xf32>
        %s18_conv_bias_value = memref.load %conv_bias[%channel_18] : memref<64xf32>
        %s18_bias_value = memref.load %bias[%channel_18] : memref<64xf32>
        %s18_offset = arith.muli %channel_18, %columns : index
        %s18_index = arith.addi %column_base, %s18_offset : index
        %s18_x = memref.load %input[%s18_index] : memref<16777216xf32>
        %s18_pre0 = arith.divf %s18_x, %c_n32 : f32
        %s18_pre1 = arith.addf %s18_pre0, %s18_conv_bias_value : f32
        %s18_pre2 = arith.addf %s18_pre1, %s18_bias_value : f32
        %s18_shifted = arith.subf %s18_pre2, %maximum : f32
        %s18_e = math.exp %s18_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s18_y = arith.divf %s18_e, %sum : f32
        %s18_post0_negative = arith.cmpf ogt, %c_zero, %s18_y : f32
        %s18_post0_doubled = arith.mulf %s18_y, %c_two : f32
        %s18_post0_negated = arith.mulf %s18_y, %c_minus_two : f32
        %s18_post0_argument = arith.select %s18_post0_negative, %s18_post0_doubled, %s18_post0_negated : f32
        %s18_post0_exp = math.exp %s18_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s18_post0_numerator = arith.subf %c_one, %s18_post0_exp : f32
        %s18_post0_denominator = arith.addf %c_one, %s18_post0_exp : f32
        %s18_post0_quotient = arith.divf %s18_post0_numerator, %s18_post0_denominator : f32
        %s18_post0_flipped = arith.mulf %s18_post0_quotient, %c_minus_one : f32
        %s18_post0 = arith.select %s18_post0_negative, %s18_post0_flipped, %s18_post0_quotient : f32
        %s18_post1 = arith.mulf %s18_post0, %c_two : f32
        memref.store %s18_post1, %output[%s18_index] : memref<16777216xf32>
        %s19_conv_bias_value = memref.load %conv_bias[%channel_19] : memref<64xf32>
        %s19_bias_value = memref.load %bias[%channel_19] : memref<64xf32>
        %s19_offset = arith.muli %channel_19, %columns : index
        %s19_index = arith.addi %column_base, %s19_offset : index
        %s19_x = memref.load %input[%s19_index] : memref<16777216xf32>
        %s19_pre0 = arith.divf %s19_x, %c_n32 : f32
        %s19_pre1 = arith.addf %s19_pre0, %s19_conv_bias_value : f32
        %s19_pre2 = arith.addf %s19_pre1, %s19_bias_value : f32
        %s19_shifted = arith.subf %s19_pre2, %maximum : f32
        %s19_e = math.exp %s19_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s19_y = arith.divf %s19_e, %sum : f32
        %s19_post0_negative = arith.cmpf ogt, %c_zero, %s19_y : f32
        %s19_post0_doubled = arith.mulf %s19_y, %c_two : f32
        %s19_post0_negated = arith.mulf %s19_y, %c_minus_two : f32
        %s19_post0_argument = arith.select %s19_post0_negative, %s19_post0_doubled, %s19_post0_negated : f32
        %s19_post0_exp = math.exp %s19_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s19_post0_numerator = arith.subf %c_one, %s19_post0_exp : f32
        %s19_post0_denominator = arith.addf %c_one, %s19_post0_exp : f32
        %s19_post0_quotient = arith.divf %s19_post0_numerator, %s19_post0_denominator : f32
        %s19_post0_flipped = arith.mulf %s19_post0_quotient, %c_minus_one : f32
        %s19_post0 = arith.select %s19_post0_negative, %s19_post0_flipped, %s19_post0_quotient : f32
        %s19_post1 = arith.mulf %s19_post0, %c_two : f32
        memref.store %s19_post1, %output[%s19_index] : memref<16777216xf32>
        %s20_conv_bias_value = memref.load %conv_bias[%channel_20] : memref<64xf32>
        %s20_bias_value = memref.load %bias[%channel_20] : memref<64xf32>
        %s20_offset = arith.muli %channel_20, %columns : index
        %s20_index = arith.addi %column_base, %s20_offset : index
        %s20_x = memref.load %input[%s20_index] : memref<16777216xf32>
        %s20_pre0 = arith.divf %s20_x, %c_n32 : f32
        %s20_pre1 = arith.addf %s20_pre0, %s20_conv_bias_value : f32
        %s20_pre2 = arith.addf %s20_pre1, %s20_bias_value : f32
        %s20_shifted = arith.subf %s20_pre2, %maximum : f32
        %s20_e = math.exp %s20_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s20_y = arith.divf %s20_e, %sum : f32
        %s20_post0_negative = arith.cmpf ogt, %c_zero, %s20_y : f32
        %s20_post0_doubled = arith.mulf %s20_y, %c_two : f32
        %s20_post0_negated = arith.mulf %s20_y, %c_minus_two : f32
        %s20_post0_argument = arith.select %s20_post0_negative, %s20_post0_doubled, %s20_post0_negated : f32
        %s20_post0_exp = math.exp %s20_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s20_post0_numerator = arith.subf %c_one, %s20_post0_exp : f32
        %s20_post0_denominator = arith.addf %c_one, %s20_post0_exp : f32
        %s20_post0_quotient = arith.divf %s20_post0_numerator, %s20_post0_denominator : f32
        %s20_post0_flipped = arith.mulf %s20_post0_quotient, %c_minus_one : f32
        %s20_post0 = arith.select %s20_post0_negative, %s20_post0_flipped, %s20_post0_quotient : f32
        %s20_post1 = arith.mulf %s20_post0, %c_two : f32
        memref.store %s20_post1, %output[%s20_index] : memref<16777216xf32>
        %s21_conv_bias_value = memref.load %conv_bias[%channel_21] : memref<64xf32>
        %s21_bias_value = memref.load %bias[%channel_21] : memref<64xf32>
        %s21_offset = arith.muli %channel_21, %columns : index
        %s21_index = arith.addi %column_base, %s21_offset : index
        %s21_x = memref.load %input[%s21_index] : memref<16777216xf32>
        %s21_pre0 = arith.divf %s21_x, %c_n32 : f32
        %s21_pre1 = arith.addf %s21_pre0, %s21_conv_bias_value : f32
        %s21_pre2 = arith.addf %s21_pre1, %s21_bias_value : f32
        %s21_shifted = arith.subf %s21_pre2, %maximum : f32
        %s21_e = math.exp %s21_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s21_y = arith.divf %s21_e, %sum : f32
        %s21_post0_negative = arith.cmpf ogt, %c_zero, %s21_y : f32
        %s21_post0_doubled = arith.mulf %s21_y, %c_two : f32
        %s21_post0_negated = arith.mulf %s21_y, %c_minus_two : f32
        %s21_post0_argument = arith.select %s21_post0_negative, %s21_post0_doubled, %s21_post0_negated : f32
        %s21_post0_exp = math.exp %s21_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s21_post0_numerator = arith.subf %c_one, %s21_post0_exp : f32
        %s21_post0_denominator = arith.addf %c_one, %s21_post0_exp : f32
        %s21_post0_quotient = arith.divf %s21_post0_numerator, %s21_post0_denominator : f32
        %s21_post0_flipped = arith.mulf %s21_post0_quotient, %c_minus_one : f32
        %s21_post0 = arith.select %s21_post0_negative, %s21_post0_flipped, %s21_post0_quotient : f32
        %s21_post1 = arith.mulf %s21_post0, %c_two : f32
        memref.store %s21_post1, %output[%s21_index] : memref<16777216xf32>
        %s22_conv_bias_value = memref.load %conv_bias[%channel_22] : memref<64xf32>
        %s22_bias_value = memref.load %bias[%channel_22] : memref<64xf32>
        %s22_offset = arith.muli %channel_22, %columns : index
        %s22_index = arith.addi %column_base, %s22_offset : index
        %s22_x = memref.load %input[%s22_index] : memref<16777216xf32>
        %s22_pre0 = arith.divf %s22_x, %c_n32 : f32
        %s22_pre1 = arith.addf %s22_pre0, %s22_conv_bias_value : f32
        %s22_pre2 = arith.addf %s22_pre1, %s22_bias_value : f32
        %s22_shifted = arith.subf %s22_pre2, %maximum : f32
        %s22_e = math.exp %s22_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s22_y = arith.divf %s22_e, %sum : f32
        %s22_post0_negative = arith.cmpf ogt, %c_zero, %s22_y : f32
        %s22_post0_doubled = arith.mulf %s22_y, %c_two : f32
        %s22_post0_negated = arith.mulf %s22_y, %c_minus_two : f32
        %s22_post0_argument = arith.select %s22_post0_negative, %s22_post0_doubled, %s22_post0_negated : f32
        %s22_post0_exp = math.exp %s22_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s22_post0_numerator = arith.subf %c_one, %s22_post0_exp : f32
        %s22_post0_denominator = arith.addf %c_one, %s22_post0_exp : f32
        %s22_post0_quotient = arith.divf %s22_post0_numerator, %s22_post0_denominator : f32
        %s22_post0_flipped = arith.mulf %s22_post0_quotient, %c_minus_one : f32
        %s22_post0 = arith.select %s22_post0_negative, %s22_post0_flipped, %s22_post0_quotient : f32
        %s22_post1 = arith.mulf %s22_post0, %c_two : f32
        memref.store %s22_post1, %output[%s22_index] : memref<16777216xf32>
        %s23_conv_bias_value = memref.load %conv_bias[%channel_23] : memref<64xf32>
        %s23_bias_value = memref.load %bias[%channel_23] : memref<64xf32>
        %s23_offset = arith.muli %channel_23, %columns : index
        %s23_index = arith.addi %column_base, %s23_offset : index
        %s23_x = memref.load %input[%s23_index] : memref<16777216xf32>
        %s23_pre0 = arith.divf %s23_x, %c_n32 : f32
        %s23_pre1 = arith.addf %s23_pre0, %s23_conv_bias_value : f32
        %s23_pre2 = arith.addf %s23_pre1, %s23_bias_value : f32
        %s23_shifted = arith.subf %s23_pre2, %maximum : f32
        %s23_e = math.exp %s23_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s23_y = arith.divf %s23_e, %sum : f32
        %s23_post0_negative = arith.cmpf ogt, %c_zero, %s23_y : f32
        %s23_post0_doubled = arith.mulf %s23_y, %c_two : f32
        %s23_post0_negated = arith.mulf %s23_y, %c_minus_two : f32
        %s23_post0_argument = arith.select %s23_post0_negative, %s23_post0_doubled, %s23_post0_negated : f32
        %s23_post0_exp = math.exp %s23_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s23_post0_numerator = arith.subf %c_one, %s23_post0_exp : f32
        %s23_post0_denominator = arith.addf %c_one, %s23_post0_exp : f32
        %s23_post0_quotient = arith.divf %s23_post0_numerator, %s23_post0_denominator : f32
        %s23_post0_flipped = arith.mulf %s23_post0_quotient, %c_minus_one : f32
        %s23_post0 = arith.select %s23_post0_negative, %s23_post0_flipped, %s23_post0_quotient : f32
        %s23_post1 = arith.mulf %s23_post0, %c_two : f32
        memref.store %s23_post1, %output[%s23_index] : memref<16777216xf32>
        %s24_conv_bias_value = memref.load %conv_bias[%channel_24] : memref<64xf32>
        %s24_bias_value = memref.load %bias[%channel_24] : memref<64xf32>
        %s24_offset = arith.muli %channel_24, %columns : index
        %s24_index = arith.addi %column_base, %s24_offset : index
        %s24_x = memref.load %input[%s24_index] : memref<16777216xf32>
        %s24_pre0 = arith.divf %s24_x, %c_n32 : f32
        %s24_pre1 = arith.addf %s24_pre0, %s24_conv_bias_value : f32
        %s24_pre2 = arith.addf %s24_pre1, %s24_bias_value : f32
        %s24_shifted = arith.subf %s24_pre2, %maximum : f32
        %s24_e = math.exp %s24_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s24_y = arith.divf %s24_e, %sum : f32
        %s24_post0_negative = arith.cmpf ogt, %c_zero, %s24_y : f32
        %s24_post0_doubled = arith.mulf %s24_y, %c_two : f32
        %s24_post0_negated = arith.mulf %s24_y, %c_minus_two : f32
        %s24_post0_argument = arith.select %s24_post0_negative, %s24_post0_doubled, %s24_post0_negated : f32
        %s24_post0_exp = math.exp %s24_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s24_post0_numerator = arith.subf %c_one, %s24_post0_exp : f32
        %s24_post0_denominator = arith.addf %c_one, %s24_post0_exp : f32
        %s24_post0_quotient = arith.divf %s24_post0_numerator, %s24_post0_denominator : f32
        %s24_post0_flipped = arith.mulf %s24_post0_quotient, %c_minus_one : f32
        %s24_post0 = arith.select %s24_post0_negative, %s24_post0_flipped, %s24_post0_quotient : f32
        %s24_post1 = arith.mulf %s24_post0, %c_two : f32
        memref.store %s24_post1, %output[%s24_index] : memref<16777216xf32>
        %s25_conv_bias_value = memref.load %conv_bias[%channel_25] : memref<64xf32>
        %s25_bias_value = memref.load %bias[%channel_25] : memref<64xf32>
        %s25_offset = arith.muli %channel_25, %columns : index
        %s25_index = arith.addi %column_base, %s25_offset : index
        %s25_x = memref.load %input[%s25_index] : memref<16777216xf32>
        %s25_pre0 = arith.divf %s25_x, %c_n32 : f32
        %s25_pre1 = arith.addf %s25_pre0, %s25_conv_bias_value : f32
        %s25_pre2 = arith.addf %s25_pre1, %s25_bias_value : f32
        %s25_shifted = arith.subf %s25_pre2, %maximum : f32
        %s25_e = math.exp %s25_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s25_y = arith.divf %s25_e, %sum : f32
        %s25_post0_negative = arith.cmpf ogt, %c_zero, %s25_y : f32
        %s25_post0_doubled = arith.mulf %s25_y, %c_two : f32
        %s25_post0_negated = arith.mulf %s25_y, %c_minus_two : f32
        %s25_post0_argument = arith.select %s25_post0_negative, %s25_post0_doubled, %s25_post0_negated : f32
        %s25_post0_exp = math.exp %s25_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s25_post0_numerator = arith.subf %c_one, %s25_post0_exp : f32
        %s25_post0_denominator = arith.addf %c_one, %s25_post0_exp : f32
        %s25_post0_quotient = arith.divf %s25_post0_numerator, %s25_post0_denominator : f32
        %s25_post0_flipped = arith.mulf %s25_post0_quotient, %c_minus_one : f32
        %s25_post0 = arith.select %s25_post0_negative, %s25_post0_flipped, %s25_post0_quotient : f32
        %s25_post1 = arith.mulf %s25_post0, %c_two : f32
        memref.store %s25_post1, %output[%s25_index] : memref<16777216xf32>
        %s26_conv_bias_value = memref.load %conv_bias[%channel_26] : memref<64xf32>
        %s26_bias_value = memref.load %bias[%channel_26] : memref<64xf32>
        %s26_offset = arith.muli %channel_26, %columns : index
        %s26_index = arith.addi %column_base, %s26_offset : index
        %s26_x = memref.load %input[%s26_index] : memref<16777216xf32>
        %s26_pre0 = arith.divf %s26_x, %c_n32 : f32
        %s26_pre1 = arith.addf %s26_pre0, %s26_conv_bias_value : f32
        %s26_pre2 = arith.addf %s26_pre1, %s26_bias_value : f32
        %s26_shifted = arith.subf %s26_pre2, %maximum : f32
        %s26_e = math.exp %s26_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s26_y = arith.divf %s26_e, %sum : f32
        %s26_post0_negative = arith.cmpf ogt, %c_zero, %s26_y : f32
        %s26_post0_doubled = arith.mulf %s26_y, %c_two : f32
        %s26_post0_negated = arith.mulf %s26_y, %c_minus_two : f32
        %s26_post0_argument = arith.select %s26_post0_negative, %s26_post0_doubled, %s26_post0_negated : f32
        %s26_post0_exp = math.exp %s26_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s26_post0_numerator = arith.subf %c_one, %s26_post0_exp : f32
        %s26_post0_denominator = arith.addf %c_one, %s26_post0_exp : f32
        %s26_post0_quotient = arith.divf %s26_post0_numerator, %s26_post0_denominator : f32
        %s26_post0_flipped = arith.mulf %s26_post0_quotient, %c_minus_one : f32
        %s26_post0 = arith.select %s26_post0_negative, %s26_post0_flipped, %s26_post0_quotient : f32
        %s26_post1 = arith.mulf %s26_post0, %c_two : f32
        memref.store %s26_post1, %output[%s26_index] : memref<16777216xf32>
        %s27_conv_bias_value = memref.load %conv_bias[%channel_27] : memref<64xf32>
        %s27_bias_value = memref.load %bias[%channel_27] : memref<64xf32>
        %s27_offset = arith.muli %channel_27, %columns : index
        %s27_index = arith.addi %column_base, %s27_offset : index
        %s27_x = memref.load %input[%s27_index] : memref<16777216xf32>
        %s27_pre0 = arith.divf %s27_x, %c_n32 : f32
        %s27_pre1 = arith.addf %s27_pre0, %s27_conv_bias_value : f32
        %s27_pre2 = arith.addf %s27_pre1, %s27_bias_value : f32
        %s27_shifted = arith.subf %s27_pre2, %maximum : f32
        %s27_e = math.exp %s27_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s27_y = arith.divf %s27_e, %sum : f32
        %s27_post0_negative = arith.cmpf ogt, %c_zero, %s27_y : f32
        %s27_post0_doubled = arith.mulf %s27_y, %c_two : f32
        %s27_post0_negated = arith.mulf %s27_y, %c_minus_two : f32
        %s27_post0_argument = arith.select %s27_post0_negative, %s27_post0_doubled, %s27_post0_negated : f32
        %s27_post0_exp = math.exp %s27_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s27_post0_numerator = arith.subf %c_one, %s27_post0_exp : f32
        %s27_post0_denominator = arith.addf %c_one, %s27_post0_exp : f32
        %s27_post0_quotient = arith.divf %s27_post0_numerator, %s27_post0_denominator : f32
        %s27_post0_flipped = arith.mulf %s27_post0_quotient, %c_minus_one : f32
        %s27_post0 = arith.select %s27_post0_negative, %s27_post0_flipped, %s27_post0_quotient : f32
        %s27_post1 = arith.mulf %s27_post0, %c_two : f32
        memref.store %s27_post1, %output[%s27_index] : memref<16777216xf32>
        %s28_conv_bias_value = memref.load %conv_bias[%channel_28] : memref<64xf32>
        %s28_bias_value = memref.load %bias[%channel_28] : memref<64xf32>
        %s28_offset = arith.muli %channel_28, %columns : index
        %s28_index = arith.addi %column_base, %s28_offset : index
        %s28_x = memref.load %input[%s28_index] : memref<16777216xf32>
        %s28_pre0 = arith.divf %s28_x, %c_n32 : f32
        %s28_pre1 = arith.addf %s28_pre0, %s28_conv_bias_value : f32
        %s28_pre2 = arith.addf %s28_pre1, %s28_bias_value : f32
        %s28_shifted = arith.subf %s28_pre2, %maximum : f32
        %s28_e = math.exp %s28_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s28_y = arith.divf %s28_e, %sum : f32
        %s28_post0_negative = arith.cmpf ogt, %c_zero, %s28_y : f32
        %s28_post0_doubled = arith.mulf %s28_y, %c_two : f32
        %s28_post0_negated = arith.mulf %s28_y, %c_minus_two : f32
        %s28_post0_argument = arith.select %s28_post0_negative, %s28_post0_doubled, %s28_post0_negated : f32
        %s28_post0_exp = math.exp %s28_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s28_post0_numerator = arith.subf %c_one, %s28_post0_exp : f32
        %s28_post0_denominator = arith.addf %c_one, %s28_post0_exp : f32
        %s28_post0_quotient = arith.divf %s28_post0_numerator, %s28_post0_denominator : f32
        %s28_post0_flipped = arith.mulf %s28_post0_quotient, %c_minus_one : f32
        %s28_post0 = arith.select %s28_post0_negative, %s28_post0_flipped, %s28_post0_quotient : f32
        %s28_post1 = arith.mulf %s28_post0, %c_two : f32
        memref.store %s28_post1, %output[%s28_index] : memref<16777216xf32>
        %s29_conv_bias_value = memref.load %conv_bias[%channel_29] : memref<64xf32>
        %s29_bias_value = memref.load %bias[%channel_29] : memref<64xf32>
        %s29_offset = arith.muli %channel_29, %columns : index
        %s29_index = arith.addi %column_base, %s29_offset : index
        %s29_x = memref.load %input[%s29_index] : memref<16777216xf32>
        %s29_pre0 = arith.divf %s29_x, %c_n32 : f32
        %s29_pre1 = arith.addf %s29_pre0, %s29_conv_bias_value : f32
        %s29_pre2 = arith.addf %s29_pre1, %s29_bias_value : f32
        %s29_shifted = arith.subf %s29_pre2, %maximum : f32
        %s29_e = math.exp %s29_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s29_y = arith.divf %s29_e, %sum : f32
        %s29_post0_negative = arith.cmpf ogt, %c_zero, %s29_y : f32
        %s29_post0_doubled = arith.mulf %s29_y, %c_two : f32
        %s29_post0_negated = arith.mulf %s29_y, %c_minus_two : f32
        %s29_post0_argument = arith.select %s29_post0_negative, %s29_post0_doubled, %s29_post0_negated : f32
        %s29_post0_exp = math.exp %s29_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s29_post0_numerator = arith.subf %c_one, %s29_post0_exp : f32
        %s29_post0_denominator = arith.addf %c_one, %s29_post0_exp : f32
        %s29_post0_quotient = arith.divf %s29_post0_numerator, %s29_post0_denominator : f32
        %s29_post0_flipped = arith.mulf %s29_post0_quotient, %c_minus_one : f32
        %s29_post0 = arith.select %s29_post0_negative, %s29_post0_flipped, %s29_post0_quotient : f32
        %s29_post1 = arith.mulf %s29_post0, %c_two : f32
        memref.store %s29_post1, %output[%s29_index] : memref<16777216xf32>
        %s30_conv_bias_value = memref.load %conv_bias[%channel_30] : memref<64xf32>
        %s30_bias_value = memref.load %bias[%channel_30] : memref<64xf32>
        %s30_offset = arith.muli %channel_30, %columns : index
        %s30_index = arith.addi %column_base, %s30_offset : index
        %s30_x = memref.load %input[%s30_index] : memref<16777216xf32>
        %s30_pre0 = arith.divf %s30_x, %c_n32 : f32
        %s30_pre1 = arith.addf %s30_pre0, %s30_conv_bias_value : f32
        %s30_pre2 = arith.addf %s30_pre1, %s30_bias_value : f32
        %s30_shifted = arith.subf %s30_pre2, %maximum : f32
        %s30_e = math.exp %s30_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s30_y = arith.divf %s30_e, %sum : f32
        %s30_post0_negative = arith.cmpf ogt, %c_zero, %s30_y : f32
        %s30_post0_doubled = arith.mulf %s30_y, %c_two : f32
        %s30_post0_negated = arith.mulf %s30_y, %c_minus_two : f32
        %s30_post0_argument = arith.select %s30_post0_negative, %s30_post0_doubled, %s30_post0_negated : f32
        %s30_post0_exp = math.exp %s30_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s30_post0_numerator = arith.subf %c_one, %s30_post0_exp : f32
        %s30_post0_denominator = arith.addf %c_one, %s30_post0_exp : f32
        %s30_post0_quotient = arith.divf %s30_post0_numerator, %s30_post0_denominator : f32
        %s30_post0_flipped = arith.mulf %s30_post0_quotient, %c_minus_one : f32
        %s30_post0 = arith.select %s30_post0_negative, %s30_post0_flipped, %s30_post0_quotient : f32
        %s30_post1 = arith.mulf %s30_post0, %c_two : f32
        memref.store %s30_post1, %output[%s30_index] : memref<16777216xf32>
        %s31_conv_bias_value = memref.load %conv_bias[%channel_31] : memref<64xf32>
        %s31_bias_value = memref.load %bias[%channel_31] : memref<64xf32>
        %s31_offset = arith.muli %channel_31, %columns : index
        %s31_index = arith.addi %column_base, %s31_offset : index
        %s31_x = memref.load %input[%s31_index] : memref<16777216xf32>
        %s31_pre0 = arith.divf %s31_x, %c_n32 : f32
        %s31_pre1 = arith.addf %s31_pre0, %s31_conv_bias_value : f32
        %s31_pre2 = arith.addf %s31_pre1, %s31_bias_value : f32
        %s31_shifted = arith.subf %s31_pre2, %maximum : f32
        %s31_e = math.exp %s31_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s31_y = arith.divf %s31_e, %sum : f32
        %s31_post0_negative = arith.cmpf ogt, %c_zero, %s31_y : f32
        %s31_post0_doubled = arith.mulf %s31_y, %c_two : f32
        %s31_post0_negated = arith.mulf %s31_y, %c_minus_two : f32
        %s31_post0_argument = arith.select %s31_post0_negative, %s31_post0_doubled, %s31_post0_negated : f32
        %s31_post0_exp = math.exp %s31_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s31_post0_numerator = arith.subf %c_one, %s31_post0_exp : f32
        %s31_post0_denominator = arith.addf %c_one, %s31_post0_exp : f32
        %s31_post0_quotient = arith.divf %s31_post0_numerator, %s31_post0_denominator : f32
        %s31_post0_flipped = arith.mulf %s31_post0_quotient, %c_minus_one : f32
        %s31_post0 = arith.select %s31_post0_negative, %s31_post0_flipped, %s31_post0_quotient : f32
        %s31_post1 = arith.mulf %s31_post0, %c_two : f32
        memref.store %s31_post1, %output[%s31_index] : memref<16777216xf32>
        %s32_conv_bias_value = memref.load %conv_bias[%channel_32] : memref<64xf32>
        %s32_bias_value = memref.load %bias[%channel_32] : memref<64xf32>
        %s32_offset = arith.muli %channel_32, %columns : index
        %s32_index = arith.addi %column_base, %s32_offset : index
        %s32_x = memref.load %input[%s32_index] : memref<16777216xf32>
        %s32_pre0 = arith.divf %s32_x, %c_n32 : f32
        %s32_pre1 = arith.addf %s32_pre0, %s32_conv_bias_value : f32
        %s32_pre2 = arith.addf %s32_pre1, %s32_bias_value : f32
        %s32_shifted = arith.subf %s32_pre2, %maximum : f32
        %s32_e = math.exp %s32_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s32_y = arith.divf %s32_e, %sum : f32
        %s32_post0_negative = arith.cmpf ogt, %c_zero, %s32_y : f32
        %s32_post0_doubled = arith.mulf %s32_y, %c_two : f32
        %s32_post0_negated = arith.mulf %s32_y, %c_minus_two : f32
        %s32_post0_argument = arith.select %s32_post0_negative, %s32_post0_doubled, %s32_post0_negated : f32
        %s32_post0_exp = math.exp %s32_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s32_post0_numerator = arith.subf %c_one, %s32_post0_exp : f32
        %s32_post0_denominator = arith.addf %c_one, %s32_post0_exp : f32
        %s32_post0_quotient = arith.divf %s32_post0_numerator, %s32_post0_denominator : f32
        %s32_post0_flipped = arith.mulf %s32_post0_quotient, %c_minus_one : f32
        %s32_post0 = arith.select %s32_post0_negative, %s32_post0_flipped, %s32_post0_quotient : f32
        %s32_post1 = arith.mulf %s32_post0, %c_two : f32
        memref.store %s32_post1, %output[%s32_index] : memref<16777216xf32>
        %s33_conv_bias_value = memref.load %conv_bias[%channel_33] : memref<64xf32>
        %s33_bias_value = memref.load %bias[%channel_33] : memref<64xf32>
        %s33_offset = arith.muli %channel_33, %columns : index
        %s33_index = arith.addi %column_base, %s33_offset : index
        %s33_x = memref.load %input[%s33_index] : memref<16777216xf32>
        %s33_pre0 = arith.divf %s33_x, %c_n32 : f32
        %s33_pre1 = arith.addf %s33_pre0, %s33_conv_bias_value : f32
        %s33_pre2 = arith.addf %s33_pre1, %s33_bias_value : f32
        %s33_shifted = arith.subf %s33_pre2, %maximum : f32
        %s33_e = math.exp %s33_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s33_y = arith.divf %s33_e, %sum : f32
        %s33_post0_negative = arith.cmpf ogt, %c_zero, %s33_y : f32
        %s33_post0_doubled = arith.mulf %s33_y, %c_two : f32
        %s33_post0_negated = arith.mulf %s33_y, %c_minus_two : f32
        %s33_post0_argument = arith.select %s33_post0_negative, %s33_post0_doubled, %s33_post0_negated : f32
        %s33_post0_exp = math.exp %s33_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s33_post0_numerator = arith.subf %c_one, %s33_post0_exp : f32
        %s33_post0_denominator = arith.addf %c_one, %s33_post0_exp : f32
        %s33_post0_quotient = arith.divf %s33_post0_numerator, %s33_post0_denominator : f32
        %s33_post0_flipped = arith.mulf %s33_post0_quotient, %c_minus_one : f32
        %s33_post0 = arith.select %s33_post0_negative, %s33_post0_flipped, %s33_post0_quotient : f32
        %s33_post1 = arith.mulf %s33_post0, %c_two : f32
        memref.store %s33_post1, %output[%s33_index] : memref<16777216xf32>
        %s34_conv_bias_value = memref.load %conv_bias[%channel_34] : memref<64xf32>
        %s34_bias_value = memref.load %bias[%channel_34] : memref<64xf32>
        %s34_offset = arith.muli %channel_34, %columns : index
        %s34_index = arith.addi %column_base, %s34_offset : index
        %s34_x = memref.load %input[%s34_index] : memref<16777216xf32>
        %s34_pre0 = arith.divf %s34_x, %c_n32 : f32
        %s34_pre1 = arith.addf %s34_pre0, %s34_conv_bias_value : f32
        %s34_pre2 = arith.addf %s34_pre1, %s34_bias_value : f32
        %s34_shifted = arith.subf %s34_pre2, %maximum : f32
        %s34_e = math.exp %s34_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s34_y = arith.divf %s34_e, %sum : f32
        %s34_post0_negative = arith.cmpf ogt, %c_zero, %s34_y : f32
        %s34_post0_doubled = arith.mulf %s34_y, %c_two : f32
        %s34_post0_negated = arith.mulf %s34_y, %c_minus_two : f32
        %s34_post0_argument = arith.select %s34_post0_negative, %s34_post0_doubled, %s34_post0_negated : f32
        %s34_post0_exp = math.exp %s34_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s34_post0_numerator = arith.subf %c_one, %s34_post0_exp : f32
        %s34_post0_denominator = arith.addf %c_one, %s34_post0_exp : f32
        %s34_post0_quotient = arith.divf %s34_post0_numerator, %s34_post0_denominator : f32
        %s34_post0_flipped = arith.mulf %s34_post0_quotient, %c_minus_one : f32
        %s34_post0 = arith.select %s34_post0_negative, %s34_post0_flipped, %s34_post0_quotient : f32
        %s34_post1 = arith.mulf %s34_post0, %c_two : f32
        memref.store %s34_post1, %output[%s34_index] : memref<16777216xf32>
        %s35_conv_bias_value = memref.load %conv_bias[%channel_35] : memref<64xf32>
        %s35_bias_value = memref.load %bias[%channel_35] : memref<64xf32>
        %s35_offset = arith.muli %channel_35, %columns : index
        %s35_index = arith.addi %column_base, %s35_offset : index
        %s35_x = memref.load %input[%s35_index] : memref<16777216xf32>
        %s35_pre0 = arith.divf %s35_x, %c_n32 : f32
        %s35_pre1 = arith.addf %s35_pre0, %s35_conv_bias_value : f32
        %s35_pre2 = arith.addf %s35_pre1, %s35_bias_value : f32
        %s35_shifted = arith.subf %s35_pre2, %maximum : f32
        %s35_e = math.exp %s35_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s35_y = arith.divf %s35_e, %sum : f32
        %s35_post0_negative = arith.cmpf ogt, %c_zero, %s35_y : f32
        %s35_post0_doubled = arith.mulf %s35_y, %c_two : f32
        %s35_post0_negated = arith.mulf %s35_y, %c_minus_two : f32
        %s35_post0_argument = arith.select %s35_post0_negative, %s35_post0_doubled, %s35_post0_negated : f32
        %s35_post0_exp = math.exp %s35_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s35_post0_numerator = arith.subf %c_one, %s35_post0_exp : f32
        %s35_post0_denominator = arith.addf %c_one, %s35_post0_exp : f32
        %s35_post0_quotient = arith.divf %s35_post0_numerator, %s35_post0_denominator : f32
        %s35_post0_flipped = arith.mulf %s35_post0_quotient, %c_minus_one : f32
        %s35_post0 = arith.select %s35_post0_negative, %s35_post0_flipped, %s35_post0_quotient : f32
        %s35_post1 = arith.mulf %s35_post0, %c_two : f32
        memref.store %s35_post1, %output[%s35_index] : memref<16777216xf32>
        %s36_conv_bias_value = memref.load %conv_bias[%channel_36] : memref<64xf32>
        %s36_bias_value = memref.load %bias[%channel_36] : memref<64xf32>
        %s36_offset = arith.muli %channel_36, %columns : index
        %s36_index = arith.addi %column_base, %s36_offset : index
        %s36_x = memref.load %input[%s36_index] : memref<16777216xf32>
        %s36_pre0 = arith.divf %s36_x, %c_n32 : f32
        %s36_pre1 = arith.addf %s36_pre0, %s36_conv_bias_value : f32
        %s36_pre2 = arith.addf %s36_pre1, %s36_bias_value : f32
        %s36_shifted = arith.subf %s36_pre2, %maximum : f32
        %s36_e = math.exp %s36_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s36_y = arith.divf %s36_e, %sum : f32
        %s36_post0_negative = arith.cmpf ogt, %c_zero, %s36_y : f32
        %s36_post0_doubled = arith.mulf %s36_y, %c_two : f32
        %s36_post0_negated = arith.mulf %s36_y, %c_minus_two : f32
        %s36_post0_argument = arith.select %s36_post0_negative, %s36_post0_doubled, %s36_post0_negated : f32
        %s36_post0_exp = math.exp %s36_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s36_post0_numerator = arith.subf %c_one, %s36_post0_exp : f32
        %s36_post0_denominator = arith.addf %c_one, %s36_post0_exp : f32
        %s36_post0_quotient = arith.divf %s36_post0_numerator, %s36_post0_denominator : f32
        %s36_post0_flipped = arith.mulf %s36_post0_quotient, %c_minus_one : f32
        %s36_post0 = arith.select %s36_post0_negative, %s36_post0_flipped, %s36_post0_quotient : f32
        %s36_post1 = arith.mulf %s36_post0, %c_two : f32
        memref.store %s36_post1, %output[%s36_index] : memref<16777216xf32>
        %s37_conv_bias_value = memref.load %conv_bias[%channel_37] : memref<64xf32>
        %s37_bias_value = memref.load %bias[%channel_37] : memref<64xf32>
        %s37_offset = arith.muli %channel_37, %columns : index
        %s37_index = arith.addi %column_base, %s37_offset : index
        %s37_x = memref.load %input[%s37_index] : memref<16777216xf32>
        %s37_pre0 = arith.divf %s37_x, %c_n32 : f32
        %s37_pre1 = arith.addf %s37_pre0, %s37_conv_bias_value : f32
        %s37_pre2 = arith.addf %s37_pre1, %s37_bias_value : f32
        %s37_shifted = arith.subf %s37_pre2, %maximum : f32
        %s37_e = math.exp %s37_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s37_y = arith.divf %s37_e, %sum : f32
        %s37_post0_negative = arith.cmpf ogt, %c_zero, %s37_y : f32
        %s37_post0_doubled = arith.mulf %s37_y, %c_two : f32
        %s37_post0_negated = arith.mulf %s37_y, %c_minus_two : f32
        %s37_post0_argument = arith.select %s37_post0_negative, %s37_post0_doubled, %s37_post0_negated : f32
        %s37_post0_exp = math.exp %s37_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s37_post0_numerator = arith.subf %c_one, %s37_post0_exp : f32
        %s37_post0_denominator = arith.addf %c_one, %s37_post0_exp : f32
        %s37_post0_quotient = arith.divf %s37_post0_numerator, %s37_post0_denominator : f32
        %s37_post0_flipped = arith.mulf %s37_post0_quotient, %c_minus_one : f32
        %s37_post0 = arith.select %s37_post0_negative, %s37_post0_flipped, %s37_post0_quotient : f32
        %s37_post1 = arith.mulf %s37_post0, %c_two : f32
        memref.store %s37_post1, %output[%s37_index] : memref<16777216xf32>
        %s38_conv_bias_value = memref.load %conv_bias[%channel_38] : memref<64xf32>
        %s38_bias_value = memref.load %bias[%channel_38] : memref<64xf32>
        %s38_offset = arith.muli %channel_38, %columns : index
        %s38_index = arith.addi %column_base, %s38_offset : index
        %s38_x = memref.load %input[%s38_index] : memref<16777216xf32>
        %s38_pre0 = arith.divf %s38_x, %c_n32 : f32
        %s38_pre1 = arith.addf %s38_pre0, %s38_conv_bias_value : f32
        %s38_pre2 = arith.addf %s38_pre1, %s38_bias_value : f32
        %s38_shifted = arith.subf %s38_pre2, %maximum : f32
        %s38_e = math.exp %s38_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s38_y = arith.divf %s38_e, %sum : f32
        %s38_post0_negative = arith.cmpf ogt, %c_zero, %s38_y : f32
        %s38_post0_doubled = arith.mulf %s38_y, %c_two : f32
        %s38_post0_negated = arith.mulf %s38_y, %c_minus_two : f32
        %s38_post0_argument = arith.select %s38_post0_negative, %s38_post0_doubled, %s38_post0_negated : f32
        %s38_post0_exp = math.exp %s38_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s38_post0_numerator = arith.subf %c_one, %s38_post0_exp : f32
        %s38_post0_denominator = arith.addf %c_one, %s38_post0_exp : f32
        %s38_post0_quotient = arith.divf %s38_post0_numerator, %s38_post0_denominator : f32
        %s38_post0_flipped = arith.mulf %s38_post0_quotient, %c_minus_one : f32
        %s38_post0 = arith.select %s38_post0_negative, %s38_post0_flipped, %s38_post0_quotient : f32
        %s38_post1 = arith.mulf %s38_post0, %c_two : f32
        memref.store %s38_post1, %output[%s38_index] : memref<16777216xf32>
        %s39_conv_bias_value = memref.load %conv_bias[%channel_39] : memref<64xf32>
        %s39_bias_value = memref.load %bias[%channel_39] : memref<64xf32>
        %s39_offset = arith.muli %channel_39, %columns : index
        %s39_index = arith.addi %column_base, %s39_offset : index
        %s39_x = memref.load %input[%s39_index] : memref<16777216xf32>
        %s39_pre0 = arith.divf %s39_x, %c_n32 : f32
        %s39_pre1 = arith.addf %s39_pre0, %s39_conv_bias_value : f32
        %s39_pre2 = arith.addf %s39_pre1, %s39_bias_value : f32
        %s39_shifted = arith.subf %s39_pre2, %maximum : f32
        %s39_e = math.exp %s39_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s39_y = arith.divf %s39_e, %sum : f32
        %s39_post0_negative = arith.cmpf ogt, %c_zero, %s39_y : f32
        %s39_post0_doubled = arith.mulf %s39_y, %c_two : f32
        %s39_post0_negated = arith.mulf %s39_y, %c_minus_two : f32
        %s39_post0_argument = arith.select %s39_post0_negative, %s39_post0_doubled, %s39_post0_negated : f32
        %s39_post0_exp = math.exp %s39_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s39_post0_numerator = arith.subf %c_one, %s39_post0_exp : f32
        %s39_post0_denominator = arith.addf %c_one, %s39_post0_exp : f32
        %s39_post0_quotient = arith.divf %s39_post0_numerator, %s39_post0_denominator : f32
        %s39_post0_flipped = arith.mulf %s39_post0_quotient, %c_minus_one : f32
        %s39_post0 = arith.select %s39_post0_negative, %s39_post0_flipped, %s39_post0_quotient : f32
        %s39_post1 = arith.mulf %s39_post0, %c_two : f32
        memref.store %s39_post1, %output[%s39_index] : memref<16777216xf32>
        %s40_conv_bias_value = memref.load %conv_bias[%channel_40] : memref<64xf32>
        %s40_bias_value = memref.load %bias[%channel_40] : memref<64xf32>
        %s40_offset = arith.muli %channel_40, %columns : index
        %s40_index = arith.addi %column_base, %s40_offset : index
        %s40_x = memref.load %input[%s40_index] : memref<16777216xf32>
        %s40_pre0 = arith.divf %s40_x, %c_n32 : f32
        %s40_pre1 = arith.addf %s40_pre0, %s40_conv_bias_value : f32
        %s40_pre2 = arith.addf %s40_pre1, %s40_bias_value : f32
        %s40_shifted = arith.subf %s40_pre2, %maximum : f32
        %s40_e = math.exp %s40_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s40_y = arith.divf %s40_e, %sum : f32
        %s40_post0_negative = arith.cmpf ogt, %c_zero, %s40_y : f32
        %s40_post0_doubled = arith.mulf %s40_y, %c_two : f32
        %s40_post0_negated = arith.mulf %s40_y, %c_minus_two : f32
        %s40_post0_argument = arith.select %s40_post0_negative, %s40_post0_doubled, %s40_post0_negated : f32
        %s40_post0_exp = math.exp %s40_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s40_post0_numerator = arith.subf %c_one, %s40_post0_exp : f32
        %s40_post0_denominator = arith.addf %c_one, %s40_post0_exp : f32
        %s40_post0_quotient = arith.divf %s40_post0_numerator, %s40_post0_denominator : f32
        %s40_post0_flipped = arith.mulf %s40_post0_quotient, %c_minus_one : f32
        %s40_post0 = arith.select %s40_post0_negative, %s40_post0_flipped, %s40_post0_quotient : f32
        %s40_post1 = arith.mulf %s40_post0, %c_two : f32
        memref.store %s40_post1, %output[%s40_index] : memref<16777216xf32>
        %s41_conv_bias_value = memref.load %conv_bias[%channel_41] : memref<64xf32>
        %s41_bias_value = memref.load %bias[%channel_41] : memref<64xf32>
        %s41_offset = arith.muli %channel_41, %columns : index
        %s41_index = arith.addi %column_base, %s41_offset : index
        %s41_x = memref.load %input[%s41_index] : memref<16777216xf32>
        %s41_pre0 = arith.divf %s41_x, %c_n32 : f32
        %s41_pre1 = arith.addf %s41_pre0, %s41_conv_bias_value : f32
        %s41_pre2 = arith.addf %s41_pre1, %s41_bias_value : f32
        %s41_shifted = arith.subf %s41_pre2, %maximum : f32
        %s41_e = math.exp %s41_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s41_y = arith.divf %s41_e, %sum : f32
        %s41_post0_negative = arith.cmpf ogt, %c_zero, %s41_y : f32
        %s41_post0_doubled = arith.mulf %s41_y, %c_two : f32
        %s41_post0_negated = arith.mulf %s41_y, %c_minus_two : f32
        %s41_post0_argument = arith.select %s41_post0_negative, %s41_post0_doubled, %s41_post0_negated : f32
        %s41_post0_exp = math.exp %s41_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s41_post0_numerator = arith.subf %c_one, %s41_post0_exp : f32
        %s41_post0_denominator = arith.addf %c_one, %s41_post0_exp : f32
        %s41_post0_quotient = arith.divf %s41_post0_numerator, %s41_post0_denominator : f32
        %s41_post0_flipped = arith.mulf %s41_post0_quotient, %c_minus_one : f32
        %s41_post0 = arith.select %s41_post0_negative, %s41_post0_flipped, %s41_post0_quotient : f32
        %s41_post1 = arith.mulf %s41_post0, %c_two : f32
        memref.store %s41_post1, %output[%s41_index] : memref<16777216xf32>
        %s42_conv_bias_value = memref.load %conv_bias[%channel_42] : memref<64xf32>
        %s42_bias_value = memref.load %bias[%channel_42] : memref<64xf32>
        %s42_offset = arith.muli %channel_42, %columns : index
        %s42_index = arith.addi %column_base, %s42_offset : index
        %s42_x = memref.load %input[%s42_index] : memref<16777216xf32>
        %s42_pre0 = arith.divf %s42_x, %c_n32 : f32
        %s42_pre1 = arith.addf %s42_pre0, %s42_conv_bias_value : f32
        %s42_pre2 = arith.addf %s42_pre1, %s42_bias_value : f32
        %s42_shifted = arith.subf %s42_pre2, %maximum : f32
        %s42_e = math.exp %s42_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s42_y = arith.divf %s42_e, %sum : f32
        %s42_post0_negative = arith.cmpf ogt, %c_zero, %s42_y : f32
        %s42_post0_doubled = arith.mulf %s42_y, %c_two : f32
        %s42_post0_negated = arith.mulf %s42_y, %c_minus_two : f32
        %s42_post0_argument = arith.select %s42_post0_negative, %s42_post0_doubled, %s42_post0_negated : f32
        %s42_post0_exp = math.exp %s42_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s42_post0_numerator = arith.subf %c_one, %s42_post0_exp : f32
        %s42_post0_denominator = arith.addf %c_one, %s42_post0_exp : f32
        %s42_post0_quotient = arith.divf %s42_post0_numerator, %s42_post0_denominator : f32
        %s42_post0_flipped = arith.mulf %s42_post0_quotient, %c_minus_one : f32
        %s42_post0 = arith.select %s42_post0_negative, %s42_post0_flipped, %s42_post0_quotient : f32
        %s42_post1 = arith.mulf %s42_post0, %c_two : f32
        memref.store %s42_post1, %output[%s42_index] : memref<16777216xf32>
        %s43_conv_bias_value = memref.load %conv_bias[%channel_43] : memref<64xf32>
        %s43_bias_value = memref.load %bias[%channel_43] : memref<64xf32>
        %s43_offset = arith.muli %channel_43, %columns : index
        %s43_index = arith.addi %column_base, %s43_offset : index
        %s43_x = memref.load %input[%s43_index] : memref<16777216xf32>
        %s43_pre0 = arith.divf %s43_x, %c_n32 : f32
        %s43_pre1 = arith.addf %s43_pre0, %s43_conv_bias_value : f32
        %s43_pre2 = arith.addf %s43_pre1, %s43_bias_value : f32
        %s43_shifted = arith.subf %s43_pre2, %maximum : f32
        %s43_e = math.exp %s43_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s43_y = arith.divf %s43_e, %sum : f32
        %s43_post0_negative = arith.cmpf ogt, %c_zero, %s43_y : f32
        %s43_post0_doubled = arith.mulf %s43_y, %c_two : f32
        %s43_post0_negated = arith.mulf %s43_y, %c_minus_two : f32
        %s43_post0_argument = arith.select %s43_post0_negative, %s43_post0_doubled, %s43_post0_negated : f32
        %s43_post0_exp = math.exp %s43_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s43_post0_numerator = arith.subf %c_one, %s43_post0_exp : f32
        %s43_post0_denominator = arith.addf %c_one, %s43_post0_exp : f32
        %s43_post0_quotient = arith.divf %s43_post0_numerator, %s43_post0_denominator : f32
        %s43_post0_flipped = arith.mulf %s43_post0_quotient, %c_minus_one : f32
        %s43_post0 = arith.select %s43_post0_negative, %s43_post0_flipped, %s43_post0_quotient : f32
        %s43_post1 = arith.mulf %s43_post0, %c_two : f32
        memref.store %s43_post1, %output[%s43_index] : memref<16777216xf32>
        %s44_conv_bias_value = memref.load %conv_bias[%channel_44] : memref<64xf32>
        %s44_bias_value = memref.load %bias[%channel_44] : memref<64xf32>
        %s44_offset = arith.muli %channel_44, %columns : index
        %s44_index = arith.addi %column_base, %s44_offset : index
        %s44_x = memref.load %input[%s44_index] : memref<16777216xf32>
        %s44_pre0 = arith.divf %s44_x, %c_n32 : f32
        %s44_pre1 = arith.addf %s44_pre0, %s44_conv_bias_value : f32
        %s44_pre2 = arith.addf %s44_pre1, %s44_bias_value : f32
        %s44_shifted = arith.subf %s44_pre2, %maximum : f32
        %s44_e = math.exp %s44_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s44_y = arith.divf %s44_e, %sum : f32
        %s44_post0_negative = arith.cmpf ogt, %c_zero, %s44_y : f32
        %s44_post0_doubled = arith.mulf %s44_y, %c_two : f32
        %s44_post0_negated = arith.mulf %s44_y, %c_minus_two : f32
        %s44_post0_argument = arith.select %s44_post0_negative, %s44_post0_doubled, %s44_post0_negated : f32
        %s44_post0_exp = math.exp %s44_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s44_post0_numerator = arith.subf %c_one, %s44_post0_exp : f32
        %s44_post0_denominator = arith.addf %c_one, %s44_post0_exp : f32
        %s44_post0_quotient = arith.divf %s44_post0_numerator, %s44_post0_denominator : f32
        %s44_post0_flipped = arith.mulf %s44_post0_quotient, %c_minus_one : f32
        %s44_post0 = arith.select %s44_post0_negative, %s44_post0_flipped, %s44_post0_quotient : f32
        %s44_post1 = arith.mulf %s44_post0, %c_two : f32
        memref.store %s44_post1, %output[%s44_index] : memref<16777216xf32>
        %s45_conv_bias_value = memref.load %conv_bias[%channel_45] : memref<64xf32>
        %s45_bias_value = memref.load %bias[%channel_45] : memref<64xf32>
        %s45_offset = arith.muli %channel_45, %columns : index
        %s45_index = arith.addi %column_base, %s45_offset : index
        %s45_x = memref.load %input[%s45_index] : memref<16777216xf32>
        %s45_pre0 = arith.divf %s45_x, %c_n32 : f32
        %s45_pre1 = arith.addf %s45_pre0, %s45_conv_bias_value : f32
        %s45_pre2 = arith.addf %s45_pre1, %s45_bias_value : f32
        %s45_shifted = arith.subf %s45_pre2, %maximum : f32
        %s45_e = math.exp %s45_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s45_y = arith.divf %s45_e, %sum : f32
        %s45_post0_negative = arith.cmpf ogt, %c_zero, %s45_y : f32
        %s45_post0_doubled = arith.mulf %s45_y, %c_two : f32
        %s45_post0_negated = arith.mulf %s45_y, %c_minus_two : f32
        %s45_post0_argument = arith.select %s45_post0_negative, %s45_post0_doubled, %s45_post0_negated : f32
        %s45_post0_exp = math.exp %s45_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s45_post0_numerator = arith.subf %c_one, %s45_post0_exp : f32
        %s45_post0_denominator = arith.addf %c_one, %s45_post0_exp : f32
        %s45_post0_quotient = arith.divf %s45_post0_numerator, %s45_post0_denominator : f32
        %s45_post0_flipped = arith.mulf %s45_post0_quotient, %c_minus_one : f32
        %s45_post0 = arith.select %s45_post0_negative, %s45_post0_flipped, %s45_post0_quotient : f32
        %s45_post1 = arith.mulf %s45_post0, %c_two : f32
        memref.store %s45_post1, %output[%s45_index] : memref<16777216xf32>
        %s46_conv_bias_value = memref.load %conv_bias[%channel_46] : memref<64xf32>
        %s46_bias_value = memref.load %bias[%channel_46] : memref<64xf32>
        %s46_offset = arith.muli %channel_46, %columns : index
        %s46_index = arith.addi %column_base, %s46_offset : index
        %s46_x = memref.load %input[%s46_index] : memref<16777216xf32>
        %s46_pre0 = arith.divf %s46_x, %c_n32 : f32
        %s46_pre1 = arith.addf %s46_pre0, %s46_conv_bias_value : f32
        %s46_pre2 = arith.addf %s46_pre1, %s46_bias_value : f32
        %s46_shifted = arith.subf %s46_pre2, %maximum : f32
        %s46_e = math.exp %s46_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s46_y = arith.divf %s46_e, %sum : f32
        %s46_post0_negative = arith.cmpf ogt, %c_zero, %s46_y : f32
        %s46_post0_doubled = arith.mulf %s46_y, %c_two : f32
        %s46_post0_negated = arith.mulf %s46_y, %c_minus_two : f32
        %s46_post0_argument = arith.select %s46_post0_negative, %s46_post0_doubled, %s46_post0_negated : f32
        %s46_post0_exp = math.exp %s46_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s46_post0_numerator = arith.subf %c_one, %s46_post0_exp : f32
        %s46_post0_denominator = arith.addf %c_one, %s46_post0_exp : f32
        %s46_post0_quotient = arith.divf %s46_post0_numerator, %s46_post0_denominator : f32
        %s46_post0_flipped = arith.mulf %s46_post0_quotient, %c_minus_one : f32
        %s46_post0 = arith.select %s46_post0_negative, %s46_post0_flipped, %s46_post0_quotient : f32
        %s46_post1 = arith.mulf %s46_post0, %c_two : f32
        memref.store %s46_post1, %output[%s46_index] : memref<16777216xf32>
        %s47_conv_bias_value = memref.load %conv_bias[%channel_47] : memref<64xf32>
        %s47_bias_value = memref.load %bias[%channel_47] : memref<64xf32>
        %s47_offset = arith.muli %channel_47, %columns : index
        %s47_index = arith.addi %column_base, %s47_offset : index
        %s47_x = memref.load %input[%s47_index] : memref<16777216xf32>
        %s47_pre0 = arith.divf %s47_x, %c_n32 : f32
        %s47_pre1 = arith.addf %s47_pre0, %s47_conv_bias_value : f32
        %s47_pre2 = arith.addf %s47_pre1, %s47_bias_value : f32
        %s47_shifted = arith.subf %s47_pre2, %maximum : f32
        %s47_e = math.exp %s47_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s47_y = arith.divf %s47_e, %sum : f32
        %s47_post0_negative = arith.cmpf ogt, %c_zero, %s47_y : f32
        %s47_post0_doubled = arith.mulf %s47_y, %c_two : f32
        %s47_post0_negated = arith.mulf %s47_y, %c_minus_two : f32
        %s47_post0_argument = arith.select %s47_post0_negative, %s47_post0_doubled, %s47_post0_negated : f32
        %s47_post0_exp = math.exp %s47_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s47_post0_numerator = arith.subf %c_one, %s47_post0_exp : f32
        %s47_post0_denominator = arith.addf %c_one, %s47_post0_exp : f32
        %s47_post0_quotient = arith.divf %s47_post0_numerator, %s47_post0_denominator : f32
        %s47_post0_flipped = arith.mulf %s47_post0_quotient, %c_minus_one : f32
        %s47_post0 = arith.select %s47_post0_negative, %s47_post0_flipped, %s47_post0_quotient : f32
        %s47_post1 = arith.mulf %s47_post0, %c_two : f32
        memref.store %s47_post1, %output[%s47_index] : memref<16777216xf32>
        %s48_conv_bias_value = memref.load %conv_bias[%channel_48] : memref<64xf32>
        %s48_bias_value = memref.load %bias[%channel_48] : memref<64xf32>
        %s48_offset = arith.muli %channel_48, %columns : index
        %s48_index = arith.addi %column_base, %s48_offset : index
        %s48_x = memref.load %input[%s48_index] : memref<16777216xf32>
        %s48_pre0 = arith.divf %s48_x, %c_n32 : f32
        %s48_pre1 = arith.addf %s48_pre0, %s48_conv_bias_value : f32
        %s48_pre2 = arith.addf %s48_pre1, %s48_bias_value : f32
        %s48_shifted = arith.subf %s48_pre2, %maximum : f32
        %s48_e = math.exp %s48_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s48_y = arith.divf %s48_e, %sum : f32
        %s48_post0_negative = arith.cmpf ogt, %c_zero, %s48_y : f32
        %s48_post0_doubled = arith.mulf %s48_y, %c_two : f32
        %s48_post0_negated = arith.mulf %s48_y, %c_minus_two : f32
        %s48_post0_argument = arith.select %s48_post0_negative, %s48_post0_doubled, %s48_post0_negated : f32
        %s48_post0_exp = math.exp %s48_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s48_post0_numerator = arith.subf %c_one, %s48_post0_exp : f32
        %s48_post0_denominator = arith.addf %c_one, %s48_post0_exp : f32
        %s48_post0_quotient = arith.divf %s48_post0_numerator, %s48_post0_denominator : f32
        %s48_post0_flipped = arith.mulf %s48_post0_quotient, %c_minus_one : f32
        %s48_post0 = arith.select %s48_post0_negative, %s48_post0_flipped, %s48_post0_quotient : f32
        %s48_post1 = arith.mulf %s48_post0, %c_two : f32
        memref.store %s48_post1, %output[%s48_index] : memref<16777216xf32>
        %s49_conv_bias_value = memref.load %conv_bias[%channel_49] : memref<64xf32>
        %s49_bias_value = memref.load %bias[%channel_49] : memref<64xf32>
        %s49_offset = arith.muli %channel_49, %columns : index
        %s49_index = arith.addi %column_base, %s49_offset : index
        %s49_x = memref.load %input[%s49_index] : memref<16777216xf32>
        %s49_pre0 = arith.divf %s49_x, %c_n32 : f32
        %s49_pre1 = arith.addf %s49_pre0, %s49_conv_bias_value : f32
        %s49_pre2 = arith.addf %s49_pre1, %s49_bias_value : f32
        %s49_shifted = arith.subf %s49_pre2, %maximum : f32
        %s49_e = math.exp %s49_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s49_y = arith.divf %s49_e, %sum : f32
        %s49_post0_negative = arith.cmpf ogt, %c_zero, %s49_y : f32
        %s49_post0_doubled = arith.mulf %s49_y, %c_two : f32
        %s49_post0_negated = arith.mulf %s49_y, %c_minus_two : f32
        %s49_post0_argument = arith.select %s49_post0_negative, %s49_post0_doubled, %s49_post0_negated : f32
        %s49_post0_exp = math.exp %s49_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s49_post0_numerator = arith.subf %c_one, %s49_post0_exp : f32
        %s49_post0_denominator = arith.addf %c_one, %s49_post0_exp : f32
        %s49_post0_quotient = arith.divf %s49_post0_numerator, %s49_post0_denominator : f32
        %s49_post0_flipped = arith.mulf %s49_post0_quotient, %c_minus_one : f32
        %s49_post0 = arith.select %s49_post0_negative, %s49_post0_flipped, %s49_post0_quotient : f32
        %s49_post1 = arith.mulf %s49_post0, %c_two : f32
        memref.store %s49_post1, %output[%s49_index] : memref<16777216xf32>
        %s50_conv_bias_value = memref.load %conv_bias[%channel_50] : memref<64xf32>
        %s50_bias_value = memref.load %bias[%channel_50] : memref<64xf32>
        %s50_offset = arith.muli %channel_50, %columns : index
        %s50_index = arith.addi %column_base, %s50_offset : index
        %s50_x = memref.load %input[%s50_index] : memref<16777216xf32>
        %s50_pre0 = arith.divf %s50_x, %c_n32 : f32
        %s50_pre1 = arith.addf %s50_pre0, %s50_conv_bias_value : f32
        %s50_pre2 = arith.addf %s50_pre1, %s50_bias_value : f32
        %s50_shifted = arith.subf %s50_pre2, %maximum : f32
        %s50_e = math.exp %s50_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s50_y = arith.divf %s50_e, %sum : f32
        %s50_post0_negative = arith.cmpf ogt, %c_zero, %s50_y : f32
        %s50_post0_doubled = arith.mulf %s50_y, %c_two : f32
        %s50_post0_negated = arith.mulf %s50_y, %c_minus_two : f32
        %s50_post0_argument = arith.select %s50_post0_negative, %s50_post0_doubled, %s50_post0_negated : f32
        %s50_post0_exp = math.exp %s50_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s50_post0_numerator = arith.subf %c_one, %s50_post0_exp : f32
        %s50_post0_denominator = arith.addf %c_one, %s50_post0_exp : f32
        %s50_post0_quotient = arith.divf %s50_post0_numerator, %s50_post0_denominator : f32
        %s50_post0_flipped = arith.mulf %s50_post0_quotient, %c_minus_one : f32
        %s50_post0 = arith.select %s50_post0_negative, %s50_post0_flipped, %s50_post0_quotient : f32
        %s50_post1 = arith.mulf %s50_post0, %c_two : f32
        memref.store %s50_post1, %output[%s50_index] : memref<16777216xf32>
        %s51_conv_bias_value = memref.load %conv_bias[%channel_51] : memref<64xf32>
        %s51_bias_value = memref.load %bias[%channel_51] : memref<64xf32>
        %s51_offset = arith.muli %channel_51, %columns : index
        %s51_index = arith.addi %column_base, %s51_offset : index
        %s51_x = memref.load %input[%s51_index] : memref<16777216xf32>
        %s51_pre0 = arith.divf %s51_x, %c_n32 : f32
        %s51_pre1 = arith.addf %s51_pre0, %s51_conv_bias_value : f32
        %s51_pre2 = arith.addf %s51_pre1, %s51_bias_value : f32
        %s51_shifted = arith.subf %s51_pre2, %maximum : f32
        %s51_e = math.exp %s51_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s51_y = arith.divf %s51_e, %sum : f32
        %s51_post0_negative = arith.cmpf ogt, %c_zero, %s51_y : f32
        %s51_post0_doubled = arith.mulf %s51_y, %c_two : f32
        %s51_post0_negated = arith.mulf %s51_y, %c_minus_two : f32
        %s51_post0_argument = arith.select %s51_post0_negative, %s51_post0_doubled, %s51_post0_negated : f32
        %s51_post0_exp = math.exp %s51_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s51_post0_numerator = arith.subf %c_one, %s51_post0_exp : f32
        %s51_post0_denominator = arith.addf %c_one, %s51_post0_exp : f32
        %s51_post0_quotient = arith.divf %s51_post0_numerator, %s51_post0_denominator : f32
        %s51_post0_flipped = arith.mulf %s51_post0_quotient, %c_minus_one : f32
        %s51_post0 = arith.select %s51_post0_negative, %s51_post0_flipped, %s51_post0_quotient : f32
        %s51_post1 = arith.mulf %s51_post0, %c_two : f32
        memref.store %s51_post1, %output[%s51_index] : memref<16777216xf32>
        %s52_conv_bias_value = memref.load %conv_bias[%channel_52] : memref<64xf32>
        %s52_bias_value = memref.load %bias[%channel_52] : memref<64xf32>
        %s52_offset = arith.muli %channel_52, %columns : index
        %s52_index = arith.addi %column_base, %s52_offset : index
        %s52_x = memref.load %input[%s52_index] : memref<16777216xf32>
        %s52_pre0 = arith.divf %s52_x, %c_n32 : f32
        %s52_pre1 = arith.addf %s52_pre0, %s52_conv_bias_value : f32
        %s52_pre2 = arith.addf %s52_pre1, %s52_bias_value : f32
        %s52_shifted = arith.subf %s52_pre2, %maximum : f32
        %s52_e = math.exp %s52_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s52_y = arith.divf %s52_e, %sum : f32
        %s52_post0_negative = arith.cmpf ogt, %c_zero, %s52_y : f32
        %s52_post0_doubled = arith.mulf %s52_y, %c_two : f32
        %s52_post0_negated = arith.mulf %s52_y, %c_minus_two : f32
        %s52_post0_argument = arith.select %s52_post0_negative, %s52_post0_doubled, %s52_post0_negated : f32
        %s52_post0_exp = math.exp %s52_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s52_post0_numerator = arith.subf %c_one, %s52_post0_exp : f32
        %s52_post0_denominator = arith.addf %c_one, %s52_post0_exp : f32
        %s52_post0_quotient = arith.divf %s52_post0_numerator, %s52_post0_denominator : f32
        %s52_post0_flipped = arith.mulf %s52_post0_quotient, %c_minus_one : f32
        %s52_post0 = arith.select %s52_post0_negative, %s52_post0_flipped, %s52_post0_quotient : f32
        %s52_post1 = arith.mulf %s52_post0, %c_two : f32
        memref.store %s52_post1, %output[%s52_index] : memref<16777216xf32>
        %s53_conv_bias_value = memref.load %conv_bias[%channel_53] : memref<64xf32>
        %s53_bias_value = memref.load %bias[%channel_53] : memref<64xf32>
        %s53_offset = arith.muli %channel_53, %columns : index
        %s53_index = arith.addi %column_base, %s53_offset : index
        %s53_x = memref.load %input[%s53_index] : memref<16777216xf32>
        %s53_pre0 = arith.divf %s53_x, %c_n32 : f32
        %s53_pre1 = arith.addf %s53_pre0, %s53_conv_bias_value : f32
        %s53_pre2 = arith.addf %s53_pre1, %s53_bias_value : f32
        %s53_shifted = arith.subf %s53_pre2, %maximum : f32
        %s53_e = math.exp %s53_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s53_y = arith.divf %s53_e, %sum : f32
        %s53_post0_negative = arith.cmpf ogt, %c_zero, %s53_y : f32
        %s53_post0_doubled = arith.mulf %s53_y, %c_two : f32
        %s53_post0_negated = arith.mulf %s53_y, %c_minus_two : f32
        %s53_post0_argument = arith.select %s53_post0_negative, %s53_post0_doubled, %s53_post0_negated : f32
        %s53_post0_exp = math.exp %s53_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s53_post0_numerator = arith.subf %c_one, %s53_post0_exp : f32
        %s53_post0_denominator = arith.addf %c_one, %s53_post0_exp : f32
        %s53_post0_quotient = arith.divf %s53_post0_numerator, %s53_post0_denominator : f32
        %s53_post0_flipped = arith.mulf %s53_post0_quotient, %c_minus_one : f32
        %s53_post0 = arith.select %s53_post0_negative, %s53_post0_flipped, %s53_post0_quotient : f32
        %s53_post1 = arith.mulf %s53_post0, %c_two : f32
        memref.store %s53_post1, %output[%s53_index] : memref<16777216xf32>
        %s54_conv_bias_value = memref.load %conv_bias[%channel_54] : memref<64xf32>
        %s54_bias_value = memref.load %bias[%channel_54] : memref<64xf32>
        %s54_offset = arith.muli %channel_54, %columns : index
        %s54_index = arith.addi %column_base, %s54_offset : index
        %s54_x = memref.load %input[%s54_index] : memref<16777216xf32>
        %s54_pre0 = arith.divf %s54_x, %c_n32 : f32
        %s54_pre1 = arith.addf %s54_pre0, %s54_conv_bias_value : f32
        %s54_pre2 = arith.addf %s54_pre1, %s54_bias_value : f32
        %s54_shifted = arith.subf %s54_pre2, %maximum : f32
        %s54_e = math.exp %s54_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s54_y = arith.divf %s54_e, %sum : f32
        %s54_post0_negative = arith.cmpf ogt, %c_zero, %s54_y : f32
        %s54_post0_doubled = arith.mulf %s54_y, %c_two : f32
        %s54_post0_negated = arith.mulf %s54_y, %c_minus_two : f32
        %s54_post0_argument = arith.select %s54_post0_negative, %s54_post0_doubled, %s54_post0_negated : f32
        %s54_post0_exp = math.exp %s54_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s54_post0_numerator = arith.subf %c_one, %s54_post0_exp : f32
        %s54_post0_denominator = arith.addf %c_one, %s54_post0_exp : f32
        %s54_post0_quotient = arith.divf %s54_post0_numerator, %s54_post0_denominator : f32
        %s54_post0_flipped = arith.mulf %s54_post0_quotient, %c_minus_one : f32
        %s54_post0 = arith.select %s54_post0_negative, %s54_post0_flipped, %s54_post0_quotient : f32
        %s54_post1 = arith.mulf %s54_post0, %c_two : f32
        memref.store %s54_post1, %output[%s54_index] : memref<16777216xf32>
        %s55_conv_bias_value = memref.load %conv_bias[%channel_55] : memref<64xf32>
        %s55_bias_value = memref.load %bias[%channel_55] : memref<64xf32>
        %s55_offset = arith.muli %channel_55, %columns : index
        %s55_index = arith.addi %column_base, %s55_offset : index
        %s55_x = memref.load %input[%s55_index] : memref<16777216xf32>
        %s55_pre0 = arith.divf %s55_x, %c_n32 : f32
        %s55_pre1 = arith.addf %s55_pre0, %s55_conv_bias_value : f32
        %s55_pre2 = arith.addf %s55_pre1, %s55_bias_value : f32
        %s55_shifted = arith.subf %s55_pre2, %maximum : f32
        %s55_e = math.exp %s55_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s55_y = arith.divf %s55_e, %sum : f32
        %s55_post0_negative = arith.cmpf ogt, %c_zero, %s55_y : f32
        %s55_post0_doubled = arith.mulf %s55_y, %c_two : f32
        %s55_post0_negated = arith.mulf %s55_y, %c_minus_two : f32
        %s55_post0_argument = arith.select %s55_post0_negative, %s55_post0_doubled, %s55_post0_negated : f32
        %s55_post0_exp = math.exp %s55_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s55_post0_numerator = arith.subf %c_one, %s55_post0_exp : f32
        %s55_post0_denominator = arith.addf %c_one, %s55_post0_exp : f32
        %s55_post0_quotient = arith.divf %s55_post0_numerator, %s55_post0_denominator : f32
        %s55_post0_flipped = arith.mulf %s55_post0_quotient, %c_minus_one : f32
        %s55_post0 = arith.select %s55_post0_negative, %s55_post0_flipped, %s55_post0_quotient : f32
        %s55_post1 = arith.mulf %s55_post0, %c_two : f32
        memref.store %s55_post1, %output[%s55_index] : memref<16777216xf32>
        %s56_conv_bias_value = memref.load %conv_bias[%channel_56] : memref<64xf32>
        %s56_bias_value = memref.load %bias[%channel_56] : memref<64xf32>
        %s56_offset = arith.muli %channel_56, %columns : index
        %s56_index = arith.addi %column_base, %s56_offset : index
        %s56_x = memref.load %input[%s56_index] : memref<16777216xf32>
        %s56_pre0 = arith.divf %s56_x, %c_n32 : f32
        %s56_pre1 = arith.addf %s56_pre0, %s56_conv_bias_value : f32
        %s56_pre2 = arith.addf %s56_pre1, %s56_bias_value : f32
        %s56_shifted = arith.subf %s56_pre2, %maximum : f32
        %s56_e = math.exp %s56_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s56_y = arith.divf %s56_e, %sum : f32
        %s56_post0_negative = arith.cmpf ogt, %c_zero, %s56_y : f32
        %s56_post0_doubled = arith.mulf %s56_y, %c_two : f32
        %s56_post0_negated = arith.mulf %s56_y, %c_minus_two : f32
        %s56_post0_argument = arith.select %s56_post0_negative, %s56_post0_doubled, %s56_post0_negated : f32
        %s56_post0_exp = math.exp %s56_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s56_post0_numerator = arith.subf %c_one, %s56_post0_exp : f32
        %s56_post0_denominator = arith.addf %c_one, %s56_post0_exp : f32
        %s56_post0_quotient = arith.divf %s56_post0_numerator, %s56_post0_denominator : f32
        %s56_post0_flipped = arith.mulf %s56_post0_quotient, %c_minus_one : f32
        %s56_post0 = arith.select %s56_post0_negative, %s56_post0_flipped, %s56_post0_quotient : f32
        %s56_post1 = arith.mulf %s56_post0, %c_two : f32
        memref.store %s56_post1, %output[%s56_index] : memref<16777216xf32>
        %s57_conv_bias_value = memref.load %conv_bias[%channel_57] : memref<64xf32>
        %s57_bias_value = memref.load %bias[%channel_57] : memref<64xf32>
        %s57_offset = arith.muli %channel_57, %columns : index
        %s57_index = arith.addi %column_base, %s57_offset : index
        %s57_x = memref.load %input[%s57_index] : memref<16777216xf32>
        %s57_pre0 = arith.divf %s57_x, %c_n32 : f32
        %s57_pre1 = arith.addf %s57_pre0, %s57_conv_bias_value : f32
        %s57_pre2 = arith.addf %s57_pre1, %s57_bias_value : f32
        %s57_shifted = arith.subf %s57_pre2, %maximum : f32
        %s57_e = math.exp %s57_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s57_y = arith.divf %s57_e, %sum : f32
        %s57_post0_negative = arith.cmpf ogt, %c_zero, %s57_y : f32
        %s57_post0_doubled = arith.mulf %s57_y, %c_two : f32
        %s57_post0_negated = arith.mulf %s57_y, %c_minus_two : f32
        %s57_post0_argument = arith.select %s57_post0_negative, %s57_post0_doubled, %s57_post0_negated : f32
        %s57_post0_exp = math.exp %s57_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s57_post0_numerator = arith.subf %c_one, %s57_post0_exp : f32
        %s57_post0_denominator = arith.addf %c_one, %s57_post0_exp : f32
        %s57_post0_quotient = arith.divf %s57_post0_numerator, %s57_post0_denominator : f32
        %s57_post0_flipped = arith.mulf %s57_post0_quotient, %c_minus_one : f32
        %s57_post0 = arith.select %s57_post0_negative, %s57_post0_flipped, %s57_post0_quotient : f32
        %s57_post1 = arith.mulf %s57_post0, %c_two : f32
        memref.store %s57_post1, %output[%s57_index] : memref<16777216xf32>
        %s58_conv_bias_value = memref.load %conv_bias[%channel_58] : memref<64xf32>
        %s58_bias_value = memref.load %bias[%channel_58] : memref<64xf32>
        %s58_offset = arith.muli %channel_58, %columns : index
        %s58_index = arith.addi %column_base, %s58_offset : index
        %s58_x = memref.load %input[%s58_index] : memref<16777216xf32>
        %s58_pre0 = arith.divf %s58_x, %c_n32 : f32
        %s58_pre1 = arith.addf %s58_pre0, %s58_conv_bias_value : f32
        %s58_pre2 = arith.addf %s58_pre1, %s58_bias_value : f32
        %s58_shifted = arith.subf %s58_pre2, %maximum : f32
        %s58_e = math.exp %s58_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s58_y = arith.divf %s58_e, %sum : f32
        %s58_post0_negative = arith.cmpf ogt, %c_zero, %s58_y : f32
        %s58_post0_doubled = arith.mulf %s58_y, %c_two : f32
        %s58_post0_negated = arith.mulf %s58_y, %c_minus_two : f32
        %s58_post0_argument = arith.select %s58_post0_negative, %s58_post0_doubled, %s58_post0_negated : f32
        %s58_post0_exp = math.exp %s58_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s58_post0_numerator = arith.subf %c_one, %s58_post0_exp : f32
        %s58_post0_denominator = arith.addf %c_one, %s58_post0_exp : f32
        %s58_post0_quotient = arith.divf %s58_post0_numerator, %s58_post0_denominator : f32
        %s58_post0_flipped = arith.mulf %s58_post0_quotient, %c_minus_one : f32
        %s58_post0 = arith.select %s58_post0_negative, %s58_post0_flipped, %s58_post0_quotient : f32
        %s58_post1 = arith.mulf %s58_post0, %c_two : f32
        memref.store %s58_post1, %output[%s58_index] : memref<16777216xf32>
        %s59_conv_bias_value = memref.load %conv_bias[%channel_59] : memref<64xf32>
        %s59_bias_value = memref.load %bias[%channel_59] : memref<64xf32>
        %s59_offset = arith.muli %channel_59, %columns : index
        %s59_index = arith.addi %column_base, %s59_offset : index
        %s59_x = memref.load %input[%s59_index] : memref<16777216xf32>
        %s59_pre0 = arith.divf %s59_x, %c_n32 : f32
        %s59_pre1 = arith.addf %s59_pre0, %s59_conv_bias_value : f32
        %s59_pre2 = arith.addf %s59_pre1, %s59_bias_value : f32
        %s59_shifted = arith.subf %s59_pre2, %maximum : f32
        %s59_e = math.exp %s59_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s59_y = arith.divf %s59_e, %sum : f32
        %s59_post0_negative = arith.cmpf ogt, %c_zero, %s59_y : f32
        %s59_post0_doubled = arith.mulf %s59_y, %c_two : f32
        %s59_post0_negated = arith.mulf %s59_y, %c_minus_two : f32
        %s59_post0_argument = arith.select %s59_post0_negative, %s59_post0_doubled, %s59_post0_negated : f32
        %s59_post0_exp = math.exp %s59_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s59_post0_numerator = arith.subf %c_one, %s59_post0_exp : f32
        %s59_post0_denominator = arith.addf %c_one, %s59_post0_exp : f32
        %s59_post0_quotient = arith.divf %s59_post0_numerator, %s59_post0_denominator : f32
        %s59_post0_flipped = arith.mulf %s59_post0_quotient, %c_minus_one : f32
        %s59_post0 = arith.select %s59_post0_negative, %s59_post0_flipped, %s59_post0_quotient : f32
        %s59_post1 = arith.mulf %s59_post0, %c_two : f32
        memref.store %s59_post1, %output[%s59_index] : memref<16777216xf32>
        %s60_conv_bias_value = memref.load %conv_bias[%channel_60] : memref<64xf32>
        %s60_bias_value = memref.load %bias[%channel_60] : memref<64xf32>
        %s60_offset = arith.muli %channel_60, %columns : index
        %s60_index = arith.addi %column_base, %s60_offset : index
        %s60_x = memref.load %input[%s60_index] : memref<16777216xf32>
        %s60_pre0 = arith.divf %s60_x, %c_n32 : f32
        %s60_pre1 = arith.addf %s60_pre0, %s60_conv_bias_value : f32
        %s60_pre2 = arith.addf %s60_pre1, %s60_bias_value : f32
        %s60_shifted = arith.subf %s60_pre2, %maximum : f32
        %s60_e = math.exp %s60_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s60_y = arith.divf %s60_e, %sum : f32
        %s60_post0_negative = arith.cmpf ogt, %c_zero, %s60_y : f32
        %s60_post0_doubled = arith.mulf %s60_y, %c_two : f32
        %s60_post0_negated = arith.mulf %s60_y, %c_minus_two : f32
        %s60_post0_argument = arith.select %s60_post0_negative, %s60_post0_doubled, %s60_post0_negated : f32
        %s60_post0_exp = math.exp %s60_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s60_post0_numerator = arith.subf %c_one, %s60_post0_exp : f32
        %s60_post0_denominator = arith.addf %c_one, %s60_post0_exp : f32
        %s60_post0_quotient = arith.divf %s60_post0_numerator, %s60_post0_denominator : f32
        %s60_post0_flipped = arith.mulf %s60_post0_quotient, %c_minus_one : f32
        %s60_post0 = arith.select %s60_post0_negative, %s60_post0_flipped, %s60_post0_quotient : f32
        %s60_post1 = arith.mulf %s60_post0, %c_two : f32
        memref.store %s60_post1, %output[%s60_index] : memref<16777216xf32>
        %s61_conv_bias_value = memref.load %conv_bias[%channel_61] : memref<64xf32>
        %s61_bias_value = memref.load %bias[%channel_61] : memref<64xf32>
        %s61_offset = arith.muli %channel_61, %columns : index
        %s61_index = arith.addi %column_base, %s61_offset : index
        %s61_x = memref.load %input[%s61_index] : memref<16777216xf32>
        %s61_pre0 = arith.divf %s61_x, %c_n32 : f32
        %s61_pre1 = arith.addf %s61_pre0, %s61_conv_bias_value : f32
        %s61_pre2 = arith.addf %s61_pre1, %s61_bias_value : f32
        %s61_shifted = arith.subf %s61_pre2, %maximum : f32
        %s61_e = math.exp %s61_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s61_y = arith.divf %s61_e, %sum : f32
        %s61_post0_negative = arith.cmpf ogt, %c_zero, %s61_y : f32
        %s61_post0_doubled = arith.mulf %s61_y, %c_two : f32
        %s61_post0_negated = arith.mulf %s61_y, %c_minus_two : f32
        %s61_post0_argument = arith.select %s61_post0_negative, %s61_post0_doubled, %s61_post0_negated : f32
        %s61_post0_exp = math.exp %s61_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s61_post0_numerator = arith.subf %c_one, %s61_post0_exp : f32
        %s61_post0_denominator = arith.addf %c_one, %s61_post0_exp : f32
        %s61_post0_quotient = arith.divf %s61_post0_numerator, %s61_post0_denominator : f32
        %s61_post0_flipped = arith.mulf %s61_post0_quotient, %c_minus_one : f32
        %s61_post0 = arith.select %s61_post0_negative, %s61_post0_flipped, %s61_post0_quotient : f32
        %s61_post1 = arith.mulf %s61_post0, %c_two : f32
        memref.store %s61_post1, %output[%s61_index] : memref<16777216xf32>
        %s62_conv_bias_value = memref.load %conv_bias[%channel_62] : memref<64xf32>
        %s62_bias_value = memref.load %bias[%channel_62] : memref<64xf32>
        %s62_offset = arith.muli %channel_62, %columns : index
        %s62_index = arith.addi %column_base, %s62_offset : index
        %s62_x = memref.load %input[%s62_index] : memref<16777216xf32>
        %s62_pre0 = arith.divf %s62_x, %c_n32 : f32
        %s62_pre1 = arith.addf %s62_pre0, %s62_conv_bias_value : f32
        %s62_pre2 = arith.addf %s62_pre1, %s62_bias_value : f32
        %s62_shifted = arith.subf %s62_pre2, %maximum : f32
        %s62_e = math.exp %s62_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s62_y = arith.divf %s62_e, %sum : f32
        %s62_post0_negative = arith.cmpf ogt, %c_zero, %s62_y : f32
        %s62_post0_doubled = arith.mulf %s62_y, %c_two : f32
        %s62_post0_negated = arith.mulf %s62_y, %c_minus_two : f32
        %s62_post0_argument = arith.select %s62_post0_negative, %s62_post0_doubled, %s62_post0_negated : f32
        %s62_post0_exp = math.exp %s62_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s62_post0_numerator = arith.subf %c_one, %s62_post0_exp : f32
        %s62_post0_denominator = arith.addf %c_one, %s62_post0_exp : f32
        %s62_post0_quotient = arith.divf %s62_post0_numerator, %s62_post0_denominator : f32
        %s62_post0_flipped = arith.mulf %s62_post0_quotient, %c_minus_one : f32
        %s62_post0 = arith.select %s62_post0_negative, %s62_post0_flipped, %s62_post0_quotient : f32
        %s62_post1 = arith.mulf %s62_post0, %c_two : f32
        memref.store %s62_post1, %output[%s62_index] : memref<16777216xf32>
        %s63_conv_bias_value = memref.load %conv_bias[%channel_63] : memref<64xf32>
        %s63_bias_value = memref.load %bias[%channel_63] : memref<64xf32>
        %s63_offset = arith.muli %channel_63, %columns : index
        %s63_index = arith.addi %column_base, %s63_offset : index
        %s63_x = memref.load %input[%s63_index] : memref<16777216xf32>
        %s63_pre0 = arith.divf %s63_x, %c_n32 : f32
        %s63_pre1 = arith.addf %s63_pre0, %s63_conv_bias_value : f32
        %s63_pre2 = arith.addf %s63_pre1, %s63_bias_value : f32
        %s63_shifted = arith.subf %s63_pre2, %maximum : f32
        %s63_e = math.exp %s63_shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s63_y = arith.divf %s63_e, %sum : f32
        %s63_post0_negative = arith.cmpf ogt, %c_zero, %s63_y : f32
        %s63_post0_doubled = arith.mulf %s63_y, %c_two : f32
        %s63_post0_negated = arith.mulf %s63_y, %c_minus_two : f32
        %s63_post0_argument = arith.select %s63_post0_negative, %s63_post0_doubled, %s63_post0_negated : f32
        %s63_post0_exp = math.exp %s63_post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %s63_post0_numerator = arith.subf %c_one, %s63_post0_exp : f32
        %s63_post0_denominator = arith.addf %c_one, %s63_post0_exp : f32
        %s63_post0_quotient = arith.divf %s63_post0_numerator, %s63_post0_denominator : f32
        %s63_post0_flipped = arith.mulf %s63_post0_quotient, %c_minus_one : f32
        %s63_post0 = arith.select %s63_post0_negative, %s63_post0_flipped, %s63_post0_quotient : f32
        %s63_post1 = arith.mulf %s63_post0, %c_two : f32
        memref.store %s63_post1, %output[%s63_index] : memref<16777216xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }
}
