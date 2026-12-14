module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<150994944xf32>, %w: memref<4608xf32>, %conv_bias: memref<64xf32>, %out: memref<128xf32>, %rows: index, %batches: index) {
    %y = memref.alloc() : memref<1195409408xf32>
    %s = memref.alloc() : memref<73932800xf32>
    %q = memref.alloc() : memref<1155200xf32>
    %h = memref.alloc() : memref<12160xf32>
    func.call @conv2d(%x, %w, %y, %rows) {kcert.stage = "conv"} : (memref<150994944xf32>, memref<4608xf32>, memref<1195409408xf32>, index) -> ()
    func.call @conv_pool(%y, %conv_bias, %s, %rows) {kcert.stage = "pool"} : (memref<1195409408xf32>, memref<64xf32>, memref<73932800xf32>, index) -> ()
    func.call @channel_sum(%s, %q, %batches) {kcert.stage = "channels"} : (memref<73932800xf32>, memref<1155200xf32>, index) -> ()
    func.call @row_sum(%q, %h, %batches) {kcert.stage = "rows"} : (memref<1155200xf32>, memref<12160xf32>, index) -> ()
    func.call @position_sum(%h, %out, %batches) {kcert.stage = "total"} : (memref<12160xf32>, memref<128xf32>, index) -> ()
    return
  }

  func.func @conv2d(%input: memref<150994944xf32>, %weight: memref<4608xf32>, %output: memref<1195409408xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 147456 : index
    %batch_stride = arith.constant 1179648 : index
    %out_length = arith.constant 145924 : index
    %terms = arith.constant 72 : index
    %taps = arith.constant 9 : index
    %kernel_w = arith.constant 3 : index
    %out_w = arith.constant 382 : index
    %stride_h = arith.constant 384 : index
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
          %kh = arith.divui %tap, %kernel_w : index
          %ow = arith.remui %position, %out_w : index
          %oh = arith.divui %position, %out_w : index
          %ch = arith.addi %oh, %kh : index
          %cw = arith.addi %ow, %kw : index
          %offset_h = arith.muli %ch, %stride_h : index
          %column = arith.addi %offset_h, %cw : index
          %local = arith.addi %row, %column : index
          %address = arith.addi %base, %local : index
          %x = memref.load %input[%address] : memref<150994944xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<4608xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<1195409408xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_pool(%input: memref<1195409408xf32>, %conv_bias: memref<64xf32>, %output: memref<73932800xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %channels = arith.constant 64 : index
    %plane = arith.constant 145924 : index
    %positions = arith.constant 9025 : index
    %lanes = arith.constant 16 : index
    %pooled_w = arith.constant 95 : index
    %window_w = arith.constant 4 : index
    %pitch_w = arith.constant 382 : index
    %step_h = arith.constant 4 : index
    %step_w = arith.constant 4 : index
    %c_zero = arith.constant 0.0 : f32
    %c_one = arith.constant 1.0 : f32
    %c_minus_one = arith.constant -1.0 : f32
    %initial = arith.constant 0.0 : f32
    %divisor = arith.constant 16.0 : f32
    scf.for %r = %zero to %rows step %one {
      %channel = arith.remui %r, %channels : index
      %base = arith.muli %r, %plane : index
      %out_base = arith.muli %r, %positions : index
      scf.for %position = %zero to %positions step %one {
        %conv_bias_value = memref.load %conv_bias[%channel] : memref<64xf32>
        %folded = scf.for %lane = %zero to %lanes step %one iter_args(%acc = %initial) -> (f32) {
          %out_h = arith.divui %position, %pooled_w : index
          %out_rest_h = arith.remui %position, %pooled_w : index
          %lane_h = arith.divui %lane, %window_w : index
          %lane_rest_h = arith.remui %lane, %window_w : index
          %start_h = arith.muli %out_h, %step_h : index
          %in_h = arith.addi %start_h, %lane_h : index
          %start_w = arith.muli %out_rest_h, %step_w : index
          %in_w = arith.addi %start_w, %lane_rest_h : index
          %off_h = arith.muli %in_h, %pitch_w : index
          %sum_w = arith.addi %off_h, %in_w : index
          %address = arith.addi %base, %sum_w : index
          %loaded = memref.load %input[%address] : memref<1195409408xf32>
          %pre0 = arith.addf %loaded, %conv_bias_value : f32
          %next = arith.addf %acc, %pre0 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %averaged = arith.divf %folded, %divisor : f32
        %post0_negative = arith.cmpf ogt, %c_zero, %averaged : f32
        %post0_negated = arith.mulf %averaged, %c_minus_one : f32
        %post0_argument = arith.select %post0_negative, %averaged, %post0_negated : f32
        %post0_exp = math.exp %post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %post0_denominator = arith.addf %c_one, %post0_exp : f32
        %post0_numerator = arith.select %post0_negative, %post0_exp, %c_one : f32
        %post0 = arith.divf %post0_numerator, %post0_denominator : f32
        %out_index = arith.addi %out_base, %position : index
        memref.store %post0, %output[%out_index] : memref<73932800xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @channel_sum(%input: memref<73932800xf32>, %output: memref<1155200xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 9025 : index
    %count = arith.constant 64 : index
    %pitch = arith.constant 9025 : index
    %row_stride = arith.constant 577600 : index
    %initial = arith.constant 0.0 : f32
    scf.for %r = %zero to %rows step %one {
      %base = arith.muli %r, %row_stride : index
      %out_base = arith.muli %r, %columns : index
      scf.for %column = %zero to %columns step %one {
        %folded = scf.for %k = %zero to %count step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %k, %pitch : index
          %row_index = arith.addi %base, %offset : index
          %index = arith.addi %row_index, %column : index
          %x = memref.load %input[%index] : memref<73932800xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %column : index
        memref.store %folded, %output[%out_index] : memref<1155200xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @row_sum(%input: memref<1155200xf32>, %output: memref<12160xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 95 : index
    %count = arith.constant 95 : index
    %pitch = arith.constant 95 : index
    %row_stride = arith.constant 9025 : index
    %initial = arith.constant 0.0 : f32
    scf.for %r = %zero to %rows step %one {
      %base = arith.muli %r, %row_stride : index
      %out_base = arith.muli %r, %columns : index
      scf.for %column = %zero to %columns step %one {
        %folded = scf.for %k = %zero to %count step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %k, %pitch : index
          %row_index = arith.addi %base, %offset : index
          %index = arith.addi %row_index, %column : index
          %x = memref.load %input[%index] : memref<1155200xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %column : index
        memref.store %folded, %output[%out_index] : memref<12160xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @position_sum(%input: memref<12160xf32>, %output: memref<128xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 1 : index
    %count = arith.constant 95 : index
    %pitch = arith.constant 1 : index
    %row_stride = arith.constant 95 : index
    %initial = arith.constant 0.0 : f32
    scf.for %r = %zero to %rows step %one {
      %base = arith.muli %r, %row_stride : index
      %out_base = arith.muli %r, %columns : index
      scf.for %column = %zero to %columns step %one {
        %folded = scf.for %k = %zero to %count step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %k, %pitch : index
          %row_index = arith.addi %base, %offset : index
          %index = arith.addi %row_index, %column : index
          %x = memref.load %input[%index] : memref<12160xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %column : index
        memref.store %folded, %output[%out_index] : memref<128xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
