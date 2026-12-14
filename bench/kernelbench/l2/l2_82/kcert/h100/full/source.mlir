module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<67108864xf32>, %w: memref<4608xf32>, %conv_bias: memref<64xf32>, %bias: memref<64xf32>, %out: memref<32514048xf32>, %rows: index) {
    %y = memref.alloc() : memref<528515072xf32>
    func.call @conv2d(%x, %w, %y, %rows) {kcert.stage = "conv"} : (memref<67108864xf32>, memref<4608xf32>, memref<528515072xf32>, index) -> ()
    func.call @conv_pool(%y, %conv_bias, %bias, %out, %rows) {kcert.stage = "pool"} : (memref<528515072xf32>, memref<64xf32>, memref<64xf32>, memref<32514048xf32>, index) -> ()
    return
  }

  func.func @conv2d(%input: memref<67108864xf32>, %weight: memref<4608xf32>, %output: memref<528515072xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 65536 : index
    %batch_stride = arith.constant 524288 : index
    %out_length = arith.constant 64516 : index
    %terms = arith.constant 72 : index
    %taps = arith.constant 9 : index
    %kernel_w = arith.constant 3 : index
    %out_w = arith.constant 254 : index
    %stride_h = arith.constant 256 : index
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
          %x = memref.load %input[%address] : memref<67108864xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<4608xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<528515072xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_pool(%input: memref<528515072xf32>, %conv_bias: memref<64xf32>, %bias: memref<64xf32>, %output: memref<32514048xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %channels = arith.constant 64 : index
    %plane = arith.constant 64516 : index
    %positions = arith.constant 3969 : index
    %lanes = arith.constant 16 : index
    %pooled_w = arith.constant 63 : index
    %window_w = arith.constant 4 : index
    %pitch_w = arith.constant 254 : index
    %step_h = arith.constant 4 : index
    %step_w = arith.constant 4 : index
    %c_zero = arith.constant 0.0 : f32
    %c_one = arith.constant 1.0 : f32
    %c_two = arith.constant 2.0 : f32
    %c_minus_two = arith.constant -2.0 : f32
    %c_minus_one = arith.constant -1.0 : f32
    %initial = arith.constant 0xFF800000 : f32
    scf.for %r = %zero to %rows step %one {
      %channel = arith.remui %r, %channels : index
      %base = arith.muli %r, %plane : index
      %out_base = arith.muli %r, %positions : index
      scf.for %position = %zero to %positions step %one {
        %conv_bias_value = memref.load %conv_bias[%channel] : memref<64xf32>
        %bias_value = memref.load %bias[%channel] : memref<64xf32>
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
          %loaded = memref.load %input[%address] : memref<528515072xf32>
          %acc_ordered = arith.cmpf ole, %acc, %acc : f32
          %keep_acc = arith.cmpf ole, %loaded, %acc : f32
          %picked = arith.select %keep_acc, %acc, %loaded : f32
          %retain_nan = arith.select %acc_ordered, %picked, %acc : f32
          %x_ordered = arith.cmpf ole, %loaded, %loaded : f32
          %next = arith.select %x_ordered, %retain_nan, %loaded : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %post0 = arith.addf %folded, %conv_bias_value : f32
        %post1_negative = arith.cmpf ogt, %c_zero, %post0 : f32
        %post1_doubled = arith.mulf %post0, %c_two : f32
        %post1_negated = arith.mulf %post0, %c_minus_two : f32
        %post1_argument = arith.select %post1_negative, %post1_doubled, %post1_negated : f32
        %post1_exp = math.exp %post1_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %post1_numerator = arith.subf %c_one, %post1_exp : f32
        %post1_denominator = arith.addf %c_one, %post1_exp : f32
        %post1_quotient = arith.divf %post1_numerator, %post1_denominator : f32
        %post1_flipped = arith.mulf %post1_quotient, %c_minus_one : f32
        %post1 = arith.select %post1_negative, %post1_flipped, %post1_quotient : f32
        %post2 = arith.mulf %post1, %c_two : f32
        %post3 = arith.addf %post2, %bias_value : f32
        %out_index = arith.addi %out_base, %position : index
        memref.store %post3, %output[%out_index] : memref<32514048xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
