module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<16777216xf32>, %w: memref<4608xf32>, %conv_bias: memref<64xf32>, %weight: memref<64xf32>, %bias: memref<64xf32>, %out: memref<2032128xf32>, %rows: index, %slices: index, %batches: index) {
    %c15876 = arith.constant 15876 : index
    %scaled_rows_15876 = arith.muli %rows, %c15876 : index
    %y = memref.alloc() : memref<130056192xf32>
    %k = memref.alloc() : memref<2048xf32>
    %s1 = memref.alloc() : memref<1032192xf32>
    %s2 = memref.alloc() : memref<1032192xf32>
    %c1 = memref.alloc() : memref<258048xf32>
    %c2 = memref.alloc() : memref<258048xf32>
    %mean = memref.alloc() : memref<2048xf32>
    %denom = memref.alloc() : memref<2048xf32>
    %r = memref.alloc() : memref<130056192xf32>
    func.call @conv2d(%x, %w, %y, %rows) {kcert.stage = "conv"} : (memref<16777216xf32>, memref<4608xf32>, memref<130056192xf32>, index) -> ()
    func.call @gn_shift(%y, %conv_bias, %k, %slices) {kcert.stage = "shift"} : (memref<130056192xf32>, memref<64xf32>, memref<2048xf32>, index) -> ()
    func.call @gn_moments(%y, %conv_bias, %k, %s1, %s2, %slices) {kcert.stage = "moments"} : (memref<130056192xf32>, memref<64xf32>, memref<2048xf32>, memref<1032192xf32>, memref<1032192xf32>, index) -> ()
    func.call @gn_combine(%s1, %s2, %c1, %c2, %slices) {kcert.stage = "combine"} : (memref<1032192xf32>, memref<1032192xf32>, memref<258048xf32>, memref<258048xf32>, index) -> ()
    func.call @gn_stats(%k, %c1, %c2, %mean, %denom, %slices) {kcert.stage = "stats"} : (memref<2048xf32>, memref<258048xf32>, memref<258048xf32>, memref<2048xf32>, memref<2048xf32>, index) -> ()
    func.call @gn_tanh_hardswish_residual(%y, %conv_bias, %weight, %bias, %mean, %denom, %r, %scaled_rows_15876) {kcert.stage = "residual"} : (memref<130056192xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<2048xf32>, memref<2048xf32>, memref<130056192xf32>, index) -> ()
    func.call @channel_lse(%r, %out, %batches) {kcert.stage = "lse"} : (memref<130056192xf32>, memref<2032128xf32>, index) -> ()
    return
  }

  func.func @conv2d(%input: memref<16777216xf32>, %weight: memref<4608xf32>, %output: memref<130056192xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 16384 : index
    %batch_stride = arith.constant 131072 : index
    %out_length = arith.constant 15876 : index
    %terms = arith.constant 72 : index
    %taps = arith.constant 9 : index
    %kernel_w = arith.constant 3 : index
    %out_w = arith.constant 126 : index
    %stride_h = arith.constant 128 : index
    %zero_float = arith.constant 0.0 : f32
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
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
          %x = memref.load %input[%address] : memref<16777216xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<4608xf32>
          %wb = arith.bitcast %w : f32 to i32
          %wm = arith.andi %wb, %magnitude : i32
          %wn = arith.cmpi ugt, %wm, %infinity : i32
          %wa = arith.addi %wb, %half : i32
          %wk = arith.andi %wa, %keep : i32
          %ws = arith.select %wn, %canonical, %wk : i32
          %wr = arith.bitcast %ws : i32 to f32
          %xb = arith.bitcast %x : f32 to i32
          %xm = arith.andi %xb, %magnitude : i32
          %xn = arith.cmpi ugt, %xm, %infinity : i32
          %xa = arith.addi %xb, %half : i32
          %xk = arith.andi %xa, %keep : i32
          %xs = arith.select %xn, %canonical, %xk : i32
          %xr = arith.bitcast %xs : i32 to f32
          %next = math.fma %wr, %xr, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<130056192xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @gn_shift(%x: memref<130056192xf32>, %bias: memref<64xf32>, %shift_k: memref<2048xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %count = arith.constant 504 : index
    %group_stride = arith.constant 63504 : index
    %sample_offset = arith.constant 7938 : index
    %gm = arith.constant 16 : index
    %gmul = arith.constant 4 : index
    %sinner0 = arith.constant 126 : index
    %sstride0 = arith.constant 15876 : index
    %initial = arith.constant 0.0 : f32
    %size = arith.constant 504.0 : f32
    scf.for %g = %zero to %groups step %one {
      %gstart = arith.muli %g, %group_stride : index
      %gbase = arith.addi %gstart, %sample_offset : index
      %gmod = arith.remui %g, %gm : index
      %bias_base = arith.muli %gmod, %gmul : index
      scf.for %slot = %zero to %one step %one {
        %sum = scf.for %t = %zero to %count step %one iter_args(%acc = %initial) -> (f32) {
          %s0 = arith.divui %t, %sinner0 : index
          %srest0 = arith.remui %t, %sinner0 : index
          %soff0 = arith.muli %s0, %sstride0 : index
          %ssum1 = arith.addi %soff0, %srest0 : index
          %index = arith.addi %gbase, %ssum1 : index
          %v = memref.load %x[%index] : memref<130056192xf32>
          %bias_index = arith.addi %bias_base, %s0 : index
          %b = memref.load %bias[%bias_index] : memref<64xf32>
          %z = arith.addf %v, %b : f32
          %next = arith.addf %acc, %z : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %mean = arith.divf %sum, %size : f32
        %out_index = arith.addi %g, %slot : index
        memref.store %mean, %shift_k[%out_index] : memref<2048xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @gn_moments(%x: memref<130056192xf32>, %bias: memref<64xf32>, %shift_k: memref<2048xf32>, %s1: memref<1032192xf32>, %s2: memref<1032192xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %owners = arith.constant 504 : index
    %count = arith.constant 126 : index
    %pitch = arith.constant 126 : index
    %group_stride = arith.constant 63504 : index
    %gm = arith.constant 16 : index
    %gmul = arith.constant 4 : index
    %oinner0 = arith.constant 126 : index
    %ostride0 = arith.constant 15876 : index
    %initial = arith.constant 0.0 : f32
    scf.for %g = %zero to %groups step %one {
      %out_base = arith.muli %g, %owners : index
      %gbase = arith.muli %g, %group_stride : index
      %gmod = arith.remui %g, %gm : index
      %bias_base = arith.muli %gmod, %gmul : index
      scf.for %j = %zero to %owners step %one {
        %o0 = arith.divui %j, %oinner0 : index
        %orest0 = arith.remui %j, %oinner0 : index
        %ooff0 = arith.muli %o0, %ostride0 : index
        %osum1 = arith.addi %ooff0, %orest0 : index
        %base = arith.addi %gbase, %osum1 : index
        %bias_index = arith.addi %bias_base, %o0 : index
        %b = memref.load %bias[%bias_index] : memref<64xf32>
        %shift = memref.load %shift_k[%g] : memref<2048xf32>
        %u1, %u2 = scf.for %k = %zero to %count step %one iter_args(%a = %initial, %bb = %initial) -> (f32, f32) {
          %offset = arith.muli %k, %pitch : index
          %index = arith.addi %base, %offset : index
          %v = memref.load %x[%index] : memref<130056192xf32>
          %z = arith.addf %v, %b : f32
          %d = arith.subf %z, %shift : f32
          %q = arith.mulf %d, %d : f32
          %a_next = arith.addf %a, %d : f32
          %b_next = arith.addf %bb, %q : f32
          scf.yield %a_next, %b_next : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %u1, %s1[%out_index] : memref<1032192xf32>
        memref.store %u2, %s2[%out_index] : memref<1032192xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @gn_combine(%t1: memref<1032192xf32>, %t2: memref<1032192xf32>, %s1: memref<258048xf32>, %s2: memref<258048xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %owners = arith.constant 126 : index
    %count = arith.constant 4 : index
    %pitch = arith.constant 126 : index
    %group_stride = arith.constant 504 : index
    %initial = arith.constant 0.0 : f32
    scf.for %g = %zero to %groups step %one {
      %out_base = arith.muli %g, %owners : index
      %gbase = arith.muli %g, %group_stride : index
      scf.for %j = %zero to %owners step %one {
        %base = arith.addi %gbase, %j : index
        %u1, %u2 = scf.for %k = %zero to %count step %one iter_args(%a = %initial, %bb = %initial) -> (f32, f32) {
          %offset = arith.muli %k, %pitch : index
          %index = arith.addi %base, %offset : index
          %p1 = memref.load %t1[%index] : memref<1032192xf32>
          %a_next = arith.addf %a, %p1 : f32
          %p2 = memref.load %t2[%index] : memref<1032192xf32>
          %b_next = arith.addf %bb, %p2 : f32
          scf.yield %a_next, %b_next : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %u1, %s1[%out_index] : memref<258048xf32>
        memref.store %u2, %s2[%out_index] : memref<258048xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @gn_stats(%shift_k: memref<2048xf32>, %t1: memref<258048xf32>, %t2: memref<258048xf32>, %mean: memref<2048xf32>, %denom: memref<2048xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 126 : index
    %initial = arith.constant 0.0 : f32
    %count_f = arith.constant 63504.0 : f32
    %epsilon = arith.constant 0x3727C5AC : f32
    scf.for %g = %zero to %groups step %one {
      %base = arith.muli %g, %columns : index
      scf.for %slot = %zero to %one step %one {
        %shift = memref.load %shift_k[%g] : memref<2048xf32>
        %u1, %u2 = scf.for %column = %zero to %columns step %one iter_args(%a = %initial, %b = %initial) -> (f32, f32) {
          %row_index = arith.addi %base, %column : index
          %index = arith.addi %row_index, %slot : index
          %p1 = memref.load %t1[%index] : memref<258048xf32>
          %a_next = arith.addf %a, %p1 : f32
          %p2 = memref.load %t2[%index] : memref<258048xf32>
          %b_next = arith.addf %b, %p2 : f32
          scf.yield %a_next, %b_next : f32, f32
        } {kcert.id = "k"}
        %m1 = arith.divf %u1, %count_f : f32
        %second = arith.divf %u2, %count_f : f32
        %square = arith.mulf %m1, %m1 : f32
        %raw = arith.subf %second, %square : f32
        %nonpositive = arith.cmpf ole, %raw, %initial : f32
        %variance = arith.select %nonpositive, %initial, %raw : f32
        %shifted = arith.addf %variance, %epsilon : f32
        %root = math.sqrt %shifted : f32
        %average = arith.addf %shift, %m1 : f32
        %out_index = arith.addi %g, %slot : index
        memref.store %average, %mean[%out_index] : memref<2048xf32>
        memref.store %root, %denom[%out_index] : memref<2048xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @gn_tanh_hardswish_residual(%input: memref<130056192xf32>, %conv_bias: memref<64xf32>, %weight: memref<64xf32>, %bias: memref<64xf32>, %mean: memref<2048xf32>, %denom: memref<2048xf32>, %output: memref<130056192xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %plane = arith.constant 15876 : index
    %channels = arith.constant 64 : index
    %group_words = arith.constant 63504 : index
    %c_zero = arith.constant 0.0 : f32
    %c_one = arith.constant 1.0 : f32
    %c_two = arith.constant 2.0 : f32
    %c_minus_two = arith.constant -2.0 : f32
    %c_minus_one = arith.constant -1.0 : f32
    %c_three = arith.constant 3.0 : f32
    %c_six = arith.constant 6.0 : f32
    scf.for %i = %zero to %count step %one {
      %row = arith.divui %i, %plane : index
      %channel = arith.remui %row, %channels : index
      %group = arith.divui %i, %group_words : index
      %conv_bias_value = memref.load %conv_bias[%channel] : memref<64xf32>
      %weight_value = memref.load %weight[%channel] : memref<64xf32>
      %bias_value = memref.load %bias[%channel] : memref<64xf32>
      %mean_value = memref.load %mean[%group] : memref<2048xf32>
      %denom_value = memref.load %denom[%group] : memref<2048xf32>
      %x = memref.load %input[%i] : memref<130056192xf32>
      %op0 = arith.addf %x, %conv_bias_value : f32
      %op2 = arith.subf %op0, %mean_value : f32
      %op3 = arith.divf %op2, %denom_value : f32
      %op4 = arith.mulf %op3, %weight_value : f32
      %op5 = arith.addf %op4, %bias_value : f32
      %op6_negative = arith.cmpf ogt, %c_zero, %op5 : f32
      %op6_doubled = arith.mulf %op5, %c_two : f32
      %op6_negated = arith.mulf %op5, %c_minus_two : f32
      %op6_argument = arith.select %op6_negative, %op6_doubled, %op6_negated : f32
      %op6_exp = math.exp %op6_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %op6_numerator = arith.subf %c_one, %op6_exp : f32
      %op6_denominator = arith.addf %c_one, %op6_exp : f32
      %op6_quotient = arith.divf %op6_numerator, %op6_denominator : f32
      %op6_flipped = arith.mulf %op6_quotient, %c_minus_one : f32
      %op6 = arith.select %op6_negative, %op6_flipped, %op6_quotient : f32
      %op7_shifted = arith.addf %op6, %c_three : f32
      %op7_below = arith.cmpf ogt, %c_zero, %op7_shifted : f32
      %op7_raised = arith.select %op7_below, %c_zero, %op7_shifted : f32
      %op7_above = arith.cmpf ogt, %op7_raised, %c_six : f32
      %op7_gate = arith.select %op7_above, %c_six, %op7_raised : f32
      %op7_product = arith.mulf %op6, %op7_gate : f32
      %op7 = arith.divf %op7_product, %c_six : f32
      %op8 = arith.addf %op7, %op0 : f32
      memref.store %op8, %output[%i] : memref<130056192xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @channel_lse(%input: memref<130056192xf32>, %output: memref<2032128xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %channels = arith.constant 64 : index
    %plane = arith.constant 15876 : index
    %row_stride = arith.constant 1016064 : index
    %zero_float = arith.constant 0.0 : f32
    %negative_infinity = arith.constant 0xFF800000 : f32
    scf.for %r = %zero to %rows step %one {
      %base = arith.muli %r, %row_stride : index
      %out_base = arith.muli %r, %plane : index
      scf.for %s = %zero to %plane step %one {
        %column_base = arith.addi %base, %s : index
        %maximum = scf.for %c = %zero to %channels step %one iter_args(%running_max = %negative_infinity) -> (f32) {
          %offset_max = arith.muli %c, %plane : index
          %index_max = arith.addi %column_base, %offset_max : index
          %x_max = memref.load %input[%index_max] : memref<130056192xf32>
          %greater = arith.cmpf ogt, %x_max, %running_max : f32
          %unordered = arith.cmpf uno, %x_max, %x_max : f32
          %ordered_max = arith.select %greater, %x_max, %running_max : f32
          %next_max = arith.select %unordered, %x_max, %ordered_max : f32
          scf.yield %next_max : f32
        } {kcert.id = "loop0.0.0"}
        %sum = scf.for %c = %zero to %channels step %one iter_args(%running_sum = %zero_float) -> (f32) {
          %offset_sum = arith.muli %c, %plane : index
          %index_sum = arith.addi %column_base, %offset_sum : index
          %x_sum = memref.load %input[%index_sum] : memref<130056192xf32>
          %shifted = arith.subf %x_sum, %maximum : f32
          %exponential = math.exp %shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %next_sum = arith.addf %running_sum, %exponential : f32
          scf.yield %next_sum : f32
        } {kcert.id = "loop0.0.1"}
        %logarithm = math.log %sum {kcert.arithmetic = "fp32-log-approx/v1"} : f32
        %lse = arith.addf %logarithm, %maximum : f32
        %out_index = arith.addi %out_base, %s : index
        memref.store %lse, %output[%out_index] : memref<2032128xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }
}
