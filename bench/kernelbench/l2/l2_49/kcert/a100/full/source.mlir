module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<8388608xf32>, %w: memref<55296xf32>, %conv_bias: memref<64xf32>, %out: memref<134217728xf32>, %rows: index, %batches: index) {
    %c131072 = arith.constant 131072 : index
    %scaled_rows_131072 = arith.muli %rows, %c131072 : index
    %y = memref.alloc() : memref<134217728xf32>
    %maxima = memref.alloc() : memref<2097152xf32>
    %sums = memref.alloc() : memref<2097152xf32>
    func.call @conv_transpose3d(%x, %w, %y, %rows) {kcert.stage = "conv"} : (memref<8388608xf32>, memref<55296xf32>, memref<134217728xf32>, index) -> ()
    func.call @channel_statistics(%y, %conv_bias, %maxima, %sums, %batches) {kcert.stage = "statistics"} : (memref<134217728xf32>, memref<64xf32>, memref<2097152xf32>, memref<2097152xf32>, index) -> ()
    func.call @channel_finish(%y, %conv_bias, %maxima, %sums, %out, %scaled_rows_131072) {kcert.stage = "finish"} : (memref<134217728xf32>, memref<64xf32>, memref<2097152xf32>, memref<2097152xf32>, memref<134217728xf32>, index) -> ()
    return
  }

  func.func @conv_transpose3d(%input: memref<8388608xf32>, %weight: memref<55296xf32>, %output: memref<134217728xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 16384 : index
    %batch_stride = arith.constant 524288 : index
    %out_length = arith.constant 131072 : index
    %terms = arith.constant 864 : index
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
    %weight_stride = arith.constant 1728 : index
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
      %weight_base = arith.muli %channel, %taps : index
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
          %x = memref.load %input[%address] : memref<8388608xf32>
          %weight_row = arith.muli %ic, %weight_stride : index
          %tap_next = arith.addi %tap, %one : index
          %flip_product = arith.muli %tap_next, %last_tap : index
          %flipped = arith.remui %flip_product, %taps : index
          %weight_local = arith.addi %weight_row, %flipped : index
          %weight_index = arith.addi %weight_base, %weight_local : index
          %w = memref.load %weight[%weight_index] : memref<55296xf32>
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
          %product = math.fma %wr, %xr, %acc : f32
          %next = arith.select %inside, %product, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<134217728xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @channel_statistics(%input: memref<134217728xf32>, %conv_bias: memref<64xf32>, %maxima: memref<2097152xf32>, %sums: memref<2097152xf32>, %batches: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %channels = arith.constant 64 : index
    %plane = arith.constant 131072 : index
    %row_stride = arith.constant 8388608 : index
    %zero_float = arith.constant 0.0 : f32
    %negative_infinity = arith.constant 0xFF800000 : f32
    scf.for %r = %zero to %batches step %one {
      %base = arith.muli %r, %row_stride : index
      %stat_base = arith.muli %r, %plane : index
      scf.for %column = %zero to %plane step %one {
        %column_base = arith.addi %base, %column : index
        %stat_index = arith.addi %stat_base, %column : index
        %maximum = scf.for %k = %zero to %channels step %one iter_args(%running_max = %negative_infinity) -> (f32) {
          %offset = arith.muli %k, %plane : index
          %index = arith.addi %column_base, %offset : index
          %x = memref.load %input[%index] : memref<134217728xf32>
          %cb = memref.load %conv_bias[%k] : memref<64xf32>
          %v = arith.addf %x, %cb : f32
          %greater = arith.cmpf ogt, %v, %running_max : f32
          %unordered = arith.cmpf uno, %v, %v : f32
          %ordered_max = arith.select %greater, %v, %running_max : f32
          %next_max = arith.select %unordered, %v, %ordered_max : f32
          scf.yield %next_max : f32
        } {kcert.id = "loop0.0.0"}
        %sum = scf.for %k = %zero to %channels step %one iter_args(%running_sum = %zero_float) -> (f32) {
          %offset = arith.muli %k, %plane : index
          %index = arith.addi %column_base, %offset : index
          %x = memref.load %input[%index] : memref<134217728xf32>
          %cb = memref.load %conv_bias[%k] : memref<64xf32>
          %v = arith.addf %x, %cb : f32
          %shifted = arith.subf %v, %maximum : f32
          %e = math.exp %shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %next_sum = arith.addf %running_sum, %e : f32
          scf.yield %next_sum : f32
        } {kcert.id = "loop0.0.1"}
        memref.store %maximum, %maxima[%stat_index] : memref<2097152xf32>
        memref.store %sum, %sums[%stat_index] : memref<2097152xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @channel_finish(%input: memref<134217728xf32>, %conv_bias: memref<64xf32>, %maxima: memref<2097152xf32>, %sums: memref<2097152xf32>, %output: memref<134217728xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %channels = arith.constant 64 : index
    %plane = arith.constant 131072 : index
    %fzero = arith.constant 0.0 : f32
    %fone = arith.constant 1.0 : f32
    %fmone = arith.constant -1.0 : f32
    %ftwo = arith.constant 2.0 : f32
    scf.for %i = %zero to %count step %one {
      %row = arith.divui %i, %plane : index
      %channel = arith.remui %row, %channels : index
      %batch = arith.divui %row, %channels : index
      %column = arith.remui %i, %plane : index
      %stat_base = arith.muli %batch, %plane : index
      %stat_index = arith.addi %stat_base, %column : index
      %x = memref.load %input[%i] : memref<134217728xf32>
      %cb = memref.load %conv_bias[%channel] : memref<64xf32>
      %v = arith.addf %x, %cb : f32
      %maximum = memref.load %maxima[%stat_index] : memref<2097152xf32>
      %sum = memref.load %sums[%stat_index] : memref<2097152xf32>
      %shifted = arith.subf %v, %maximum : f32
      %e = math.exp %shifted {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %softmax = arith.divf %e, %sum : f32
      %post0_negative = arith.cmpf ogt, %fzero, %softmax : f32
      %post0_negated = arith.mulf %softmax, %fmone : f32
      %post0_argument = arith.select %post0_negative, %softmax, %post0_negated : f32
      %post0_exp = math.exp %post0_argument {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %post0_denominator = arith.addf %fone, %post0_exp : f32
      %post0_numerator = arith.select %post0_negative, %post0_exp, %fone : f32
      %post0 = arith.divf %post0_numerator, %post0_denominator : f32
      memref.store %post0, %output[%i] : memref<134217728xf32>
    } {kcert.id = "elem"}
    return
  }
}
