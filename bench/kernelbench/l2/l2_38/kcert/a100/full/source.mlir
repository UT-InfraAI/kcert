module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<134217728xf32>, %w: memref<55296xf32>, %conv_bias: memref<64xf32>, %scale: memref<64xf32>, %pooled: memref<16777216xf32>, %out: memref<268435456xf32>, %rows_pool: index, %rows: index, %rowsum_partial_outer: index, %rowsum_final_outer: index) {
    %c131072 = arith.constant 131072 : index
    %scaled_rows_131072 = arith.muli %rows, %c131072 : index
    %y = memref.alloc() : memref<268435456xf32>
    %rowsum_p = memref.alloc() : memref<524288xf32>
    %rowsum = memref.alloc() : memref<2048xf32>
    func.call @input_average_pool(%x, %pooled, %rows_pool) {kcert.stage = "pool"} : (memref<134217728xf32>, memref<16777216xf32>, index) -> ()
    func.call @conv_transpose3d(%pooled, %w, %y, %rows) {kcert.stage = "conv"} : (memref<16777216xf32>, memref<55296xf32>, memref<268435456xf32>, index) -> ()
    func.call @rowsum_partial(%y, %conv_bias, %rowsum_p, %rowsum_partial_outer) {kcert.stage = "rowsum_partial"} : (memref<268435456xf32>, memref<64xf32>, memref<524288xf32>, index) -> ()
    func.call @rowsum_final(%rowsum_p, %rowsum, %rowsum_final_outer) {kcert.stage = "rowsum_final"} : (memref<524288xf32>, memref<2048xf32>, index) -> ()
    func.call @normalize(%y, %conv_bias, %rowsum, %scale, %out, %scaled_rows_131072) {kcert.stage = "normalize"} : (memref<268435456xf32>, memref<64xf32>, memref<2048xf32>, memref<64xf32>, memref<268435456xf32>, index) -> ()
    return
  }

  func.func @input_average_pool(%input: memref<134217728xf32>, %output: memref<16777216xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %channels = arith.constant 32 : index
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
    %initial = arith.constant 0.0 : f32
    %divisor = arith.constant 8.0 : f32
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
          %loaded = memref.load %input[%address] : memref<134217728xf32>
          %next = arith.addf %acc, %loaded : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %averaged = arith.divf %folded, %divisor : f32
        %out_index = arith.addi %out_base, %position : index
        memref.store %averaged, %output[%out_index] : memref<16777216xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_transpose3d(%input: memref<16777216xf32>, %weight: memref<55296xf32>, %output: memref<268435456xf32>, %rows: index) {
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
          %x = memref.load %input[%address] : memref<16777216xf32>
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
        memref.store %sum, %output[%out_index] : memref<268435456xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @rowsum_partial(%y: memref<268435456xf32>, %conv_bias: memref<64xf32>, %rowsum_p: memref<524288xf32>, %outer: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c131072 = arith.constant 131072 : index
    %c256 = arith.constant 256 : index
    %c512 = arith.constant 512 : index
    %c64 = arith.constant 64 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %f3f800000 = arith.constant 0x3F800000 : f32
    scf.for %o = %zero to %outer step %one {
      %base = arith.muli %o, %c131072 : index
      %out_base = arith.muli %o, %c256 : index
      scf.for %j = %zero to %c256 step %one {
        %jq = arith.muli %j, %one : index
        %first = arith.addi %base, %jq : index
        %total = scf.for %k = %zero to %c512 step %one iter_args(%acc = %f00000000) -> (f32) {
          %kq = arith.muli %k, %c256 : index
          %element = arith.addi %first, %kq : index
          %w1 = memref.load %y[%element] : memref<268435456xf32>
          %grp3 = arith.divui %element, %c131072 : index
          %channel2 = arith.remui %grp3, %c64 : index
          %w4 = memref.load %conv_bias[%channel2] : memref<64xf32>
          %v5 = arith.addf %w1, %w4 : f32
          %p6 = arith.cmpf ole, %v5, %f00000000 : f32
          %v7 = arith.select %p6, %f00000000, %v5 : f32
          %p8 = arith.cmpf ole, %f3f800000, %v7 : f32
          %v9 = arith.select %p8, %f3f800000, %v7 : f32
          %v10 = arith.subf %v9, %f3f800000 : f32
          %exp11 = math.exp %v10 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %next = arith.addf %acc, %exp11 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %total, %rowsum_p[%out_index] : memref<524288xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @rowsum_final(%rowsum_p: memref<524288xf32>, %rowsum: memref<2048xf32>, %outer: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c8192 = arith.constant 8192 : index
    %c256 = arith.constant 256 : index
    %c32 = arith.constant 32 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %o = %zero to %outer step %one {
      %base = arith.muli %o, %c8192 : index
      %out_base = arith.muli %o, %c32 : index
      scf.for %j = %zero to %c32 step %one {
        %jq = arith.muli %j, %c256 : index
        %first = arith.addi %base, %jq : index
        %total = scf.for %k = %zero to %c256 step %one iter_args(%acc = %f00000000) -> (f32) {
          %kq = arith.muli %k, %one : index
          %element = arith.addi %first, %kq : index
          %x1 = memref.load %rowsum_p[%element] : memref<524288xf32>
          %next = arith.addf %acc, %x1 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %total, %rowsum[%out_index] : memref<2048xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @normalize(%y: memref<268435456xf32>, %conv_bias: memref<64xf32>, %rowsum: memref<2048xf32>, %scale: memref<64xf32>, %out: memref<268435456xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c131072 = arith.constant 131072 : index
    %c64 = arith.constant 64 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %f3f800000 = arith.constant 0x3F800000 : f32
    scf.for %i = %zero to %count step %one {
      %w1 = memref.load %y[%i] : memref<268435456xf32>
      %grp3 = arith.divui %i, %c131072 : index
      %channel2 = arith.remui %grp3, %c64 : index
      %w4 = memref.load %conv_bias[%channel2] : memref<64xf32>
      %v5 = arith.addf %w1, %w4 : f32
      %p6 = arith.cmpf ole, %v5, %f00000000 : f32
      %v7 = arith.select %p6, %f00000000, %v5 : f32
      %p8 = arith.cmpf ole, %f3f800000, %v7 : f32
      %v9 = arith.select %p8, %f3f800000, %v7 : f32
      %v10 = arith.subf %v9, %f3f800000 : f32
      %exp11 = math.exp %v10 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %w12 = memref.load %rowsum[%grp3] : memref<2048xf32>
      %v13 = arith.divf %exp11, %w12 : f32
      %channel14 = arith.remui %grp3, %c64 : index
      %w15 = memref.load %scale[%channel14] : memref<64xf32>
      %v16 = arith.mulf %v13, %w15 : f32
      memref.store %v16, %out[%i] : memref<268435456xf32>
    } {kcert.id = "elem"}
    return
  }
}
