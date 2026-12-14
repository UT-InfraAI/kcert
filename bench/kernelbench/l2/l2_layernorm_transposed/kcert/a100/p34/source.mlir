module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<16777216xf32>, %w: memref<131072xf32>, %bias: memref<64xf32>, %gamma: memref<64xf32>, %beta: memref<64xf32>, %out: memref<268435456xf32>, %rows: index) {
    %c131072 = arith.constant 131072 : index
    %scaled_rows_131072 = arith.muli %rows, %c131072 : index
    %y = memref.alloc() : memref<268435456xf32>
    %mean = memref.alloc() : memref<4194304xf32>
    %denom = memref.alloc() : memref<4194304xf32>
    func.call @conv_transpose3d(%x, %w, %y, %rows) {kcert.stage = "conv"} : (memref<16777216xf32>, memref<131072xf32>, memref<268435456xf32>, index) -> ()
    func.call @stats(%y, %bias, %mean, %denom, %rows) {kcert.stage = "stats"} : (memref<268435456xf32>, memref<64xf32>, memref<4194304xf32>, memref<4194304xf32>, index) -> ()
    func.call @normalize_gelu(%y, %bias, %mean, %denom, %gamma, %beta, %out, %scaled_rows_131072) {kcert.stage = "normalize_gelu"} : (memref<268435456xf32>, memref<64xf32>, memref<4194304xf32>, memref<4194304xf32>, memref<64xf32>, memref<64xf32>, memref<268435456xf32>, index) -> ()
    return
  }

  func.func @conv_transpose3d(%input: memref<16777216xf32>, %weight: memref<131072xf32>, %output: memref<268435456xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 16384 : index
    %batch_stride = arith.constant 524288 : index
    %out_length = arith.constant 131072 : index
    %terms = arith.constant 2048 : index
    %taps = arith.constant 64 : index
    %kernel_h = arith.constant 4 : index
    %kernel_w = arith.constant 4 : index
    %out_h = arith.constant 64 : index
    %out_w = arith.constant 64 : index
    %stride_d = arith.constant 1024 : index
    %stride_h = arith.constant 32 : index
    %pad_d = arith.constant 2 : index
    %limit_d = arith.constant 32 : index
    %extent_d = arith.constant 32 : index
    %shift_d = arith.constant 30 : index
    %step_d = arith.constant 2 : index
    %pad_h = arith.constant 2 : index
    %limit_h = arith.constant 64 : index
    %extent_h = arith.constant 64 : index
    %shift_h = arith.constant 62 : index
    %step_h = arith.constant 2 : index
    %pad_w = arith.constant 2 : index
    %limit_w = arith.constant 64 : index
    %extent_w = arith.constant 64 : index
    %shift_w = arith.constant 62 : index
    %step_w = arith.constant 2 : index
    %last_tap = arith.constant 63 : index
    %weight_stride = arith.constant 4096 : index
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
          %w = memref.load %weight[%weight_index] : memref<131072xf32>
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

  func.func @stats(%y: memref<268435456xf32>, %bias: memref<64xf32>, %mean: memref<4194304xf32>, %denom: memref<4194304xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c131072 = arith.constant 131072 : index
    %c2048 = arith.constant 2048 : index
    %c64 = arith.constant 64 : index
    %f42800000 = arith.constant 0x42800000 : f32
    %f3727c5ac = arith.constant 0x3727C5AC : f32
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %rows step %one {
      %base = arith.muli %r, %c131072 : index
      %output_base = arith.muli %r, %c2048 : index
      scf.for %g = %zero to %c2048 step %one {
        %offset = arith.muli %g, %c64 : index
        %first = arith.addi %base, %offset : index
        %w1 = memref.load %y[%first] : memref<268435456xf32>
        %grp3 = arith.divui %first, %c131072 : index
        %channel2 = arith.remui %grp3, %c64 : index
        %w4 = memref.load %bias[%channel2] : memref<64xf32>
        %v5 = arith.addf %w1, %w4 : f32
        %t1, %t2 = scf.for %lane = %zero to %c64 step %one iter_args(%a = %f00000000, %b = %f00000000) -> (f32, f32) {
          %index = arith.addi %first, %lane : index
          %w6 = memref.load %y[%index] : memref<268435456xf32>
          %grp8 = arith.divui %index, %c131072 : index
          %channel7 = arith.remui %grp8, %c64 : index
          %w9 = memref.load %bias[%channel7] : memref<64xf32>
          %v10 = arith.addf %w6, %w9 : f32
          %d = arith.subf %v10, %v5 : f32
          %q = arith.mulf %d, %d : f32
          %next1 = arith.addf %a, %d : f32
          %next2 = arith.addf %b, %q : f32
          scf.yield %next1, %next2 : f32, f32
        } {kcert.id = "k"}
        %moment1 = arith.divf %t1, %f42800000 : f32
        %second = arith.divf %t2, %f42800000 : f32
        %square = arith.mulf %moment1, %moment1 : f32
        %raw = arith.subf %second, %square : f32
        %low = arith.cmpf ole, %raw, %f00000000 : f32
        %var = arith.select %low, %f00000000, %raw : f32
        %shifted = arith.addf %var, %f3727c5ac : f32
        %std = math.sqrt %shifted : f32
        %average = arith.addf %v5, %moment1 : f32
        %out_index = arith.addi %output_base, %g : index
        memref.store %average, %mean[%out_index] : memref<4194304xf32>
        memref.store %std, %denom[%out_index] : memref<4194304xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @normalize_gelu(%y: memref<268435456xf32>, %bias: memref<64xf32>, %mean: memref<4194304xf32>, %denom: memref<4194304xf32>, %gamma: memref<64xf32>, %beta: memref<64xf32>, %out: memref<268435456xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c131072 = arith.constant 131072 : index
    %c64 = arith.constant 64 : index
    %f3f3504f3 = arith.constant 0x3F3504F3 : f32
    %f3f000000 = arith.constant 0x3F000000 : f32
    %f3f800000 = arith.constant 0x3F800000 : f32
    scf.for %i = %zero to %count step %one {
      %w1 = memref.load %y[%i] : memref<268435456xf32>
      %grp3 = arith.divui %i, %c131072 : index
      %channel2 = arith.remui %grp3, %c64 : index
      %w4 = memref.load %bias[%channel2] : memref<64xf32>
      %v5 = arith.addf %w1, %w4 : f32
      %grp6 = arith.divui %i, %c64 : index
      %w7 = memref.load %mean[%grp6] : memref<4194304xf32>
      %v8 = arith.subf %v5, %w7 : f32
      %w9 = memref.load %denom[%grp6] : memref<4194304xf32>
      %v10 = arith.divf %v8, %w9 : f32
      %col11 = arith.remui %i, %c64 : index
      %w12 = memref.load %gamma[%col11] : memref<64xf32>
      %v13 = arith.mulf %v10, %w12 : f32
      %w14 = memref.load %beta[%col11] : memref<64xf32>
      %v15 = arith.addf %v13, %w14 : f32
      %z16 = arith.mulf %v15, %f3f3504f3 : f32
      %erf17 = math.erf %z16 {kcert.arithmetic = "fp32-erf-approx/v1"} : f32
      %h18 = arith.mulf %v15, %f3f000000 : f32
      %w19 = arith.addf %f3f800000, %erf17 : f32
      %g20 = arith.mulf %h18, %w19 : f32
      %v21 = arith.mulf %g20, %f3f800000 : f32
      memref.store %v21, %out[%i] : memref<268435456xf32>
    } {kcert.id = "elem"}
    return
  }
}
