module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<33554432xf32>, %w: memref<131072xf32>, %b0: memref<128xf32>, %out: memref<276889600xf32>, %rows: index) {
    %c16900 = arith.constant 16900 : index
    %scaled_rows_16900 = arith.muli %rows, %c16900 : index
    %y = memref.alloc() : memref<276889600xf32>
    func.call @conv_transpose2d(%x, %w, %y, %rows) {kcert.stage = "conv"} : (memref<33554432xf32>, memref<131072xf32>, memref<276889600xf32>, index) -> ()
    func.call @out(%y, %b0, %out, %scaled_rows_16900) {kcert.stage = "out"} : (memref<276889600xf32>, memref<128xf32>, memref<276889600xf32>, index) -> ()
    return
  }

  func.func @conv_transpose2d(%input: memref<33554432xf32>, %weight: memref<131072xf32>, %output: memref<276889600xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %plane = arith.constant 4096 : index
    %batch_stride = arith.constant 262144 : index
    %out_length = arith.constant 16900 : index
    %terms = arith.constant 1024 : index
    %taps = arith.constant 16 : index
    %kernel_w = arith.constant 4 : index
    %out_w = arith.constant 130 : index
    %stride_h = arith.constant 64 : index
    %pad_h = arith.constant 3 : index
    %limit_h = arith.constant 129 : index
    %extent_h = arith.constant 128 : index
    %shift_h = arith.constant 125 : index
    %step_h = arith.constant 2 : index
    %pad_w = arith.constant 3 : index
    %limit_w = arith.constant 129 : index
    %extent_w = arith.constant 128 : index
    %shift_w = arith.constant 125 : index
    %step_w = arith.constant 2 : index
    %last_tap = arith.constant 15 : index
    %weight_stride = arith.constant 2048 : index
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
          %kh = arith.divui %tap, %kernel_w : index
          %ow = arith.remui %position, %out_w : index
          %oh = arith.divui %position, %out_w : index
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
          %inside_4 = arith.andi %inside_h, %aligned_h : i1
          %inside_3 = arith.andi %inside_4, %inside_w : i1
          %inside = arith.andi %inside_3, %aligned_w : i1
          %offset_h = arith.muli %ch, %stride_h : index
          %column = arith.addi %offset_h, %cw : index
          %local = arith.addi %row, %column : index
          %address = arith.addi %base, %local : index
          %x = memref.load %input[%address] : memref<33554432xf32>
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
        memref.store %sum, %output[%out_index] : memref<276889600xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @out(%y: memref<276889600xf32>, %b0: memref<128xf32>, %out: memref<276889600xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c16900 = arith.constant 16900 : index
    %c128 = arith.constant 128 : index
    %f3f000000 = arith.constant 0x3F000000 : f32
    %f00000000 = arith.constant 0x00000000 : f32
    %f3f3504f3 = arith.constant 0x3F3504F3 : f32
    %f3f800000 = arith.constant 0x3F800000 : f32
    %f40000000 = arith.constant 0x40000000 : f32
    scf.for %i = %zero to %count step %one {
      %w1 = memref.load %y[%i] : memref<276889600xf32>
      %grp3 = arith.divui %i, %c16900 : index
      %channel2 = arith.remui %grp3, %c128 : index
      %w4 = memref.load %b0[%channel2] : memref<128xf32>
      %v5 = arith.addf %w1, %w4 : f32
      %v6 = arith.addf %v5, %f3f000000 : f32
      %p7 = arith.cmpf ole, %f00000000, %v6 : f32
      %v8 = arith.select %p7, %f00000000, %v6 : f32
      %z9 = arith.mulf %v8, %f3f3504f3 : f32
      %erf10 = math.erf %z9 {kcert.arithmetic = "fp32-erf-approx/v1"} : f32
      %h11 = arith.mulf %v8, %f3f000000 : f32
      %w12 = arith.addf %f3f800000, %erf10 : f32
      %g13 = arith.mulf %h11, %w12 : f32
      %v14 = arith.mulf %g13, %f40000000 : f32
      memref.store %v14, %out[%i] : memref<276889600xf32>
    } {kcert.id = "elem"}
    return
  }
}
