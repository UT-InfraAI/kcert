module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%input: memref<67108864xf32>, %weight: memref<6144xf32>, %output: memref<268436480xf32>, %rows: index) {
    func.call @conv_transpose1d(%input, %weight, %output, %rows) {kcert.stage = "conv_transpose1d"} : (memref<67108864xf32>, memref<6144xf32>, memref<268436480xf32>, index) -> ()
    return
  }

  func.func @conv_transpose1d(%input: memref<67108864xf32>, %weight: memref<6144xf32>, %output: memref<268436480xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %length = arith.constant 131072 : index
    %batch_stride = arith.constant 4194304 : index
    %out_length = arith.constant 262145 : index
    %terms = arith.constant 96 : index
    %kernel_width = arith.constant 3 : index
    %dilation_w = arith.constant 2 : index
    %pad_w = arith.constant 3 : index
    %limit_w = arith.constant 262145 : index
    %extent_w = arith.constant 262144 : index
    %shift_w = arith.constant 262141 : index
    %step_w = arith.constant 2 : index
    %last_tap = arith.constant 2 : index
    %weight_stride = arith.constant 192 : index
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
      %weight_base = arith.muli %channel, %kernel_width : index
      %out_base = arith.muli %r, %out_length : index
      scf.for %position = %zero to %out_length step %one {
        %sum = scf.for %t = %zero to %terms step %one iter_args(%acc = %zero_float) -> (f32) {
          %ic = arith.divui %t, %kernel_width : index
          %tap = arith.remui %t, %kernel_width : index
          %row = arith.muli %ic, %length : index
          %spread_w = arith.muli %tap, %dilation_w : index
          %padded = arith.addi %position, %spread_w : index
          %low_w = arith.cmpi uge, %padded, %pad_w : index
          %high_w = arith.cmpi ule, %padded, %limit_w : index
          %inside_w = arith.andi %low_w, %high_w : i1
          %shifted_w = arith.addi %padded, %shift_w : index
          %dilated_w = arith.remui %shifted_w, %extent_w : index
          %phase_w = arith.remui %dilated_w, %step_w : index
          %aligned_w = arith.cmpi eq, %phase_w, %zero : index
          %column = arith.divui %dilated_w, %step_w : index
          %inside = arith.andi %inside_w, %aligned_w : i1
          %local = arith.addi %row, %column : index
          %address = arith.addi %base, %local : index
          %x = memref.load %input[%address] : memref<67108864xf32>
          %weight_row = arith.muli %ic, %weight_stride : index
          %tap_next = arith.addi %tap, %one : index
          %flip_product = arith.muli %tap_next, %last_tap : index
          %flipped = arith.remui %flip_product, %kernel_width : index
          %weight_local = arith.addi %weight_row, %flipped : index
          %weight_index = arith.addi %weight_base, %weight_local : index
          %w = memref.load %weight[%weight_index] : memref<6144xf32>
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
        memref.store %sum, %output[%out_index] : memref<268436480xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
