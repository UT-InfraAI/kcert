module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<8388608xf32>, %w: memref<55296xf32>, %prelaid: memref<55296xf32>, %out: memref<142771200xf32>, %rows: index) {
    %c139425 = arith.constant 139425 : index
    %scaled_rows_139425 = arith.muli %rows, %c139425 : index
    %dense = memref.alloc() : memref<16777216xf32>
    func.call @weight_prelayout(%w, %prelaid) {kcert.stage = "weight"} : (memref<55296xf32>, memref<55296xf32>) -> ()
    func.call @conv3d(%x, %prelaid, %dense, %rows) {kcert.stage = "conv"} : (memref<8388608xf32>, memref<55296xf32>, memref<16777216xf32>, index) -> ()
    func.call @interleave(%dense, %out, %scaled_rows_139425) {kcert.stage = "interleave"} : (memref<16777216xf32>, memref<142771200xf32>, index) -> ()
    return
  }

  func.func @weight_prelayout(%weight: memref<55296xf32>, %prelaid: memref<55296xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %count = arith.constant 55296 : index
    %terms = arith.constant 864 : index
    %taps = arith.constant 27 : index
    %last_tap = arith.constant 26 : index
    %out_channels = arith.constant 64 : index
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
    scf.for %i = %zero to %count step %one {
      %oc = arith.divui %i, %terms : index
      %term = arith.remui %i, %terms : index
      %ic = arith.divui %term, %taps : index
      %tap = arith.remui %term, %taps : index
      %tap_next = arith.addi %tap, %one : index
      %flip_product = arith.muli %tap_next, %last_tap : index
      %flipped = arith.remui %flip_product, %taps : index
      %row0 = arith.muli %ic, %out_channels : index
      %row = arith.addi %row0, %oc : index
      %base = arith.muli %row, %taps : index
      %index = arith.addi %base, %flipped : index
      %w = memref.load %weight[%index] : memref<55296xf32>
      %wb = arith.bitcast %w : f32 to i32
      %wm = arith.andi %wb, %magnitude : i32
      %wn = arith.cmpi ugt, %wm, %infinity : i32
      %wa = arith.addi %wb, %half : i32
      %wk = arith.andi %wa, %keep : i32
      %ws = arith.select %wn, %canonical, %wk : i32
      %wr = arith.bitcast %ws : i32 to f32
      memref.store %wr, %prelaid[%i] : memref<55296xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv3d(%input: memref<8388608xf32>, %weight: memref<55296xf32>, %output: memref<16777216xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 16384 : index
    %batch_stride = arith.constant 524288 : index
    %out_length = arith.constant 16384 : index
    %terms = arith.constant 864 : index
    %taps = arith.constant 27 : index
    %kernel_h = arith.constant 3 : index
    %kernel_w = arith.constant 3 : index
    %out_h = arith.constant 32 : index
    %out_w = arith.constant 32 : index
    %stride_d = arith.constant 1024 : index
    %stride_h = arith.constant 32 : index
    %pad_d = arith.constant 1 : index
    %limit_d = arith.constant 16 : index
    %extent_d = arith.constant 16 : index
    %shift_d = arith.constant 15 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 32 : index
    %extent_h = arith.constant 32 : index
    %shift_h = arith.constant 31 : index
    %pad_w = arith.constant 1 : index
    %limit_w = arith.constant 32 : index
    %extent_w = arith.constant 32 : index
    %shift_w = arith.constant 31 : index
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
          %cd = arith.remui %shifted_d, %extent_d : index
          %padded_h = arith.addi %oh, %kh : index
          %low_h = arith.cmpi uge, %padded_h, %pad_h : index
          %high_h = arith.cmpi ule, %padded_h, %limit_h : index
          %inside_h = arith.andi %low_h, %high_h : i1
          %shifted_h = arith.addi %padded_h, %shift_h : index
          %ch = arith.remui %shifted_h, %extent_h : index
          %padded_w = arith.addi %ow, %kw : index
          %low_w = arith.cmpi uge, %padded_w, %pad_w : index
          %high_w = arith.cmpi ule, %padded_w, %limit_w : index
          %inside_w = arith.andi %low_w, %high_w : i1
          %shifted_w = arith.addi %padded_w, %shift_w : index
          %cw = arith.remui %shifted_w, %extent_w : index
          %inside_3 = arith.andi %inside_d, %inside_h : i1
          %inside = arith.andi %inside_3, %inside_w : i1
          %offset_d = arith.muli %cd, %stride_d : index
          %offset_h = arith.muli %ch, %stride_h : index
          %partial_0 = arith.addi %offset_d, %offset_h : index
          %column = arith.addi %partial_0, %cw : index
          %local = arith.addi %row, %column : index
          %address = arith.addi %base, %local : index
          %x = memref.load %input[%address] : memref<8388608xf32>
          %weight_index = arith.addi %weight_base, %t : index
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
        memref.store %sum, %output[%out_index] : memref<16777216xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @interleave(%dense: memref<16777216xf32>, %output: memref<142771200xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_plane = arith.constant 139425 : index
    %dense_plane = arith.constant 16384 : index
    %out_h = arith.constant 65 : index
    %out_w = arith.constant 65 : index
    %stride_d = arith.constant 2 : index
    %residue_d = arith.constant 1 : index
    %live_d = arith.constant 16 : index
    %stride_h = arith.constant 2 : index
    %residue_h = arith.constant 1 : index
    %live_h = arith.constant 32 : index
    %stride_w = arith.constant 2 : index
    %residue_w = arith.constant 1 : index
    %live_w = arith.constant 32 : index
    %zero_float = arith.constant 0.0 : f32
    scf.for %i = %zero to %count step %one {
      %row = arith.divui %i, %out_plane : index
      %position = arith.remui %i, %out_plane : index
      %o_w = arith.remui %position, %out_w : index
      %rest_w = arith.divui %position, %out_w : index
      %o_h = arith.remui %rest_w, %out_h : index
      %rest_h = arith.divui %rest_w, %out_h : index
      %m_d = arith.remui %rest_h, %stride_d : index
      %in_d = arith.cmpi eq, %m_d, %residue_d : index
      %q_d = arith.divui %rest_h, %stride_d : index
      %w_d = arith.remui %q_d, %live_d : index
      %m_h = arith.remui %o_h, %stride_h : index
      %in_h = arith.cmpi eq, %m_h, %residue_h : index
      %q_h = arith.divui %o_h, %stride_h : index
      %w_h = arith.remui %q_h, %live_h : index
      %live_h_and = arith.andi %in_d, %in_h : i1
      %m_w = arith.remui %o_w, %stride_w : index
      %in_w = arith.cmpi eq, %m_w, %residue_w : index
      %q_w = arith.divui %o_w, %stride_w : index
      %w_w = arith.remui %q_w, %live_w : index
      %live_w_and = arith.andi %live_h_and, %in_w : i1
      %scaled_h = arith.muli %w_d, %live_h : index
      %local_h = arith.addi %scaled_h, %w_h : index
      %scaled_w = arith.muli %local_h, %live_w : index
      %local_w = arith.addi %scaled_w, %w_w : index
      %dense_row = arith.muli %row, %dense_plane : index
      %j = arith.addi %dense_row, %local_w : index
      %v = memref.load %dense[%j] : memref<16777216xf32>
      %y = arith.select %live_w_and, %v, %zero_float : f32
      memref.store %y, %output[%i] : memref<142771200xf32>
    } {kcert.id = "elem"}
    return
  }
}
