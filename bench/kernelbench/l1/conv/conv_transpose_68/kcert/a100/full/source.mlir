module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<134217728xf32>, %w: memref<153600xf32>, %prelaid: memref<153600xf32>, %out: memref<312508416xf32>, %rows: index) {
    func.call @weight_prelayout(%w, %prelaid) {kcert.stage = "weight"} : (memref<153600xf32>, memref<153600xf32>) -> ()
    func.call @conv3d(%x, %prelaid, %out, %rows) {kcert.stage = "conv"} : (memref<134217728xf32>, memref<153600xf32>, memref<312508416xf32>, index) -> ()
    return
  }

  func.func @weight_prelayout(%weight: memref<153600xf32>, %prelaid: memref<153600xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %count = arith.constant 153600 : index
    %terms = arith.constant 2400 : index
    %taps = arith.constant 75 : index
    %last_tap = arith.constant 74 : index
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
      %w = memref.load %weight[%index] : memref<153600xf32>
      %wb = arith.bitcast %w : f32 to i32
      %wm = arith.andi %wb, %magnitude : i32
      %wn = arith.cmpi ugt, %wm, %infinity : i32
      %wa = arith.addi %wb, %half : i32
      %wk = arith.andi %wa, %keep : i32
      %ws = arith.select %wn, %canonical, %wk : i32
      %wr = arith.bitcast %ws : i32 to f32
      memref.store %wr, %prelaid[%i] : memref<153600xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv3d(%input: memref<134217728xf32>, %weight: memref<153600xf32>, %output: memref<312508416xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 262144 : index
    %batch_stride = arith.constant 8388608 : index
    %out_length = arith.constant 305184 : index
    %terms = arith.constant 2400 : index
    %taps = arith.constant 75 : index
    %kernel_h = arith.constant 5 : index
    %kernel_w = arith.constant 5 : index
    %out_h = arith.constant 68 : index
    %out_w = arith.constant 68 : index
    %stride_d = arith.constant 4096 : index
    %stride_h = arith.constant 64 : index
    %pad_d = arith.constant 2 : index
    %limit_d = arith.constant 65 : index
    %extent_d = arith.constant 64 : index
    %shift_d = arith.constant 62 : index
    %pad_h = arith.constant 4 : index
    %limit_h = arith.constant 67 : index
    %extent_h = arith.constant 64 : index
    %shift_h = arith.constant 60 : index
    %pad_w = arith.constant 4 : index
    %limit_w = arith.constant 67 : index
    %extent_w = arith.constant 64 : index
    %shift_w = arith.constant 60 : index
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
          %x = memref.load %input[%address] : memref<134217728xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<153600xf32>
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
        memref.store %sum, %output[%out_index] : memref<312508416xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
