module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%input: memref<67108864xf32>, %weight: memref<92160xf32>, %output: memref<129007616xf32>, %rows: index) {
    func.call @conv2d(%input, %weight, %output, %rows) {kcert.stage = "conv2d"} : (memref<67108864xf32>, memref<92160xf32>, memref<129007616xf32>, index) -> ()
    return
  }

  func.func @conv2d(%input: memref<67108864xf32>, %weight: memref<92160xf32>, %output: memref<129007616xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 262144 : index
    %batch_stride = arith.constant 8388608 : index
    %out_length = arith.constant 251968 : index
    %terms = arith.constant 1440 : index
    %taps = arith.constant 45 : index
    %kernel_w = arith.constant 9 : index
    %out_w = arith.constant 496 : index
    %stride_h = arith.constant 512 : index
    %dilation_h = arith.constant 2 : index
    %dilation_w = arith.constant 3 : index
    %pad_h = arith.constant 2 : index
    %limit_h = arith.constant 513 : index
    %extent_h = arith.constant 512 : index
    %shift_h = arith.constant 510 : index
    %pad_w = arith.constant 4 : index
    %limit_w = arith.constant 515 : index
    %extent_w = arith.constant 512 : index
    %shift_w = arith.constant 508 : index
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
          %spread_h = arith.muli %kh, %dilation_h : index
          %padded_h = arith.addi %oh, %spread_h : index
          %low_h = arith.cmpi uge, %padded_h, %pad_h : index
          %high_h = arith.cmpi ule, %padded_h, %limit_h : index
          %inside_h = arith.andi %low_h, %high_h : i1
          %shifted_h = arith.addi %padded_h, %shift_h : index
          %ch = arith.remui %shifted_h, %extent_h : index
          %spread_w = arith.muli %kw, %dilation_w : index
          %padded_w = arith.addi %ow, %spread_w : index
          %low_w = arith.cmpi uge, %padded_w, %pad_w : index
          %high_w = arith.cmpi ule, %padded_w, %limit_w : index
          %inside_w = arith.andi %low_w, %high_w : i1
          %shifted_w = arith.addi %padded_w, %shift_w : index
          %cw = arith.remui %shifted_w, %extent_w : index
          %inside = arith.andi %inside_h, %inside_w : i1
          %offset_h = arith.muli %ch, %stride_h : index
          %column = arith.addi %offset_h, %cw : index
          %local = arith.addi %row, %column : index
          %address = arith.addi %base, %local : index
          %x = memref.load %input[%address] : memref<67108864xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<92160xf32>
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
        memref.store %sum, %output[%out_index] : memref<129007616xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
