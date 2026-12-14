module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<67108864xf32>, %w: memref<4608xf32>, %conv_bias: memref<64xf32>, %out: memref<8192xf32>, %rows: index, %out_rows: index) {
    %y = memref.alloc() : memref<528515072xf32>
    %partial = memref.alloc() : memref<2080768xf32>
    func.call @conv2d(%x, %w, %y, %rows) {kcert.stage = "conv"} : (memref<67108864xf32>, memref<4608xf32>, memref<528515072xf32>, index) -> ()
    func.call @gelu_moments(%y, %conv_bias, %partial, %rows) {kcert.stage = "gelu_moments"} : (memref<528515072xf32>, memref<64xf32>, memref<2080768xf32>, index) -> ()
    func.call @channel_mean(%partial, %out, %out_rows) {kcert.stage = "out"} : (memref<2080768xf32>, memref<8192xf32>, index) -> ()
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
          %x = memref.load %input[%address] : memref<67108864xf32>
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
        memref.store %sum, %output[%out_index] : memref<528515072xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @gelu_moments(%y: memref<528515072xf32>, %conv_bias: memref<64xf32>, %partial: memref<2080768xf32>, %outer: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c64516 = arith.constant 64516 : index
    %c254 = arith.constant 254 : index
    %c64 = arith.constant 64 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %f3d372713 = arith.constant 0x3D372713 : f32
    %f3f4c422a = arith.constant 0x3F4C422A : f32
    %f3f000000 = arith.constant 0x3F000000 : f32
    %f3f800000 = arith.constant 0x3F800000 : f32
    scf.for %o = %zero to %outer step %one {
      %base = arith.muli %o, %c64516 : index
      %out_base = arith.muli %o, %c254 : index
      scf.for %j = %zero to %c254 step %one {
        %jq = arith.muli %j, %one : index
        %first = arith.addi %base, %jq : index
        %total = scf.for %k = %zero to %c254 step %one iter_args(%acc = %f00000000) -> (f32) {
          %kq = arith.muli %k, %c254 : index
          %element = arith.addi %first, %kq : index
          %w1 = memref.load %y[%element] : memref<528515072xf32>
          %grp3 = arith.divui %element, %c64516 : index
          %channel2 = arith.remui %grp3, %c64 : index
          %w4 = memref.load %conv_bias[%channel2] : memref<64xf32>
          %v5 = arith.addf %w1, %w4 : f32
          %sq6 = arith.mulf %v5, %v5 : f32
          %coef7 = arith.mulf %sq6, %f3d372713 : f32
          %cubic8 = math.fma %coef7, %v5, %v5 : f32
          %arg9 = arith.mulf %f3f4c422a, %cubic8 : f32
          %th13 = math.tanh %arg9 {kcert.arithmetic = "h100-tanh-fp32/v1"} : f32
          %half10 = arith.mulf %v5, %f3f000000 : f32
          %sum11 = arith.addf %f3f800000, %th13 : f32
          %gelu12 = arith.mulf %half10, %sum11 : f32
          %next = arith.addf %acc, %gelu12 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %total, %partial[%out_index] : memref<2080768xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @channel_mean(%input: memref<2080768xf32>, %output: memref<8192xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 1 : index
    %count = arith.constant 254 : index
    %pitch = arith.constant 1 : index
    %row_stride = arith.constant 254 : index
    %initial = arith.constant 0.0 : f32
    %divisor = arith.constant 64516.0 : f32
    scf.for %r = %zero to %rows step %one {
      %base = arith.muli %r, %row_stride : index
      %out_base = arith.muli %r, %columns : index
      scf.for %column = %zero to %columns step %one {
        %folded = scf.for %k = %zero to %count step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %k, %pitch : index
          %row_index = arith.addi %base, %offset : index
          %index = arith.addi %row_index, %column : index
          %x = memref.load %input[%index] : memref<2080768xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %averaged = arith.divf %folded, %divisor : f32
        %out_index = arith.addi %out_base, %column : index
        memref.store %averaged, %output[%out_index] : memref<8192xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
