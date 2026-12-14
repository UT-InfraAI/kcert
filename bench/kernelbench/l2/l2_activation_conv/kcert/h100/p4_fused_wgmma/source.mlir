module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<268435456xf32>, %w: memref<73728xf32>, %conv_bias: memref<128xf32>, %out: memref<528515072xf32>, %rows: index, %pixels: index) {
    %c1152 = arith.constant 1152 : index
    %nhwc = memref.alloc() : memref<268435456xf32>
    %krsc = memref.alloc() : memref<73728xf32>
    func.call @to_nhwc(%x, %nhwc, %pixels) {kcert.stage = "transpose"} : (memref<268435456xf32>, memref<268435456xf32>, index) -> ()
    func.call @to_nhwc_0(%w, %krsc, %c1152) {kcert.stage = "weight"} : (memref<73728xf32>, memref<73728xf32>, index) -> ()
    func.call @conv2d(%nhwc, %krsc, %conv_bias, %out, %rows) {kcert.stage = "conv"} : (memref<268435456xf32>, memref<73728xf32>, memref<128xf32>, memref<528515072xf32>, index) -> ()
    return
  }

  func.func @to_nhwc(%input: memref<268435456xf32>, %nhwc: memref<268435456xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %pixels = arith.constant 65536 : index
    %bstride = arith.constant 4194304 : index
    %unit = arith.constant 1 : index
    %channels = arith.constant 64 : index
    %fz = arith.constant 0.0 : f32
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %pixels : index
      %pixel = arith.remui %r, %pixels : index
      %base = arith.muli %batch, %bstride : index
      %wbase = arith.muli %pixel, %unit : index
      %obase = arith.muli %r, %channels : index
      scf.for %c = %zero to %channels step %one {
        %v = scf.for %t = %zero to %one step %one iter_args(%acc = %fz) -> (f32) {
          %rowv = arith.muli %c, %pixels : index
          %local = arith.addi %rowv, %wbase : index
          %addr = arith.addi %base, %local : index
          %x = memref.load %input[%addr] : memref<268435456xf32>
          %xb = arith.bitcast %x : f32 to i32
          %xm = arith.andi %xb, %magnitude : i32
          %xn = arith.cmpi ugt, %xm, %infinity : i32
          %xa = arith.addi %xb, %half : i32
          %xk = arith.andi %xa, %keep : i32
          %xs = arith.select %xn, %canonical, %xk : i32
          %xr = arith.bitcast %xs : i32 to f32
          scf.yield %xr : f32
        } {kcert.id = "k"}
        %outidx = arith.addi %obase, %c : index
        memref.store %v, %nhwc[%outidx] : memref<268435456xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @to_nhwc_0(%input: memref<73728xf32>, %nhwc: memref<73728xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %pixels = arith.constant 9 : index
    %bstride = arith.constant 576 : index
    %unit = arith.constant 1 : index
    %channels = arith.constant 64 : index
    %fz = arith.constant 0.0 : f32
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %pixels : index
      %pixel = arith.remui %r, %pixels : index
      %base = arith.muli %batch, %bstride : index
      %wbase = arith.muli %pixel, %unit : index
      %obase = arith.muli %r, %channels : index
      scf.for %c = %zero to %channels step %one {
        %v = scf.for %t = %zero to %one step %one iter_args(%acc = %fz) -> (f32) {
          %rowv = arith.muli %c, %pixels : index
          %local = arith.addi %rowv, %wbase : index
          %addr = arith.addi %base, %local : index
          %x = memref.load %input[%addr] : memref<73728xf32>
          %xb = arith.bitcast %x : f32 to i32
          %xm = arith.andi %xb, %magnitude : i32
          %xn = arith.cmpi ugt, %xm, %infinity : i32
          %xa = arith.addi %xb, %half : i32
          %xk = arith.andi %xa, %keep : i32
          %xs = arith.select %xn, %canonical, %xk : i32
          %xr = arith.bitcast %xs : i32 to f32
          scf.yield %xr : f32
        } {kcert.id = "k"}
        %outidx = arith.addi %obase, %c : index
        memref.store %v, %nhwc[%outidx] : memref<73728xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv2d(%input: memref<268435456xf32>, %weight: memref<73728xf32>, %conv_bias: memref<128xf32>, %output: memref<528515072xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %plane = arith.constant 4194304 : index
    %batch_stride = arith.constant 4194304 : index
    %out_length = arith.constant 64516 : index
    %terms = arith.constant 576 : index
    %taps = arith.constant 576 : index
    %kernel_w = arith.constant 192 : index
    %out_w = arith.constant 254 : index
    %stride_h = arith.constant 16384 : index
    %step_w = arith.constant 64 : index
    %zero_float = arith.constant 0.0 : f32
    %ep_f41a00000 = arith.constant 0x41A00000 : f32
    %ep_f40000000 = arith.constant 0x40000000 : f32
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
          %scaled_w = arith.muli %ow, %step_w : index
          %cw = arith.addi %scaled_w, %kw : index
          %offset_h = arith.muli %ch, %stride_h : index
          %column = arith.addi %offset_h, %cw : index
          %local = arith.addi %row, %column : index
          %address = arith.addi %base, %local : index
          %x = memref.load %input[%address] : memref<268435456xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<73728xf32>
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
        %ep_bias1 = memref.load %conv_bias[%channel] : memref<128xf32>
        %ep_biased2 = arith.addf %sum, %ep_bias1 : f32
        %ep_high3 = arith.cmpf ogt, %ep_biased2, %ep_f41a00000 : f32
        %ep_bounded4 = arith.select %ep_high3, %ep_f41a00000, %ep_biased2 : f32
        %ep_e5 = math.exp %ep_bounded4 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
        %ep_e26 = arith.mulf %ep_e5, %ep_e5 : f32
        %ep_twice7 = arith.mulf %ep_e5, %ep_f40000000 : f32
        %ep_num8 = arith.addf %ep_e26, %ep_twice7 : f32
        %ep_den9 = arith.addf %ep_num8, %ep_f40000000 : f32
        %ep_ratio10 = arith.divf %ep_num8, %ep_den9 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
        %ep_mish11 = arith.mulf %ep_biased2, %ep_ratio10 : f32
        %ep_result12 = arith.select %ep_high3, %ep_biased2, %ep_mish11 : f32
        %ep_high13 = arith.cmpf ogt, %ep_result12, %ep_f41a00000 : f32
        %ep_bounded14 = arith.select %ep_high13, %ep_f41a00000, %ep_result12 : f32
        %ep_e15 = math.exp %ep_bounded14 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
        %ep_e216 = arith.mulf %ep_e15, %ep_e15 : f32
        %ep_twice17 = arith.mulf %ep_e15, %ep_f40000000 : f32
        %ep_num18 = arith.addf %ep_e216, %ep_twice17 : f32
        %ep_den19 = arith.addf %ep_num18, %ep_f40000000 : f32
        %ep_ratio20 = arith.divf %ep_num18, %ep_den19 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
        %ep_mish21 = arith.mulf %ep_result12, %ep_ratio20 : f32
        %ep_result22 = arith.select %ep_high13, %ep_result12, %ep_mish21 : f32
        %out_index = arith.addi %out_base, %position : index
        memref.store %ep_result22, %output[%out_index] : memref<528515072xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
