module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<268435456xf32>, %w: memref<73728xf32>, %conv_bias: memref<128xf32>, %nhwc: memref<268435456xf32>, %krsc: memref<73728xf32>, %out: memref<528515072xf32>, %rows: index, %pixels: index) {
    func.call @to_nhwc(%x, %nhwc, %pixels) {kcert.stage = "transpose"} : (memref<268435456xf32>, memref<268435456xf32>, index) -> ()
    func.call @to_krsc(%w, %krsc) {kcert.stage = "weight"} : (memref<73728xf32>, memref<73728xf32>) -> ()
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
          scf.yield %x : f32
        } {kcert.id = "k"}
        %outidx = arith.addi %obase, %c : index
        memref.store %v, %nhwc[%outidx] : memref<268435456xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @to_krsc(%weight: memref<73728xf32>, %krsc: memref<73728xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %count = arith.constant 73728 : index
    %channels = arith.constant 64 : index
    %taps = arith.constant 9 : index
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %rest = arith.divui %i, %channels : index
      %tap = arith.remui %rest, %taps : index
      %oc = arith.divui %rest, %taps : index
      %row0 = arith.muli %oc, %channels : index
      %row = arith.addi %row0, %channel : index
      %base = arith.muli %row, %taps : index
      %index = arith.addi %base, %tap : index
      %w = memref.load %weight[%index] : memref<73728xf32>
      memref.store %w, %krsc[%i] : memref<73728xf32>
    } {kcert.id = "elem"}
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
    %ep_f3f800000 = arith.constant 0x3F800000 : f32
    %ep_f00000000 = arith.constant 0x00000000 : f32
    %ep_f40000000 = arith.constant 0x40000000 : f32
    %ep_fc0000000 = arith.constant 0xC0000000 : f32
    %ep_fbf800000 = arith.constant 0xBF800000 : f32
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
        %ep_mx3 = math.exp %ep_biased2 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %ep_ms4 = math.log1p %ep_mx3 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
        %ep_tneg5 = arith.cmpf ogt, %ep_f00000000, %ep_ms4 : f32
        %ep_td6 = arith.mulf %ep_ms4, %ep_f40000000 : f32
        %ep_tm7 = arith.mulf %ep_ms4, %ep_fc0000000 : f32
        %ep_tt8 = arith.select %ep_tneg5, %ep_td6, %ep_tm7 : f32
        %ep_tx9 = math.exp %ep_tt8 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %ep_tn10 = arith.subf %ep_f3f800000, %ep_tx9 : f32
        %ep_tden11 = arith.addf %ep_f3f800000, %ep_tx9 : f32
        %ep_tq12 = arith.divf %ep_tn10, %ep_tden11 : f32
        %ep_tf13 = arith.mulf %ep_tq12, %ep_fbf800000 : f32
        %ep_th14 = arith.select %ep_tneg5, %ep_tf13, %ep_tq12 : f32
        %ep_mish15 = arith.mulf %ep_biased2, %ep_th14 : f32
        %ep_mx16 = math.exp %ep_mish15 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %ep_ms17 = math.log1p %ep_mx16 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
        %ep_tneg18 = arith.cmpf ogt, %ep_f00000000, %ep_ms17 : f32
        %ep_td19 = arith.mulf %ep_ms17, %ep_f40000000 : f32
        %ep_tm20 = arith.mulf %ep_ms17, %ep_fc0000000 : f32
        %ep_tt21 = arith.select %ep_tneg18, %ep_td19, %ep_tm20 : f32
        %ep_tx22 = math.exp %ep_tt21 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %ep_tn23 = arith.subf %ep_f3f800000, %ep_tx22 : f32
        %ep_tden24 = arith.addf %ep_f3f800000, %ep_tx22 : f32
        %ep_tq25 = arith.divf %ep_tn23, %ep_tden24 : f32
        %ep_tf26 = arith.mulf %ep_tq25, %ep_fbf800000 : f32
        %ep_th27 = arith.select %ep_tneg18, %ep_tf26, %ep_tq25 : f32
        %ep_mish28 = arith.mulf %ep_mish15, %ep_th27 : f32
        %out_index = arith.addi %out_base, %position : index
        memref.store %ep_mish28, %output[%out_index] : memref<528515072xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
