module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<134217728xf32>, %w: memref<73728xf32>, %conv_bias: memref<128xf32>, %out: memref<65028096xf32>, %rows: index, %pixels: index) {
    %c1152 = arith.constant 1152 : index
    %nhwc = memref.alloc() : memref<134217728xf32>
    %krsc = memref.alloc() : memref<73728xf32>
    %y = memref.alloc() : memref<260112384xf32>
    func.call @to_nhwc(%x, %nhwc, %pixels) {kcert.stage = "transpose"} : (memref<134217728xf32>, memref<134217728xf32>, index) -> ()
    func.call @to_nhwc_0(%w, %krsc, %c1152) {kcert.stage = "weight"} : (memref<73728xf32>, memref<73728xf32>, index) -> ()
    func.call @conv2d(%nhwc, %krsc, %y, %rows) {kcert.stage = "conv"} : (memref<134217728xf32>, memref<73728xf32>, memref<260112384xf32>, index) -> ()
    func.call @pool(%y, %conv_bias, %out, %rows) {kcert.stage = "pool"} : (memref<260112384xf32>, memref<128xf32>, memref<65028096xf32>, index) -> ()
    return
  }

  func.func @to_nhwc(%input: memref<134217728xf32>, %nhwc: memref<134217728xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %pixels = arith.constant 16384 : index
    %bstride = arith.constant 1048576 : index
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
          %x = memref.load %input[%addr] : memref<134217728xf32>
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
        memref.store %v, %nhwc[%outidx] : memref<134217728xf32>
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

  func.func @conv2d(%input: memref<134217728xf32>, %weight: memref<73728xf32>, %output: memref<260112384xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %plane = arith.constant 1048576 : index
    %batch_stride = arith.constant 1048576 : index
    %out_length = arith.constant 15876 : index
    %terms = arith.constant 576 : index
    %taps = arith.constant 576 : index
    %kernel_w = arith.constant 192 : index
    %out_w = arith.constant 126 : index
    %stride_h = arith.constant 8192 : index
    %step_w = arith.constant 64 : index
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
          %scaled_w = arith.muli %ow, %step_w : index
          %cw = arith.addi %scaled_w, %kw : index
          %offset_h = arith.muli %ch, %stride_h : index
          %column = arith.addi %offset_h, %cw : index
          %local = arith.addi %row, %column : index
          %address = arith.addi %base, %local : index
          %x = memref.load %input[%address] : memref<134217728xf32>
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
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<260112384xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @pool(%y: memref<260112384xf32>, %conv_bias: memref<128xf32>, %output: memref<65028096xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %channels = arith.constant 128 : index
    %plane = arith.constant 15876 : index
    %positions = arith.constant 3969 : index
    %lanes = arith.constant 4 : index
    %pooled_w = arith.constant 63 : index
    %window_w = arith.constant 2 : index
    %pitch_w = arith.constant 126 : index
    %step_h = arith.constant 2 : index
    %step_w = arith.constant 2 : index
    %c_zero = arith.constant 0.0 : f32
    %c_one = arith.constant 1.0 : f32
    %c_two = arith.constant 2.0 : f32
    %c_minus_two = arith.constant -2.0 : f32
    %c_minus_one = arith.constant -1.0 : f32
    %c_half = arith.constant 0.5 : f32
    %c_fifth = arith.constant 0x3E4CCCCD : f32
    %c_three = arith.constant 3.0 : f32
    %c_six = arith.constant 6.0 : f32
    %initial = arith.constant 0xFF800000 : f32
    %f3f800000 = arith.constant 0x3F800000 : f32
    %f00000000 = arith.constant 0x00000000 : f32
    %f40000000 = arith.constant 0x40000000 : f32
    %fc0000000 = arith.constant 0xC0000000 : f32
    %fbf800000 = arith.constant 0xBF800000 : f32
    scf.for %r = %zero to %rows step %one {
      %channel = arith.remui %r, %channels : index
      %base = arith.muli %r, %plane : index
      %out_base = arith.muli %r, %positions : index
      scf.for %position = %zero to %positions step %one {
        %conv_bias_value = memref.load %conv_bias[%channel] : memref<128xf32>
        %folded = scf.for %lane = %zero to %lanes step %one iter_args(%acc = %initial) -> (f32) {
          %out_h = arith.divui %position, %pooled_w : index
          %out_rest_h = arith.remui %position, %pooled_w : index
          %lane_h = arith.divui %lane, %window_w : index
          %lane_rest_h = arith.remui %lane, %window_w : index
          %start_h = arith.muli %out_h, %step_h : index
          %in_h = arith.addi %start_h, %lane_h : index
          %start_w = arith.muli %out_rest_h, %step_w : index
          %in_w = arith.addi %start_w, %lane_rest_h : index
          %off_h = arith.muli %in_h, %pitch_w : index
          %sum_w = arith.addi %off_h, %in_w : index
          %address = arith.addi %base, %sum_w : index
          %loaded = memref.load %y[%address] : memref<260112384xf32>
          %pre0 = arith.addf %loaded, %conv_bias_value : f32
          %pre1 = arith.subf %pre0, %c_half : f32
          %pre2_shifted = arith.addf %pre1, %c_three : f32
          %pre2_below = arith.cmpf ogt, %c_zero, %pre2_shifted : f32
          %pre2_raised = arith.select %pre2_below, %c_zero, %pre2_shifted : f32
          %pre2_above = arith.cmpf ogt, %pre2_raised, %c_six : f32
          %pre2_gate = arith.select %pre2_above, %c_six, %pre2_raised : f32
          %pre2_product = arith.mulf %pre1, %pre2_gate : f32
          %pre2 = arith.divf %pre2_product, %c_six : f32
          %acc_ordered = arith.cmpf ole, %acc, %acc : f32
          %keep_acc = arith.cmpf ole, %pre2, %acc : f32
          %picked = arith.select %keep_acc, %acc, %pre2 : f32
          %retain_nan = arith.select %acc_ordered, %picked, %acc : f32
          %x_ordered = arith.cmpf ole, %pre2, %pre2 : f32
          %next = arith.select %x_ordered, %retain_nan, %pre2 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        %mx1 = math.exp %folded {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %ms2 = math.log1p %mx1 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
        %tneg3 = arith.cmpf ogt, %f00000000, %ms2 : f32
        %td4 = arith.mulf %ms2, %f40000000 : f32
        %tm5 = arith.mulf %ms2, %fc0000000 : f32
        %tt6 = arith.select %tneg3, %td4, %tm5 : f32
        %tx7 = math.exp %tt6 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
        %tn8 = arith.subf %f3f800000, %tx7 : f32
        %tden9 = arith.addf %f3f800000, %tx7 : f32
        %tq10 = arith.divf %tn8, %tden9 : f32
        %tf11 = arith.mulf %tq10, %fbf800000 : f32
        %th12 = arith.select %tneg3, %tf11, %tq10 : f32
        %mish13 = arith.mulf %folded, %th12 : f32
        memref.store %mish13, %output[%out_index] : memref<65028096xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
