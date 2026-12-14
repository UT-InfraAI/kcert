module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<67108864xf32>, %w: memref<6912xf32>, %conv_bias: memref<32xf32>, %learned_bias: memref<32xf32>, %out: memref<236175360xf32>, %rows: index) {
    %c115320 = arith.constant 115320 : index
    %scaled_rows_115320 = arith.muli %rows, %c115320 : index
    %y = memref.alloc() : memref<236175360xf32>
    func.call @conv3d(%x, %w, %y, %rows) {kcert.stage = "conv"} : (memref<67108864xf32>, memref<6912xf32>, memref<236175360xf32>, index) -> ()
    func.call @out(%y, %conv_bias, %learned_bias, %out, %scaled_rows_115320) {kcert.stage = "out"} : (memref<236175360xf32>, memref<32xf32>, memref<32xf32>, memref<236175360xf32>, index) -> ()
    return
  }

  func.func @conv3d(%input: memref<67108864xf32>, %weight: memref<6912xf32>, %output: memref<236175360xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 32 : index
    %plane = arith.constant 131072 : index
    %batch_stride = arith.constant 1048576 : index
    %out_length = arith.constant 115320 : index
    %terms = arith.constant 216 : index
    %taps = arith.constant 27 : index
    %kernel_h = arith.constant 3 : index
    %kernel_w = arith.constant 3 : index
    %out_h = arith.constant 62 : index
    %out_w = arith.constant 62 : index
    %stride_d = arith.constant 4096 : index
    %stride_h = arith.constant 64 : index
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
          %cd = arith.addi %od, %kd : index
          %ch = arith.addi %oh, %kh : index
          %cw = arith.addi %ow, %kw : index
          %offset_d = arith.muli %cd, %stride_d : index
          %offset_h = arith.muli %ch, %stride_h : index
          %partial_0 = arith.addi %offset_d, %offset_h : index
          %column = arith.addi %partial_0, %cw : index
          %local = arith.addi %row, %column : index
          %address = arith.addi %base, %local : index
          %x = memref.load %input[%address] : memref<67108864xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<6912xf32>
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
        memref.store %sum, %output[%out_index] : memref<236175360xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @out(%y: memref<236175360xf32>, %conv_bias: memref<32xf32>, %learned_bias: memref<32xf32>, %out: memref<236175360xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c115320 = arith.constant 115320 : index
    %c32 = arith.constant 32 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %f3c23d70a = arith.constant 0x3C23D70A : f32
    %f3f3504f3 = arith.constant 0x3F3504F3 : f32
    %f3f000000 = arith.constant 0x3F000000 : f32
    %f3f800000 = arith.constant 0x3F800000 : f32
    %fbf800000 = arith.constant 0xBF800000 : f32
    scf.for %i = %zero to %count step %one {
      %w1 = memref.load %y[%i] : memref<236175360xf32>
      %grp3 = arith.divui %i, %c115320 : index
      %channel2 = arith.remui %grp3, %c32 : index
      %w4 = memref.load %conv_bias[%channel2] : memref<32xf32>
      %v5 = arith.addf %w1, %w4 : f32
      %p6 = arith.cmpf ole, %v5, %f00000000 : f32
      %v7 = arith.select %p6, %f00000000, %v5 : f32
      %v8 = arith.mulf %v7, %f3c23d70a : f32
      %p9 = arith.cmpf ole, %v7, %f00000000 : f32
      %v10 = arith.select %p9, %v8, %v7 : f32
      %z11 = arith.mulf %v10, %f3f3504f3 : f32
      %erf12 = math.erf %z11 {kcert.arithmetic = "fp32-erf-approx/v1"} : f32
      %h13 = arith.mulf %v10, %f3f000000 : f32
      %w14 = arith.addf %f3f800000, %erf12 : f32
      %g15 = arith.mulf %h13, %w14 : f32
      %neg16 = arith.cmpf ogt, %f00000000, %g15 : f32
      %m17 = arith.mulf %g15, %fbf800000 : f32
      %t18 = arith.select %neg16, %g15, %m17 : f32
      %s19 = math.exp %t18 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %d20 = arith.addf %f3f800000, %s19 : f32
      %num21 = arith.select %neg16, %s19, %f3f800000 : f32
      %sg22 = arith.divf %num21, %d20 : f32
      %channel23 = arith.remui %grp3, %c32 : index
      %w24 = memref.load %learned_bias[%channel23] : memref<32xf32>
      %v25 = arith.addf %sg22, %w24 : f32
      memref.store %v25, %out[%i] : memref<236175360xf32>
    } {kcert.id = "elem"}
    return
  }
}
