module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<67108864xf32>, %w: memref<55296xf32>, %conv_bias: memref<64xf32>, %out: memref<118087680xf32>, %rows: index, %pixels: index) {
    %c1728 = arith.constant 1728 : index
    %c115320 = arith.constant 115320 : index
    %scaled_rows_115320 = arith.muli %rows, %c115320 : index
    %y = memref.alloc() : memref<118087680xf32>
    %ndhwc = memref.alloc() : memref<67108864xf32>
    %krsc = memref.alloc() : memref<55296xf32>
    func.call @to_nhwc(%x, %ndhwc, %pixels) {kcert.stage = "transpose"} : (memref<67108864xf32>, memref<67108864xf32>, index) -> ()
    func.call @to_nhwc_0(%w, %krsc, %c1728) {kcert.stage = "weight"} : (memref<55296xf32>, memref<55296xf32>, index) -> ()
    func.call @conv3d(%ndhwc, %krsc, %y, %rows) {kcert.stage = "volume"} : (memref<67108864xf32>, memref<55296xf32>, memref<118087680xf32>, index) -> ()
    func.call @out(%y, %conv_bias, %out, %scaled_rows_115320) {kcert.stage = "out"} : (memref<118087680xf32>, memref<64xf32>, memref<118087680xf32>, index) -> ()
    return
  }

  func.func @to_nhwc(%input: memref<67108864xf32>, %nhwc: memref<67108864xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %pixels = arith.constant 131072 : index
    %bstride = arith.constant 4194304 : index
    %unit = arith.constant 1 : index
    %channels = arith.constant 32 : index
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
          %x = memref.load %input[%addr] : memref<67108864xf32>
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
        memref.store %v, %nhwc[%outidx] : memref<67108864xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @to_nhwc_0(%input: memref<55296xf32>, %nhwc: memref<55296xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %pixels = arith.constant 27 : index
    %bstride = arith.constant 864 : index
    %unit = arith.constant 1 : index
    %channels = arith.constant 32 : index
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
          %x = memref.load %input[%addr] : memref<55296xf32>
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
        memref.store %v, %nhwc[%outidx] : memref<55296xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv3d(%input: memref<67108864xf32>, %weight: memref<55296xf32>, %output: memref<118087680xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 4194304 : index
    %batch_stride = arith.constant 4194304 : index
    %out_length = arith.constant 115320 : index
    %terms = arith.constant 864 : index
    %taps = arith.constant 864 : index
    %kernel_h = arith.constant 3 : index
    %kernel_w = arith.constant 96 : index
    %out_h = arith.constant 62 : index
    %out_w = arith.constant 62 : index
    %stride_d = arith.constant 131072 : index
    %stride_h = arith.constant 2048 : index
    %step_w = arith.constant 32 : index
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
          %scaled_w = arith.muli %ow, %step_w : index
          %cw = arith.addi %scaled_w, %kw : index
          %offset_d = arith.muli %cd, %stride_d : index
          %offset_h = arith.muli %ch, %stride_h : index
          %partial_0 = arith.addi %offset_d, %offset_h : index
          %column = arith.addi %partial_0, %cw : index
          %local = arith.addi %row, %column : index
          %address = arith.addi %base, %local : index
          %x = memref.load %input[%address] : memref<67108864xf32>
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
          %next = math.fma %wr, %xr, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<118087680xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @out(%y: memref<118087680xf32>, %conv_bias: memref<64xf32>, %out: memref<118087680xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c115320 = arith.constant 115320 : index
    %c64 = arith.constant 64 : index
    %f41a00000 = arith.constant 0x41A00000 : f32
    %f40000000 = arith.constant 0x40000000 : f32
    %f3f800000 = arith.constant 0x3F800000 : f32
    %f00000000 = arith.constant 0x00000000 : f32
    %fc0000000 = arith.constant 0xC0000000 : f32
    %fbf800000 = arith.constant 0xBF800000 : f32
    scf.for %i = %zero to %count step %one {
      %w1 = memref.load %y[%i] : memref<118087680xf32>
      %grp3 = arith.divui %i, %c115320 : index
      %channel2 = arith.remui %grp3, %c64 : index
      %w4 = memref.load %conv_bias[%channel2] : memref<64xf32>
      %v5 = arith.addf %w1, %w4 : f32
      %high6 = arith.cmpf ogt, %v5, %f41a00000 : f32
      %bounded7 = arith.select %high6, %f41a00000, %v5 : f32
      %e8 = math.exp %bounded7  {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
      %e29 = arith.mulf %e8, %e8 : f32
      %twice10 = arith.mulf %e8, %f40000000 : f32
      %num11 = arith.addf %e29, %twice10 : f32
      %den12 = arith.addf %num11, %f40000000 : f32
      %ratio13 = arith.divf %num11, %den12 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
      %mish14 = arith.mulf %v5, %ratio13 : f32
      %result15 = arith.select %high6, %v5, %mish14 : f32
      %tneg16 = arith.cmpf ogt, %f00000000, %result15 : f32
      %td17 = arith.mulf %result15, %f40000000 : f32
      %tm18 = arith.mulf %result15, %fc0000000 : f32
      %tt19 = arith.select %tneg16, %td17, %tm18 : f32
      %tx20 = math.exp %tt19  {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
      %tn21 = arith.subf %f3f800000, %tx20 : f32
      %tden22 = arith.addf %f3f800000, %tx20 : f32
      %tq23 = arith.divf %tn21, %tden22 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
      %tf24 = arith.mulf %tq23, %fbf800000 : f32
      %th25 = arith.select %tneg16, %tf24, %tq23 : f32
      memref.store %th25, %out[%i] : memref<118087680xf32>
    } {kcert.id = "elem"}
    return
  }
}
