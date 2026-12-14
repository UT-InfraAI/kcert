module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<25165824xf32>, %w: memref<1296xf32>, %conv_bias: memref<16xf32>, %scale: memref<16xf32>, %multiplier: memref<16xf32>, %out: memref<110215168xf32>, %rows: index) {
    %c53816 = arith.constant 53816 : index
    %scaled_rows_53816 = arith.muli %rows, %c53816 : index
    %y = memref.alloc() : memref<110215168xf32>
    func.call @conv3d(%x, %w, %y, %rows) {kcert.stage = "conv"} : (memref<25165824xf32>, memref<1296xf32>, memref<110215168xf32>, index) -> ()
    func.call @out(%y, %conv_bias, %scale, %multiplier, %out, %scaled_rows_53816) {kcert.stage = "out"} : (memref<110215168xf32>, memref<16xf32>, memref<16xf32>, memref<16xf32>, memref<110215168xf32>, index) -> ()
    return
  }

  func.func @conv3d(%input: memref<25165824xf32>, %weight: memref<1296xf32>, %output: memref<110215168xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 16 : index
    %plane = arith.constant 65536 : index
    %batch_stride = arith.constant 196608 : index
    %out_length = arith.constant 53816 : index
    %terms = arith.constant 81 : index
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
          %x = memref.load %input[%address] : memref<25165824xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<1296xf32>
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
        memref.store %sum, %output[%out_index] : memref<110215168xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @out(%y: memref<110215168xf32>, %conv_bias: memref<16xf32>, %scale: memref<16xf32>, %multiplier: memref<16xf32>, %out: memref<110215168xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c53816 = arith.constant 53816 : index
    %c16 = arith.constant 16 : index
    %f3f800000 = arith.constant 0x3F800000 : f32
    %f00000000 = arith.constant 0x00000000 : f32
    %f40000000 = arith.constant 0x40000000 : f32
    %fc0000000 = arith.constant 0xC0000000 : f32
    %fbf800000 = arith.constant 0xBF800000 : f32
    scf.for %i = %zero to %count step %one {
      %w1 = memref.load %y[%i] : memref<110215168xf32>
      %grp3 = arith.divui %i, %c53816 : index
      %channel2 = arith.remui %grp3, %c16 : index
      %w4 = memref.load %conv_bias[%channel2] : memref<16xf32>
      %v5 = arith.addf %w1, %w4 : f32
      %channel6 = arith.remui %grp3, %c16 : index
      %w7 = memref.load %scale[%channel6] : memref<16xf32>
      %v8 = arith.mulf %v5, %w7 : f32
      %tneg9 = arith.cmpf ogt, %f00000000, %v8 : f32
      %td10 = arith.mulf %v8, %f40000000 : f32
      %tm11 = arith.mulf %v8, %fc0000000 : f32
      %tt12 = arith.select %tneg9, %td10, %tm11 : f32
      %tx13 = math.exp %tt12 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %tn14 = arith.subf %f3f800000, %tx13 : f32
      %tden15 = arith.addf %f3f800000, %tx13 : f32
      %tq16 = arith.divf %tn14, %tden15 : f32
      %tf17 = arith.mulf %tq16, %fbf800000 : f32
      %th18 = arith.select %tneg9, %tf17, %tq16 : f32
      %channel19 = arith.remui %grp3, %c16 : index
      %w20 = memref.load %multiplier[%channel19] : memref<16xf32>
      %v21 = arith.mulf %th18, %w20 : f32
      %neg22 = arith.cmpf ogt, %f00000000, %v21 : f32
      %m23 = arith.mulf %v21, %fbf800000 : f32
      %t24 = arith.select %neg22, %v21, %m23 : f32
      %s25 = math.exp %t24 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %d26 = arith.addf %f3f800000, %s25 : f32
      %num27 = arith.select %neg22, %s25, %f3f800000 : f32
      %sg28 = arith.divf %num27, %d26 : f32
      memref.store %sg28, %out[%i] : memref<110215168xf32>
    } {kcert.id = "elem"}
    return
  }
}
