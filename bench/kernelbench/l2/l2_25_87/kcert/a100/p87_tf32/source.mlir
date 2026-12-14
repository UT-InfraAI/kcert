module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<67108864xf32>, %w: memref<4608xf32>, %bias: memref<64xf32>, %out: memref<528515072xf32>, %rows: index) {
    %c64516 = arith.constant 64516 : index
    %scaled_rows_64516 = arith.muli %rows, %c64516 : index
    %y = memref.alloc() : memref<528515072xf32>
    func.call @conv2d(%x, %w, %y, %rows) {kcert.stage = "conv"} : (memref<67108864xf32>, memref<4608xf32>, memref<528515072xf32>, index) -> ()
    func.call @activation(%y, %bias, %out, %scaled_rows_64516) {kcert.stage = "activation"} : (memref<528515072xf32>, memref<64xf32>, memref<528515072xf32>, index) -> ()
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

  func.func @activation(%y: memref<528515072xf32>, %bias: memref<64xf32>, %out: memref<528515072xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c64516 = arith.constant 64516 : index
    %c64 = arith.constant 64 : index
    %f3f000000 = arith.constant 0x3F000000 : f32
    %f3e4ccccd = arith.constant 0x3E4CCCCD : f32
    %f3f800000 = arith.constant 0x3F800000 : f32
    %f00000000 = arith.constant 0x00000000 : f32
    %f40000000 = arith.constant 0x40000000 : f32
    %fc0000000 = arith.constant 0xC0000000 : f32
    %fbf800000 = arith.constant 0xBF800000 : f32
    scf.for %i = %zero to %count step %one {
      %w1 = memref.load %y[%i] : memref<528515072xf32>
      %grp3 = arith.divui %i, %c64516 : index
      %channel2 = arith.remui %grp3, %c64 : index
      %w4 = memref.load %bias[%channel2] : memref<64xf32>
      %v5 = arith.addf %w1, %w4 : f32
      %v6 = arith.subf %v5, %f3f000000 : f32
      %v7 = arith.subf %v6, %f3e4ccccd : f32
      %mx8 = math.exp %v7 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %ms9 = math.log1p %mx8 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
      %tneg10 = arith.cmpf ogt, %f00000000, %ms9 : f32
      %td11 = arith.mulf %ms9, %f40000000 : f32
      %tm12 = arith.mulf %ms9, %fc0000000 : f32
      %tt13 = arith.select %tneg10, %td11, %tm12 : f32
      %tx14 = math.exp %tt13 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %tn15 = arith.subf %f3f800000, %tx14 : f32
      %tden16 = arith.addf %f3f800000, %tx14 : f32
      %tq17 = arith.divf %tn15, %tden16 : f32
      %tf18 = arith.mulf %tq17, %fbf800000 : f32
      %th19 = arith.select %tneg10, %tf18, %tq17 : f32
      %mish20 = arith.mulf %v7, %th19 : f32
      memref.store %mish20, %out[%i] : memref<528515072xf32>
    } {kcert.id = "elem"}
    return
  }
}
