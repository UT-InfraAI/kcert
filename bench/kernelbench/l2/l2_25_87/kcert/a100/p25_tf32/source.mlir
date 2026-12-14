module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<134217728xf32>, %w: memref<9216xf32>, %bias: memref<64xf32>, %out: memref<8258048xf32>, %rows: index, %count: index, %images: index) {
    %y = memref.alloc() : memref<528515072xf32>
    %minimum = memref.alloc() : memref<8258048xf32>
    func.call @conv2d(%x, %w, %y, %rows) {kcert.stage = "conv"} : (memref<134217728xf32>, memref<9216xf32>, memref<528515072xf32>, index) -> ()
    func.call @channel_min(%y, %bias, %minimum, %images) {kcert.stage = "minimum"} : (memref<528515072xf32>, memref<64xf32>, memref<8258048xf32>, index) -> ()
    func.call @activation(%minimum, %out, %count) {kcert.stage = "activation"} : (memref<8258048xf32>, memref<8258048xf32>, index) -> ()
    return
  }

  func.func @conv2d(%input: memref<134217728xf32>, %weight: memref<9216xf32>, %output: memref<528515072xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 65536 : index
    %batch_stride = arith.constant 1048576 : index
    %out_length = arith.constant 64516 : index
    %terms = arith.constant 144 : index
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
          %x = memref.load %input[%address] : memref<134217728xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<9216xf32>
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

  func.func @channel_min(%conv: memref<528515072xf32>, %b0: memref<64xf32>, %output: memref<8258048xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 64516 : index
    %count = arith.constant 64 : index
    %pitch = arith.constant 64516 : index
    %row_stride = arith.constant 4129024 : index
    %scale = arith.constant 0x3F800000 : f32
    %initial = arith.constant 0x7F800000 : f32
    scf.for %r = %zero to %rows step %one {
      %base = arith.muli %r, %row_stride : index
      %out_base = arith.muli %r, %columns : index
      scf.for %column = %zero to %columns step %one {
        %folded = scf.for %k = %zero to %count step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %k, %pitch : index
          %row_index = arith.addi %base, %offset : index
          %index = arith.addi %row_index, %column : index
          %x = memref.load %conv[%index] : memref<528515072xf32>
          %bias = memref.load %b0[%k] : memref<64xf32>
          %biased = arith.addf %x, %bias : f32
          %scaled = arith.mulf %biased, %scale : f32
          %acc_ordered = arith.cmpf ole, %acc, %acc : f32
          %keep_acc = arith.cmpf ole, %acc, %scaled : f32
          %picked = arith.select %keep_acc, %acc, %scaled : f32
          %next = arith.select %acc_ordered, %picked, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %column : index
        memref.store %folded, %output[%out_index] : memref<8258048xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @activation(%minimum: memref<8258048xf32>, %out: memref<8258048xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f3f800000 = arith.constant 0x3F800000 : f32
    %f00000000 = arith.constant 0x00000000 : f32
    %f40000000 = arith.constant 0x40000000 : f32
    %fc0000000 = arith.constant 0xC0000000 : f32
    %fbf800000 = arith.constant 0xBF800000 : f32
    scf.for %i = %zero to %count step %one {
      %w1 = memref.load %minimum[%i] : memref<8258048xf32>
      %tneg2 = arith.cmpf ogt, %f00000000, %w1 : f32
      %td3 = arith.mulf %w1, %f40000000 : f32
      %tm4 = arith.mulf %w1, %fc0000000 : f32
      %tt5 = arith.select %tneg2, %td3, %tm4 : f32
      %tx6 = math.exp %tt5 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %tn7 = arith.subf %f3f800000, %tx6 : f32
      %tden8 = arith.addf %f3f800000, %tx6 : f32
      %tq9 = arith.divf %tn7, %tden8 : f32
      %tf10 = arith.mulf %tq9, %fbf800000 : f32
      %th11 = arith.select %tneg2, %tf10, %tq9 : f32
      %tneg12 = arith.cmpf ogt, %f00000000, %th11 : f32
      %td13 = arith.mulf %th11, %f40000000 : f32
      %tm14 = arith.mulf %th11, %fc0000000 : f32
      %tt15 = arith.select %tneg12, %td13, %tm14 : f32
      %tx16 = math.exp %tt15 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %tn17 = arith.subf %f3f800000, %tx16 : f32
      %tden18 = arith.addf %f3f800000, %tx16 : f32
      %tq19 = arith.divf %tn17, %tden18 : f32
      %tf20 = arith.mulf %tq19, %fbf800000 : f32
      %th21 = arith.select %tneg12, %tf20, %tq19 : f32
      memref.store %th21, %out[%i] : memref<8258048xf32>
    } {kcert.id = "elem"}
    return
  }
}
