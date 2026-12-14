module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<134217728xf32>, %w: memref<9216xf32>, %bias: memref<64xf32>, %out: memref<8258048xf32>, %pixels: index, %images: index, %count: index) {
    %nhwc = memref.alloc() : memref<134217728xf32>
    %krsc = memref.alloc() : memref<24576xf32>
    %minimum = memref.alloc() : memref<8258048xf32>
    func.call @to_nhwc(%x, %nhwc, %pixels) {kcert.stage = "transpose"} : (memref<134217728xf32>, memref<134217728xf32>, index) -> ()
    func.call @pair_krsc(%w, %krsc) {kcert.stage = "weight"} : (memref<9216xf32>, memref<24576xf32>) -> ()
    func.call @conv2d(%nhwc, %krsc, %bias, %minimum, %images) {kcert.stage = "fold"} : (memref<134217728xf32>, memref<24576xf32>, memref<64xf32>, memref<8258048xf32>, index) -> ()
    func.call @activation(%minimum, %out, %count) {kcert.stage = "activation"} : (memref<8258048xf32>, memref<8258048xf32>, index) -> ()
    return
  }

  func.func @to_nhwc(%input: memref<134217728xf32>, %nhwc: memref<134217728xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %pixels = arith.constant 65536 : index
    %bstride = arith.constant 1048576 : index
    %unit = arith.constant 1 : index
    %channels = arith.constant 16 : index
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

  func.func @pair_krsc(%weight: memref<9216xf32>, %krsc: memref<24576xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %count = arith.constant 24576 : index
    %lanes = arith.constant 32 : index
    %channels = arith.constant 16 : index
    %pair_columns = arith.constant 2 : index
    %rows = arith.constant 3 : index
    %out_channels = arith.constant 64 : index
    %columns = arith.constant 3 : index
    %span = arith.constant 4 : index
    %back = arith.constant 3 : index
    %outside = arith.constant 0 : i32
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
    scf.for %i = %zero to %count step %one {
      %lane = arith.remui %i, %lanes : index
      %tap = arith.divui %i, %lanes : index
      %pair = arith.remui %tap, %pair_columns : index
      %row_rest = arith.divui %tap, %pair_columns : index
      %row = arith.remui %row_rest, %rows : index
      %o2 = arith.divui %row_rest, %rows : index
      %parity = arith.divui %o2, %out_channels : index
      %oc = arith.remui %o2, %out_channels : index
      %side = arith.divui %lane, %channels : index
      %channel = arith.remui %lane, %channels : index
      %pair2 = arith.addi %pair, %pair : index
      %even_column = arith.addi %pair2, %side : index
      %column_back = arith.addi %even_column, %back : index
      %odd_column = arith.remui %column_back, %span : index
      %odd = arith.cmpi ugt, %parity, %zero : index
      %column = arith.select %odd, %odd_column, %even_column : index
      %inside = arith.cmpi ult, %column, %columns : index
      %read_column = arith.remui %column, %columns : index
      %plane0 = arith.muli %oc, %channels : index
      %plane = arith.addi %plane0, %channel : index
      %line0 = arith.muli %plane, %rows : index
      %line = arith.addi %line0, %row : index
      %base = arith.muli %line, %columns : index
      %index = arith.addi %base, %read_column : index
      %w = memref.load %weight[%index] : memref<9216xf32>
      %wb = arith.bitcast %w : f32 to i32
      %wm = arith.andi %wb, %magnitude : i32
      %wn = arith.cmpi ugt, %wm, %infinity : i32
      %wa = arith.addi %wb, %half : i32
      %wk = arith.andi %wa, %keep : i32
      %ws = arith.select %wn, %canonical, %wk : i32
      %wr = arith.bitcast %ws : i32 to f32
      %wz = arith.select %inside, %ws, %outside : i32
      %wo = arith.bitcast %wz : i32 to f32
      memref.store %wo, %krsc[%i] : memref<24576xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d(%input: memref<134217728xf32>, %weight: memref<24576xf32>, %b0: memref<64xf32>, %output: memref<8258048xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %plane = arith.constant 1048576 : index
    %batch_stride = arith.constant 1048576 : index
    %out_length = arith.constant 32258 : index
    %terms = arith.constant 192 : index
    %taps = arith.constant 192 : index
    %kernel_w = arith.constant 64 : index
    %out_w = arith.constant 127 : index
    %stride_h = arith.constant 4096 : index
    %step_w = arith.constant 32 : index
    %zero_float = arith.constant 0.0 : f32
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
    %scale = arith.constant 1.0 : f32
    %initial = arith.constant 0x7F800000 : f32
    %group = arith.constant 64 : index
    %groups = arith.constant 2 : index
    %out_pixels = arith.constant 64516 : index
    scf.for %batch = %zero to %rows step %one {
      %base = arith.muli %batch, %batch_stride : index
      %image_base = arith.muli %batch, %out_length : index
      %out_base = arith.muli %image_base, %groups : index
      scf.for %pixel = %zero to %out_pixels step %one {
        %position = arith.divui %pixel, %groups : index
        %parity = arith.remui %pixel, %groups : index
        %group_base = arith.muli %parity, %group : index
        %folded = scf.for %k = %zero to %group step %one iter_args(%best = %initial) -> (f32) {
          %channel = arith.addi %group_base, %k : index
          %weight_base = arith.muli %channel, %terms : index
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
            %w = memref.load %weight[%weight_index] : memref<24576xf32>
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
          } {kcert.id = "loop0.0.0.0"}
          %bias = memref.load %b0[%k] : memref<64xf32>
          %biased = arith.addf %sum, %bias : f32
          %scaled = arith.mulf %biased, %scale : f32
          %acc_ordered = arith.cmpf ole, %best, %best : f32
          %keep_acc = arith.cmpf ole, %best, %scaled : f32
          %picked = arith.select %keep_acc, %best, %scaled : f32
          %next_min = arith.select %acc_ordered, %picked, %best : f32
          scf.yield %next_min : f32
        } {kcert.id = "loop0.0.0"}
        %out_index = arith.addi %out_base, %pixel : index
        memref.store %folded, %output[%out_index] : memref<8258048xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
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
