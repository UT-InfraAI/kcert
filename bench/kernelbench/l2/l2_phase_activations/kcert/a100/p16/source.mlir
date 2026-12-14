module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<134217728xf32>, %w: memref<36864xf32>, %b0: memref<64xf32>, %x0: memref<135266304xf32>, %x1: memref<136323072xf32>, %w0: memref<16384xf32>, %w1: memref<32768xf32>, %out: memref<536870912xf32>, %pixels: index, %padded0: index, %padded1: index, %weight0_count: index, %parameter_count: index, %packed_rows: index) {
    %c2 = arith.constant 2 : index
    %scaled_packed_rows_2 = arith.muli %packed_rows, %c2 : index
    %nhwc = memref.alloc() : memref<134217728xf32>
    %b0p = memref.alloc() : memref<128xf32>
    func.call @to_nhwc(%x, %nhwc, %pixels) {kcert.stage = "transpose"} : (memref<134217728xf32>, memref<134217728xf32>, index) -> ()
    func.call @pad0(%nhwc, %x0, %padded0) {kcert.stage = "pad0"} : (memref<134217728xf32>, memref<135266304xf32>, index) -> ()
    func.call @pad1(%nhwc, %x1, %padded1) {kcert.stage = "pad1"} : (memref<134217728xf32>, memref<136323072xf32>, index) -> ()
    func.call @pack0(%w, %w0, %weight0_count) {kcert.stage = "pack0"} : (memref<36864xf32>, memref<16384xf32>, index) -> ()
    func.call @pack1(%w, %w1, %scaled_packed_rows_2) {kcert.stage = "pack1"} : (memref<36864xf32>, memref<32768xf32>, index) -> ()
    func.call @parameters(%b0, %b0p, %parameter_count) {kcert.stage = "parameters"} : (memref<64xf32>, memref<128xf32>, index) -> ()
    func.call @conv2d(%x0, %w0, %b0p, %out, %packed_rows) {kcert.stage = "pair0"} : (memref<135266304xf32>, memref<16384xf32>, memref<128xf32>, memref<536870912xf32>, index) -> ()
    func.call @conv2d_0(%x1, %w1, %b0p, %out, %packed_rows) {kcert.stage = "pair1"} : (memref<136323072xf32>, memref<32768xf32>, memref<128xf32>, memref<536870912xf32>, index) -> ()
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
          scf.yield %x : f32
        } {kcert.id = "k"}
        %outidx = arith.addi %obase, %c : index
        memref.store %v, %nhwc[%outidx] : memref<134217728xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @pad0(%nhwc: memref<134217728xf32>, %x0: memref<135266304xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c16512 = arith.constant 16512 : index
    %c129 = arith.constant 129 : index
    %c128 = arith.constant 128 : index
    %c16384 = arith.constant 16384 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %pixel = arith.divui %i, %c64 : index
      %channel = arith.remui %i, %c64 : index
      %batch = arith.divui %pixel, %c16512 : index
      %pos = arith.remui %pixel, %c16512 : index
      %h = arith.divui %pos, %c129 : index
      %w = arith.remui %pos, %c129 : index
      %wh = arith.remui %h, %c128 : index
      %ww = arith.remui %w, %c128 : index
      %b_base = arith.muli %batch, %c16384 : index
      %h_off = arith.muli %wh, %c128 : index
      %row = arith.addi %b_base, %h_off : index
      %local = arith.addi %row, %ww : index
      %base = arith.muli %local, %c64 : index
      %addr = arith.addi %base, %channel : index
      %original = memref.load %nhwc[%addr] : memref<134217728xf32>
      %inside_h = arith.cmpi ult, %h, %c128 : index
      %inside_w = arith.cmpi ult, %w, %c128 : index
      %inside = arith.andi %inside_h, %inside_w : i1
      %word = arith.select %inside, %original, %f00000000 : f32
      memref.store %word, %x0[%i] : memref<135266304xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @pad1(%nhwc: memref<134217728xf32>, %x1: memref<136323072xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c16641 = arith.constant 16641 : index
    %c129 = arith.constant 129 : index
    %c128 = arith.constant 128 : index
    %c16384 = arith.constant 16384 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %pixel = arith.divui %i, %c64 : index
      %channel = arith.remui %i, %c64 : index
      %batch = arith.divui %pixel, %c16641 : index
      %pos = arith.remui %pixel, %c16641 : index
      %h = arith.divui %pos, %c129 : index
      %w = arith.remui %pos, %c129 : index
      %wh = arith.remui %h, %c128 : index
      %ww = arith.remui %w, %c128 : index
      %b_base = arith.muli %batch, %c16384 : index
      %h_off = arith.muli %wh, %c128 : index
      %row = arith.addi %b_base, %h_off : index
      %local = arith.addi %row, %ww : index
      %base = arith.muli %local, %c64 : index
      %addr = arith.addi %base, %channel : index
      %original = memref.load %nhwc[%addr] : memref<134217728xf32>
      %inside_h = arith.cmpi ult, %h, %c128 : index
      %inside_w = arith.cmpi ult, %w, %c128 : index
      %inside = arith.andi %inside_h, %inside_w : i1
      %word = arith.select %inside, %original, %f00000000 : f32
      memref.store %word, %x1[%i] : memref<136323072xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @pack0(%w: memref<36864xf32>, %w0: memref<16384xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c2 = arith.constant 2 : index
    %c3 = arith.constant 3 : index
    %c36864 = arith.constant 36864 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %ic = arith.remui %i, %c64 : index
      %tap_row = arith.divui %i, %c64 : index
      %kw = arith.remui %tap_row, %c2 : index
      %h_row = arith.divui %tap_row, %c2 : index
      %kh = arith.remui %h_row, %one : index
      %channel = arith.divui %h_row, %one : index
      %oc = arith.remui %channel, %c64 : index
      %wp = arith.divui %channel, %c64 : index
      %tw0 = arith.addi %wp, %kw : index
      %tw1 = arith.addi %tw0, %one : index
      %tw = arith.remui %tw1, %c3 : index
      %th0 = arith.addi %kh, %one : index
      %th = arith.remui %th0, %c3 : index
      %ic_base = arith.muli %ic, %c64 : index
      %ic_oc = arith.addi %ic_base, %oc : index
      %h_base = arith.muli %ic_oc, %c3 : index
      %h = arith.addi %h_base, %th : index
      %w_base = arith.muli %h, %c3 : index
      %addr = arith.addi %w_base, %tw : index
      %safe = arith.remui %addr, %c36864 : index
      %original = memref.load %w[%safe] : memref<36864xf32>
      %inside = arith.cmpi ule, %kw, %wp : index
      %word = arith.select %inside, %original, %f00000000 : f32
      memref.store %word, %w0[%i] : memref<16384xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @pack1(%w: memref<36864xf32>, %w1: memref<32768xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c2 = arith.constant 2 : index
    %c3 = arith.constant 3 : index
    %c36864 = arith.constant 36864 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %ic = arith.remui %i, %c64 : index
      %tap_row = arith.divui %i, %c64 : index
      %kw = arith.remui %tap_row, %c2 : index
      %h_row = arith.divui %tap_row, %c2 : index
      %kh = arith.remui %h_row, %c2 : index
      %channel = arith.divui %h_row, %c2 : index
      %oc = arith.remui %channel, %c64 : index
      %wp = arith.divui %channel, %c64 : index
      %tw0 = arith.addi %wp, %kw : index
      %tw1 = arith.addi %tw0, %one : index
      %tw = arith.remui %tw1, %c3 : index
      %th0 = arith.addi %kh, %c2 : index
      %th = arith.remui %th0, %c3 : index
      %ic_base = arith.muli %ic, %c64 : index
      %ic_oc = arith.addi %ic_base, %oc : index
      %h_base = arith.muli %ic_oc, %c3 : index
      %h = arith.addi %h_base, %th : index
      %w_base = arith.muli %h, %c3 : index
      %addr = arith.addi %w_base, %tw : index
      %safe = arith.remui %addr, %c36864 : index
      %original = memref.load %w[%safe] : memref<36864xf32>
      %inside = arith.cmpi ule, %kw, %wp : index
      %word = arith.select %inside, %original, %f00000000 : f32
      memref.store %word, %w1[%i] : memref<32768xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @parameters(%b0: memref<64xf32>, %b0p: memref<128xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    scf.for %i = %zero to %count step %one {
      %c = arith.remui %i, %c64 : index
      %p0 = memref.load %b0[%c] : memref<64xf32>
      memref.store %p0, %b0p[%i] : memref<128xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d(%input: memref<135266304xf32>, %weight: memref<16384xf32>, %b0p: memref<128xf32>, %output: memref<536870912xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %plane = arith.constant 1056768 : index
    %batch_stride = arith.constant 1056768 : index
    %out_length = arith.constant 16384 : index
    %terms = arith.constant 128 : index
    %taps = arith.constant 128 : index
    %kernel_w = arith.constant 128 : index
    %out_w = arith.constant 128 : index
    %stride_h = arith.constant 8256 : index
    %step_w = arith.constant 64 : index
    %zero_float = arith.constant 0.0 : f32
    %f41a00000 = arith.constant 0x41A00000 : f32
    %f40000000 = arith.constant 0x40000000 : f32
    %f3f000000 = arith.constant 0x3F000000 : f32
    %fbf800000 = arith.constant 0xBF800000 : f32
    %f3f800000 = arith.constant 0x3F800000 : f32
    %il_oct = arith.constant 64 : index
    %il_wq = arith.constant 128 : index
    %il_hq = arith.constant 128 : index
    %il_sh = arith.constant 2 : index
    %il_hp = arith.constant 0 : index
    %il_sw = arith.constant 2 : index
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
          %x = memref.load %input[%address] : memref<135266304xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<16384xf32>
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
        %ep_b0 = memref.load %b0p[%channel] : memref<128xf32>
        %ep_o = arith.addf %sum, %ep_b0 : f32
        %high1 = arith.cmpf ogt, %ep_o, %f41a00000 : f32
        %bounded2 = arith.select %high1, %f41a00000, %ep_o : f32
        %e3 = math.exp %bounded2 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
        %e24 = arith.mulf %e3, %e3 : f32
        %twice5 = arith.mulf %e3, %f40000000 : f32
        %num6 = arith.addf %e24, %twice5 : f32
        %den7 = arith.addf %num6, %f40000000 : f32
        %ratio8 = arith.divf %num6, %den7 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
        %mish9 = arith.mulf %ep_o, %ratio8 : f32
        %result10 = arith.select %high1, %ep_o, %mish9 : f32
        %v11 = arith.addf %result10, %f3f000000 : f32
        %p12 = arith.cmpf ole, %v11, %fbf800000 : f32
        %v13 = arith.select %p12, %fbf800000, %v11 : f32
        %p14 = arith.cmpf ole, %f3f800000, %v13 : f32
        %v15 = arith.select %p14, %f3f800000, %v13 : f32
        %v16 = arith.mulf %v15, %f40000000 : f32
        %il_wp = arith.divui %channel, %il_oct : index
        %il_c = arith.remui %channel, %il_oct : index
        %il_img = arith.divui %r, %out_channels : index
        %il_qh = arith.divui %position, %il_wq : index
        %il_qw = arith.remui %position, %il_wq : index
        %il_t1 = arith.muli %il_img, %il_oct : index
        %il_t2 = arith.addi %il_t1, %il_c : index
        %il_t3 = arith.muli %il_t2, %il_hq : index
        %il_t4 = arith.addi %il_t3, %il_qh : index
        %il_t5 = arith.muli %il_t4, %il_sh : index
        %il_t6 = arith.addi %il_t5, %il_hp : index
        %il_t7 = arith.muli %il_t6, %il_wq : index
        %il_t8 = arith.addi %il_t7, %il_qw : index
        %il_t9 = arith.muli %il_t8, %il_sw : index
        %out_index = arith.addi %il_t9, %il_wp : index
        memref.store %v16, %output[%out_index] : memref<536870912xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv2d_0(%input: memref<136323072xf32>, %weight: memref<32768xf32>, %b0p: memref<128xf32>, %output: memref<536870912xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %plane = arith.constant 1065024 : index
    %batch_stride = arith.constant 1065024 : index
    %out_length = arith.constant 16384 : index
    %terms = arith.constant 256 : index
    %taps = arith.constant 256 : index
    %kernel_w = arith.constant 128 : index
    %out_w = arith.constant 128 : index
    %stride_h = arith.constant 8256 : index
    %step_w = arith.constant 64 : index
    %zero_float = arith.constant 0.0 : f32
    %f41a00000 = arith.constant 0x41A00000 : f32
    %f40000000 = arith.constant 0x40000000 : f32
    %f3f000000 = arith.constant 0x3F000000 : f32
    %fbf800000 = arith.constant 0xBF800000 : f32
    %f3f800000 = arith.constant 0x3F800000 : f32
    %il_oct = arith.constant 64 : index
    %il_wq = arith.constant 128 : index
    %il_hq = arith.constant 128 : index
    %il_sh = arith.constant 2 : index
    %il_hp = arith.constant 1 : index
    %il_sw = arith.constant 2 : index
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
          %x = memref.load %input[%address] : memref<136323072xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<32768xf32>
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
        %ep_b0 = memref.load %b0p[%channel] : memref<128xf32>
        %ep_o = arith.addf %sum, %ep_b0 : f32
        %high1 = arith.cmpf ogt, %ep_o, %f41a00000 : f32
        %bounded2 = arith.select %high1, %f41a00000, %ep_o : f32
        %e3 = math.exp %bounded2 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
        %e24 = arith.mulf %e3, %e3 : f32
        %twice5 = arith.mulf %e3, %f40000000 : f32
        %num6 = arith.addf %e24, %twice5 : f32
        %den7 = arith.addf %num6, %f40000000 : f32
        %ratio8 = arith.divf %num6, %den7 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
        %mish9 = arith.mulf %ep_o, %ratio8 : f32
        %result10 = arith.select %high1, %ep_o, %mish9 : f32
        %v11 = arith.addf %result10, %f3f000000 : f32
        %p12 = arith.cmpf ole, %v11, %fbf800000 : f32
        %v13 = arith.select %p12, %fbf800000, %v11 : f32
        %p14 = arith.cmpf ole, %f3f800000, %v13 : f32
        %v15 = arith.select %p14, %f3f800000, %v13 : f32
        %v16 = arith.mulf %v15, %f40000000 : f32
        %il_wp = arith.divui %channel, %il_oct : index
        %il_c = arith.remui %channel, %il_oct : index
        %il_img = arith.divui %r, %out_channels : index
        %il_qh = arith.divui %position, %il_wq : index
        %il_qw = arith.remui %position, %il_wq : index
        %il_t1 = arith.muli %il_img, %il_oct : index
        %il_t2 = arith.addi %il_t1, %il_c : index
        %il_t3 = arith.muli %il_t2, %il_hq : index
        %il_t4 = arith.addi %il_t3, %il_qh : index
        %il_t5 = arith.muli %il_t4, %il_sh : index
        %il_t6 = arith.addi %il_t5, %il_hp : index
        %il_t7 = arith.muli %il_t6, %il_wq : index
        %il_t8 = arith.addi %il_t7, %il_qw : index
        %il_t9 = arith.muli %il_t8, %il_sw : index
        %out_index = arith.addi %il_t9, %il_wp : index
        memref.store %v16, %output[%out_index] : memref<536870912xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
