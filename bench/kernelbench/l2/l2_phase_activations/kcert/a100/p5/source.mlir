module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<134217728xf32>, %w: memref<65536xf32>, %b0: memref<64xf32>, %subtract: memref<64xf32>, %x0: memref<136851456xf32>, %x1: memref<136851456xf32>, %w0: memref<49152xf32>, %w1: memref<49152xf32>, %out: memref<538970112xf32>, %pixels: index, %parameter_count: index, %packed_rows: index) {
    %c33411 = arith.constant 33411 : index
    %c12 = arith.constant 12 : index
    %scaled_packed_rows_33411 = arith.muli %packed_rows, %c33411 : index
    %scaled_packed_rows_12 = arith.muli %packed_rows, %c12 : index
    %nhwc = memref.alloc() : memref<134217728xf32>
    %b0p = memref.alloc() : memref<128xf32>
    %subtractp = memref.alloc() : memref<128xf32>
    func.call @to_nhwc(%x, %nhwc, %pixels) {kcert.stage = "transpose"} : (memref<134217728xf32>, memref<134217728xf32>, index) -> ()
    func.call @pad(%nhwc, %x0, %x1, %scaled_packed_rows_33411) {kcert.stage = "pad"} : (memref<134217728xf32>, memref<136851456xf32>, memref<136851456xf32>, index) -> ()
    func.call @pack0(%w, %w0, %scaled_packed_rows_12) {kcert.stage = "pack0"} : (memref<65536xf32>, memref<49152xf32>, index) -> ()
    func.call @pack1(%w, %w1, %scaled_packed_rows_12) {kcert.stage = "pack1"} : (memref<65536xf32>, memref<49152xf32>, index) -> ()
    func.call @parameters(%b0, %subtract, %b0p, %subtractp, %parameter_count) {kcert.stage = "parameters"} : (memref<64xf32>, memref<64xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @conv2d(%x0, %w0, %b0p, %subtractp, %out, %packed_rows) {kcert.stage = "pair0"} : (memref<136851456xf32>, memref<49152xf32>, memref<128xf32>, memref<128xf32>, memref<538970112xf32>, index) -> ()
    func.call @conv2d_0(%x1, %w1, %b0p, %subtractp, %out, %packed_rows) {kcert.stage = "pair1"} : (memref<136851456xf32>, memref<49152xf32>, memref<128xf32>, memref<128xf32>, memref<538970112xf32>, index) -> ()
    return
  }

  func.func @to_nhwc(%input: memref<134217728xf32>, %nhwc: memref<134217728xf32>, %rows: index) {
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
          %x = memref.load %input[%addr] : memref<134217728xf32>
          scf.yield %x : f32
        } {kcert.id = "k"}
        %outidx = arith.addi %obase, %c : index
        memref.store %v, %nhwc[%outidx] : memref<134217728xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @pad(%nhwc: memref<134217728xf32>, %x0: memref<136851456xf32>, %x1: memref<136851456xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c66822 = arith.constant 66822 : index
    %c259 = arith.constant 259 : index
    %c255 = arith.constant 255 : index
    %c256 = arith.constant 256 : index
    %c65536 = arith.constant 65536 : index
    %c257 = arith.constant 257 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %pixel = arith.divui %i, %c64 : index
      %ic = arith.remui %i, %c64 : index
      %batch = arith.divui %pixel, %c66822 : index
      %pos = arith.remui %pixel, %c66822 : index
      %h = arith.divui %pos, %c259 : index
      %w = arith.remui %pos, %c259 : index
      %shift_h0 = arith.addi %h, %c255 : index
      %safe_h0 = arith.remui %shift_h0, %c256 : index
      %shift_w0 = arith.addi %w, %c255 : index
      %safe_w0 = arith.remui %shift_w0, %c256 : index
      %bbase0 = arith.muli %batch, %c65536 : index
      %hbase0 = arith.muli %safe_h0, %c256 : index
      %p0_0 = arith.addi %bbase0, %hbase0 : index
      %p1_0 = arith.addi %p0_0, %safe_w0 : index
      %base0 = arith.muli %p1_0, %c64 : index
      %addr0 = arith.addi %base0, %ic : index
      %original0 = memref.load %nhwc[%addr0] : memref<134217728xf32>
      %hl0 = arith.cmpi uge, %h, %one : index
      %hu0 = arith.cmpi ult, %h, %c257 : index
      %wl0 = arith.cmpi uge, %w, %one : index
      %wu0 = arith.cmpi ult, %w, %c257 : index
      %hok0 = arith.andi %hl0, %hu0 : i1
      %wok0 = arith.andi %wl0, %wu0 : i1
      %ok0 = arith.andi %hok0, %wok0 : i1
      %word0 = arith.select %ok0, %original0, %f00000000 : f32
      memref.store %word0, %x0[%i] : memref<136851456xf32>
      %shift_h1 = arith.addi %h, %c256 : index
      %safe_h1 = arith.remui %shift_h1, %c256 : index
      %shift_w1 = arith.addi %w, %c255 : index
      %safe_w1 = arith.remui %shift_w1, %c256 : index
      %bbase1 = arith.muli %batch, %c65536 : index
      %hbase1 = arith.muli %safe_h1, %c256 : index
      %p0_1 = arith.addi %bbase1, %hbase1 : index
      %p1_1 = arith.addi %p0_1, %safe_w1 : index
      %base1 = arith.muli %p1_1, %c64 : index
      %addr1 = arith.addi %base1, %ic : index
      %original1 = memref.load %nhwc[%addr1] : memref<134217728xf32>
      %hl1 = arith.cmpi uge, %h, %zero : index
      %hu1 = arith.cmpi ult, %h, %c256 : index
      %wl1 = arith.cmpi uge, %w, %one : index
      %wu1 = arith.cmpi ult, %w, %c257 : index
      %hok1 = arith.andi %hl1, %hu1 : i1
      %wok1 = arith.andi %wl1, %wu1 : i1
      %ok1 = arith.andi %hok1, %wok1 : i1
      %word1 = arith.select %ok1, %original1, %f00000000 : f32
      memref.store %word1, %x1[%i] : memref<136851456xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @pack0(%w: memref<65536xf32>, %w0: memref<49152xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c3 = arith.constant 3 : index
    %c2 = arith.constant 2 : index
    %c4 = arith.constant 4 : index
    %c65536 = arith.constant 65536 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %ic = arith.remui %i, %c64 : index
      %q0 = arith.divui %i, %c64 : index
      %kw = arith.remui %q0, %c3 : index
      %q1 = arith.divui %q0, %c3 : index
      %kh = arith.remui %q1, %c2 : index
      %channel = arith.divui %q1, %c2 : index
      %oc = arith.remui %channel, %c64 : index
      %wp = arith.divui %channel, %c64 : index
      %kh_next = arith.addi %kh, %one : index
      %kh_flip = arith.remui %kh_next, %c2 : index
      %th_delta = arith.muli %kh_flip, %c2 : index
      %th = arith.addi %th_delta, %one : index
      %tw0 = arith.addi %wp, %c3 : index
      %tw_delta = arith.muli %kw, %c2 : index
      %tw_shift = arith.addi %tw0, %tw_delta : index
      %tw = arith.remui %tw_shift, %c4 : index
      %wp_end = arith.addi %wp, %one : index
      %wl = arith.cmpi uge, %kw, %wp : index
      %wu = arith.cmpi ule, %kw, %wp_end : index
      %inside = arith.andi %wl, %wu : i1
      %icbase = arith.muli %ic, %c64 : index
      %row = arith.addi %icbase, %oc : index
      %hbase = arith.muli %row, %c4 : index
      %haddr = arith.addi %hbase, %th : index
      %wbase = arith.muli %haddr, %c4 : index
      %addr = arith.addi %wbase, %tw : index
      %safe = arith.remui %addr, %c65536 : index
      %raw = memref.load %w[%safe] : memref<65536xf32>
      %word = arith.select %inside, %raw, %f00000000 : f32
      memref.store %word, %w0[%i] : memref<49152xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @pack1(%w: memref<65536xf32>, %w1: memref<49152xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c3 = arith.constant 3 : index
    %c2 = arith.constant 2 : index
    %c4 = arith.constant 4 : index
    %c65536 = arith.constant 65536 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %ic = arith.remui %i, %c64 : index
      %q0 = arith.divui %i, %c64 : index
      %kw = arith.remui %q0, %c3 : index
      %q1 = arith.divui %q0, %c3 : index
      %kh = arith.remui %q1, %c2 : index
      %channel = arith.divui %q1, %c2 : index
      %oc = arith.remui %channel, %c64 : index
      %wp = arith.divui %channel, %c64 : index
      %kh_next = arith.addi %kh, %one : index
      %kh_flip = arith.remui %kh_next, %c2 : index
      %th_delta = arith.muli %kh_flip, %c2 : index
      %th = arith.addi %th_delta, %zero : index
      %tw0 = arith.addi %wp, %c3 : index
      %tw_delta = arith.muli %kw, %c2 : index
      %tw_shift = arith.addi %tw0, %tw_delta : index
      %tw = arith.remui %tw_shift, %c4 : index
      %wp_end = arith.addi %wp, %one : index
      %wl = arith.cmpi uge, %kw, %wp : index
      %wu = arith.cmpi ule, %kw, %wp_end : index
      %inside = arith.andi %wl, %wu : i1
      %icbase = arith.muli %ic, %c64 : index
      %row = arith.addi %icbase, %oc : index
      %hbase = arith.muli %row, %c4 : index
      %haddr = arith.addi %hbase, %th : index
      %wbase = arith.muli %haddr, %c4 : index
      %addr = arith.addi %wbase, %tw : index
      %safe = arith.remui %addr, %c65536 : index
      %raw = memref.load %w[%safe] : memref<65536xf32>
      %word = arith.select %inside, %raw, %f00000000 : f32
      memref.store %word, %w1[%i] : memref<49152xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @parameters(%b0: memref<64xf32>, %subtract: memref<64xf32>, %b0p: memref<128xf32>, %subtractp: memref<128xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    scf.for %i = %zero to %count step %one {
      %c = arith.remui %i, %c64 : index
      %p0 = memref.load %b0[%c] : memref<64xf32>
      memref.store %p0, %b0p[%i] : memref<128xf32>
      %p1 = memref.load %subtract[%c] : memref<64xf32>
      memref.store %p1, %subtractp[%i] : memref<128xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d(%input: memref<136851456xf32>, %weight: memref<49152xf32>, %b0p: memref<128xf32>, %subtractp: memref<128xf32>, %output: memref<538970112xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %plane = arith.constant 4276608 : index
    %batch_stride = arith.constant 4276608 : index
    %out_length = arith.constant 66049 : index
    %terms = arith.constant 384 : index
    %taps = arith.constant 384 : index
    %kernel_w = arith.constant 192 : index
    %out_w = arith.constant 257 : index
    %stride_h = arith.constant 16576 : index
    %step_w = arith.constant 64 : index
    %zero_float = arith.constant 0.0 : f32
    %f3f800000 = arith.constant 0x3F800000 : f32
    %f00000000 = arith.constant 0x00000000 : f32
    %f40000000 = arith.constant 0x40000000 : f32
    %fc0000000 = arith.constant 0xC0000000 : f32
    %fbf800000 = arith.constant 0xBF800000 : f32
    %il_oct = arith.constant 64 : index
    %il_wq = arith.constant 257 : index
    %il_hq = arith.constant 257 : index
    %il_sh = arith.constant 2 : index
    %il_hp = arith.constant 0 : index
    %il_sw = arith.constant 2 : index
    %crop_ph = arith.constant 514 : index
    %crop_pw = arith.constant 514 : index
    %crop_h = arith.constant 513 : index
    %crop_w = arith.constant 513 : index
    %crop_cap = arith.constant 538970112 : index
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
          %x = memref.load %input[%address] : memref<136851456xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<49152xf32>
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
        %ep_s = memref.load %subtractp[%channel] : memref<128xf32>
        %ep_shift = arith.subf %ep_o, %ep_s : f32
        %tneg1 = arith.cmpf ogt, %f00000000, %ep_shift : f32
        %td2 = arith.mulf %ep_shift, %f40000000 : f32
        %tm3 = arith.mulf %ep_shift, %fc0000000 : f32
        %tt4 = arith.select %tneg1, %td2, %tm3 : f32
        %tx5 = math.exp %tt4 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
        %tn6 = arith.subf %f3f800000, %tx5 : f32
        %tden7 = arith.addf %f3f800000, %tx5 : f32
        %tq8 = arith.divf %tn6, %tden7 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
        %tf9 = arith.mulf %tq8, %fbf800000 : f32
        %th10 = arith.select %tneg1, %tf9, %tq8 : f32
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
        %crop_row = arith.divui %out_index, %crop_pw : index
        %crop_n = arith.divui %crop_row, %crop_ph : index
        %crop_y = arith.remui %crop_row, %crop_ph : index
        %crop_x = arith.remui %out_index, %crop_pw : index
        %crop_hin = arith.cmpi ult, %crop_y, %crop_h : index
        %crop_win = arith.cmpi ult, %crop_x, %crop_w : index
        %crop_live = arith.andi %crop_hin, %crop_win : i1
        %crop_nh = arith.muli %crop_n, %crop_h : index
        %crop_r = arith.addi %crop_nh, %crop_y : index
        %crop_base = arith.muli %crop_r, %crop_w : index
        %crop_raw = arith.addi %crop_base, %crop_x : index
        %crop_addr = arith.remui %crop_raw, %crop_cap : index
        scf.if %crop_live {
          memref.store %th10, %output[%crop_addr] : memref<538970112xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv2d_0(%input: memref<136851456xf32>, %weight: memref<49152xf32>, %b0p: memref<128xf32>, %subtractp: memref<128xf32>, %output: memref<538970112xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %plane = arith.constant 4276608 : index
    %batch_stride = arith.constant 4276608 : index
    %out_length = arith.constant 66049 : index
    %terms = arith.constant 384 : index
    %taps = arith.constant 384 : index
    %kernel_w = arith.constant 192 : index
    %out_w = arith.constant 257 : index
    %stride_h = arith.constant 16576 : index
    %step_w = arith.constant 64 : index
    %zero_float = arith.constant 0.0 : f32
    %f3f800000 = arith.constant 0x3F800000 : f32
    %f00000000 = arith.constant 0x00000000 : f32
    %f40000000 = arith.constant 0x40000000 : f32
    %fc0000000 = arith.constant 0xC0000000 : f32
    %fbf800000 = arith.constant 0xBF800000 : f32
    %il_oct = arith.constant 64 : index
    %il_wq = arith.constant 257 : index
    %il_hq = arith.constant 257 : index
    %il_sh = arith.constant 2 : index
    %il_hp = arith.constant 1 : index
    %il_sw = arith.constant 2 : index
    %crop_ph = arith.constant 514 : index
    %crop_pw = arith.constant 514 : index
    %crop_h = arith.constant 513 : index
    %crop_w = arith.constant 513 : index
    %crop_cap = arith.constant 538970112 : index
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
          %x = memref.load %input[%address] : memref<136851456xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<49152xf32>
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
        %ep_s = memref.load %subtractp[%channel] : memref<128xf32>
        %ep_shift = arith.subf %ep_o, %ep_s : f32
        %tneg1 = arith.cmpf ogt, %f00000000, %ep_shift : f32
        %td2 = arith.mulf %ep_shift, %f40000000 : f32
        %tm3 = arith.mulf %ep_shift, %fc0000000 : f32
        %tt4 = arith.select %tneg1, %td2, %tm3 : f32
        %tx5 = math.exp %tt4 {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
        %tn6 = arith.subf %f3f800000, %tx5 : f32
        %tden7 = arith.addf %f3f800000, %tx5 : f32
        %tq8 = arith.divf %tn6, %tden7 {kcert.arithmetic = "fp32-div-hw/v1"} : f32
        %tf9 = arith.mulf %tq8, %fbf800000 : f32
        %th10 = arith.select %tneg1, %tf9, %tq8 : f32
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
        %crop_row = arith.divui %out_index, %crop_pw : index
        %crop_n = arith.divui %crop_row, %crop_ph : index
        %crop_y = arith.remui %crop_row, %crop_ph : index
        %crop_x = arith.remui %out_index, %crop_pw : index
        %crop_hin = arith.cmpi ult, %crop_y, %crop_h : index
        %crop_win = arith.cmpi ult, %crop_x, %crop_w : index
        %crop_live = arith.andi %crop_hin, %crop_win : i1
        %crop_nh = arith.muli %crop_n, %crop_h : index
        %crop_r = arith.addi %crop_nh, %crop_y : index
        %crop_base = arith.muli %crop_r, %crop_w : index
        %crop_raw = arith.addi %crop_base, %crop_x : index
        %crop_addr = arith.remui %crop_raw, %crop_cap : index
        scf.if %crop_live {
          memref.store %th10, %output[%crop_addr] : memref<538970112xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
