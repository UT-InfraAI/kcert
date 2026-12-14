module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<134217728xf32>, %w: memref<36864xf32>, %b0: memref<64xf32>, %out: memref<536870912xf32>, %rows: index, %pixels: index) {
    %c65536 = arith.constant 65536 : index
    %scaled_rows_65536 = arith.muli %rows, %c65536 : index
    %nhwc = memref.alloc() : memref<134217728xf32>
    %w0 = memref.alloc() : memref<4096xf32>
    %w1 = memref.alloc() : memref<8192xf32>
    %w2 = memref.alloc() : memref<8192xf32>
    %w3 = memref.alloc() : memref<16384xf32>
    %y0 = memref.alloc() : memref<134217728xf32>
    %y1 = memref.alloc() : memref<135266304xf32>
    %y2 = memref.alloc() : memref<135266304xf32>
    %y3 = memref.alloc() : memref<136323072xf32>
    func.call @to_nhwc(%x, %nhwc, %pixels) {kcert.stage = "transpose"} : (memref<134217728xf32>, memref<134217728xf32>, index) -> ()
    func.call @phase_krsc(%w, %w0) {kcert.stage = "weight0"} : (memref<36864xf32>, memref<4096xf32>) -> ()
    func.call @phase_krsc_0(%w, %w1, %w2) {kcert.stage = "weight12"} : (memref<36864xf32>, memref<8192xf32>, memref<8192xf32>) -> ()
    func.call @phase_krsc_1(%w, %w3) {kcert.stage = "weight3"} : (memref<36864xf32>, memref<16384xf32>) -> ()
    func.call @conv2d(%nhwc, %w0, %y0, %rows) {kcert.stage = "phase0"} : (memref<134217728xf32>, memref<4096xf32>, memref<134217728xf32>, index) -> ()
    func.call @conv2d_0(%nhwc, %w1, %y1, %rows) {kcert.stage = "phase1"} : (memref<134217728xf32>, memref<8192xf32>, memref<135266304xf32>, index) -> ()
    func.call @conv2d_1(%nhwc, %w2, %y2, %rows) {kcert.stage = "phase2"} : (memref<134217728xf32>, memref<8192xf32>, memref<135266304xf32>, index) -> ()
    func.call @conv2d_2(%nhwc, %w3, %y3, %rows) {kcert.stage = "phase3"} : (memref<134217728xf32>, memref<16384xf32>, memref<136323072xf32>, index) -> ()
    func.call @out(%y0, %y1, %y2, %y3, %b0, %out, %scaled_rows_65536) {kcert.stage = "out"} : (memref<134217728xf32>, memref<135266304xf32>, memref<135266304xf32>, memref<136323072xf32>, memref<64xf32>, memref<536870912xf32>, index) -> ()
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

  func.func @phase_krsc(%w: memref<36864xf32>, %w0: memref<4096xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c2 = arith.constant 2 : index
    %c3 = arith.constant 3 : index
    %c4096 = arith.constant 4096 : index
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
    scf.for %i = %zero to %c4096 step %one {
      %ic = arith.remui %i, %c64 : index
      %t = arith.divui %i, %c64 : index
      %ic_base = arith.muli %ic, %c64 : index
      %jw0 = arith.remui %t, %one : index
      %hrow0 = arith.divui %t, %one : index
      %jh0 = arith.remui %hrow0, %one : index
      %oc0 = arith.divui %hrow0, %one : index
      %jh_next0 = arith.addi %jh0, %one : index
      %jh_prod0 = arith.muli %jh_next0, %zero : index
      %jh_rev0 = arith.remui %jh_prod0, %one : index
      %th_two0 = arith.muli %jh_rev0, %c2 : index
      %th0 = arith.addi %th_two0, %one : index
      %jw_next0 = arith.addi %jw0, %one : index
      %jw_prod0 = arith.muli %jw_next0, %zero : index
      %jw_rev0 = arith.remui %jw_prod0, %one : index
      %tw_two0 = arith.muli %jw_rev0, %c2 : index
      %tw0 = arith.addi %tw_two0, %one : index
      %row0 = arith.addi %ic_base, %oc0 : index
      %hbase0 = arith.muli %row0, %c3 : index
      %h0 = arith.addi %hbase0, %th0 : index
      %wbase0 = arith.muli %h0, %c3 : index
      %addr0 = arith.addi %wbase0, %tw0 : index
      %raw0 = memref.load %w[%addr0] : memref<36864xf32>
      %rb0 = arith.bitcast %raw0 : f32 to i32
      %rm0 = arith.andi %rb0, %magnitude : i32
      %rn0 = arith.cmpi ugt, %rm0, %infinity : i32
      %ra0 = arith.addi %rb0, %half : i32
      %rk0 = arith.andi %ra0, %keep : i32
      %rs0 = arith.select %rn0, %canonical, %rk0 : i32
      %rr0 = arith.bitcast %rs0 : i32 to f32
      memref.store %rr0, %w0[%i] : memref<4096xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @phase_krsc_0(%w: memref<36864xf32>, %w1: memref<8192xf32>, %w2: memref<8192xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c2 = arith.constant 2 : index
    %c3 = arith.constant 3 : index
    %c8192 = arith.constant 8192 : index
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
    scf.for %i = %zero to %c8192 step %one {
      %ic = arith.remui %i, %c64 : index
      %t = arith.divui %i, %c64 : index
      %ic_base = arith.muli %ic, %c64 : index
      %jw1 = arith.remui %t, %c2 : index
      %hrow1 = arith.divui %t, %c2 : index
      %jh1 = arith.remui %hrow1, %one : index
      %oc1 = arith.divui %hrow1, %one : index
      %jh_next1 = arith.addi %jh1, %one : index
      %jh_prod1 = arith.muli %jh_next1, %zero : index
      %jh_rev1 = arith.remui %jh_prod1, %one : index
      %th_two1 = arith.muli %jh_rev1, %c2 : index
      %th1 = arith.addi %th_two1, %one : index
      %jw_next1 = arith.addi %jw1, %one : index
      %jw_prod1 = arith.muli %jw_next1, %one : index
      %jw_rev1 = arith.remui %jw_prod1, %c2 : index
      %tw_two1 = arith.muli %jw_rev1, %c2 : index
      %tw1 = arith.addi %tw_two1, %zero : index
      %row1 = arith.addi %ic_base, %oc1 : index
      %hbase1 = arith.muli %row1, %c3 : index
      %h1 = arith.addi %hbase1, %th1 : index
      %wbase1 = arith.muli %h1, %c3 : index
      %addr1 = arith.addi %wbase1, %tw1 : index
      %raw1 = memref.load %w[%addr1] : memref<36864xf32>
      %rb1 = arith.bitcast %raw1 : f32 to i32
      %rm1 = arith.andi %rb1, %magnitude : i32
      %rn1 = arith.cmpi ugt, %rm1, %infinity : i32
      %ra1 = arith.addi %rb1, %half : i32
      %rk1 = arith.andi %ra1, %keep : i32
      %rs1 = arith.select %rn1, %canonical, %rk1 : i32
      %rr1 = arith.bitcast %rs1 : i32 to f32
      memref.store %rr1, %w1[%i] : memref<8192xf32>
      %jw2 = arith.remui %t, %one : index
      %hrow2 = arith.divui %t, %one : index
      %jh2 = arith.remui %hrow2, %c2 : index
      %oc2 = arith.divui %hrow2, %c2 : index
      %jh_next2 = arith.addi %jh2, %one : index
      %jh_prod2 = arith.muli %jh_next2, %one : index
      %jh_rev2 = arith.remui %jh_prod2, %c2 : index
      %th_two2 = arith.muli %jh_rev2, %c2 : index
      %th2 = arith.addi %th_two2, %zero : index
      %jw_next2 = arith.addi %jw2, %one : index
      %jw_prod2 = arith.muli %jw_next2, %zero : index
      %jw_rev2 = arith.remui %jw_prod2, %one : index
      %tw_two2 = arith.muli %jw_rev2, %c2 : index
      %tw2 = arith.addi %tw_two2, %one : index
      %row2 = arith.addi %ic_base, %oc2 : index
      %hbase2 = arith.muli %row2, %c3 : index
      %h2 = arith.addi %hbase2, %th2 : index
      %wbase2 = arith.muli %h2, %c3 : index
      %addr2 = arith.addi %wbase2, %tw2 : index
      %raw2 = memref.load %w[%addr2] : memref<36864xf32>
      %rb2 = arith.bitcast %raw2 : f32 to i32
      %rm2 = arith.andi %rb2, %magnitude : i32
      %rn2 = arith.cmpi ugt, %rm2, %infinity : i32
      %ra2 = arith.addi %rb2, %half : i32
      %rk2 = arith.andi %ra2, %keep : i32
      %rs2 = arith.select %rn2, %canonical, %rk2 : i32
      %rr2 = arith.bitcast %rs2 : i32 to f32
      memref.store %rr2, %w2[%i] : memref<8192xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @phase_krsc_1(%w: memref<36864xf32>, %w3: memref<16384xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c2 = arith.constant 2 : index
    %c3 = arith.constant 3 : index
    %c16384 = arith.constant 16384 : index
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
    scf.for %i = %zero to %c16384 step %one {
      %ic = arith.remui %i, %c64 : index
      %t = arith.divui %i, %c64 : index
      %ic_base = arith.muli %ic, %c64 : index
      %jw3 = arith.remui %t, %c2 : index
      %hrow3 = arith.divui %t, %c2 : index
      %jh3 = arith.remui %hrow3, %c2 : index
      %oc3 = arith.divui %hrow3, %c2 : index
      %jh_next3 = arith.addi %jh3, %one : index
      %jh_prod3 = arith.muli %jh_next3, %one : index
      %jh_rev3 = arith.remui %jh_prod3, %c2 : index
      %th_two3 = arith.muli %jh_rev3, %c2 : index
      %th3 = arith.addi %th_two3, %zero : index
      %jw_next3 = arith.addi %jw3, %one : index
      %jw_prod3 = arith.muli %jw_next3, %one : index
      %jw_rev3 = arith.remui %jw_prod3, %c2 : index
      %tw_two3 = arith.muli %jw_rev3, %c2 : index
      %tw3 = arith.addi %tw_two3, %zero : index
      %row3 = arith.addi %ic_base, %oc3 : index
      %hbase3 = arith.muli %row3, %c3 : index
      %h3 = arith.addi %hbase3, %th3 : index
      %wbase3 = arith.muli %h3, %c3 : index
      %addr3 = arith.addi %wbase3, %tw3 : index
      %raw3 = memref.load %w[%addr3] : memref<36864xf32>
      %rb3 = arith.bitcast %raw3 : f32 to i32
      %rm3 = arith.andi %rb3, %magnitude : i32
      %rn3 = arith.cmpi ugt, %rm3, %infinity : i32
      %ra3 = arith.addi %rb3, %half : i32
      %rk3 = arith.andi %ra3, %keep : i32
      %rs3 = arith.select %rn3, %canonical, %rk3 : i32
      %rr3 = arith.bitcast %rs3 : i32 to f32
      memref.store %rr3, %w3[%i] : memref<16384xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d(%input: memref<134217728xf32>, %weight: memref<4096xf32>, %output: memref<134217728xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 1048576 : index
    %batch_stride = arith.constant 1048576 : index
    %out_length = arith.constant 16384 : index
    %terms = arith.constant 64 : index
    %taps = arith.constant 64 : index
    %kernel_w = arith.constant 64 : index
    %out_w = arith.constant 128 : index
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
          %w = memref.load %weight[%weight_index] : memref<4096xf32>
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
        memref.store %sum, %output[%out_index] : memref<134217728xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv2d_0(%input: memref<134217728xf32>, %weight: memref<8192xf32>, %output: memref<135266304xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 1048576 : index
    %batch_stride = arith.constant 1048576 : index
    %out_length = arith.constant 16512 : index
    %terms = arith.constant 128 : index
    %taps = arith.constant 128 : index
    %kernel_w = arith.constant 128 : index
    %out_w = arith.constant 129 : index
    %stride_h = arith.constant 8192 : index
    %step_w = arith.constant 64 : index
    %pad_w = arith.constant 64 : index
    %limit_w = arith.constant 8255 : index
    %extent_w = arith.constant 8192 : index
    %shift_w = arith.constant 8128 : index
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
          %padded_w = arith.addi %scaled_w, %kw : index
          %low_w = arith.cmpi uge, %padded_w, %pad_w : index
          %high_w = arith.cmpi ule, %padded_w, %limit_w : index
          %inside_w = arith.andi %low_w, %high_w : i1
          %shifted_w = arith.addi %padded_w, %shift_w : index
          %cw = arith.remui %shifted_w, %extent_w : index
          %offset_h = arith.muli %ch, %stride_h : index
          %column = arith.addi %offset_h, %cw : index
          %local = arith.addi %row, %column : index
          %address = arith.addi %base, %local : index
          %x = memref.load %input[%address] : memref<134217728xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<8192xf32>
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
          %product = math.fma %wr, %xr, %acc : f32
          %next = arith.select %inside_w, %product, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<135266304xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv2d_1(%input: memref<134217728xf32>, %weight: memref<8192xf32>, %output: memref<135266304xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 1048576 : index
    %batch_stride = arith.constant 1048576 : index
    %out_length = arith.constant 16512 : index
    %terms = arith.constant 128 : index
    %taps = arith.constant 128 : index
    %kernel_w = arith.constant 64 : index
    %out_w = arith.constant 128 : index
    %stride_h = arith.constant 8192 : index
    %step_w = arith.constant 64 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 128 : index
    %extent_h = arith.constant 128 : index
    %shift_h = arith.constant 127 : index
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
          %padded_h = arith.addi %oh, %kh : index
          %low_h = arith.cmpi uge, %padded_h, %pad_h : index
          %high_h = arith.cmpi ule, %padded_h, %limit_h : index
          %inside_h = arith.andi %low_h, %high_h : i1
          %shifted_h = arith.addi %padded_h, %shift_h : index
          %ch = arith.remui %shifted_h, %extent_h : index
          %scaled_w = arith.muli %ow, %step_w : index
          %cw = arith.addi %scaled_w, %kw : index
          %offset_h = arith.muli %ch, %stride_h : index
          %column = arith.addi %offset_h, %cw : index
          %local = arith.addi %row, %column : index
          %address = arith.addi %base, %local : index
          %x = memref.load %input[%address] : memref<134217728xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<8192xf32>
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
          %product = math.fma %wr, %xr, %acc : f32
          %next = arith.select %inside_h, %product, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<135266304xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv2d_2(%input: memref<134217728xf32>, %weight: memref<16384xf32>, %output: memref<136323072xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 1048576 : index
    %batch_stride = arith.constant 1048576 : index
    %out_length = arith.constant 16641 : index
    %terms = arith.constant 256 : index
    %taps = arith.constant 256 : index
    %kernel_w = arith.constant 128 : index
    %out_w = arith.constant 129 : index
    %stride_h = arith.constant 8192 : index
    %step_w = arith.constant 64 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 128 : index
    %extent_h = arith.constant 128 : index
    %shift_h = arith.constant 127 : index
    %pad_w = arith.constant 64 : index
    %limit_w = arith.constant 8255 : index
    %extent_w = arith.constant 8192 : index
    %shift_w = arith.constant 8128 : index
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
          %padded_h = arith.addi %oh, %kh : index
          %low_h = arith.cmpi uge, %padded_h, %pad_h : index
          %high_h = arith.cmpi ule, %padded_h, %limit_h : index
          %inside_h = arith.andi %low_h, %high_h : i1
          %shifted_h = arith.addi %padded_h, %shift_h : index
          %ch = arith.remui %shifted_h, %extent_h : index
          %scaled_w = arith.muli %ow, %step_w : index
          %padded_w = arith.addi %scaled_w, %kw : index
          %low_w = arith.cmpi uge, %padded_w, %pad_w : index
          %high_w = arith.cmpi ule, %padded_w, %limit_w : index
          %inside_w = arith.andi %low_w, %high_w : i1
          %shifted_w = arith.addi %padded_w, %shift_w : index
          %cw = arith.remui %shifted_w, %extent_w : index
          %inside = arith.andi %inside_h, %inside_w : i1
          %offset_h = arith.muli %ch, %stride_h : index
          %column = arith.addi %offset_h, %cw : index
          %local = arith.addi %row, %column : index
          %address = arith.addi %base, %local : index
          %x = memref.load %input[%address] : memref<134217728xf32>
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
          %product = math.fma %wr, %xr, %acc : f32
          %next = arith.select %inside, %product, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<136323072xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @out(%y0: memref<134217728xf32>, %y1: memref<135266304xf32>, %y2: memref<135266304xf32>, %y3: memref<136323072xf32>, %b0: memref<64xf32>, %out: memref<536870912xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c65536 = arith.constant 65536 : index
    %c256 = arith.constant 256 : index
    %c2 = arith.constant 2 : index
    %c64 = arith.constant 64 : index
    %c16384 = arith.constant 16384 : index
    %c128 = arith.constant 128 : index
    %c16512 = arith.constant 16512 : index
    %c129 = arith.constant 129 : index
    %c16641 = arith.constant 16641 : index
    %c130 = arith.constant 130 : index
    %f3f800000 = arith.constant 0x3F800000 : f32
    %f00000000 = arith.constant 0x00000000 : f32
    %f40000000 = arith.constant 0x40000000 : f32
    %fc0000000 = arith.constant 0xC0000000 : f32
    %fbf800000 = arith.constant 0xBF800000 : f32
    %f3f000000 = arith.constant 0x3F000000 : f32
    scf.for %i = %zero to %count step %one {
      %row = arith.divui %i, %c65536 : index
      %position = arith.remui %i, %c65536 : index
      %h = arith.divui %position, %c256 : index
      %w = arith.remui %position, %c256 : index
      %hr = arith.remui %h, %c2 : index
      %wr = arith.remui %w, %c2 : index
      %hq = arith.divui %h, %c2 : index
      %wq = arith.divui %w, %c2 : index
      %c = arith.remui %row, %c64 : index
      %base0 = arith.muli %row, %c16384 : index
      %hoff0 = arith.muli %hq, %c128 : index
      %local0 = arith.addi %hoff0, %wq : index
      %row0 = arith.addi %base0, %local0 : index
      %address0 = arith.addi %row0, %zero : index
      %word0 = memref.load %y0[%address0] : memref<134217728xf32>
      %base1 = arith.muli %row, %c16512 : index
      %hoff1 = arith.muli %hq, %c129 : index
      %local1 = arith.addi %hoff1, %wq : index
      %row1 = arith.addi %base1, %local1 : index
      %address1 = arith.addi %row1, %one : index
      %word1 = memref.load %y1[%address1] : memref<135266304xf32>
      %base2 = arith.muli %row, %c16512 : index
      %hoff2 = arith.muli %hq, %c128 : index
      %local2 = arith.addi %hoff2, %wq : index
      %row2 = arith.addi %base2, %local2 : index
      %address2 = arith.addi %row2, %c128 : index
      %word2 = memref.load %y2[%address2] : memref<135266304xf32>
      %base3 = arith.muli %row, %c16641 : index
      %hoff3 = arith.muli %hq, %c129 : index
      %local3 = arith.addi %hoff3, %wq : index
      %row3 = arith.addi %base3, %local3 : index
      %address3 = arith.addi %row3, %c130 : index
      %word3 = memref.load %y3[%address3] : memref<136323072xf32>
      %even_h = arith.cmpi eq, %hr, %zero : index
      %even_w = arith.cmpi eq, %wr, %zero : index
      %even = arith.select %even_w, %word0, %word1 : f32
      %odd = arith.select %even_w, %word2, %word3 : f32
      %conv = arith.select %even_h, %even, %odd : f32
      %bias = memref.load %b0[%c] : memref<64xf32>
      %biased = arith.addf %conv, %bias : f32
      %mx1 = math.exp %biased {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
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
      %mish13 = arith.mulf %biased, %th12 : f32
      %v14 = arith.addf %mish13, %f3f000000 : f32
      %p15 = arith.cmpf ole, %v14, %fbf800000 : f32
      %v16 = arith.select %p15, %fbf800000, %v14 : f32
      %p17 = arith.cmpf ole, %f3f800000, %v16 : f32
      %v18 = arith.select %p17, %f3f800000, %v16 : f32
      %v19 = arith.mulf %v18, %f40000000 : f32
      memref.store %v19, %out[%i] : memref<536870912xf32>
    } {kcert.id = "elem"}
    return
  }
}
