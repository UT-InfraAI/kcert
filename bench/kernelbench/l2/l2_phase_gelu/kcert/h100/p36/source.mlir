module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<16777216xf32>, %w: memref<73728xf32>, %b0: memref<128xf32>, %bias: memref<1xf32>, %out: memref<4096xf32>, %pixels: index, %images: index, %count: index) {
    %nhwc = memref.alloc() : memref<16777216xf32>
    %w0 = memref.alloc() : memref<8192xf32>
    %w1 = memref.alloc() : memref<16384xf32>
    %w2 = memref.alloc() : memref<16384xf32>
    %w3 = memref.alloc() : memref<32768xf32>
    %m0 = memref.alloc() : memref<262144xf32>
    %m1 = memref.alloc() : memref<264192xf32>
    %m2 = memref.alloc() : memref<264192xf32>
    %m3 = memref.alloc() : memref<266256xf32>
    %sum = memref.alloc() : memref<4096xf32>
    func.call @to_nhwc(%x, %nhwc, %pixels) {kcert.stage = "transpose"} : (memref<16777216xf32>, memref<16777216xf32>, index) -> ()
    func.call @phase_krsc(%w, %w0) {kcert.stage = "weight0"} : (memref<73728xf32>, memref<8192xf32>) -> ()
    func.call @phase_krsc_0(%w, %w1, %w2) {kcert.stage = "weight12"} : (memref<73728xf32>, memref<16384xf32>, memref<16384xf32>) -> ()
    func.call @phase_krsc_1(%w, %w3) {kcert.stage = "weight3"} : (memref<73728xf32>, memref<32768xf32>) -> ()
    func.call @conv2d(%nhwc, %w0, %b0, %m0, %images) {kcert.stage = "fold0"} : (memref<16777216xf32>, memref<8192xf32>, memref<128xf32>, memref<262144xf32>, index) -> ()
    func.call @conv2d_0(%nhwc, %w1, %b0, %m1, %images) {kcert.stage = "fold1"} : (memref<16777216xf32>, memref<16384xf32>, memref<128xf32>, memref<264192xf32>, index) -> ()
    func.call @conv2d_1(%nhwc, %w2, %b0, %m2, %images) {kcert.stage = "fold2"} : (memref<16777216xf32>, memref<16384xf32>, memref<128xf32>, memref<264192xf32>, index) -> ()
    func.call @conv2d_2(%nhwc, %w3, %b0, %m3, %images) {kcert.stage = "fold3"} : (memref<16777216xf32>, memref<32768xf32>, memref<128xf32>, memref<266256xf32>, index) -> ()
    func.call @phase_sum(%m0, %m1, %m2, %m3, %sum, %images) {kcert.stage = "sum"} : (memref<262144xf32>, memref<264192xf32>, memref<264192xf32>, memref<266256xf32>, memref<4096xf32>, index) -> ()
    func.call @out(%sum, %bias, %out, %count) {kcert.stage = "out"} : (memref<4096xf32>, memref<1xf32>, memref<4096xf32>, index) -> ()
    return
  }

  func.func @to_nhwc(%input: memref<16777216xf32>, %nhwc: memref<16777216xf32>, %rows: index) {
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
          %x = memref.load %input[%addr] : memref<16777216xf32>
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
        memref.store %v, %nhwc[%outidx] : memref<16777216xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @phase_krsc(%w: memref<73728xf32>, %w0: memref<8192xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c128 = arith.constant 128 : index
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
      %ic_base = arith.muli %ic, %c128 : index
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
      %raw0 = memref.load %w[%addr0] : memref<73728xf32>
      %rb0 = arith.bitcast %raw0 : f32 to i32
      %rm0 = arith.andi %rb0, %magnitude : i32
      %rn0 = arith.cmpi ugt, %rm0, %infinity : i32
      %ra0 = arith.addi %rb0, %half : i32
      %rk0 = arith.andi %ra0, %keep : i32
      %rs0 = arith.select %rn0, %canonical, %rk0 : i32
      %rr0 = arith.bitcast %rs0 : i32 to f32
      memref.store %rr0, %w0[%i] : memref<8192xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @phase_krsc_0(%w: memref<73728xf32>, %w1: memref<16384xf32>, %w2: memref<16384xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c128 = arith.constant 128 : index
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
      %ic_base = arith.muli %ic, %c128 : index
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
      %raw1 = memref.load %w[%addr1] : memref<73728xf32>
      %rb1 = arith.bitcast %raw1 : f32 to i32
      %rm1 = arith.andi %rb1, %magnitude : i32
      %rn1 = arith.cmpi ugt, %rm1, %infinity : i32
      %ra1 = arith.addi %rb1, %half : i32
      %rk1 = arith.andi %ra1, %keep : i32
      %rs1 = arith.select %rn1, %canonical, %rk1 : i32
      %rr1 = arith.bitcast %rs1 : i32 to f32
      memref.store %rr1, %w1[%i] : memref<16384xf32>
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
      %raw2 = memref.load %w[%addr2] : memref<73728xf32>
      %rb2 = arith.bitcast %raw2 : f32 to i32
      %rm2 = arith.andi %rb2, %magnitude : i32
      %rn2 = arith.cmpi ugt, %rm2, %infinity : i32
      %ra2 = arith.addi %rb2, %half : i32
      %rk2 = arith.andi %ra2, %keep : i32
      %rs2 = arith.select %rn2, %canonical, %rk2 : i32
      %rr2 = arith.bitcast %rs2 : i32 to f32
      memref.store %rr2, %w2[%i] : memref<16384xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @phase_krsc_1(%w: memref<73728xf32>, %w3: memref<32768xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c128 = arith.constant 128 : index
    %c2 = arith.constant 2 : index
    %c3 = arith.constant 3 : index
    %c32768 = arith.constant 32768 : index
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
    scf.for %i = %zero to %c32768 step %one {
      %ic = arith.remui %i, %c64 : index
      %t = arith.divui %i, %c64 : index
      %ic_base = arith.muli %ic, %c128 : index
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
      %raw3 = memref.load %w[%addr3] : memref<73728xf32>
      %rb3 = arith.bitcast %raw3 : f32 to i32
      %rm3 = arith.andi %rb3, %magnitude : i32
      %rn3 = arith.cmpi ugt, %rm3, %infinity : i32
      %ra3 = arith.addi %rb3, %half : i32
      %rk3 = arith.andi %ra3, %keep : i32
      %rs3 = arith.select %rn3, %canonical, %rk3 : i32
      %rr3 = arith.bitcast %rs3 : i32 to f32
      memref.store %rr3, %w3[%i] : memref<32768xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d(%input: memref<16777216xf32>, %weight: memref<8192xf32>, %b0: memref<128xf32>, %output: memref<262144xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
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
    %scale = arith.constant 1.0 : f32
    %initial = arith.constant 0x7F800000 : f32
    scf.for %batch = %zero to %rows step %one {
      %base = arith.muli %batch, %batch_stride : index
      %out_base = arith.muli %batch, %out_length : index
      scf.for %position = %zero to %out_length step %one {
        %folded = scf.for %channel = %zero to %out_channels step %one iter_args(%best = %initial) -> (f32) {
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
            %x = memref.load %input[%address] : memref<16777216xf32>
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
            %next = math.fma %wr, %xr, %acc : f32
            scf.yield %next : f32
          } {kcert.id = "loop0.0.0.0"}
          %bias = memref.load %b0[%channel] : memref<128xf32>
          %biased = arith.addf %sum, %bias : f32
          %scaled = arith.mulf %biased, %scale : f32
          %acc_ordered = arith.cmpf ole, %best, %best : f32
          %keep_acc = arith.cmpf ole, %best, %scaled : f32
          %picked = arith.select %keep_acc, %best, %scaled : f32
          %next_min = arith.select %acc_ordered, %picked, %best : f32
          scf.yield %next_min : f32
        } {kcert.id = "loop0.0.0"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %folded, %output[%out_index] : memref<262144xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @conv2d_0(%input: memref<16777216xf32>, %weight: memref<16384xf32>, %b0: memref<128xf32>, %output: memref<264192xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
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
    %scale = arith.constant 1.0 : f32
    %initial = arith.constant 0x7F800000 : f32
    scf.for %batch = %zero to %rows step %one {
      %base = arith.muli %batch, %batch_stride : index
      %out_base = arith.muli %batch, %out_length : index
      scf.for %position = %zero to %out_length step %one {
        %folded = scf.for %channel = %zero to %out_channels step %one iter_args(%best = %initial) -> (f32) {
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
            %x = memref.load %input[%address] : memref<16777216xf32>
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
            %next = arith.select %inside_w, %product, %acc : f32
            scf.yield %next : f32
          } {kcert.id = "loop0.0.0.0"}
          %bias = memref.load %b0[%channel] : memref<128xf32>
          %biased = arith.addf %sum, %bias : f32
          %scaled = arith.mulf %biased, %scale : f32
          %acc_ordered = arith.cmpf ole, %best, %best : f32
          %keep_acc = arith.cmpf ole, %best, %scaled : f32
          %picked = arith.select %keep_acc, %best, %scaled : f32
          %next_min = arith.select %acc_ordered, %picked, %best : f32
          scf.yield %next_min : f32
        } {kcert.id = "loop0.0.0"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %folded, %output[%out_index] : memref<264192xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @conv2d_1(%input: memref<16777216xf32>, %weight: memref<16384xf32>, %b0: memref<128xf32>, %output: memref<264192xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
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
    %scale = arith.constant 1.0 : f32
    %initial = arith.constant 0x7F800000 : f32
    scf.for %batch = %zero to %rows step %one {
      %base = arith.muli %batch, %batch_stride : index
      %out_base = arith.muli %batch, %out_length : index
      scf.for %position = %zero to %out_length step %one {
        %folded = scf.for %channel = %zero to %out_channels step %one iter_args(%best = %initial) -> (f32) {
          %weight_base = arith.muli %channel, %terms : index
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
            %x = memref.load %input[%address] : memref<16777216xf32>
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
            %next = arith.select %inside_h, %product, %acc : f32
            scf.yield %next : f32
          } {kcert.id = "loop0.0.0.0"}
          %bias = memref.load %b0[%channel] : memref<128xf32>
          %biased = arith.addf %sum, %bias : f32
          %scaled = arith.mulf %biased, %scale : f32
          %acc_ordered = arith.cmpf ole, %best, %best : f32
          %keep_acc = arith.cmpf ole, %best, %scaled : f32
          %picked = arith.select %keep_acc, %best, %scaled : f32
          %next_min = arith.select %acc_ordered, %picked, %best : f32
          scf.yield %next_min : f32
        } {kcert.id = "loop0.0.0"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %folded, %output[%out_index] : memref<264192xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @conv2d_2(%input: memref<16777216xf32>, %weight: memref<32768xf32>, %b0: memref<128xf32>, %output: memref<266256xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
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
    %scale = arith.constant 1.0 : f32
    %initial = arith.constant 0x7F800000 : f32
    scf.for %batch = %zero to %rows step %one {
      %base = arith.muli %batch, %batch_stride : index
      %out_base = arith.muli %batch, %out_length : index
      scf.for %position = %zero to %out_length step %one {
        %folded = scf.for %channel = %zero to %out_channels step %one iter_args(%best = %initial) -> (f32) {
          %weight_base = arith.muli %channel, %terms : index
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
            %x = memref.load %input[%address] : memref<16777216xf32>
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
            %product = math.fma %wr, %xr, %acc : f32
            %next = arith.select %inside, %product, %acc : f32
            scf.yield %next : f32
          } {kcert.id = "loop0.0.0.0"}
          %bias = memref.load %b0[%channel] : memref<128xf32>
          %biased = arith.addf %sum, %bias : f32
          %scaled = arith.mulf %biased, %scale : f32
          %acc_ordered = arith.cmpf ole, %best, %best : f32
          %keep_acc = arith.cmpf ole, %best, %scaled : f32
          %picked = arith.select %keep_acc, %best, %scaled : f32
          %next_min = arith.select %acc_ordered, %picked, %best : f32
          scf.yield %next_min : f32
        } {kcert.id = "loop0.0.0"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %folded, %output[%out_index] : memref<266256xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @phase_sum(%m0: memref<262144xf32>, %m1: memref<264192xf32>, %m2: memref<264192xf32>, %m3: memref<266256xf32>, %sum: memref<4096xf32>, %images: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c16384 = arith.constant 16384 : index
    %c16512 = arith.constant 16512 : index
    %c16641 = arith.constant 16641 : index
    %c128 = arith.constant 128 : index
    %c129 = arith.constant 129 : index
    %c130 = arith.constant 130 : index
    %c256 = arith.constant 256 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %r = %zero to %images step %one {
      %base0 = arith.muli %r, %c16384 : index
      %base1 = arith.muli %r, %c16512 : index
      %base2 = arith.muli %r, %c16641 : index
      %out_base = arith.muli %r, %c256 : index
      scf.for %column = %zero to %c256 step %one {
        %wq = arith.divui %column, %c2 : index
        %wr = arith.remui %column, %c2 : index
        %even_w = arith.cmpi eq, %wr, %zero : index
        %folded = scf.for %h = %zero to %c256 step %one iter_args(%acc = %f00000000) -> (f32) {
          %hq = arith.divui %h, %c2 : index
          %hr = arith.remui %h, %c2 : index
          %even_h = arith.cmpi eq, %hr, %zero : index
          %hbase0 = arith.muli %hq, %c128 : index
          %local0 = arith.addi %hbase0, %wq : index
          %hbase1 = arith.muli %hq, %c129 : index
          %local1 = arith.addi %hbase1, %wq : index
          %addr0 = arith.addi %base0, %local0 : index
          %v0 = memref.load %m0[%addr0] : memref<262144xf32>
          %near1 = arith.addi %base1, %local1 : index
          %addr1 = arith.addi %near1, %one : index
          %v1 = memref.load %m1[%addr1] : memref<264192xf32>
          %near2 = arith.addi %base1, %local0 : index
          %addr2 = arith.addi %near2, %c128 : index
          %v2 = memref.load %m2[%addr2] : memref<264192xf32>
          %near3 = arith.addi %base2, %local1 : index
          %addr3 = arith.addi %near3, %c130 : index
          %v3 = memref.load %m3[%addr3] : memref<266256xf32>
          %even = arith.select %even_w, %v0, %v1 : f32
          %odd = arith.select %even_w, %v2, %v3 : f32
          %word = arith.select %even_h, %even, %odd : f32
          %next = arith.addf %acc, %word : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_idx = arith.addi %out_base, %column : index
        memref.store %folded, %sum[%out_idx] : memref<4096xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @out(%sum: memref<4096xf32>, %bias: memref<1xf32>, %out: memref<4096xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f3f3504f3 = arith.constant 0x3F3504F3 : f32
    %f3f000000 = arith.constant 0x3F000000 : f32
    %f3f800000 = arith.constant 0x3F800000 : f32
    scf.for %i = %zero to %count step %one {
      %w1 = memref.load %sum[%i] : memref<4096xf32>
      %z2 = arith.mulf %w1, %f3f3504f3 : f32
      %erf3 = math.erf %z2 {kcert.arithmetic = "fp32-erf-hw/v1"} : f32
      %h4 = arith.mulf %w1, %f3f000000 : f32
      %w5 = arith.addf %f3f800000, %erf3 : f32
      %g6 = arith.mulf %h4, %w5 : f32
      %w7 = memref.load %bias[%zero] : memref<1xf32>
      %v8 = arith.addf %g6, %w7 : f32
      memref.store %v8, %out[%i] : memref<4096xf32>
    } {kcert.id = "elem"}
    return
  }
}
