module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<536870912xf32>, %w: memref<36864xf32>, %conv_bias: memref<64xf32>, %gamma: memref<64xf32>, %beta: memref<64xf32>, %out: memref<545292288xf32>, %rows: index, %gn_groups: index, %pixels: index) {
    %c576 = arith.constant 576 : index
    %c66564 = arith.constant 66564 : index
    %scaled_rows_66564 = arith.muli %rows, %c66564 : index
    %packed_w = memref.alloc() : memref<36864xf32>
    %nhwc = memref.alloc() : memref<536870912xf32>
    %krsc = memref.alloc() : memref<36864xf32>
    %y = memref.alloc() : memref<545292288xf32>
    %gn_shift = memref.alloc() : memref<1024xf32>
    %gn_s1 = memref.alloc() : memref<2113536xf32>
    %gn_s2 = memref.alloc() : memref<2113536xf32>
    %gn_c1 = memref.alloc() : memref<264192xf32>
    %gn_c2 = memref.alloc() : memref<264192xf32>
    %gn_mean = memref.alloc() : memref<1024xf32>
    %gn_denom = memref.alloc() : memref<1024xf32>
    func.call @weight_prelayout(%w, %packed_w) {kcert.stage = "prelayout"} : (memref<36864xf32>, memref<36864xf32>) -> ()
    func.call @to_nhwc(%x, %nhwc, %pixels) {kcert.stage = "transpose"} : (memref<536870912xf32>, memref<536870912xf32>, index) -> ()
    func.call @to_nhwc_0(%packed_w, %krsc, %c576) {kcert.stage = "weight"} : (memref<36864xf32>, memref<36864xf32>, index) -> ()
    func.call @conv2d(%nhwc, %krsc, %y, %rows) {kcert.stage = "conv"} : (memref<536870912xf32>, memref<36864xf32>, memref<545292288xf32>, index) -> ()
    func.call @gn_shift(%y, %conv_bias, %gn_shift, %gn_groups) {kcert.stage = "gn_shift"} : (memref<545292288xf32>, memref<64xf32>, memref<1024xf32>, index) -> ()
    func.call @gn_moments(%y, %conv_bias, %gn_shift, %gn_s1, %gn_s2, %gn_groups) {kcert.stage = "gn_moments"} : (memref<545292288xf32>, memref<64xf32>, memref<1024xf32>, memref<2113536xf32>, memref<2113536xf32>, index) -> ()
    func.call @gn_combine(%gn_s1, %gn_s2, %gn_c1, %gn_c2, %gn_groups) {kcert.stage = "gn_combine"} : (memref<2113536xf32>, memref<2113536xf32>, memref<264192xf32>, memref<264192xf32>, index) -> ()
    func.call @gn_stats(%gn_shift, %gn_c1, %gn_c2, %gn_mean, %gn_denom, %gn_groups) {kcert.stage = "gn_stats"} : (memref<1024xf32>, memref<264192xf32>, memref<264192xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @out(%y, %conv_bias, %gn_mean, %gn_denom, %gamma, %beta, %out, %scaled_rows_66564) {kcert.stage = "out"} : (memref<545292288xf32>, memref<64xf32>, memref<1024xf32>, memref<1024xf32>, memref<64xf32>, memref<64xf32>, memref<545292288xf32>, index) -> ()
    return
  }

  func.func @weight_prelayout(%weight: memref<36864xf32>, %prelaid: memref<36864xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %count = arith.constant 36864 : index
    %terms = arith.constant 576 : index
    %taps = arith.constant 9 : index
    %last_tap = arith.constant 8 : index
    %out_channels = arith.constant 64 : index
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
    scf.for %i = %zero to %count step %one {
      %oc = arith.divui %i, %terms : index
      %term = arith.remui %i, %terms : index
      %ic = arith.divui %term, %taps : index
      %tap = arith.remui %term, %taps : index
      %tap_next = arith.addi %tap, %one : index
      %flip_product = arith.muli %tap_next, %last_tap : index
      %flipped = arith.remui %flip_product, %taps : index
      %row0 = arith.muli %ic, %out_channels : index
      %row = arith.addi %row0, %oc : index
      %base = arith.muli %row, %taps : index
      %index = arith.addi %base, %flipped : index
      %w = memref.load %weight[%index] : memref<36864xf32>
      %wb = arith.bitcast %w : f32 to i32
      %wm = arith.andi %wb, %magnitude : i32
      %wn = arith.cmpi ugt, %wm, %infinity : i32
      %wa = arith.addi %wb, %half : i32
      %wk = arith.andi %wa, %keep : i32
      %ws = arith.select %wn, %canonical, %wk : i32
      %wr = arith.bitcast %ws : i32 to f32
      memref.store %wr, %prelaid[%i] : memref<36864xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @to_nhwc(%input: memref<536870912xf32>, %nhwc: memref<536870912xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %pixels = arith.constant 65536 : index
    %bstride = arith.constant 4194304 : index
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
          %x = memref.load %input[%addr] : memref<536870912xf32>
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
        memref.store %v, %nhwc[%outidx] : memref<536870912xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @to_nhwc_0(%input: memref<36864xf32>, %nhwc: memref<36864xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %pixels = arith.constant 9 : index
    %bstride = arith.constant 576 : index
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
          %x = memref.load %input[%addr] : memref<36864xf32>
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
        memref.store %v, %nhwc[%outidx] : memref<36864xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv2d(%input: memref<536870912xf32>, %weight: memref<36864xf32>, %output: memref<545292288xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 4194304 : index
    %batch_stride = arith.constant 4194304 : index
    %out_length = arith.constant 66564 : index
    %terms = arith.constant 576 : index
    %taps = arith.constant 576 : index
    %kernel_w = arith.constant 192 : index
    %out_w = arith.constant 258 : index
    %stride_h = arith.constant 16384 : index
    %step_w = arith.constant 64 : index
    %pad_h = arith.constant 2 : index
    %limit_h = arith.constant 257 : index
    %extent_h = arith.constant 256 : index
    %shift_h = arith.constant 254 : index
    %pad_w = arith.constant 128 : index
    %limit_w = arith.constant 16511 : index
    %extent_w = arith.constant 16384 : index
    %shift_w = arith.constant 16256 : index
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
          %x = memref.load %input[%address] : memref<536870912xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<36864xf32>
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
        memref.store %sum, %output[%out_index] : memref<545292288xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @gn_shift(%x: memref<545292288xf32>, %bias: memref<64xf32>, %shift_k: memref<1024xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %count = arith.constant 1 : index
    %group_stride = arith.constant 532512 : index
    %sample_offset = arith.constant 0 : index
    %gm = arith.constant 8 : index
    %gmul = arith.constant 8 : index
    %initial = arith.constant 0.0 : f32
    %size = arith.constant 1.0 : f32
    %f3f3504f3 = arith.constant 0x3F3504F3 : f32
    %f3f000000 = arith.constant 0x3F000000 : f32
    %f3f800000 = arith.constant 0x3F800000 : f32
    scf.for %g = %zero to %groups step %one {
      %gstart = arith.muli %g, %group_stride : index
      %gbase = arith.addi %gstart, %sample_offset : index
      %gmod = arith.remui %g, %gm : index
      %bias_base = arith.muli %gmod, %gmul : index
      scf.for %slot = %zero to %one step %one {
        %sum = scf.for %t = %zero to %count step %one iter_args(%acc = %initial) -> (f32) {
          %index = arith.addi %gbase, %t : index
          %v = memref.load %x[%index] : memref<545292288xf32>
          %bias_index = arith.addi %bias_base, %t : index
          %b = memref.load %bias[%bias_index] : memref<64xf32>
          %z = arith.addf %v, %b : f32
          %z1 = arith.mulf %z, %f3f3504f3 : f32
          %erf2 = math.erf %z1 {kcert.arithmetic = "fp32-erf-approx/v1"} : f32
          %h3 = arith.mulf %z, %f3f000000 : f32
          %w4 = arith.addf %f3f800000, %erf2 : f32
          %g5 = arith.mulf %h3, %w4 : f32
          %next = arith.addf %acc, %g5 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %mean = arith.divf %sum, %size : f32
        %out_index = arith.addi %g, %slot : index
        memref.store %mean, %shift_k[%out_index] : memref<1024xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @gn_moments(%x: memref<545292288xf32>, %bias: memref<64xf32>, %shift_k: memref<1024xf32>, %s1: memref<2113536xf32>, %s2: memref<2113536xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %owners = arith.constant 2064 : index
    %count = arith.constant 258 : index
    %pitch = arith.constant 258 : index
    %group_stride = arith.constant 532512 : index
    %gm = arith.constant 8 : index
    %gmul = arith.constant 8 : index
    %oinner0 = arith.constant 258 : index
    %ostride0 = arith.constant 66564 : index
    %initial = arith.constant 0.0 : f32
    %f3f3504f3 = arith.constant 0x3F3504F3 : f32
    %f3f000000 = arith.constant 0x3F000000 : f32
    %f3f800000 = arith.constant 0x3F800000 : f32
    scf.for %g = %zero to %groups step %one {
      %out_base = arith.muli %g, %owners : index
      %gbase = arith.muli %g, %group_stride : index
      %gmod = arith.remui %g, %gm : index
      %bias_base = arith.muli %gmod, %gmul : index
      scf.for %j = %zero to %owners step %one {
        %o0 = arith.divui %j, %oinner0 : index
        %orest0 = arith.remui %j, %oinner0 : index
        %ooff0 = arith.muli %o0, %ostride0 : index
        %osum1 = arith.addi %ooff0, %orest0 : index
        %base = arith.addi %gbase, %osum1 : index
        %bias_index = arith.addi %bias_base, %o0 : index
        %b = memref.load %bias[%bias_index] : memref<64xf32>
        %shift = memref.load %shift_k[%g] : memref<1024xf32>
        %u1, %u2 = scf.for %k = %zero to %count step %one iter_args(%a = %initial, %bb = %initial) -> (f32, f32) {
          %offset = arith.muli %k, %pitch : index
          %index = arith.addi %base, %offset : index
          %v = memref.load %x[%index] : memref<545292288xf32>
          %z = arith.addf %v, %b : f32
          %z1 = arith.mulf %z, %f3f3504f3 : f32
          %erf2 = math.erf %z1 {kcert.arithmetic = "fp32-erf-approx/v1"} : f32
          %h3 = arith.mulf %z, %f3f000000 : f32
          %w4 = arith.addf %f3f800000, %erf2 : f32
          %g5 = arith.mulf %h3, %w4 : f32
          %d = arith.subf %g5, %shift : f32
          %q = arith.mulf %d, %d : f32
          %a_next = arith.addf %a, %d : f32
          %b_next = arith.addf %bb, %q : f32
          scf.yield %a_next, %b_next : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %u1, %s1[%out_index] : memref<2113536xf32>
        memref.store %u2, %s2[%out_index] : memref<2113536xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @gn_combine(%t1: memref<2113536xf32>, %t2: memref<2113536xf32>, %s1: memref<264192xf32>, %s2: memref<264192xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %owners = arith.constant 258 : index
    %count = arith.constant 8 : index
    %pitch = arith.constant 258 : index
    %group_stride = arith.constant 2064 : index
    %initial = arith.constant 0.0 : f32
    scf.for %g = %zero to %groups step %one {
      %out_base = arith.muli %g, %owners : index
      %gbase = arith.muli %g, %group_stride : index
      scf.for %j = %zero to %owners step %one {
        %base = arith.addi %gbase, %j : index
        %u1, %u2 = scf.for %k = %zero to %count step %one iter_args(%a = %initial, %bb = %initial) -> (f32, f32) {
          %offset = arith.muli %k, %pitch : index
          %index = arith.addi %base, %offset : index
          %p1 = memref.load %t1[%index] : memref<2113536xf32>
          %a_next = arith.addf %a, %p1 : f32
          %p2 = memref.load %t2[%index] : memref<2113536xf32>
          %b_next = arith.addf %bb, %p2 : f32
          scf.yield %a_next, %b_next : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %u1, %s1[%out_index] : memref<264192xf32>
        memref.store %u2, %s2[%out_index] : memref<264192xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @gn_stats(%shift_k: memref<1024xf32>, %t1: memref<264192xf32>, %t2: memref<264192xf32>, %mean: memref<1024xf32>, %denom: memref<1024xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 258 : index
    %initial = arith.constant 0.0 : f32
    %count_f = arith.constant 532512.0 : f32
    %epsilon = arith.constant 0x3727C5AC : f32
    scf.for %g = %zero to %groups step %one {
      %base = arith.muli %g, %columns : index
      scf.for %slot = %zero to %one step %one {
        %shift = memref.load %shift_k[%g] : memref<1024xf32>
        %u1, %u2 = scf.for %column = %zero to %columns step %one iter_args(%a = %initial, %b = %initial) -> (f32, f32) {
          %row_index = arith.addi %base, %column : index
          %index = arith.addi %row_index, %slot : index
          %p1 = memref.load %t1[%index] : memref<264192xf32>
          %a_next = arith.addf %a, %p1 : f32
          %p2 = memref.load %t2[%index] : memref<264192xf32>
          %b_next = arith.addf %b, %p2 : f32
          scf.yield %a_next, %b_next : f32, f32
        } {kcert.id = "k"}
        %m1 = arith.divf %u1, %count_f : f32
        %second = arith.divf %u2, %count_f : f32
        %square = arith.mulf %m1, %m1 : f32
        %raw = arith.subf %second, %square : f32
        %nonpositive = arith.cmpf ole, %raw, %initial : f32
        %variance = arith.select %nonpositive, %initial, %raw : f32
        %shifted = arith.addf %variance, %epsilon : f32
        %root = math.sqrt %shifted : f32
        %average = arith.addf %shift, %m1 : f32
        %out_index = arith.addi %g, %slot : index
        memref.store %average, %mean[%out_index] : memref<1024xf32>
        memref.store %root, %denom[%out_index] : memref<1024xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @out(%y: memref<545292288xf32>, %conv_bias: memref<64xf32>, %gn_mean: memref<1024xf32>, %gn_denom: memref<1024xf32>, %gamma: memref<64xf32>, %beta: memref<64xf32>, %out: memref<545292288xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c66564 = arith.constant 66564 : index
    %c64 = arith.constant 64 : index
    %c532512 = arith.constant 532512 : index
    %f3f3504f3 = arith.constant 0x3F3504F3 : f32
    %f3f000000 = arith.constant 0x3F000000 : f32
    %f3f800000 = arith.constant 0x3F800000 : f32
    scf.for %i = %zero to %count step %one {
      %w1 = memref.load %y[%i] : memref<545292288xf32>
      %grp3 = arith.divui %i, %c66564 : index
      %channel2 = arith.remui %grp3, %c64 : index
      %w4 = memref.load %conv_bias[%channel2] : memref<64xf32>
      %v5 = arith.addf %w1, %w4 : f32
      %z6 = arith.mulf %v5, %f3f3504f3 : f32
      %erf7 = math.erf %z6 {kcert.arithmetic = "fp32-erf-approx/v1"} : f32
      %h8 = arith.mulf %v5, %f3f000000 : f32
      %w9 = arith.addf %f3f800000, %erf7 : f32
      %g10 = arith.mulf %h8, %w9 : f32
      %grp11 = arith.divui %i, %c532512 : index
      %w12 = memref.load %gn_mean[%grp11] : memref<1024xf32>
      %v13 = arith.subf %g10, %w12 : f32
      %w14 = memref.load %gn_denom[%grp11] : memref<1024xf32>
      %v15 = arith.divf %v13, %w14 : f32
      %channel16 = arith.remui %grp3, %c64 : index
      %w17 = memref.load %gamma[%channel16] : memref<64xf32>
      %v18 = arith.mulf %v15, %w17 : f32
      %channel19 = arith.remui %grp3, %c64 : index
      %w20 = memref.load %beta[%channel19] : memref<64xf32>
      %v21 = arith.addf %v18, %w20 : f32
      memref.store %v21, %out[%i] : memref<545292288xf32>
    } {kcert.id = "elem"}
    return
  }
}
