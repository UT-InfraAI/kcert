module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<33554432xf32>, %w: memref<204800xf32>, %conv_bias: memref<128xf32>, %bn_gamma: memref<128xf32>, %bn_beta: memref<128xf32>, %rm: memref<128xf32>, %rv: memref<128xf32>, %gamma: memref<128xf32>, %beta: memref<128xf32>, %new_rm: memref<128xf32>, %new_rv: memref<128xf32>, %out: memref<18939904xf32>, %rows: index, %gn_groups: index, %bn_groups: index, %pixels: index) {
    %c3200 = arith.constant 3200 : index
    %c289 = arith.constant 289 : index
    %scaled_rows_289 = arith.muli %rows, %c289 : index
    %packed_w = memref.alloc() : memref<204800xf32>
    %nhwc = memref.alloc() : memref<33554432xf32>
    %krsc = memref.alloc() : memref<204800xf32>
    %y = memref.alloc() : memref<75759616xf32>
    %bn_s1 = memref.alloc() : memref<2228224xf32>
    %bn_s2 = memref.alloc() : memref<2228224xf32>
    %bn_c1 = memref.alloc() : memref<4352xf32>
    %bn_c2 = memref.alloc() : memref<4352xf32>
    %bn_mean = memref.alloc() : memref<128xf32>
    %bn_denom = memref.alloc() : memref<128xf32>
    %z = memref.alloc() : memref<18939904xf32>
    %gn_s1 = memref.alloc() : memref<1114112xf32>
    %gn_s2 = memref.alloc() : memref<1114112xf32>
    %gn_c1 = memref.alloc() : memref<69632xf32>
    %gn_c2 = memref.alloc() : memref<69632xf32>
    %gn_mean = memref.alloc() : memref<4096xf32>
    %gn_denom = memref.alloc() : memref<4096xf32>
    func.call @weight_prelayout(%w, %packed_w) {kcert.stage = "prelayout"} : (memref<204800xf32>, memref<204800xf32>) -> ()
    func.call @to_nhwc(%x, %nhwc, %pixels) {kcert.stage = "transpose"} : (memref<33554432xf32>, memref<33554432xf32>, index) -> ()
    func.call @to_nhwc_0(%packed_w, %krsc, %c3200) {kcert.stage = "weight"} : (memref<204800xf32>, memref<204800xf32>, index) -> ()
    func.call @conv2d(%nhwc, %krsc, %y, %rows) {kcert.stage = "conv"} : (memref<33554432xf32>, memref<204800xf32>, memref<75759616xf32>, index) -> ()
    func.call @bn_moments(%y, %conv_bias, %bn_s1, %bn_s2, %bn_groups) {kcert.stage = "bn_moments"} : (memref<75759616xf32>, memref<128xf32>, memref<2228224xf32>, memref<2228224xf32>, index) -> ()
    func.call @bn_combine(%bn_s1, %bn_s2, %bn_c1, %bn_c2, %bn_groups) {kcert.stage = "bn_combine"} : (memref<2228224xf32>, memref<2228224xf32>, memref<4352xf32>, memref<4352xf32>, index) -> ()
    func.call @bn_stats(%y, %conv_bias, %bn_c1, %bn_c2, %rm, %rv, %bn_mean, %bn_denom, %new_rm, %new_rv, %bn_groups) {kcert.stage = "bn_stats"} : (memref<75759616xf32>, memref<128xf32>, memref<4352xf32>, memref<4352xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @pool(%y, %conv_bias, %bn_mean, %bn_denom, %bn_gamma, %bn_beta, %z, %scaled_rows_289) {kcert.stage = "pool"} : (memref<75759616xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<18939904xf32>, index) -> ()
    func.call @gn_moments(%z, %gn_s1, %gn_s2, %gn_groups) {kcert.stage = "gn_moments"} : (memref<18939904xf32>, memref<1114112xf32>, memref<1114112xf32>, index) -> ()
    func.call @gn_combine(%gn_s1, %gn_s2, %gn_c1, %gn_c2, %gn_groups) {kcert.stage = "gn_combine"} : (memref<1114112xf32>, memref<1114112xf32>, memref<69632xf32>, memref<69632xf32>, index) -> ()
    func.call @gn_stats(%z, %gn_c1, %gn_c2, %gn_mean, %gn_denom, %gn_groups) {kcert.stage = "gn_stats"} : (memref<18939904xf32>, memref<69632xf32>, memref<69632xf32>, memref<4096xf32>, memref<4096xf32>, index) -> ()
    func.call @out(%z, %gn_mean, %gn_denom, %gamma, %beta, %out, %scaled_rows_289) {kcert.stage = "out"} : (memref<18939904xf32>, memref<4096xf32>, memref<4096xf32>, memref<128xf32>, memref<128xf32>, memref<18939904xf32>, index) -> ()
    return
  }

  func.func @weight_prelayout(%weight: memref<204800xf32>, %prelaid: memref<204800xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %count = arith.constant 204800 : index
    %terms = arith.constant 1600 : index
    %taps = arith.constant 25 : index
    %last_tap = arith.constant 24 : index
    %out_channels = arith.constant 128 : index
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
      %w = memref.load %weight[%index] : memref<204800xf32>
      %wb = arith.bitcast %w : f32 to i32
      %wm = arith.andi %wb, %magnitude : i32
      %wn = arith.cmpi ugt, %wm, %infinity : i32
      %wa = arith.addi %wb, %half : i32
      %wk = arith.andi %wa, %keep : i32
      %ws = arith.select %wn, %canonical, %wk : i32
      %wr = arith.bitcast %ws : i32 to f32
      memref.store %wr, %prelaid[%i] : memref<204800xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @to_nhwc(%input: memref<33554432xf32>, %nhwc: memref<33554432xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %pixels = arith.constant 1024 : index
    %bstride = arith.constant 65536 : index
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
          %x = memref.load %input[%addr] : memref<33554432xf32>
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
        memref.store %v, %nhwc[%outidx] : memref<33554432xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @to_nhwc_0(%input: memref<204800xf32>, %nhwc: memref<204800xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %pixels = arith.constant 25 : index
    %bstride = arith.constant 1600 : index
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
          %x = memref.load %input[%addr] : memref<204800xf32>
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
        memref.store %v, %nhwc[%outidx] : memref<204800xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv2d(%input: memref<33554432xf32>, %weight: memref<204800xf32>, %output: memref<75759616xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %plane = arith.constant 65536 : index
    %batch_stride = arith.constant 65536 : index
    %out_length = arith.constant 1156 : index
    %terms = arith.constant 1600 : index
    %taps = arith.constant 1600 : index
    %kernel_w = arith.constant 320 : index
    %out_w = arith.constant 34 : index
    %stride_h = arith.constant 2048 : index
    %step_w = arith.constant 64 : index
    %pad_h = arith.constant 3 : index
    %limit_h = arith.constant 34 : index
    %extent_h = arith.constant 32 : index
    %shift_h = arith.constant 29 : index
    %pad_w = arith.constant 192 : index
    %limit_w = arith.constant 2239 : index
    %extent_w = arith.constant 2048 : index
    %shift_w = arith.constant 1856 : index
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
          %x = memref.load %input[%address] : memref<33554432xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<204800xf32>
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
        memref.store %sum, %output[%out_index] : memref<75759616xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_moments(%x: memref<75759616xf32>, %bias: memref<128xf32>, %s1: memref<2228224xf32>, %s2: memref<2228224xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %owners = arith.constant 17408 : index
    %count = arith.constant 34 : index
    %pitch = arith.constant 34 : index
    %group_stride = arith.constant 1156 : index
    %shift_stride = arith.constant 1156 : index
    %gm = arith.constant 128 : index
    %gmul = arith.constant 1 : index
    %oinner0 = arith.constant 34 : index
    %ostride0 = arith.constant 147968 : index
    %initial = arith.constant 0.0 : f32
    scf.for %g = %zero to %groups step %one {
      %out_base = arith.muli %g, %owners : index
      %gbase = arith.muli %g, %group_stride : index
      %shift_index = arith.muli %g, %shift_stride : index
      %gmod = arith.remui %g, %gm : index
      %bias_base = arith.muli %gmod, %gmul : index
      scf.for %j = %zero to %owners step %one {
        %o0 = arith.divui %j, %oinner0 : index
        %orest0 = arith.remui %j, %oinner0 : index
        %ooff0 = arith.muli %o0, %ostride0 : index
        %osum1 = arith.addi %ooff0, %orest0 : index
        %base = arith.addi %gbase, %osum1 : index
        %b = memref.load %bias[%bias_base] : memref<128xf32>
        %s0 = memref.load %x[%shift_index] : memref<75759616xf32>
        %sb = memref.load %bias[%bias_base] : memref<128xf32>
        %shift = arith.addf %s0, %sb : f32
        %u1, %u2 = scf.for %k = %zero to %count step %one iter_args(%a = %initial, %bb = %initial) -> (f32, f32) {
          %offset = arith.muli %k, %pitch : index
          %index = arith.addi %base, %offset : index
          %v = memref.load %x[%index] : memref<75759616xf32>
          %z = arith.addf %v, %b : f32
          %d = arith.subf %z, %shift : f32
          %q = arith.mulf %d, %d : f32
          %a_next = arith.addf %a, %d : f32
          %b_next = arith.addf %bb, %q : f32
          scf.yield %a_next, %b_next : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %u1, %s1[%out_index] : memref<2228224xf32>
        memref.store %u2, %s2[%out_index] : memref<2228224xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_combine(%t1: memref<2228224xf32>, %t2: memref<2228224xf32>, %s1: memref<4352xf32>, %s2: memref<4352xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %owners = arith.constant 34 : index
    %count = arith.constant 512 : index
    %pitch = arith.constant 34 : index
    %group_stride = arith.constant 17408 : index
    %initial = arith.constant 0.0 : f32
    scf.for %g = %zero to %groups step %one {
      %out_base = arith.muli %g, %owners : index
      %gbase = arith.muli %g, %group_stride : index
      scf.for %j = %zero to %owners step %one {
        %base = arith.addi %gbase, %j : index
        %u1, %u2 = scf.for %k = %zero to %count step %one iter_args(%a = %initial, %bb = %initial) -> (f32, f32) {
          %offset = arith.muli %k, %pitch : index
          %index = arith.addi %base, %offset : index
          %p1 = memref.load %t1[%index] : memref<2228224xf32>
          %a_next = arith.addf %a, %p1 : f32
          %p2 = memref.load %t2[%index] : memref<2228224xf32>
          %b_next = arith.addf %bb, %p2 : f32
          scf.yield %a_next, %b_next : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %u1, %s1[%out_index] : memref<4352xf32>
        memref.store %u2, %s2[%out_index] : memref<4352xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_stats(%x: memref<75759616xf32>, %bias: memref<128xf32>, %t1: memref<4352xf32>, %t2: memref<4352xf32>, %rm: memref<128xf32>, %rv: memref<128xf32>, %mean: memref<128xf32>, %denom: memref<128xf32>, %new_rm: memref<128xf32>, %new_rv: memref<128xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 34 : index
    %shift_stride = arith.constant 1156 : index
    %gm = arith.constant 128 : index
    %gmul = arith.constant 1 : index
    %initial = arith.constant 0.0 : f32
    %count_f = arith.constant 591872.0 : f32
    %epsilon = arith.constant 0x3727C5AC : f32
    %degrees = arith.constant 591871.0 : f32
    %momentum = arith.constant 0x3DCCCCCD : f32
    %keep = arith.constant 0x3F666666 : f32
    scf.for %g = %zero to %groups step %one {
      %base = arith.muli %g, %columns : index
      scf.for %slot = %zero to %one step %one {
        %shift_index = arith.muli %g, %shift_stride : index
        %s0 = memref.load %x[%shift_index] : memref<75759616xf32>
        %gmod = arith.remui %g, %gm : index
        %bias_base = arith.muli %gmod, %gmul : index
        %sb = memref.load %bias[%bias_base] : memref<128xf32>
        %shift = arith.addf %s0, %sb : f32
        %u1, %u2 = scf.for %column = %zero to %columns step %one iter_args(%a = %initial, %b = %initial) -> (f32, f32) {
          %row_index = arith.addi %base, %column : index
          %index = arith.addi %row_index, %slot : index
          %p1 = memref.load %t1[%index] : memref<4352xf32>
          %a_next = arith.addf %a, %p1 : f32
          %p2 = memref.load %t2[%index] : memref<4352xf32>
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
        %old_mean = memref.load %rm[%out_index] : memref<128xf32>
        %old_var = memref.load %rv[%out_index] : memref<128xf32>
        %kept_mean = arith.mulf %old_mean, %keep : f32
        %moved_mean = arith.mulf %average, %momentum : f32
        %updated_mean = arith.addf %kept_mean, %moved_mean : f32
        %total = arith.mulf %variance, %count_f : f32
        %unbiased = arith.divf %total, %degrees : f32
        %kept_var = arith.mulf %old_var, %keep : f32
        %moved_var = arith.mulf %unbiased, %momentum : f32
        %updated_var = arith.addf %kept_var, %moved_var : f32
        memref.store %average, %mean[%out_index] : memref<128xf32>
        memref.store %root, %denom[%out_index] : memref<128xf32>
        memref.store %updated_mean, %new_rm[%out_index] : memref<128xf32>
        memref.store %updated_var, %new_rv[%out_index] : memref<128xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @pool(%y: memref<75759616xf32>, %conv_bias: memref<128xf32>, %bn_mean: memref<128xf32>, %bn_denom: memref<128xf32>, %bn_gamma: memref<128xf32>, %bn_beta: memref<128xf32>, %z: memref<18939904xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c289 = arith.constant 289 : index
    %c128 = arith.constant 128 : index
    %c17 = arith.constant 17 : index
    %c1156 = arith.constant 1156 : index
    %c68 = arith.constant 68 : index
    %c2 = arith.constant 2 : index
    %c34 = arith.constant 34 : index
    %c35 = arith.constant 35 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %f3f800000 = arith.constant 0x3F800000 : f32
    %f40000000 = arith.constant 0x40000000 : f32
    %fc0000000 = arith.constant 0xC0000000 : f32
    %fbf800000 = arith.constant 0xBF800000 : f32
    scf.for %i = %zero to %count step %one {
      %row = arith.divui %i, %c289 : index
      %pos = arith.remui %i, %c289 : index
      %channel = arith.remui %row, %c128 : index
      %ph = arith.divui %pos, %c17 : index
      %pw = arith.remui %pos, %c17 : index
      %base = arith.muli %row, %c1156 : index
      %dh = arith.muli %ph, %c68 : index
      %dw = arith.muli %pw, %c2 : index
      %head = arith.addi %base, %dh : index
      %address = arith.addi %head, %dw : index
      %weight = memref.load %bn_gamma[%channel] : memref<128xf32>
      %reverse = arith.cmpf ogt, %f00000000, %weight : f32
      %best0 = memref.load %y[%address] : memref<75759616xf32>
      %addr1 = arith.addi %address, %one : index
      %word1 = memref.load %y[%addr1] : memref<75759616xf32>
      %lt1 = arith.cmpf ogt, %best0, %word1 : f32
      %gt1 = arith.cmpf ogt, %word1, %best0 : f32
      %ordered1 = arith.select %reverse, %lt1, %gt1 : i1
      %nan1 = arith.cmpf uno, %word1, %word1 : f32
      %take1 = arith.ori %ordered1, %nan1 : i1
      %best1 = arith.select %take1, %word1, %best0 : f32
      %addr2 = arith.addi %address, %c34 : index
      %word2 = memref.load %y[%addr2] : memref<75759616xf32>
      %lt2 = arith.cmpf ogt, %best1, %word2 : f32
      %gt2 = arith.cmpf ogt, %word2, %best1 : f32
      %ordered2 = arith.select %reverse, %lt2, %gt2 : i1
      %nan2 = arith.cmpf uno, %word2, %word2 : f32
      %take2 = arith.ori %ordered2, %nan2 : i1
      %best2 = arith.select %take2, %word2, %best1 : f32
      %addr3 = arith.addi %address, %c35 : index
      %word3 = memref.load %y[%addr3] : memref<75759616xf32>
      %lt3 = arith.cmpf ogt, %best2, %word3 : f32
      %gt3 = arith.cmpf ogt, %word3, %best2 : f32
      %ordered3 = arith.select %reverse, %lt3, %gt3 : i1
      %nan3 = arith.cmpf uno, %word3, %word3 : f32
      %take3 = arith.ori %ordered3, %nan3 : i1
      %best3 = arith.select %take3, %word3, %best2 : f32
      %bias = memref.load %conv_bias[%channel] : memref<128xf32>
      %mean = memref.load %bn_mean[%channel] : memref<128xf32>
      %denom = memref.load %bn_denom[%channel] : memref<128xf32>
      %offset = memref.load %bn_beta[%channel] : memref<128xf32>
      %biased = arith.addf %best3, %bias : f32
      %centered = arith.subf %biased, %mean : f32
      %normalized = arith.divf %centered, %denom : f32
      %weighted = arith.mulf %normalized, %weight : f32
      %affine = arith.addf %weighted, %offset : f32
      %tneg1 = arith.cmpf ogt, %f00000000, %affine : f32
      %td2 = arith.mulf %affine, %f40000000 : f32
      %tm3 = arith.mulf %affine, %fc0000000 : f32
      %tt4 = arith.select %tneg1, %td2, %tm3 : f32
      %tx5 = math.exp %tt4 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %tn6 = arith.subf %f3f800000, %tx5 : f32
      %tden7 = arith.addf %f3f800000, %tx5 : f32
      %tq8 = arith.divf %tn6, %tden7 : f32
      %tf9 = arith.mulf %tq8, %fbf800000 : f32
      %th10 = arith.select %tneg1, %tf9, %tq8 : f32
      memref.store %th10, %z[%i] : memref<18939904xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @gn_moments(%x: memref<18939904xf32>, %s1: memref<1114112xf32>, %s2: memref<1114112xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %owners = arith.constant 272 : index
    %count = arith.constant 17 : index
    %pitch = arith.constant 17 : index
    %group_stride = arith.constant 4624 : index
    %shift_stride = arith.constant 4624 : index
    %oinner0 = arith.constant 17 : index
    %ostride0 = arith.constant 289 : index
    %initial = arith.constant 0.0 : f32
    scf.for %g = %zero to %groups step %one {
      %out_base = arith.muli %g, %owners : index
      %gbase = arith.muli %g, %group_stride : index
      %shift_index = arith.muli %g, %shift_stride : index
      scf.for %j = %zero to %owners step %one {
        %o0 = arith.divui %j, %oinner0 : index
        %orest0 = arith.remui %j, %oinner0 : index
        %ooff0 = arith.muli %o0, %ostride0 : index
        %osum1 = arith.addi %ooff0, %orest0 : index
        %base = arith.addi %gbase, %osum1 : index
        %shift = memref.load %x[%shift_index] : memref<18939904xf32>
        %u1, %u2 = scf.for %k = %zero to %count step %one iter_args(%a = %initial, %bb = %initial) -> (f32, f32) {
          %offset = arith.muli %k, %pitch : index
          %index = arith.addi %base, %offset : index
          %v = memref.load %x[%index] : memref<18939904xf32>
          %d = arith.subf %v, %shift : f32
          %q = arith.mulf %d, %d : f32
          %a_next = arith.addf %a, %d : f32
          %b_next = arith.addf %bb, %q : f32
          scf.yield %a_next, %b_next : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %u1, %s1[%out_index] : memref<1114112xf32>
        memref.store %u2, %s2[%out_index] : memref<1114112xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @gn_combine(%t1: memref<1114112xf32>, %t2: memref<1114112xf32>, %s1: memref<69632xf32>, %s2: memref<69632xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %owners = arith.constant 17 : index
    %count = arith.constant 16 : index
    %pitch = arith.constant 17 : index
    %group_stride = arith.constant 272 : index
    %initial = arith.constant 0.0 : f32
    scf.for %g = %zero to %groups step %one {
      %out_base = arith.muli %g, %owners : index
      %gbase = arith.muli %g, %group_stride : index
      scf.for %j = %zero to %owners step %one {
        %base = arith.addi %gbase, %j : index
        %u1, %u2 = scf.for %k = %zero to %count step %one iter_args(%a = %initial, %bb = %initial) -> (f32, f32) {
          %offset = arith.muli %k, %pitch : index
          %index = arith.addi %base, %offset : index
          %p1 = memref.load %t1[%index] : memref<1114112xf32>
          %a_next = arith.addf %a, %p1 : f32
          %p2 = memref.load %t2[%index] : memref<1114112xf32>
          %b_next = arith.addf %bb, %p2 : f32
          scf.yield %a_next, %b_next : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %u1, %s1[%out_index] : memref<69632xf32>
        memref.store %u2, %s2[%out_index] : memref<69632xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @gn_stats(%x: memref<18939904xf32>, %t1: memref<69632xf32>, %t2: memref<69632xf32>, %mean: memref<4096xf32>, %denom: memref<4096xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 17 : index
    %shift_stride = arith.constant 4624 : index
    %initial = arith.constant 0.0 : f32
    %count_f = arith.constant 4624.0 : f32
    %epsilon = arith.constant 0x3727C5AC : f32
    scf.for %g = %zero to %groups step %one {
      %base = arith.muli %g, %columns : index
      scf.for %slot = %zero to %one step %one {
        %shift_index = arith.muli %g, %shift_stride : index
        %shift = memref.load %x[%shift_index] : memref<18939904xf32>
        %u1, %u2 = scf.for %column = %zero to %columns step %one iter_args(%a = %initial, %b = %initial) -> (f32, f32) {
          %row_index = arith.addi %base, %column : index
          %index = arith.addi %row_index, %slot : index
          %p1 = memref.load %t1[%index] : memref<69632xf32>
          %a_next = arith.addf %a, %p1 : f32
          %p2 = memref.load %t2[%index] : memref<69632xf32>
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
        memref.store %average, %mean[%out_index] : memref<4096xf32>
        memref.store %root, %denom[%out_index] : memref<4096xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @out(%z: memref<18939904xf32>, %gn_mean: memref<4096xf32>, %gn_denom: memref<4096xf32>, %gamma: memref<128xf32>, %beta: memref<128xf32>, %out: memref<18939904xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4624 = arith.constant 4624 : index
    %c289 = arith.constant 289 : index
    %c128 = arith.constant 128 : index
    scf.for %i = %zero to %count step %one {
      %w1 = memref.load %z[%i] : memref<18939904xf32>
      %grp2 = arith.divui %i, %c4624 : index
      %w3 = memref.load %gn_mean[%grp2] : memref<4096xf32>
      %v4 = arith.subf %w1, %w3 : f32
      %w5 = memref.load %gn_denom[%grp2] : memref<4096xf32>
      %v6 = arith.divf %v4, %w5 : f32
      %grp8 = arith.divui %i, %c289 : index
      %channel7 = arith.remui %grp8, %c128 : index
      %w9 = memref.load %gamma[%channel7] : memref<128xf32>
      %v10 = arith.mulf %v6, %w9 : f32
      %channel11 = arith.remui %grp8, %c128 : index
      %w12 = memref.load %beta[%channel11] : memref<128xf32>
      %v13 = arith.addf %v10, %w12 : f32
      memref.store %v13, %out[%i] : memref<18939904xf32>
    } {kcert.id = "elem"}
    return
  }
}
