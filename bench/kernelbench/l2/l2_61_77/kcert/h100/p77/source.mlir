module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<16777216xf32>, %w: memref<1024000xf32>, %conv_bias: memref<128xf32>, %gamma: memref<128xf32>, %beta: memref<128xf32>, %rm: memref<128xf32>, %rv: memref<128xf32>, %new_rm: memref<128xf32>, %new_rv: memref<128xf32>, %out: memref<2048xf32>, %rows: index, %covered: index, %groups: index, %out_rows: index, %pixels: index) {
    %c4096 = arith.constant 4096 : index
    %c25920 = arith.constant 25920 : index
    %scaled_rows_4096 = arith.muli %rows, %c4096 : index
    %scaled_rows_25920 = arith.muli %rows, %c25920 : index
    %ndhwc = memref.alloc() : memref<16777216xf32>
    %nd0 = memref.alloc() : memref<8388608xf32>
    %krsc0 = memref.alloc() : memref<512000xf32>
    %y0 = memref.alloc() : memref<53084160xf32>
    %nd1 = memref.alloc() : memref<8388608xf32>
    %krsc1 = memref.alloc() : memref<512000xf32>
    %y1 = memref.alloc() : memref<53084160xf32>
    %z = memref.alloc() : memref<53084160xf32>
    %row_shift = memref.alloc() : memref<2048xf32>
    %s1 = memref.alloc() : memref<1474560xf32>
    %s2 = memref.alloc() : memref<1474560xf32>
    %c1 = memref.alloc() : memref<73728xf32>
    %c2 = memref.alloc() : memref<73728xf32>
    %d1 = memref.alloc() : memref<4608xf32>
    %d2 = memref.alloc() : memref<4608xf32>
    %mean = memref.alloc() : memref<128xf32>
    %denom = memref.alloc() : memref<128xf32>
    func.call @to_nhwc(%x, %ndhwc, %pixels) {kcert.stage = "transpose"} : (memref<16777216xf32>, memref<16777216xf32>, index) -> ()
    func.call @slice0(%ndhwc, %nd0, %scaled_rows_4096) {kcert.stage = "slice0"} : (memref<16777216xf32>, memref<8388608xf32>, index) -> ()
    func.call @weight0(%w, %krsc0) {kcert.stage = "weight0"} : (memref<1024000xf32>, memref<512000xf32>) -> ()
    func.call @conv3d(%nd0, %krsc0, %y0, %rows) {kcert.stage = "conv0"} : (memref<8388608xf32>, memref<512000xf32>, memref<53084160xf32>, index) -> ()
    func.call @slice1(%ndhwc, %nd1, %scaled_rows_4096) {kcert.stage = "slice1"} : (memref<16777216xf32>, memref<8388608xf32>, index) -> ()
    func.call @weight1(%w, %krsc1) {kcert.stage = "weight1"} : (memref<1024000xf32>, memref<512000xf32>) -> ()
    func.call @conv3d(%nd1, %krsc1, %y1, %rows) {kcert.stage = "conv1"} : (memref<8388608xf32>, memref<512000xf32>, memref<53084160xf32>, index) -> ()
    func.call @combine(%y0, %y1, %conv_bias, %z, %scaled_rows_25920) {kcert.stage = "combine"} : (memref<53084160xf32>, memref<53084160xf32>, memref<128xf32>, memref<53084160xf32>, index) -> ()
    func.call @shift(%z, %row_shift, %covered) {kcert.stage = "shift"} : (memref<53084160xf32>, memref<2048xf32>, index) -> ()
    func.call @moments(%z, %row_shift, %s1, %s2, %covered) {kcert.stage = "moments"} : (memref<53084160xf32>, memref<2048xf32>, memref<1474560xf32>, memref<1474560xf32>, index) -> ()
    func.call @depth(%s1, %s2, %c1, %c2, %covered) {kcert.stage = "depth"} : (memref<1474560xf32>, memref<1474560xf32>, memref<73728xf32>, memref<73728xf32>, index) -> ()
    func.call @batch(%c1, %c2, %d1, %d2, %groups) {kcert.stage = "batch"} : (memref<73728xf32>, memref<73728xf32>, memref<4608xf32>, memref<4608xf32>, index) -> ()
    func.call @stats(%z, %d1, %d2, %rm, %rv, %mean, %denom, %new_rm, %new_rv, %groups) {kcert.stage = "stats"} : (memref<53084160xf32>, memref<4608xf32>, memref<4608xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @channel_mean(%c1, %gamma, %beta, %mean, %denom, %row_shift, %out, %out_rows) {kcert.stage = "out"} : (memref<73728xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<2048xf32>, memref<2048xf32>, index) -> ()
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

  func.func @slice0(%ndhwc: memref<16777216xf32>, %nd0: memref<8388608xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c32 = arith.constant 32 : index
    %c64 = arith.constant 64 : index
    scf.for %i = %zero to %count step %one {
      %c = arith.remui %i, %c32 : index
      %pixel = arith.divui %i, %c32 : index
      %base = arith.muli %pixel, %c64 : index
      %offset = arith.addi %c, %zero : index
      %address = arith.addi %base, %offset : index
      %word = memref.load %ndhwc[%address] : memref<16777216xf32>
      memref.store %word, %nd0[%i] : memref<8388608xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @weight0(%w: memref<1024000xf32>, %krsc0: memref<512000xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c32 = arith.constant 32 : index
    %c125 = arith.constant 125 : index
    %c124 = arith.constant 124 : index
    %c128 = arith.constant 128 : index
    %c512000 = arith.constant 512000 : index
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
    scf.for %i = %zero to %c512000 step %one {
      %ic = arith.remui %i, %c32 : index
      %t_oc = arith.divui %i, %c32 : index
      %t = arith.remui %t_oc, %c125 : index
      %oc = arith.divui %t_oc, %c125 : index
      %t_next = arith.addi %t, %one : index
      %t_prod = arith.muli %t_next, %c124 : index
      %flipped = arith.remui %t_prod, %c125 : index
      %channel = arith.addi %ic, %zero : index
      %row_base = arith.muli %channel, %c128 : index
      %row = arith.addi %row_base, %oc : index
      %tap_base = arith.muli %row, %c125 : index
      %address = arith.addi %tap_base, %flipped : index
      %raw = memref.load %w[%address] : memref<1024000xf32>
      %rb = arith.bitcast %raw : f32 to i32
      %rm = arith.andi %rb, %magnitude : i32
      %rn = arith.cmpi ugt, %rm, %infinity : i32
      %ra = arith.addi %rb, %half : i32
      %rk = arith.andi %ra, %keep : i32
      %rs = arith.select %rn, %canonical, %rk : i32
      %rr = arith.bitcast %rs : i32 to f32
      memref.store %rr, %krsc0[%i] : memref<512000xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv3d(%input: memref<8388608xf32>, %weight: memref<512000xf32>, %output: memref<53084160xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %plane = arith.constant 524288 : index
    %batch_stride = arith.constant 524288 : index
    %out_length = arith.constant 25920 : index
    %terms = arith.constant 4000 : index
    %taps = arith.constant 4000 : index
    %kernel_h = arith.constant 5 : index
    %kernel_w = arith.constant 160 : index
    %out_h = arith.constant 36 : index
    %out_w = arith.constant 36 : index
    %stride_d = arith.constant 32768 : index
    %stride_h = arith.constant 1024 : index
    %step_w = arith.constant 32 : index
    %pad_d = arith.constant 4 : index
    %limit_d = arith.constant 19 : index
    %extent_d = arith.constant 16 : index
    %shift_d = arith.constant 12 : index
    %pad_h = arith.constant 4 : index
    %limit_h = arith.constant 35 : index
    %extent_h = arith.constant 32 : index
    %shift_h = arith.constant 28 : index
    %pad_w = arith.constant 128 : index
    %limit_w = arith.constant 1151 : index
    %extent_w = arith.constant 1024 : index
    %shift_w = arith.constant 896 : index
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
          %padded_d = arith.addi %od, %kd : index
          %low_d = arith.cmpi uge, %padded_d, %pad_d : index
          %high_d = arith.cmpi ule, %padded_d, %limit_d : index
          %inside_d = arith.andi %low_d, %high_d : i1
          %shifted_d = arith.addi %padded_d, %shift_d : index
          %cd = arith.remui %shifted_d, %extent_d : index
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
          %inside_3 = arith.andi %inside_d, %inside_h : i1
          %inside = arith.andi %inside_3, %inside_w : i1
          %offset_d = arith.muli %cd, %stride_d : index
          %offset_h = arith.muli %ch, %stride_h : index
          %partial_0 = arith.addi %offset_d, %offset_h : index
          %column = arith.addi %partial_0, %cw : index
          %local = arith.addi %row, %column : index
          %address = arith.addi %base, %local : index
          %x = memref.load %input[%address] : memref<8388608xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<512000xf32>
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
        memref.store %sum, %output[%out_index] : memref<53084160xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @slice1(%ndhwc: memref<16777216xf32>, %nd1: memref<8388608xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c32 = arith.constant 32 : index
    %c64 = arith.constant 64 : index
    scf.for %i = %zero to %count step %one {
      %c = arith.remui %i, %c32 : index
      %pixel = arith.divui %i, %c32 : index
      %base = arith.muli %pixel, %c64 : index
      %offset = arith.addi %c, %c32 : index
      %address = arith.addi %base, %offset : index
      %word = memref.load %ndhwc[%address] : memref<16777216xf32>
      memref.store %word, %nd1[%i] : memref<8388608xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @weight1(%w: memref<1024000xf32>, %krsc1: memref<512000xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c32 = arith.constant 32 : index
    %c125 = arith.constant 125 : index
    %c124 = arith.constant 124 : index
    %c128 = arith.constant 128 : index
    %c512000 = arith.constant 512000 : index
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
    scf.for %i = %zero to %c512000 step %one {
      %ic = arith.remui %i, %c32 : index
      %t_oc = arith.divui %i, %c32 : index
      %t = arith.remui %t_oc, %c125 : index
      %oc = arith.divui %t_oc, %c125 : index
      %t_next = arith.addi %t, %one : index
      %t_prod = arith.muli %t_next, %c124 : index
      %flipped = arith.remui %t_prod, %c125 : index
      %channel = arith.addi %ic, %c32 : index
      %row_base = arith.muli %channel, %c128 : index
      %row = arith.addi %row_base, %oc : index
      %tap_base = arith.muli %row, %c125 : index
      %address = arith.addi %tap_base, %flipped : index
      %raw = memref.load %w[%address] : memref<1024000xf32>
      %rb = arith.bitcast %raw : f32 to i32
      %rm = arith.andi %rb, %magnitude : i32
      %rn = arith.cmpi ugt, %rm, %infinity : i32
      %ra = arith.addi %rb, %half : i32
      %rk = arith.andi %ra, %keep : i32
      %rs = arith.select %rn, %canonical, %rk : i32
      %rr = arith.bitcast %rs : i32 to f32
      memref.store %rr, %krsc1[%i] : memref<512000xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @combine(%y0: memref<53084160xf32>, %y1: memref<53084160xf32>, %conv_bias: memref<128xf32>, %z: memref<53084160xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c25920 = arith.constant 25920 : index
    %c128 = arith.constant 128 : index
    %f40000000 = arith.constant 0x40000000 : f32
    scf.for %i = %zero to %count step %one {
      %row = arith.divui %i, %c25920 : index
      %channel = arith.remui %row, %c128 : index
      %total0 = memref.load %y0[%i] : memref<53084160xf32>
      %partial1 = memref.load %y1[%i] : memref<53084160xf32>
      %total1 = arith.addf %total0, %partial1 : f32
      %bias = memref.load %conv_bias[%channel] : memref<128xf32>
      %biased = arith.addf %total1, %bias : f32
      %scaled = arith.mulf %biased, %f40000000 : f32
      memref.store %scaled, %z[%i] : memref<53084160xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @shift(%z: memref<53084160xf32>, %row_shift: memref<2048xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c128 = arith.constant 128 : index
    %c25920 = arith.constant 25920 : index
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %c128 : index
      %first = arith.muli %channel, %c25920 : index
      %s = memref.load %z[%first] : memref<53084160xf32>
      memref.store %s, %row_shift[%i] : memref<2048xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @moments(%x: memref<53084160xf32>, %shift_k: memref<2048xf32>, %s1: memref<1474560xf32>, %s2: memref<1474560xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %owners = arith.constant 720 : index
    %count = arith.constant 36 : index
    %pitch = arith.constant 36 : index
    %group_stride = arith.constant 25920 : index
    %oinner0 = arith.constant 36 : index
    %ostride0 = arith.constant 1296 : index
    %initial = arith.constant 0.0 : f32
    scf.for %g = %zero to %groups step %one {
      %out_base = arith.muli %g, %owners : index
      %gbase = arith.muli %g, %group_stride : index
      scf.for %j = %zero to %owners step %one {
        %o0 = arith.divui %j, %oinner0 : index
        %orest0 = arith.remui %j, %oinner0 : index
        %ooff0 = arith.muli %o0, %ostride0 : index
        %osum1 = arith.addi %ooff0, %orest0 : index
        %base = arith.addi %gbase, %osum1 : index
        %shift = memref.load %shift_k[%g] : memref<2048xf32>
        %u1, %u2 = scf.for %k = %zero to %count step %one iter_args(%a = %initial, %bb = %initial) -> (f32, f32) {
          %offset = arith.muli %k, %pitch : index
          %index = arith.addi %base, %offset : index
          %v = memref.load %x[%index] : memref<53084160xf32>
          %d = arith.subf %v, %shift : f32
          %q = arith.mulf %d, %d : f32
          %a_next = arith.addf %a, %d : f32
          %b_next = arith.addf %bb, %q : f32
          scf.yield %a_next, %b_next : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %u1, %s1[%out_index] : memref<1474560xf32>
        memref.store %u2, %s2[%out_index] : memref<1474560xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @depth(%t1: memref<1474560xf32>, %t2: memref<1474560xf32>, %s1: memref<73728xf32>, %s2: memref<73728xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %owners = arith.constant 36 : index
    %count = arith.constant 20 : index
    %pitch = arith.constant 36 : index
    %group_stride = arith.constant 720 : index
    %initial = arith.constant 0.0 : f32
    scf.for %g = %zero to %groups step %one {
      %out_base = arith.muli %g, %owners : index
      %gbase = arith.muli %g, %group_stride : index
      scf.for %j = %zero to %owners step %one {
        %base = arith.addi %gbase, %j : index
        %u1, %u2 = scf.for %k = %zero to %count step %one iter_args(%a = %initial, %bb = %initial) -> (f32, f32) {
          %offset = arith.muli %k, %pitch : index
          %index = arith.addi %base, %offset : index
          %p1 = memref.load %t1[%index] : memref<1474560xf32>
          %a_next = arith.addf %a, %p1 : f32
          %p2 = memref.load %t2[%index] : memref<1474560xf32>
          %b_next = arith.addf %bb, %p2 : f32
          scf.yield %a_next, %b_next : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %u1, %s1[%out_index] : memref<73728xf32>
        memref.store %u2, %s2[%out_index] : memref<73728xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @batch(%t1: memref<73728xf32>, %t2: memref<73728xf32>, %s1: memref<4608xf32>, %s2: memref<4608xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %owners = arith.constant 36 : index
    %count = arith.constant 16 : index
    %pitch = arith.constant 4608 : index
    %group_stride = arith.constant 36 : index
    %initial = arith.constant 0.0 : f32
    scf.for %g = %zero to %groups step %one {
      %out_base = arith.muli %g, %owners : index
      %gbase = arith.muli %g, %group_stride : index
      scf.for %j = %zero to %owners step %one {
        %base = arith.addi %gbase, %j : index
        %u1, %u2 = scf.for %k = %zero to %count step %one iter_args(%a = %initial, %bb = %initial) -> (f32, f32) {
          %offset = arith.muli %k, %pitch : index
          %index = arith.addi %base, %offset : index
          %p1 = memref.load %t1[%index] : memref<73728xf32>
          %a_next = arith.addf %a, %p1 : f32
          %p2 = memref.load %t2[%index] : memref<73728xf32>
          %b_next = arith.addf %bb, %p2 : f32
          scf.yield %a_next, %b_next : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %u1, %s1[%out_index] : memref<4608xf32>
        memref.store %u2, %s2[%out_index] : memref<4608xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @stats(%x: memref<53084160xf32>, %t1: memref<4608xf32>, %t2: memref<4608xf32>, %rm: memref<128xf32>, %rv: memref<128xf32>, %mean: memref<128xf32>, %denom: memref<128xf32>, %new_rm: memref<128xf32>, %new_rv: memref<128xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 36 : index
    %shift_stride = arith.constant 25920 : index
    %initial = arith.constant 0.0 : f32
    %count_f = arith.constant 414720.0 : f32
    %epsilon = arith.constant 0x3727C5AC : f32
    %degrees = arith.constant 414719.0 : f32
    %momentum = arith.constant 0x3DCCCCCD : f32
    %keep = arith.constant 0x3F666666 : f32
    scf.for %g = %zero to %groups step %one {
      %base = arith.muli %g, %columns : index
      scf.for %slot = %zero to %one step %one {
        %shift_index = arith.muli %g, %shift_stride : index
        %shift = memref.load %x[%shift_index] : memref<53084160xf32>
        %u1, %u2 = scf.for %column = %zero to %columns step %one iter_args(%a = %initial, %b = %initial) -> (f32, f32) {
          %row_index = arith.addi %base, %column : index
          %index = arith.addi %row_index, %slot : index
          %p1 = memref.load %t1[%index] : memref<4608xf32>
          %a_next = arith.addf %a, %p1 : f32
          %p2 = memref.load %t2[%index] : memref<4608xf32>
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

  func.func @channel_mean(%input: memref<73728xf32>, %gamma: memref<128xf32>, %beta: memref<128xf32>, %mean: memref<128xf32>, %denom: memref<128xf32>, %shift: memref<2048xf32>, %output: memref<2048xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 1 : index
    %count = arith.constant 36 : index
    %pitch = arith.constant 1 : index
    %row_stride = arith.constant 36 : index
    %channels = arith.constant 128 : index
    %slice_div = arith.constant 1 : index
    %initial = arith.constant 0.0 : f32
    %divisor = arith.constant 25920.0 : f32
    scf.for %r = %zero to %rows step %one {
      %base = arith.muli %r, %row_stride : index
      %out_base = arith.muli %r, %columns : index
      %channel = arith.remui %r, %channels : index
      %slice = arith.divui %r, %slice_div : index
      scf.for %column = %zero to %columns step %one {
        %gamma_value = memref.load %gamma[%channel] : memref<128xf32>
        %beta_value = memref.load %beta[%channel] : memref<128xf32>
        %mean_value = memref.load %mean[%channel] : memref<128xf32>
        %denom_value = memref.load %denom[%channel] : memref<128xf32>
        %shift_value = memref.load %shift[%slice] : memref<2048xf32>
        %folded = scf.for %k = %zero to %count step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %k, %pitch : index
          %row_index = arith.addi %base, %offset : index
          %index = arith.addi %row_index, %column : index
          %x = memref.load %input[%index] : memref<73728xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %averaged = arith.divf %folded, %divisor : f32
        %post0 = arith.addf %averaged, %shift_value : f32
        %post1 = arith.subf %post0, %mean_value : f32
        %post2 = arith.divf %post1, %denom_value : f32
        %post3 = arith.mulf %post2, %gamma_value : f32
        %post4 = arith.addf %post3, %beta_value : f32
        %out_index = arith.addi %out_base, %column : index
        memref.store %post4, %output[%out_index] : memref<2048xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
