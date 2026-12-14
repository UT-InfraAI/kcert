module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<33554432xf32>, %w: memref<221184xf32>, %gamma: memref<128xf32>, %beta: memref<128xf32>, %padded: memref<47775744xf32>, %krsc: memref<221184xf32>, %out: memref<80494592xf32>, %rows: index, %groups: index, %pixels: index, %padded_words: index) {
    %c39304 = arith.constant 39304 : index
    %scaled_rows_39304 = arith.muli %rows, %c39304 : index
    %ndhwc = memref.alloc() : memref<33554432xf32>
    %y = memref.alloc() : memref<80494592xf32>
    %k = memref.alloc() : memref<128xf32>
    %s1 = memref.alloc() : memref<2367488xf32>
    %s2 = memref.alloc() : memref<2367488xf32>
    %c1 = memref.alloc() : memref<4352xf32>
    %c2 = memref.alloc() : memref<4352xf32>
    %mean = memref.alloc() : memref<128xf32>
    %denom = memref.alloc() : memref<128xf32>
    func.call @to_nhwc(%x, %ndhwc, %pixels) {kcert.stage = "transpose"} : (memref<33554432xf32>, memref<33554432xf32>, index) -> ()
    func.call @pad_volume(%ndhwc, %padded, %padded_words) {kcert.stage = "pad_volume"} : (memref<33554432xf32>, memref<47775744xf32>, index) -> ()
    func.call @to_krsc(%w, %krsc) {kcert.stage = "pack_weights"} : (memref<221184xf32>, memref<221184xf32>) -> ()
    func.call @conv3d(%padded, %krsc, %y, %rows) {kcert.stage = "volume"} : (memref<47775744xf32>, memref<221184xf32>, memref<80494592xf32>, index) -> ()
    func.call @shift(%y, %k, %groups) {kcert.stage = "shift"} : (memref<80494592xf32>, memref<128xf32>, index) -> ()
    func.call @moments(%y, %k, %s1, %s2, %groups) {kcert.stage = "moments"} : (memref<80494592xf32>, memref<128xf32>, memref<2367488xf32>, memref<2367488xf32>, index) -> ()
    func.call @combine(%s1, %s2, %c1, %c2, %groups) {kcert.stage = "combine"} : (memref<2367488xf32>, memref<2367488xf32>, memref<4352xf32>, memref<4352xf32>, index) -> ()
    func.call @stats(%k, %c1, %c2, %mean, %denom, %groups) {kcert.stage = "stats"} : (memref<128xf32>, memref<4352xf32>, memref<4352xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @out(%y, %mean, %denom, %gamma, %beta, %out, %scaled_rows_39304) {kcert.stage = "out"} : (memref<80494592xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<80494592xf32>, index) -> ()
    return
  }

  func.func @to_nhwc(%input: memref<33554432xf32>, %nhwc: memref<33554432xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %pixels = arith.constant 32768 : index
    %bstride = arith.constant 2097152 : index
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
          %x = memref.load %input[%addr] : memref<33554432xf32>
          scf.yield %x : f32
        } {kcert.id = "k"}
        %outidx = arith.addi %obase, %c : index
        memref.store %v, %nhwc[%outidx] : memref<33554432xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @pad_volume(%ndhwc: memref<33554432xf32>, %padded: memref<47775744xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c46656 = arith.constant 46656 : index
    %c1296 = arith.constant 1296 : index
    %c36 = arith.constant 36 : index
    %c2 = arith.constant 2 : index
    %c34 = arith.constant 34 : index
    %c30 = arith.constant 30 : index
    %c32 = arith.constant 32 : index
    %c32768 = arith.constant 32768 : index
    %c1024 = arith.constant 1024 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %pixel = arith.divui %i, %c64 : index
      %channel = arith.remui %i, %c64 : index
      %batch = arith.divui %pixel, %c46656 : index
      %position = arith.remui %pixel, %c46656 : index
      %z = arith.divui %position, %c1296 : index
      %plane_pos = arith.remui %position, %c1296 : index
      %h = arith.divui %plane_pos, %c36 : index
      %w = arith.remui %plane_pos, %c36 : index
      %z_low = arith.cmpi uge, %z, %c2 : index
      %z_high = arith.cmpi ult, %z, %c34 : index
      %z_inside = arith.andi %z_low, %z_high : i1
      %z_shift = arith.addi %z, %c30 : index
      %z_safe = arith.remui %z_shift, %c32 : index
      %h_low = arith.cmpi uge, %h, %c2 : index
      %h_high = arith.cmpi ult, %h, %c34 : index
      %h_inside = arith.andi %h_low, %h_high : i1
      %h_shift = arith.addi %h, %c30 : index
      %h_safe = arith.remui %h_shift, %c32 : index
      %w_low = arith.cmpi uge, %w, %c2 : index
      %w_high = arith.cmpi ult, %w, %c34 : index
      %w_inside = arith.andi %w_low, %w_high : i1
      %w_shift = arith.addi %w, %c30 : index
      %w_safe = arith.remui %w_shift, %c32 : index
      %batch_base = arith.muli %batch, %c32768 : index
      %depth_base = arith.muli %z_safe, %c1024 : index
      %row_base = arith.muli %h_safe, %c32 : index
      %base = arith.addi %batch_base, %depth_base : index
      %row = arith.addi %base, %row_base : index
      %src_pixel = arith.addi %row, %w_safe : index
      %start = arith.muli %src_pixel, %c64 : index
      %addr = arith.addi %start, %channel : index
      %value = memref.load %ndhwc[%addr] : memref<33554432xf32>
      %depth_height_inside = arith.andi %z_inside, %h_inside : i1
      %inside = arith.andi %depth_height_inside, %w_inside : i1
      %selected = arith.select %inside, %value, %f00000000 : f32
      memref.store %selected, %padded[%i] : memref<47775744xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @to_krsc(%weight: memref<221184xf32>, %krsc: memref<221184xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %count = arith.constant 221184 : index
    %channels = arith.constant 64 : index
    %taps = arith.constant 27 : index
    %last_tap = arith.constant 26 : index
    %out_channels = arith.constant 128 : index
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %rest = arith.divui %i, %channels : index
      %tap = arith.remui %rest, %taps : index
      %oc = arith.divui %rest, %taps : index
      %tap_next = arith.addi %tap, %one : index
      %flip_product = arith.muli %tap_next, %last_tap : index
      %flipped = arith.remui %flip_product, %taps : index
      %row0 = arith.muli %channel, %out_channels : index
      %row = arith.addi %row0, %oc : index
      %base = arith.muli %row, %taps : index
      %index = arith.addi %base, %flipped : index
      %w = memref.load %weight[%index] : memref<221184xf32>
      memref.store %w, %krsc[%i] : memref<221184xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv3d(%input: memref<47775744xf32>, %weight: memref<221184xf32>, %output: memref<80494592xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %plane = arith.constant 2985984 : index
    %batch_stride = arith.constant 2985984 : index
    %out_length = arith.constant 39304 : index
    %terms = arith.constant 1728 : index
    %taps = arith.constant 1728 : index
    %kernel_h = arith.constant 3 : index
    %kernel_w = arith.constant 192 : index
    %out_h = arith.constant 34 : index
    %out_w = arith.constant 34 : index
    %stride_d = arith.constant 82944 : index
    %stride_h = arith.constant 2304 : index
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
          %kw_rest = arith.divui %tap, %kernel_w : index
          %kh = arith.remui %kw_rest, %kernel_h : index
          %kd = arith.divui %kw_rest, %kernel_h : index
          %ow = arith.remui %position, %out_w : index
          %ow_rest = arith.divui %position, %out_w : index
          %oh = arith.remui %ow_rest, %out_h : index
          %od = arith.divui %ow_rest, %out_h : index
          %cd = arith.addi %od, %kd : index
          %ch = arith.addi %oh, %kh : index
          %scaled_w = arith.muli %ow, %step_w : index
          %cw = arith.addi %scaled_w, %kw : index
          %offset_d = arith.muli %cd, %stride_d : index
          %offset_h = arith.muli %ch, %stride_h : index
          %partial_0 = arith.addi %offset_d, %offset_h : index
          %column = arith.addi %partial_0, %cw : index
          %local = arith.addi %row, %column : index
          %address = arith.addi %base, %local : index
          %x = memref.load %input[%address] : memref<47775744xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<221184xf32>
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
        memref.store %sum, %output[%out_index] : memref<80494592xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @shift(%x: memref<80494592xf32>, %shift_k: memref<128xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %count = arith.constant 1 : index
    %group_stride = arith.constant 628864 : index
    %sample_offset = arith.constant 0 : index
    %initial = arith.constant 0.0 : f32
    %size = arith.constant 1.0 : f32
    scf.for %g = %zero to %groups step %one {
      %gstart = arith.muli %g, %group_stride : index
      %gbase = arith.addi %gstart, %sample_offset : index
      scf.for %slot = %zero to %one step %one {
        %sum = scf.for %t = %zero to %count step %one iter_args(%acc = %initial) -> (f32) {
          %index = arith.addi %gbase, %t : index
          %v = memref.load %x[%index] : memref<80494592xf32>
          %relu_below = arith.cmpf ole, %v, %initial : f32
          %relu = arith.select %relu_below, %initial, %v : f32
          %next = arith.addf %acc, %relu : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %mean = arith.divf %sum, %size : f32
        %out_index = arith.addi %g, %slot : index
        memref.store %mean, %shift_k[%out_index] : memref<128xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @moments(%x: memref<80494592xf32>, %shift_k: memref<128xf32>, %s1: memref<2367488xf32>, %s2: memref<2367488xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %owners = arith.constant 18496 : index
    %count = arith.constant 34 : index
    %pitch = arith.constant 34 : index
    %group_stride = arith.constant 628864 : index
    %oinner0 = arith.constant 34 : index
    %ostride0 = arith.constant 1156 : index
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
        %shift = memref.load %shift_k[%g] : memref<128xf32>
        %u1, %u2 = scf.for %k = %zero to %count step %one iter_args(%a = %initial, %bb = %initial) -> (f32, f32) {
          %offset = arith.muli %k, %pitch : index
          %index = arith.addi %base, %offset : index
          %v = memref.load %x[%index] : memref<80494592xf32>
          %relu_below = arith.cmpf ole, %v, %initial : f32
          %relu = arith.select %relu_below, %initial, %v : f32
          %d = arith.subf %relu, %shift : f32
          %q = arith.mulf %d, %d : f32
          %a_next = arith.addf %a, %d : f32
          %b_next = arith.addf %bb, %q : f32
          scf.yield %a_next, %b_next : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %u1, %s1[%out_index] : memref<2367488xf32>
        memref.store %u2, %s2[%out_index] : memref<2367488xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @combine(%t1: memref<2367488xf32>, %t2: memref<2367488xf32>, %s1: memref<4352xf32>, %s2: memref<4352xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %owners = arith.constant 34 : index
    %count = arith.constant 544 : index
    %pitch = arith.constant 34 : index
    %group_stride = arith.constant 18496 : index
    %initial = arith.constant 0.0 : f32
    scf.for %g = %zero to %groups step %one {
      %out_base = arith.muli %g, %owners : index
      %gbase = arith.muli %g, %group_stride : index
      scf.for %j = %zero to %owners step %one {
        %base = arith.addi %gbase, %j : index
        %u1, %u2 = scf.for %k = %zero to %count step %one iter_args(%a = %initial, %bb = %initial) -> (f32, f32) {
          %offset = arith.muli %k, %pitch : index
          %index = arith.addi %base, %offset : index
          %p1 = memref.load %t1[%index] : memref<2367488xf32>
          %a_next = arith.addf %a, %p1 : f32
          %p2 = memref.load %t2[%index] : memref<2367488xf32>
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

  func.func @stats(%shift_k: memref<128xf32>, %t1: memref<4352xf32>, %t2: memref<4352xf32>, %mean: memref<128xf32>, %denom: memref<128xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 34 : index
    %initial = arith.constant 0.0 : f32
    %count_f = arith.constant 628864.0 : f32
    %epsilon = arith.constant 0x3727C5AC : f32
    scf.for %g = %zero to %groups step %one {
      %base = arith.muli %g, %columns : index
      scf.for %slot = %zero to %one step %one {
        %shift = memref.load %shift_k[%g] : memref<128xf32>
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
        memref.store %average, %mean[%out_index] : memref<128xf32>
        memref.store %root, %denom[%out_index] : memref<128xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @out(%y: memref<80494592xf32>, %mean: memref<128xf32>, %denom: memref<128xf32>, %gamma: memref<128xf32>, %beta: memref<128xf32>, %out: memref<80494592xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c628864 = arith.constant 628864 : index
    %c39304 = arith.constant 39304 : index
    %c128 = arith.constant 128 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %w1 = memref.load %y[%i] : memref<80494592xf32>
      %p2 = arith.cmpf ole, %w1, %f00000000 : f32
      %v3 = arith.select %p2, %f00000000, %w1 : f32
      %grp4 = arith.divui %i, %c628864 : index
      %w5 = memref.load %mean[%grp4] : memref<128xf32>
      %v6 = arith.subf %v3, %w5 : f32
      %w7 = memref.load %denom[%grp4] : memref<128xf32>
      %v8 = arith.divf %v6, %w7 : f32
      %grp10 = arith.divui %i, %c39304 : index
      %channel9 = arith.remui %grp10, %c128 : index
      %w11 = memref.load %gamma[%channel9] : memref<128xf32>
      %v12 = arith.mulf %v8, %w11 : f32
      %channel13 = arith.remui %grp10, %c128 : index
      %w14 = memref.load %beta[%channel13] : memref<128xf32>
      %v15 = arith.addf %v12, %w14 : f32
      memref.store %v15, %out[%i] : memref<80494592xf32>
    } {kcert.id = "elem"}
    return
  }
}
