module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<67108864xf32>, %w: memref<73728xf32>, %conv_bias: memref<128xf32>, %gamma: memref<128xf32>, %beta: memref<128xf32>, %rm: memref<128xf32>, %rv: memref<128xf32>, %new_rm: memref<128xf32>, %new_rv: memref<128xf32>, %out: memref<130056192xf32>, %rows: index, %pixels: index, %groups: index) {
    %c1152 = arith.constant 1152 : index
    %c15876 = arith.constant 15876 : index
    %scaled_rows_15876 = arith.muli %rows, %c15876 : index
    %nhwc = memref.alloc() : memref<67108864xf32>
    %krsc = memref.alloc() : memref<73728xf32>
    %y = memref.alloc() : memref<130056192xf32>
    %activated = memref.alloc() : memref<130056192xf32>
    %s1 = memref.alloc() : memref<1032192xf32>
    %s2 = memref.alloc() : memref<1032192xf32>
    %c1 = memref.alloc() : memref<16128xf32>
    %c2 = memref.alloc() : memref<16128xf32>
    %mean = memref.alloc() : memref<128xf32>
    %denom = memref.alloc() : memref<128xf32>
    func.call @to_nhwc(%x, %nhwc, %pixels) {kcert.stage = "transpose"} : (memref<67108864xf32>, memref<67108864xf32>, index) -> ()
    func.call @to_nhwc_0(%w, %krsc, %c1152) {kcert.stage = "weight"} : (memref<73728xf32>, memref<73728xf32>, index) -> ()
    func.call @conv2d(%nhwc, %krsc, %y, %rows) {kcert.stage = "conv"} : (memref<67108864xf32>, memref<73728xf32>, memref<130056192xf32>, index) -> ()
    func.call @activation(%y, %conv_bias, %activated, %scaled_rows_15876) {kcert.stage = "activation"} : (memref<130056192xf32>, memref<128xf32>, memref<130056192xf32>, index) -> ()
    func.call @moments(%activated, %s1, %s2, %groups) {kcert.stage = "moments"} : (memref<130056192xf32>, memref<1032192xf32>, memref<1032192xf32>, index) -> ()
    func.call @combine(%s1, %s2, %c1, %c2, %groups) {kcert.stage = "combine"} : (memref<1032192xf32>, memref<1032192xf32>, memref<16128xf32>, memref<16128xf32>, index) -> ()
    func.call @stats(%activated, %c1, %c2, %rm, %rv, %mean, %denom, %new_rm, %new_rv, %groups) {kcert.stage = "stats"} : (memref<130056192xf32>, memref<16128xf32>, memref<16128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @out(%activated, %mean, %denom, %gamma, %beta, %out, %scaled_rows_15876) {kcert.stage = "out"} : (memref<130056192xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<130056192xf32>, index) -> ()
    return
  }

  func.func @to_nhwc(%input: memref<67108864xf32>, %nhwc: memref<67108864xf32>, %rows: index) {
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
          %x = memref.load %input[%addr] : memref<67108864xf32>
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
        memref.store %v, %nhwc[%outidx] : memref<67108864xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @to_nhwc_0(%input: memref<73728xf32>, %nhwc: memref<73728xf32>, %rows: index) {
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
          %x = memref.load %input[%addr] : memref<73728xf32>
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
        memref.store %v, %nhwc[%outidx] : memref<73728xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv2d(%input: memref<67108864xf32>, %weight: memref<73728xf32>, %output: memref<130056192xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %plane = arith.constant 1048576 : index
    %batch_stride = arith.constant 1048576 : index
    %out_length = arith.constant 15876 : index
    %terms = arith.constant 576 : index
    %taps = arith.constant 576 : index
    %kernel_w = arith.constant 192 : index
    %out_w = arith.constant 126 : index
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
          %x = memref.load %input[%address] : memref<67108864xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<73728xf32>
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
        memref.store %sum, %output[%out_index] : memref<130056192xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @activation(%y: memref<130056192xf32>, %conv_bias: memref<128xf32>, %activated: memref<130056192xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c15876 = arith.constant 15876 : index
    %c128 = arith.constant 128 : index
    %f41a00000 = arith.constant 0x41A00000 : f32
    %f3f800000 = arith.constant 0x3F800000 : f32
    %f00000000 = arith.constant 0x00000000 : f32
    %f40000000 = arith.constant 0x40000000 : f32
    %fc0000000 = arith.constant 0xC0000000 : f32
    %fbf800000 = arith.constant 0xBF800000 : f32
    scf.for %i = %zero to %count step %one {
      %w1 = memref.load %y[%i] : memref<130056192xf32>
      %grp3 = arith.divui %i, %c15876 : index
      %channel2 = arith.remui %grp3, %c128 : index
      %w4 = memref.load %conv_bias[%channel2] : memref<128xf32>
      %v5 = arith.addf %w1, %w4 : f32
      %high6 = arith.cmpf ogt, %v5, %f41a00000 : f32
      %bounded7 = arith.select %high6, %f41a00000, %v5 : f32
      %exp8 = math.exp %bounded7 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %soft9 = math.log1p %exp8 {kcert.arithmetic = "fp32-log1p-approx/v1"} : f32
      %select10 = arith.select %high6, %v5, %soft9 : f32
      %tneg11 = arith.cmpf ogt, %f00000000, %select10 : f32
      %td12 = arith.mulf %select10, %f40000000 : f32
      %tm13 = arith.mulf %select10, %fc0000000 : f32
      %tt14 = arith.select %tneg11, %td12, %tm13 : f32
      %tx15 = math.exp %tt14 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %tn16 = arith.subf %f3f800000, %tx15 : f32
      %tden17 = arith.addf %f3f800000, %tx15 : f32
      %tq18 = arith.divf %tn16, %tden17 : f32
      %tf19 = arith.mulf %tq18, %fbf800000 : f32
      %th20 = arith.select %tneg11, %tf19, %tq18 : f32
      %activated21 = arith.mulf %v5, %th20 : f32
      memref.store %activated21, %activated[%i] : memref<130056192xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @moments(%x: memref<130056192xf32>, %s1: memref<1032192xf32>, %s2: memref<1032192xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %owners = arith.constant 8064 : index
    %count = arith.constant 126 : index
    %pitch = arith.constant 126 : index
    %group_stride = arith.constant 15876 : index
    %shift_stride = arith.constant 15876 : index
    %oinner0 = arith.constant 126 : index
    %ostride0 = arith.constant 2032128 : index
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
        %shift = memref.load %x[%shift_index] : memref<130056192xf32>
        %u1, %u2 = scf.for %k = %zero to %count step %one iter_args(%a = %initial, %bb = %initial) -> (f32, f32) {
          %offset = arith.muli %k, %pitch : index
          %index = arith.addi %base, %offset : index
          %v = memref.load %x[%index] : memref<130056192xf32>
          %d = arith.subf %v, %shift : f32
          %q = arith.mulf %d, %d : f32
          %a_next = arith.addf %a, %d : f32
          %b_next = arith.addf %bb, %q : f32
          scf.yield %a_next, %b_next : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %u1, %s1[%out_index] : memref<1032192xf32>
        memref.store %u2, %s2[%out_index] : memref<1032192xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @combine(%t1: memref<1032192xf32>, %t2: memref<1032192xf32>, %s1: memref<16128xf32>, %s2: memref<16128xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %owners = arith.constant 126 : index
    %count = arith.constant 64 : index
    %pitch = arith.constant 126 : index
    %group_stride = arith.constant 8064 : index
    %initial = arith.constant 0.0 : f32
    scf.for %g = %zero to %groups step %one {
      %out_base = arith.muli %g, %owners : index
      %gbase = arith.muli %g, %group_stride : index
      scf.for %j = %zero to %owners step %one {
        %base = arith.addi %gbase, %j : index
        %u1, %u2 = scf.for %k = %zero to %count step %one iter_args(%a = %initial, %bb = %initial) -> (f32, f32) {
          %offset = arith.muli %k, %pitch : index
          %index = arith.addi %base, %offset : index
          %p1 = memref.load %t1[%index] : memref<1032192xf32>
          %a_next = arith.addf %a, %p1 : f32
          %p2 = memref.load %t2[%index] : memref<1032192xf32>
          %b_next = arith.addf %bb, %p2 : f32
          scf.yield %a_next, %b_next : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %u1, %s1[%out_index] : memref<16128xf32>
        memref.store %u2, %s2[%out_index] : memref<16128xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @stats(%x: memref<130056192xf32>, %t1: memref<16128xf32>, %t2: memref<16128xf32>, %rm: memref<128xf32>, %rv: memref<128xf32>, %mean: memref<128xf32>, %denom: memref<128xf32>, %new_rm: memref<128xf32>, %new_rv: memref<128xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 126 : index
    %shift_stride = arith.constant 15876 : index
    %initial = arith.constant 0.0 : f32
    %count_f = arith.constant 1016064.0 : f32
    %epsilon = arith.constant 0x3727C5AC : f32
    %degrees = arith.constant 1016063.0 : f32
    %momentum = arith.constant 0x3DCCCCCD : f32
    %keep = arith.constant 0x3F666666 : f32
    scf.for %g = %zero to %groups step %one {
      %base = arith.muli %g, %columns : index
      scf.for %slot = %zero to %one step %one {
        %shift_index = arith.muli %g, %shift_stride : index
        %shift = memref.load %x[%shift_index] : memref<130056192xf32>
        %u1, %u2 = scf.for %column = %zero to %columns step %one iter_args(%a = %initial, %b = %initial) -> (f32, f32) {
          %row_index = arith.addi %base, %column : index
          %index = arith.addi %row_index, %slot : index
          %p1 = memref.load %t1[%index] : memref<16128xf32>
          %a_next = arith.addf %a, %p1 : f32
          %p2 = memref.load %t2[%index] : memref<16128xf32>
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

  func.func @out(%activated: memref<130056192xf32>, %mean: memref<128xf32>, %denom: memref<128xf32>, %gamma: memref<128xf32>, %beta: memref<128xf32>, %out: memref<130056192xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c15876 = arith.constant 15876 : index
    %c128 = arith.constant 128 : index
    scf.for %i = %zero to %count step %one {
      %row1 = arith.divui %i, %c15876 : index
      %channel2 = arith.remui %row1, %c128 : index
      %v = memref.load %activated[%i] : memref<130056192xf32>
      %m = memref.load %mean[%channel2] : memref<128xf32>
      %s = memref.load %denom[%channel2] : memref<128xf32>
      %d = arith.subf %v, %m : f32
      %nv = arith.divf %d, %s : f32
      %g = memref.load %gamma[%channel2] : memref<128xf32>
      %b = memref.load %beta[%channel2] : memref<128xf32>
      %scaled = arith.mulf %nv, %g : f32
      %result = arith.addf %scaled, %b : f32
      memref.store %result, %out[%i] : memref<130056192xf32>
    } {kcert.id = "elem"}
    return
  }
}
