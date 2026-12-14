module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<50331648xf32>, %w: memref<3072xf32>, %conv_bias: memref<16xf32>, %gamma: memref<16xf32>, %beta: memref<16xf32>, %out: memref<16384xf32>, %rows: index, %groups: index, %covered: index, %out_rows: index) {
    %y = memref.alloc() : memref<179126272xf32>
    %k = memref.alloc() : memref<4096xf32>
    %s1 = memref.alloc() : memref<6176768xf32>
    %s2 = memref.alloc() : memref<6176768xf32>
    %c1 = memref.alloc() : memref<475136xf32>
    %c2 = memref.alloc() : memref<475136xf32>
    %mean = memref.alloc() : memref<4096xf32>
    %denom = memref.alloc() : memref<4096xf32>
    func.call @conv3d(%x, %w, %y, %rows) {kcert.stage = "conv"} : (memref<50331648xf32>, memref<3072xf32>, memref<179126272xf32>, index) -> ()
    func.call @shift(%y, %conv_bias, %k, %groups) {kcert.stage = "shift"} : (memref<179126272xf32>, memref<16xf32>, memref<4096xf32>, index) -> ()
    func.call @moments(%y, %conv_bias, %k, %s1, %s2, %groups) {kcert.stage = "moments"} : (memref<179126272xf32>, memref<16xf32>, memref<4096xf32>, memref<6176768xf32>, memref<6176768xf32>, index) -> ()
    func.call @combine(%s1, %s2, %c1, %c2, %covered) {kcert.stage = "combine"} : (memref<6176768xf32>, memref<6176768xf32>, memref<475136xf32>, memref<475136xf32>, index) -> ()
    func.call @stats(%k, %c1, %c2, %mean, %denom, %groups) {kcert.stage = "stats"} : (memref<4096xf32>, memref<475136xf32>, memref<475136xf32>, memref<4096xf32>, memref<4096xf32>, index) -> ()
    func.call @channel_mean(%c1, %gamma, %beta, %k, %mean, %denom, %out, %out_rows) {kcert.stage = "out"} : (memref<475136xf32>, memref<16xf32>, memref<16xf32>, memref<4096xf32>, memref<4096xf32>, memref<4096xf32>, memref<16384xf32>, index) -> ()
    return
  }

  func.func @conv3d(%input: memref<50331648xf32>, %weight: memref<3072xf32>, %output: memref<179126272xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 16 : index
    %plane = arith.constant 16384 : index
    %batch_stride = arith.constant 49152 : index
    %out_length = arith.constant 10933 : index
    %terms = arith.constant 192 : index
    %taps = arith.constant 64 : index
    %kernel_h = arith.constant 4 : index
    %kernel_w = arith.constant 4 : index
    %out_h = arith.constant 29 : index
    %out_w = arith.constant 29 : index
    %stride_d = arith.constant 1024 : index
    %stride_h = arith.constant 32 : index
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
          %cw = arith.addi %ow, %kw : index
          %offset_d = arith.muli %cd, %stride_d : index
          %offset_h = arith.muli %ch, %stride_h : index
          %partial_0 = arith.addi %offset_d, %offset_h : index
          %column = arith.addi %partial_0, %cw : index
          %local = arith.addi %row, %column : index
          %address = arith.addi %base, %local : index
          %x = memref.load %input[%address] : memref<50331648xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<3072xf32>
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
        memref.store %sum, %output[%out_index] : memref<179126272xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @shift(%x: memref<179126272xf32>, %bias: memref<16xf32>, %shift_k: memref<4096xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %count = arith.constant 1 : index
    %group_stride = arith.constant 43732 : index
    %sample_offset = arith.constant 0 : index
    %gm = arith.constant 4 : index
    %gmul = arith.constant 4 : index
    %initial = arith.constant 0.0 : f32
    %size = arith.constant 1.0 : f32
    %hard_three = arith.constant 3.0 : f32
    %hard_six = arith.constant 6.0 : f32
    %hard_reciprocal = arith.constant 0x3E2AAAAB : f32
    scf.for %g = %zero to %groups step %one {
      %gstart = arith.muli %g, %group_stride : index
      %gbase = arith.addi %gstart, %sample_offset : index
      %gmod = arith.remui %g, %gm : index
      %bias_base = arith.muli %gmod, %gmul : index
      scf.for %slot = %zero to %one step %one {
        %sum = scf.for %t = %zero to %count step %one iter_args(%acc = %initial) -> (f32) {
          %index = arith.addi %gbase, %t : index
          %v = memref.load %x[%index] : memref<179126272xf32>
          %bias_index = arith.addi %bias_base, %t : index
          %b = memref.load %bias[%bias_index] : memref<16xf32>
          %z = arith.addf %v, %b : f32
          %hard_shifted = arith.addf %z, %hard_three : f32
          %hard_below = arith.cmpf ogt, %initial, %hard_shifted : f32
          %hard_low = arith.select %hard_below, %initial, %hard_shifted : f32
          %hard_above = arith.cmpf ogt, %hard_low, %hard_six : f32
          %hard_gate = arith.select %hard_above, %hard_six, %hard_low : f32
          %hard_product = arith.mulf %z, %hard_gate : f32
          %hard = arith.mulf %hard_product, %hard_reciprocal : f32
          %next = arith.addf %acc, %hard : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %mean = arith.divf %sum, %size : f32
        %out_index = arith.addi %g, %slot : index
        memref.store %mean, %shift_k[%out_index] : memref<4096xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @moments(%x: memref<179126272xf32>, %bias: memref<16xf32>, %shift_k: memref<4096xf32>, %s1: memref<6176768xf32>, %s2: memref<6176768xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %owners = arith.constant 1508 : index
    %count = arith.constant 29 : index
    %pitch = arith.constant 29 : index
    %group_stride = arith.constant 43732 : index
    %gm = arith.constant 4 : index
    %gmul = arith.constant 4 : index
    %oinner0 = arith.constant 377 : index
    %ostride0 = arith.constant 10933 : index
    %oinner1 = arith.constant 29 : index
    %ostride1 = arith.constant 841 : index
    %initial = arith.constant 0.0 : f32
    %hard_three = arith.constant 3.0 : f32
    %hard_six = arith.constant 6.0 : f32
    %hard_reciprocal = arith.constant 0x3E2AAAAB : f32
    scf.for %g = %zero to %groups step %one {
      %out_base = arith.muli %g, %owners : index
      %gbase = arith.muli %g, %group_stride : index
      %gmod = arith.remui %g, %gm : index
      %bias_base = arith.muli %gmod, %gmul : index
      scf.for %j = %zero to %owners step %one {
        %o0 = arith.divui %j, %oinner0 : index
        %orest0 = arith.remui %j, %oinner0 : index
        %o1 = arith.divui %orest0, %oinner1 : index
        %orest1 = arith.remui %orest0, %oinner1 : index
        %ooff0 = arith.muli %o0, %ostride0 : index
        %ooff1 = arith.muli %o1, %ostride1 : index
        %osum1 = arith.addi %ooff0, %ooff1 : index
        %osum2 = arith.addi %osum1, %orest1 : index
        %base = arith.addi %gbase, %osum2 : index
        %bias_index = arith.addi %bias_base, %o0 : index
        %b = memref.load %bias[%bias_index] : memref<16xf32>
        %shift = memref.load %shift_k[%g] : memref<4096xf32>
        %u1, %u2 = scf.for %k = %zero to %count step %one iter_args(%a = %initial, %bb = %initial) -> (f32, f32) {
          %offset = arith.muli %k, %pitch : index
          %index = arith.addi %base, %offset : index
          %v = memref.load %x[%index] : memref<179126272xf32>
          %z = arith.addf %v, %b : f32
          %hard_shifted = arith.addf %z, %hard_three : f32
          %hard_below = arith.cmpf ogt, %initial, %hard_shifted : f32
          %hard_low = arith.select %hard_below, %initial, %hard_shifted : f32
          %hard_above = arith.cmpf ogt, %hard_low, %hard_six : f32
          %hard_gate = arith.select %hard_above, %hard_six, %hard_low : f32
          %hard_product = arith.mulf %z, %hard_gate : f32
          %hard = arith.mulf %hard_product, %hard_reciprocal : f32
          %d = arith.subf %hard, %shift : f32
          %q = arith.mulf %d, %d : f32
          %a_next = arith.addf %a, %d : f32
          %b_next = arith.addf %bb, %q : f32
          scf.yield %a_next, %b_next : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %u1, %s1[%out_index] : memref<6176768xf32>
        memref.store %u2, %s2[%out_index] : memref<6176768xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @combine(%t1: memref<6176768xf32>, %t2: memref<6176768xf32>, %s1: memref<475136xf32>, %s2: memref<475136xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %owners = arith.constant 29 : index
    %count = arith.constant 13 : index
    %pitch = arith.constant 29 : index
    %group_stride = arith.constant 377 : index
    %initial = arith.constant 0.0 : f32
    scf.for %g = %zero to %groups step %one {
      %out_base = arith.muli %g, %owners : index
      %gbase = arith.muli %g, %group_stride : index
      scf.for %j = %zero to %owners step %one {
        %base = arith.addi %gbase, %j : index
        %u1, %u2 = scf.for %k = %zero to %count step %one iter_args(%a = %initial, %bb = %initial) -> (f32, f32) {
          %offset = arith.muli %k, %pitch : index
          %index = arith.addi %base, %offset : index
          %p1 = memref.load %t1[%index] : memref<6176768xf32>
          %a_next = arith.addf %a, %p1 : f32
          %p2 = memref.load %t2[%index] : memref<6176768xf32>
          %b_next = arith.addf %bb, %p2 : f32
          scf.yield %a_next, %b_next : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %u1, %s1[%out_index] : memref<475136xf32>
        memref.store %u2, %s2[%out_index] : memref<475136xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @stats(%shift_k: memref<4096xf32>, %t1: memref<475136xf32>, %t2: memref<475136xf32>, %mean: memref<4096xf32>, %denom: memref<4096xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 116 : index
    %initial = arith.constant 0.0 : f32
    %count_f = arith.constant 43732.0 : f32
    %epsilon = arith.constant 0x3727C5AC : f32
    scf.for %g = %zero to %groups step %one {
      %base = arith.muli %g, %columns : index
      scf.for %slot = %zero to %one step %one {
        %shift = memref.load %shift_k[%g] : memref<4096xf32>
        %u1, %u2 = scf.for %column = %zero to %columns step %one iter_args(%a = %initial, %b = %initial) -> (f32, f32) {
          %row_index = arith.addi %base, %column : index
          %index = arith.addi %row_index, %slot : index
          %p1 = memref.load %t1[%index] : memref<475136xf32>
          %a_next = arith.addf %a, %p1 : f32
          %p2 = memref.load %t2[%index] : memref<475136xf32>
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

  func.func @channel_mean(%input: memref<475136xf32>, %gamma: memref<16xf32>, %beta: memref<16xf32>, %shift: memref<4096xf32>, %mean: memref<4096xf32>, %denom: memref<4096xf32>, %output: memref<16384xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 1 : index
    %count = arith.constant 29 : index
    %pitch = arith.constant 1 : index
    %row_stride = arith.constant 29 : index
    %channels = arith.constant 16 : index
    %slice_div = arith.constant 4 : index
    %initial = arith.constant 0.0 : f32
    %divisor = arith.constant 10933.0 : f32
    scf.for %r = %zero to %rows step %one {
      %base = arith.muli %r, %row_stride : index
      %out_base = arith.muli %r, %columns : index
      %channel = arith.remui %r, %channels : index
      %slice = arith.divui %r, %slice_div : index
      scf.for %column = %zero to %columns step %one {
        %gamma_value = memref.load %gamma[%channel] : memref<16xf32>
        %beta_value = memref.load %beta[%channel] : memref<16xf32>
        %shift_value = memref.load %shift[%slice] : memref<4096xf32>
        %mean_value = memref.load %mean[%slice] : memref<4096xf32>
        %denom_value = memref.load %denom[%slice] : memref<4096xf32>
        %folded = scf.for %k = %zero to %count step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %k, %pitch : index
          %row_index = arith.addi %base, %offset : index
          %index = arith.addi %row_index, %column : index
          %x = memref.load %input[%index] : memref<475136xf32>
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
        memref.store %post4, %output[%out_index] : memref<16384xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
