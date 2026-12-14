module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<6291456xf32>, %w: memref<1296xf32>, %conv_bias: memref<16xf32>, %multiplier: memref<16xf32>, %out: memref<1612800xf32>, %rows: index, %groups: index, %orows: index) {
    %y = memref.alloc() : memref<25804800xf32>
    %k = memref.alloc() : memref<2048xf32>
    %s1 = memref.alloc() : memref<1843200xf32>
    %s2 = memref.alloc() : memref<1843200xf32>
    %c1 = memref.alloc() : memref<61440xf32>
    %c2 = memref.alloc() : memref<61440xf32>
    %mean = memref.alloc() : memref<2048xf32>
    %denom = memref.alloc() : memref<2048xf32>
    func.call @conv3d(%x, %w, %y, %rows) {kcert.stage = "conv"} : (memref<6291456xf32>, memref<1296xf32>, memref<25804800xf32>, index) -> ()
    func.call @in_shift(%y, %conv_bias, %multiplier, %k, %groups) {kcert.stage = "shift"} : (memref<25804800xf32>, memref<16xf32>, memref<16xf32>, memref<2048xf32>, index) -> ()
    func.call @in_moments(%y, %conv_bias, %multiplier, %k, %s1, %s2, %groups) {kcert.stage = "moments"} : (memref<25804800xf32>, memref<16xf32>, memref<16xf32>, memref<2048xf32>, memref<1843200xf32>, memref<1843200xf32>, index) -> ()
    func.call @in_combine(%s1, %s2, %c1, %c2, %groups) {kcert.stage = "combine"} : (memref<1843200xf32>, memref<1843200xf32>, memref<61440xf32>, memref<61440xf32>, index) -> ()
    func.call @in_stats(%k, %c1, %c2, %mean, %denom, %groups) {kcert.stage = "stats"} : (memref<2048xf32>, memref<61440xf32>, memref<61440xf32>, memref<2048xf32>, memref<2048xf32>, index) -> ()
    func.call @in_clamp_max(%y, %conv_bias, %multiplier, %mean, %denom, %out, %orows) {kcert.stage = "out"} : (memref<25804800xf32>, memref<16xf32>, memref<16xf32>, memref<2048xf32>, memref<2048xf32>, memref<1612800xf32>, index) -> ()
    return
  }

  func.func @conv3d(%input: memref<6291456xf32>, %weight: memref<1296xf32>, %output: memref<25804800xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 16 : index
    %plane = arith.constant 16384 : index
    %batch_stride = arith.constant 49152 : index
    %out_length = arith.constant 12600 : index
    %terms = arith.constant 81 : index
    %taps = arith.constant 27 : index
    %kernel_h = arith.constant 3 : index
    %kernel_w = arith.constant 3 : index
    %out_h = arith.constant 30 : index
    %out_w = arith.constant 30 : index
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
          %x = memref.load %input[%address] : memref<6291456xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<1296xf32>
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
        memref.store %sum, %output[%out_index] : memref<25804800xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @in_shift(%x: memref<25804800xf32>, %conv_bias: memref<16xf32>, %multiplier: memref<16xf32>, %shift_k: memref<2048xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %group_stride = arith.constant 12600 : index
    %channels = arith.constant 16 : index
    %initial = arith.constant 0.0 : f32
    scf.for %g = %zero to %groups step %one {
      %base = arith.muli %g, %group_stride : index
      %channel = arith.remui %g, %channels : index
      scf.for %slot = %zero to %one step %one {
        %first = scf.for %t = %zero to %one step %one iter_args(%acc = %initial) -> (f32) {
          %conv_bias_value = memref.load %conv_bias[%channel] : memref<16xf32>
          %multiplier_value = memref.load %multiplier[%channel] : memref<16xf32>
          %index = arith.addi %base, %t : index
          %v = memref.load %x[%index] : memref<25804800xf32>
          %pro0 = arith.addf %v, %conv_bias_value : f32
          %pro1 = arith.mulf %pro0, %multiplier_value : f32
          %next = arith.addf %acc, %pro1 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %g, %slot : index
        memref.store %first, %shift_k[%out_index] : memref<2048xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @in_moments(%x: memref<25804800xf32>, %conv_bias: memref<16xf32>, %multiplier: memref<16xf32>, %shift_k: memref<2048xf32>, %s1: memref<1843200xf32>, %s2: memref<1843200xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %owners = arith.constant 900 : index
    %count = arith.constant 14 : index
    %pitch = arith.constant 900 : index
    %group_stride = arith.constant 12600 : index
    %channels = arith.constant 16 : index
    %initial = arith.constant 0.0 : f32
    scf.for %g = %zero to %groups step %one {
      %out_base = arith.muli %g, %owners : index
      %gbase = arith.muli %g, %group_stride : index
      %channel = arith.remui %g, %channels : index
      scf.for %j = %zero to %owners step %one {
        %base = arith.addi %gbase, %j : index
        %conv_bias_value = memref.load %conv_bias[%channel] : memref<16xf32>
        %multiplier_value = memref.load %multiplier[%channel] : memref<16xf32>
        %shift = memref.load %shift_k[%g] : memref<2048xf32>
        %u1, %u2 = scf.for %k = %zero to %count step %one iter_args(%a = %initial, %bb = %initial) -> (f32, f32) {
          %offset = arith.muli %k, %pitch : index
          %index = arith.addi %base, %offset : index
          %v = memref.load %x[%index] : memref<25804800xf32>
          %pro0 = arith.addf %v, %conv_bias_value : f32
          %pro1 = arith.mulf %pro0, %multiplier_value : f32
          %d = arith.subf %pro1, %shift : f32
          %q = arith.mulf %d, %d : f32
          %a_next = arith.addf %a, %d : f32
          %b_next = arith.addf %bb, %q : f32
          scf.yield %a_next, %b_next : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %u1, %s1[%out_index] : memref<1843200xf32>
        memref.store %u2, %s2[%out_index] : memref<1843200xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @in_combine(%t1: memref<1843200xf32>, %t2: memref<1843200xf32>, %s1: memref<61440xf32>, %s2: memref<61440xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %owners = arith.constant 30 : index
    %count = arith.constant 30 : index
    %pitch = arith.constant 30 : index
    %group_stride = arith.constant 900 : index
    %initial = arith.constant 0.0 : f32
    scf.for %g = %zero to %groups step %one {
      %out_base = arith.muli %g, %owners : index
      %gbase = arith.muli %g, %group_stride : index
      scf.for %j = %zero to %owners step %one {
        %base = arith.addi %gbase, %j : index
        %u1, %u2 = scf.for %k = %zero to %count step %one iter_args(%a = %initial, %bb = %initial) -> (f32, f32) {
          %offset = arith.muli %k, %pitch : index
          %index = arith.addi %base, %offset : index
          %p1 = memref.load %t1[%index] : memref<1843200xf32>
          %a_next = arith.addf %a, %p1 : f32
          %p2 = memref.load %t2[%index] : memref<1843200xf32>
          %b_next = arith.addf %bb, %p2 : f32
          scf.yield %a_next, %b_next : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %u1, %s1[%out_index] : memref<61440xf32>
        memref.store %u2, %s2[%out_index] : memref<61440xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @in_stats(%shift_k: memref<2048xf32>, %t1: memref<61440xf32>, %t2: memref<61440xf32>, %mean: memref<2048xf32>, %denom: memref<2048xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 30 : index
    %initial = arith.constant 0.0 : f32
    %count_f = arith.constant 12600.0 : f32
    %epsilon = arith.constant 0x3727C5AC : f32
    scf.for %g = %zero to %groups step %one {
      %base = arith.muli %g, %columns : index
      scf.for %slot = %zero to %one step %one {
        %shift = memref.load %shift_k[%g] : memref<2048xf32>
        %u1, %u2 = scf.for %column = %zero to %columns step %one iter_args(%a = %initial, %b = %initial) -> (f32, f32) {
          %row_index = arith.addi %base, %column : index
          %index = arith.addi %row_index, %slot : index
          %p1 = memref.load %t1[%index] : memref<61440xf32>
          %a_next = arith.addf %a, %p1 : f32
          %p2 = memref.load %t2[%index] : memref<61440xf32>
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
        memref.store %average, %mean[%out_index] : memref<2048xf32>
        memref.store %root, %denom[%out_index] : memref<2048xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @in_clamp_max(%input: memref<25804800xf32>, %conv_bias: memref<16xf32>, %multiplier: memref<16xf32>, %mean: memref<2048xf32>, %denom: memref<2048xf32>, %output: memref<1612800xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %channels = arith.constant 16 : index
    %plane = arith.constant 12600 : index
    %row_stride = arith.constant 201600 : index
    %c_low = arith.constant -1.0 : f32
    %c_high = arith.constant 1.0 : f32
    %initial = arith.constant 0xFF800000 : f32
    scf.for %r = %zero to %rows step %one {
      %base = arith.muli %r, %row_stride : index
      %out_base = arith.muli %r, %plane : index
      %group_base = arith.muli %r, %channels : index
      scf.for %s = %zero to %plane step %one {
        %folded = scf.for %c = %zero to %channels step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %c, %plane : index
          %row_index = arith.addi %base, %offset : index
          %index = arith.addi %row_index, %s : index
          %group = arith.addi %group_base, %c : index
          %conv_bias_value = memref.load %conv_bias[%c] : memref<16xf32>
          %multiplier_value = memref.load %multiplier[%c] : memref<16xf32>
          %mean_value = memref.load %mean[%group] : memref<2048xf32>
          %denom_value = memref.load %denom[%group] : memref<2048xf32>
          %x = memref.load %input[%index] : memref<25804800xf32>
          %pre0 = arith.addf %x, %conv_bias_value : f32
          %pre1 = arith.mulf %pre0, %multiplier_value : f32
          %pre2 = arith.subf %pre1, %mean_value : f32
          %pre3 = arith.divf %pre2, %denom_value : f32
          %pre4_below = arith.cmpf ogt, %c_low, %pre3 : f32
          %pre4_raised = arith.select %pre4_below, %c_low, %pre3 : f32
          %pre4_above = arith.cmpf ogt, %pre4_raised, %c_high : f32
          %pre4 = arith.select %pre4_above, %c_high, %pre4_raised : f32
          %pre5 = arith.mulf %pre4, %multiplier_value : f32
          %acc_ordered = arith.cmpf ole, %acc, %acc : f32
          %keep_acc = arith.cmpf ole, %pre5, %acc : f32
          %picked = arith.select %keep_acc, %acc, %pre5 : f32
          %retain_nan = arith.select %acc_ordered, %picked, %acc : f32
          %x_ordered = arith.cmpf ole, %pre5, %pre5 : f32
          %next = arith.select %x_ordered, %retain_nan, %pre5 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %folded, %output[%out_index] : memref<1612800xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
