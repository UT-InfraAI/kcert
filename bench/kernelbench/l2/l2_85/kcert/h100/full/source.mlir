module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<16777216xf32>, %w: memref<4608xf32>, %conv_bias: memref<64xf32>, %weight: memref<64xf32>, %bias: memref<64xf32>, %scale: memref<64xf32>, %out: memref<7872512xf32>, %rows: index, %slices: index, %prows: index) {
    %y = memref.alloc() : memref<130056192xf32>
    %k = memref.alloc() : memref<2048xf32>
    %s1 = memref.alloc() : memref<1032192xf32>
    %s2 = memref.alloc() : memref<1032192xf32>
    %c1 = memref.alloc() : memref<258048xf32>
    %c2 = memref.alloc() : memref<258048xf32>
    %mean = memref.alloc() : memref<2048xf32>
    %denom = memref.alloc() : memref<2048xf32>
    func.call @conv2d(%x, %w, %y, %rows) {kcert.stage = "conv"} : (memref<16777216xf32>, memref<4608xf32>, memref<130056192xf32>, index) -> ()
    func.call @gn_shift(%y, %conv_bias, %k, %slices) {kcert.stage = "shift"} : (memref<130056192xf32>, memref<64xf32>, memref<2048xf32>, index) -> ()
    func.call @gn_moments(%y, %conv_bias, %k, %s1, %s2, %slices) {kcert.stage = "moments"} : (memref<130056192xf32>, memref<64xf32>, memref<2048xf32>, memref<1032192xf32>, memref<1032192xf32>, index) -> ()
    func.call @gn_combine(%s1, %s2, %c1, %c2, %slices) {kcert.stage = "combine"} : (memref<1032192xf32>, memref<1032192xf32>, memref<258048xf32>, memref<258048xf32>, index) -> ()
    func.call @gn_stats(%k, %c1, %c2, %mean, %denom, %slices) {kcert.stage = "stats"} : (memref<2048xf32>, memref<258048xf32>, memref<258048xf32>, memref<2048xf32>, memref<2048xf32>, index) -> ()
    func.call @gn_scale_max_pool(%y, %conv_bias, %weight, %bias, %scale, %mean, %denom, %out, %prows) {kcert.stage = "pool"} : (memref<130056192xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<2048xf32>, memref<2048xf32>, memref<7872512xf32>, index) -> ()
    return
  }

  func.func @conv2d(%input: memref<16777216xf32>, %weight: memref<4608xf32>, %output: memref<130056192xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 16384 : index
    %batch_stride = arith.constant 131072 : index
    %out_length = arith.constant 15876 : index
    %terms = arith.constant 72 : index
    %taps = arith.constant 9 : index
    %kernel_w = arith.constant 3 : index
    %out_w = arith.constant 126 : index
    %stride_h = arith.constant 128 : index
    %zero_float = arith.constant 0.0 : f32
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
          %cw = arith.addi %ow, %kw : index
          %offset_h = arith.muli %ch, %stride_h : index
          %column = arith.addi %offset_h, %cw : index
          %local = arith.addi %row, %column : index
          %address = arith.addi %base, %local : index
          %x = memref.load %input[%address] : memref<16777216xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<4608xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<130056192xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @gn_shift(%x: memref<130056192xf32>, %bias: memref<64xf32>, %shift_k: memref<2048xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %count = arith.constant 504 : index
    %group_stride = arith.constant 63504 : index
    %sample_offset = arith.constant 7938 : index
    %gm = arith.constant 16 : index
    %gmul = arith.constant 4 : index
    %sinner0 = arith.constant 126 : index
    %sstride0 = arith.constant 15876 : index
    %initial = arith.constant 0.0 : f32
    %size = arith.constant 504.0 : f32
    scf.for %g = %zero to %groups step %one {
      %gstart = arith.muli %g, %group_stride : index
      %gbase = arith.addi %gstart, %sample_offset : index
      %gmod = arith.remui %g, %gm : index
      %bias_base = arith.muli %gmod, %gmul : index
      scf.for %slot = %zero to %one step %one {
        %sum = scf.for %t = %zero to %count step %one iter_args(%acc = %initial) -> (f32) {
          %s0 = arith.divui %t, %sinner0 : index
          %srest0 = arith.remui %t, %sinner0 : index
          %soff0 = arith.muli %s0, %sstride0 : index
          %ssum1 = arith.addi %soff0, %srest0 : index
          %index = arith.addi %gbase, %ssum1 : index
          %v = memref.load %x[%index] : memref<130056192xf32>
          %bias_index = arith.addi %bias_base, %s0 : index
          %b = memref.load %bias[%bias_index] : memref<64xf32>
          %z = arith.addf %v, %b : f32
          %next = arith.addf %acc, %z : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %mean = arith.divf %sum, %size : f32
        %out_index = arith.addi %g, %slot : index
        memref.store %mean, %shift_k[%out_index] : memref<2048xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @gn_moments(%x: memref<130056192xf32>, %bias: memref<64xf32>, %shift_k: memref<2048xf32>, %s1: memref<1032192xf32>, %s2: memref<1032192xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %owners = arith.constant 504 : index
    %count = arith.constant 126 : index
    %pitch = arith.constant 126 : index
    %group_stride = arith.constant 63504 : index
    %gm = arith.constant 16 : index
    %gmul = arith.constant 4 : index
    %oinner0 = arith.constant 126 : index
    %ostride0 = arith.constant 15876 : index
    %initial = arith.constant 0.0 : f32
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
        %shift = memref.load %shift_k[%g] : memref<2048xf32>
        %u1, %u2 = scf.for %k = %zero to %count step %one iter_args(%a = %initial, %bb = %initial) -> (f32, f32) {
          %offset = arith.muli %k, %pitch : index
          %index = arith.addi %base, %offset : index
          %v = memref.load %x[%index] : memref<130056192xf32>
          %z = arith.addf %v, %b : f32
          %d = arith.subf %z, %shift : f32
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

  func.func @gn_combine(%t1: memref<1032192xf32>, %t2: memref<1032192xf32>, %s1: memref<258048xf32>, %s2: memref<258048xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %owners = arith.constant 126 : index
    %count = arith.constant 4 : index
    %pitch = arith.constant 126 : index
    %group_stride = arith.constant 504 : index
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
        memref.store %u1, %s1[%out_index] : memref<258048xf32>
        memref.store %u2, %s2[%out_index] : memref<258048xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @gn_stats(%shift_k: memref<2048xf32>, %t1: memref<258048xf32>, %t2: memref<258048xf32>, %mean: memref<2048xf32>, %denom: memref<2048xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 126 : index
    %initial = arith.constant 0.0 : f32
    %count_f = arith.constant 63504.0 : f32
    %epsilon = arith.constant 0x3727C5AC : f32
    scf.for %g = %zero to %groups step %one {
      %base = arith.muli %g, %columns : index
      scf.for %slot = %zero to %one step %one {
        %shift = memref.load %shift_k[%g] : memref<2048xf32>
        %u1, %u2 = scf.for %column = %zero to %columns step %one iter_args(%a = %initial, %b = %initial) -> (f32, f32) {
          %row_index = arith.addi %base, %column : index
          %index = arith.addi %row_index, %slot : index
          %p1 = memref.load %t1[%index] : memref<258048xf32>
          %a_next = arith.addf %a, %p1 : f32
          %p2 = memref.load %t2[%index] : memref<258048xf32>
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

  func.func @gn_scale_max_pool(%input: memref<130056192xf32>, %conv_bias: memref<64xf32>, %weight: memref<64xf32>, %bias: memref<64xf32>, %scale: memref<64xf32>, %mean: memref<2048xf32>, %denom: memref<2048xf32>, %output: memref<7872512xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %channels = arith.constant 64 : index
    %plane = arith.constant 15876 : index
    %positions = arith.constant 961 : index
    %lanes = arith.constant 16 : index
    %slice_rows = arith.constant 4 : index
    %pooled_w = arith.constant 31 : index
    %window_w = arith.constant 4 : index
    %pitch_w = arith.constant 126 : index
    %step_h = arith.constant 4 : index
    %step_w = arith.constant 4 : index
    %c_low = arith.constant 0.0 : f32
    %c_high = arith.constant 1.0 : f32
    %initial = arith.constant 0xFF800000 : f32
    scf.for %r = %zero to %rows step %one {
      %channel = arith.remui %r, %channels : index
      %base = arith.muli %r, %plane : index
      %out_base = arith.muli %r, %positions : index
      %slice = arith.divui %r, %slice_rows : index
      scf.for %position = %zero to %positions step %one {
        %conv_bias_value = memref.load %conv_bias[%channel] : memref<64xf32>
        %weight_value = memref.load %weight[%channel] : memref<64xf32>
        %bias_value = memref.load %bias[%channel] : memref<64xf32>
        %scale_value = memref.load %scale[%channel] : memref<64xf32>
        %mean_value = memref.load %mean[%slice] : memref<2048xf32>
        %denom_value = memref.load %denom[%slice] : memref<2048xf32>
        %folded = scf.for %lane = %zero to %lanes step %one iter_args(%acc = %initial) -> (f32) {
          %out_h = arith.divui %position, %pooled_w : index
          %out_rest_h = arith.remui %position, %pooled_w : index
          %lane_h = arith.divui %lane, %window_w : index
          %lane_rest_h = arith.remui %lane, %window_w : index
          %start_h = arith.muli %out_h, %step_h : index
          %in_h = arith.addi %start_h, %lane_h : index
          %start_w = arith.muli %out_rest_h, %step_w : index
          %in_w = arith.addi %start_w, %lane_rest_h : index
          %off_h = arith.muli %in_h, %pitch_w : index
          %sum_w = arith.addi %off_h, %in_w : index
          %address = arith.addi %base, %sum_w : index
          %loaded = memref.load %input[%address] : memref<130056192xf32>
          %pre0 = arith.addf %loaded, %conv_bias_value : f32
          %pre1 = arith.subf %pre0, %mean_value : f32
          %pre2 = arith.divf %pre1, %denom_value : f32
          %pre3 = arith.mulf %pre2, %weight_value : f32
          %pre4 = arith.addf %pre3, %bias_value : f32
          %pre5 = arith.mulf %pre4, %scale_value : f32
          %acc_ordered = arith.cmpf ole, %acc, %acc : f32
          %keep_acc = arith.cmpf ole, %pre5, %acc : f32
          %picked = arith.select %keep_acc, %acc, %pre5 : f32
          %retain_nan = arith.select %acc_ordered, %picked, %acc : f32
          %x_ordered = arith.cmpf ole, %pre5, %pre5 : f32
          %next = arith.select %x_ordered, %retain_nan, %pre5 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %post0_below = arith.cmpf ogt, %c_low, %folded : f32
        %post0_raised = arith.select %post0_below, %c_low, %folded : f32
        %post0_above = arith.cmpf ogt, %post0_raised, %c_high : f32
        %post0 = arith.select %post0_above, %c_high, %post0_raised : f32
        %out_index = arith.addi %out_base, %position : index
        memref.store %post0, %output[%out_index] : memref<7872512xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
