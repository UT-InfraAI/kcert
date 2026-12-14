module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<6291456xf32>, %w: memref<1296xf32>, %conv_bias: memref<16xf32>, %weight: memref<16xf32>, %bias: memref<16xf32>, %running_mean: memref<16xf32>, %running_var: memref<16xf32>, %new_running_mean: memref<16xf32>, %new_running_var: memref<16xf32>, %out: memref<3456000xf32>, %rows: index, %channels: index, %prows: index) {
    %y = memref.alloc() : memref<256048128xf32>
    %s1 = memref.alloc() : memref<4064256xf32>
    %s2 = memref.alloc() : memref<4064256xf32>
    %c1a = memref.alloc() : memref<64512xf32>
    %c1b = memref.alloc() : memref<64512xf32>
    %c2a = memref.alloc() : memref<1008xf32>
    %c2b = memref.alloc() : memref<1008xf32>
    %mean = memref.alloc() : memref<16xf32>
    %denom = memref.alloc() : memref<16xf32>
    %p1 = memref.alloc() : memref<30505984xf32>
    func.call @conv_transpose3d(%x, %w, %y, %rows) {kcert.stage = "conv"} : (memref<6291456xf32>, memref<1296xf32>, memref<256048128xf32>, index) -> ()
    func.call @bn_moments(%y, %conv_bias, %s1, %s2, %channels) {kcert.stage = "moments"} : (memref<256048128xf32>, memref<16xf32>, memref<4064256xf32>, memref<4064256xf32>, index) -> ()
    func.call @bn_combine1(%s1, %s2, %c1a, %c1b, %channels) {kcert.stage = "combine1"} : (memref<4064256xf32>, memref<4064256xf32>, memref<64512xf32>, memref<64512xf32>, index) -> ()
    func.call @bn_combine2(%c1a, %c1b, %c2a, %c2b, %channels) {kcert.stage = "combine2"} : (memref<64512xf32>, memref<64512xf32>, memref<1008xf32>, memref<1008xf32>, index) -> ()
    func.call @bn_stats(%y, %conv_bias, %c2a, %c2b, %running_mean, %running_var, %mean, %denom, %new_running_mean, %new_running_var, %channels) {kcert.stage = "stats"} : (memref<256048128xf32>, memref<16xf32>, memref<1008xf32>, memref<1008xf32>, memref<16xf32>, memref<16xf32>, memref<16xf32>, memref<16xf32>, memref<16xf32>, memref<16xf32>, index) -> ()
    func.call @bn_pool1(%y, %conv_bias, %mean, %denom, %weight, %bias, %p1, %prows) {kcert.stage = "pool1"} : (memref<256048128xf32>, memref<16xf32>, memref<16xf32>, memref<16xf32>, memref<16xf32>, memref<16xf32>, memref<30505984xf32>, index) -> ()
    func.call @bn_pool2(%p1, %out, %prows) {kcert.stage = "pool2"} : (memref<30505984xf32>, memref<3456000xf32>, index) -> ()
    return
  }

  func.func @conv_transpose3d(%input: memref<6291456xf32>, %weight: memref<1296xf32>, %output: memref<256048128xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 16 : index
    %plane = arith.constant 32768 : index
    %batch_stride = arith.constant 98304 : index
    %out_length = arith.constant 250047 : index
    %terms = arith.constant 81 : index
    %taps = arith.constant 27 : index
    %kernel_h = arith.constant 3 : index
    %kernel_w = arith.constant 3 : index
    %out_h = arith.constant 63 : index
    %out_w = arith.constant 63 : index
    %stride_d = arith.constant 1024 : index
    %stride_h = arith.constant 32 : index
    %pad_d = arith.constant 1 : index
    %limit_d = arith.constant 63 : index
    %extent_d = arith.constant 64 : index
    %shift_d = arith.constant 63 : index
    %step_d = arith.constant 2 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 63 : index
    %extent_h = arith.constant 64 : index
    %shift_h = arith.constant 63 : index
    %step_h = arith.constant 2 : index
    %pad_w = arith.constant 1 : index
    %limit_w = arith.constant 63 : index
    %extent_w = arith.constant 64 : index
    %shift_w = arith.constant 63 : index
    %step_w = arith.constant 2 : index
    %last_tap = arith.constant 26 : index
    %weight_stride = arith.constant 432 : index
    %group_channels = arith.constant 16 : index
    %group_stride = arith.constant 98304 : index
    %group_weights = arith.constant 1296 : index
    %zero_float = arith.constant 0.0 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %out_channels : index
      %channel = arith.remui %r, %out_channels : index
      %group = arith.divui %channel, %group_channels : index
      %group_local = arith.remui %channel, %group_channels : index
      %batch_base = arith.muli %batch, %batch_stride : index
      %group_base = arith.muli %group, %group_stride : index
      %base = arith.addi %batch_base, %group_base : index
      %group_weight = arith.muli %group, %group_weights : index
      %local_weight = arith.muli %group_local, %taps : index
      %weight_base = arith.addi %group_weight, %local_weight : index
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
          %dilated_d = arith.remui %shifted_d, %extent_d : index
          %phase_d = arith.remui %dilated_d, %step_d : index
          %aligned_d = arith.cmpi eq, %phase_d, %zero : index
          %cd = arith.divui %dilated_d, %step_d : index
          %padded_h = arith.addi %oh, %kh : index
          %low_h = arith.cmpi uge, %padded_h, %pad_h : index
          %high_h = arith.cmpi ule, %padded_h, %limit_h : index
          %inside_h = arith.andi %low_h, %high_h : i1
          %shifted_h = arith.addi %padded_h, %shift_h : index
          %dilated_h = arith.remui %shifted_h, %extent_h : index
          %phase_h = arith.remui %dilated_h, %step_h : index
          %aligned_h = arith.cmpi eq, %phase_h, %zero : index
          %ch = arith.divui %dilated_h, %step_h : index
          %padded_w = arith.addi %ow, %kw : index
          %low_w = arith.cmpi uge, %padded_w, %pad_w : index
          %high_w = arith.cmpi ule, %padded_w, %limit_w : index
          %inside_w = arith.andi %low_w, %high_w : i1
          %shifted_w = arith.addi %padded_w, %shift_w : index
          %dilated_w = arith.remui %shifted_w, %extent_w : index
          %phase_w = arith.remui %dilated_w, %step_w : index
          %aligned_w = arith.cmpi eq, %phase_w, %zero : index
          %cw = arith.divui %dilated_w, %step_w : index
          %inside_6 = arith.andi %inside_d, %aligned_d : i1
          %inside_5 = arith.andi %inside_6, %inside_h : i1
          %inside_4 = arith.andi %inside_5, %aligned_h : i1
          %inside_3 = arith.andi %inside_4, %inside_w : i1
          %inside = arith.andi %inside_3, %aligned_w : i1
          %offset_d = arith.muli %cd, %stride_d : index
          %offset_h = arith.muli %ch, %stride_h : index
          %partial_0 = arith.addi %offset_d, %offset_h : index
          %column = arith.addi %partial_0, %cw : index
          %local = arith.addi %row, %column : index
          %address = arith.addi %base, %local : index
          %x = memref.load %input[%address] : memref<6291456xf32>
          %weight_row = arith.muli %ic, %weight_stride : index
          %tap_next = arith.addi %tap, %one : index
          %flip_product = arith.muli %tap_next, %last_tap : index
          %flipped = arith.remui %flip_product, %taps : index
          %weight_local = arith.addi %weight_row, %flipped : index
          %weight_index = arith.addi %weight_base, %weight_local : index
          %w = memref.load %weight[%weight_index] : memref<1296xf32>
          %product = math.fma %w, %x, %acc : f32
          %next = arith.select %inside, %product, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<256048128xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_moments(%x: memref<256048128xf32>, %bias: memref<16xf32>, %s1: memref<4064256xf32>, %s2: memref<4064256xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %owners = arith.constant 254016 : index
    %count = arith.constant 63 : index
    %pitch = arith.constant 63 : index
    %group_stride = arith.constant 250047 : index
    %shift_stride = arith.constant 250047 : index
    %gm = arith.constant 16 : index
    %gmul = arith.constant 1 : index
    %oinner0 = arith.constant 3969 : index
    %ostride0 = arith.constant 4000752 : index
    %oinner1 = arith.constant 63 : index
    %ostride1 = arith.constant 3969 : index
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
        %o1 = arith.divui %orest0, %oinner1 : index
        %orest1 = arith.remui %orest0, %oinner1 : index
        %ooff0 = arith.muli %o0, %ostride0 : index
        %ooff1 = arith.muli %o1, %ostride1 : index
        %osum1 = arith.addi %ooff0, %ooff1 : index
        %osum2 = arith.addi %osum1, %orest1 : index
        %base = arith.addi %gbase, %osum2 : index
        %b = memref.load %bias[%bias_base] : memref<16xf32>
        %s0 = memref.load %x[%shift_index] : memref<256048128xf32>
        %sb = memref.load %bias[%bias_base] : memref<16xf32>
        %shift = arith.addf %s0, %sb : f32
        %u1, %u2 = scf.for %k = %zero to %count step %one iter_args(%a = %initial, %bb = %initial) -> (f32, f32) {
          %offset = arith.muli %k, %pitch : index
          %index = arith.addi %base, %offset : index
          %v = memref.load %x[%index] : memref<256048128xf32>
          %z = arith.addf %v, %b : f32
          %d = arith.subf %z, %shift : f32
          %q = arith.mulf %d, %d : f32
          %a_next = arith.addf %a, %d : f32
          %b_next = arith.addf %bb, %q : f32
          scf.yield %a_next, %b_next : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %u1, %s1[%out_index] : memref<4064256xf32>
        memref.store %u2, %s2[%out_index] : memref<4064256xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_combine1(%t1: memref<4064256xf32>, %t2: memref<4064256xf32>, %s1: memref<64512xf32>, %s2: memref<64512xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %owners = arith.constant 4032 : index
    %count = arith.constant 63 : index
    %pitch = arith.constant 63 : index
    %group_stride = arith.constant 254016 : index
    %oinner0 = arith.constant 63 : index
    %ostride0 = arith.constant 3969 : index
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
        %u1, %u2 = scf.for %k = %zero to %count step %one iter_args(%a = %initial, %bb = %initial) -> (f32, f32) {
          %offset = arith.muli %k, %pitch : index
          %index = arith.addi %base, %offset : index
          %p1 = memref.load %t1[%index] : memref<4064256xf32>
          %a_next = arith.addf %a, %p1 : f32
          %p2 = memref.load %t2[%index] : memref<4064256xf32>
          %b_next = arith.addf %bb, %p2 : f32
          scf.yield %a_next, %b_next : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %u1, %s1[%out_index] : memref<64512xf32>
        memref.store %u2, %s2[%out_index] : memref<64512xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_combine2(%t1: memref<64512xf32>, %t2: memref<64512xf32>, %s1: memref<1008xf32>, %s2: memref<1008xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %owners = arith.constant 63 : index
    %count = arith.constant 64 : index
    %pitch = arith.constant 63 : index
    %group_stride = arith.constant 4032 : index
    %initial = arith.constant 0.0 : f32
    scf.for %g = %zero to %groups step %one {
      %out_base = arith.muli %g, %owners : index
      %gbase = arith.muli %g, %group_stride : index
      scf.for %j = %zero to %owners step %one {
        %base = arith.addi %gbase, %j : index
        %u1, %u2 = scf.for %k = %zero to %count step %one iter_args(%a = %initial, %bb = %initial) -> (f32, f32) {
          %offset = arith.muli %k, %pitch : index
          %index = arith.addi %base, %offset : index
          %p1 = memref.load %t1[%index] : memref<64512xf32>
          %a_next = arith.addf %a, %p1 : f32
          %p2 = memref.load %t2[%index] : memref<64512xf32>
          %b_next = arith.addf %bb, %p2 : f32
          scf.yield %a_next, %b_next : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %u1, %s1[%out_index] : memref<1008xf32>
        memref.store %u2, %s2[%out_index] : memref<1008xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_stats(%x: memref<256048128xf32>, %bias: memref<16xf32>, %t1: memref<1008xf32>, %t2: memref<1008xf32>, %rm: memref<16xf32>, %rv: memref<16xf32>, %mean: memref<16xf32>, %denom: memref<16xf32>, %new_rm: memref<16xf32>, %new_rv: memref<16xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 63 : index
    %shift_stride = arith.constant 250047 : index
    %gm = arith.constant 16 : index
    %gmul = arith.constant 1 : index
    %initial = arith.constant 0.0 : f32
    %count_f = arith.constant 16003008.0 : f32
    %epsilon = arith.constant 0x3727C5AC : f32
    %degrees = arith.constant 16003007.0 : f32
    %momentum = arith.constant 0x3DCCCCCD : f32
    %keep = arith.constant 0x3F666666 : f32
    scf.for %g = %zero to %groups step %one {
      %base = arith.muli %g, %columns : index
      scf.for %slot = %zero to %one step %one {
        %shift_index = arith.muli %g, %shift_stride : index
        %s0 = memref.load %x[%shift_index] : memref<256048128xf32>
        %gmod = arith.remui %g, %gm : index
        %bias_base = arith.muli %gmod, %gmul : index
        %sb = memref.load %bias[%bias_base] : memref<16xf32>
        %shift = arith.addf %s0, %sb : f32
        %u1, %u2 = scf.for %column = %zero to %columns step %one iter_args(%a = %initial, %b = %initial) -> (f32, f32) {
          %row_index = arith.addi %base, %column : index
          %index = arith.addi %row_index, %slot : index
          %p1 = memref.load %t1[%index] : memref<1008xf32>
          %a_next = arith.addf %a, %p1 : f32
          %p2 = memref.load %t2[%index] : memref<1008xf32>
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
        %old_mean = memref.load %rm[%out_index] : memref<16xf32>
        %old_var = memref.load %rv[%out_index] : memref<16xf32>
        %kept_mean = arith.mulf %old_mean, %keep : f32
        %moved_mean = arith.mulf %average, %momentum : f32
        %updated_mean = arith.addf %kept_mean, %moved_mean : f32
        %total = arith.mulf %variance, %count_f : f32
        %unbiased = arith.divf %total, %degrees : f32
        %kept_var = arith.mulf %old_var, %keep : f32
        %moved_var = arith.mulf %unbiased, %momentum : f32
        %updated_var = arith.addf %kept_var, %moved_var : f32
        memref.store %average, %mean[%out_index] : memref<16xf32>
        memref.store %root, %denom[%out_index] : memref<16xf32>
        memref.store %updated_mean, %new_rm[%out_index] : memref<16xf32>
        memref.store %updated_var, %new_rv[%out_index] : memref<16xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_pool1(%input: memref<256048128xf32>, %conv_bias: memref<16xf32>, %mean: memref<16xf32>, %denom: memref<16xf32>, %weight: memref<16xf32>, %bias: memref<16xf32>, %output: memref<30505984xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %channels = arith.constant 16 : index
    %plane = arith.constant 250047 : index
    %positions = arith.constant 29791 : index
    %lanes = arith.constant 8 : index
    %pooled_h = arith.constant 961 : index
    %window_h = arith.constant 4 : index
    %pitch_h = arith.constant 3969 : index
    %pooled_w = arith.constant 31 : index
    %window_w = arith.constant 2 : index
    %pitch_w = arith.constant 63 : index
    %step_d = arith.constant 2 : index
    %step_h = arith.constant 2 : index
    %step_w = arith.constant 2 : index
    %initial = arith.constant 0.0 : f32
    %divisor = arith.constant 8.0 : f32
    scf.for %r = %zero to %rows step %one {
      %channel = arith.remui %r, %channels : index
      %base = arith.muli %r, %plane : index
      %out_base = arith.muli %r, %positions : index
      scf.for %position = %zero to %positions step %one {
        %conv_bias_value = memref.load %conv_bias[%channel] : memref<16xf32>
        %mean_value = memref.load %mean[%channel] : memref<16xf32>
        %denom_value = memref.load %denom[%channel] : memref<16xf32>
        %weight_value = memref.load %weight[%channel] : memref<16xf32>
        %bias_value = memref.load %bias[%channel] : memref<16xf32>
        %folded = scf.for %lane = %zero to %lanes step %one iter_args(%acc = %initial) -> (f32) {
          %out_d = arith.divui %position, %pooled_h : index
          %out_rest_d = arith.remui %position, %pooled_h : index
          %lane_d = arith.divui %lane, %window_h : index
          %lane_rest_d = arith.remui %lane, %window_h : index
          %start_d = arith.muli %out_d, %step_d : index
          %in_d = arith.addi %start_d, %lane_d : index
          %out_h = arith.divui %out_rest_d, %pooled_w : index
          %out_rest_h = arith.remui %out_rest_d, %pooled_w : index
          %lane_h = arith.divui %lane_rest_d, %window_w : index
          %lane_rest_h = arith.remui %lane_rest_d, %window_w : index
          %start_h = arith.muli %out_h, %step_h : index
          %in_h = arith.addi %start_h, %lane_h : index
          %start_w = arith.muli %out_rest_h, %step_w : index
          %in_w = arith.addi %start_w, %lane_rest_h : index
          %off_d = arith.muli %in_d, %pitch_h : index
          %off_h = arith.muli %in_h, %pitch_w : index
          %sum_h = arith.addi %off_d, %off_h : index
          %sum_w = arith.addi %sum_h, %in_w : index
          %address = arith.addi %base, %sum_w : index
          %loaded = memref.load %input[%address] : memref<256048128xf32>
          %pre0 = arith.addf %loaded, %conv_bias_value : f32
          %pre1 = arith.subf %pre0, %mean_value : f32
          %pre2 = arith.divf %pre1, %denom_value : f32
          %pre3 = arith.mulf %pre2, %weight_value : f32
          %pre4 = arith.addf %pre3, %bias_value : f32
          %next = arith.addf %acc, %pre4 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %averaged = arith.divf %folded, %divisor : f32
        %out_index = arith.addi %out_base, %position : index
        memref.store %averaged, %output[%out_index] : memref<30505984xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_pool2(%input: memref<30505984xf32>, %output: memref<3456000xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %channels = arith.constant 16 : index
    %plane = arith.constant 29791 : index
    %positions = arith.constant 3375 : index
    %lanes = arith.constant 8 : index
    %pooled_h = arith.constant 225 : index
    %window_h = arith.constant 4 : index
    %pitch_h = arith.constant 961 : index
    %pooled_w = arith.constant 15 : index
    %window_w = arith.constant 2 : index
    %pitch_w = arith.constant 31 : index
    %step_d = arith.constant 2 : index
    %step_h = arith.constant 2 : index
    %step_w = arith.constant 2 : index
    %initial = arith.constant 0.0 : f32
    %divisor = arith.constant 8.0 : f32
    scf.for %r = %zero to %rows step %one {
      %channel = arith.remui %r, %channels : index
      %base = arith.muli %r, %plane : index
      %out_base = arith.muli %r, %positions : index
      scf.for %position = %zero to %positions step %one {
        %folded = scf.for %lane = %zero to %lanes step %one iter_args(%acc = %initial) -> (f32) {
          %out_d = arith.divui %position, %pooled_h : index
          %out_rest_d = arith.remui %position, %pooled_h : index
          %lane_d = arith.divui %lane, %window_h : index
          %lane_rest_d = arith.remui %lane, %window_h : index
          %start_d = arith.muli %out_d, %step_d : index
          %in_d = arith.addi %start_d, %lane_d : index
          %out_h = arith.divui %out_rest_d, %pooled_w : index
          %out_rest_h = arith.remui %out_rest_d, %pooled_w : index
          %lane_h = arith.divui %lane_rest_d, %window_w : index
          %lane_rest_h = arith.remui %lane_rest_d, %window_w : index
          %start_h = arith.muli %out_h, %step_h : index
          %in_h = arith.addi %start_h, %lane_h : index
          %start_w = arith.muli %out_rest_h, %step_w : index
          %in_w = arith.addi %start_w, %lane_rest_h : index
          %off_d = arith.muli %in_d, %pitch_h : index
          %off_h = arith.muli %in_h, %pitch_w : index
          %sum_h = arith.addi %off_d, %off_h : index
          %sum_w = arith.addi %sum_h, %in_w : index
          %address = arith.addi %base, %sum_w : index
          %loaded = memref.load %input[%address] : memref<30505984xf32>
          %next = arith.addf %acc, %loaded : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %averaged = arith.divf %folded, %divisor : f32
        %out_index = arith.addi %out_base, %position : index
        memref.store %averaged, %output[%out_index] : memref<3456000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
