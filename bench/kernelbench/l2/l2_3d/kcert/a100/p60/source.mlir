module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<6291456xf32>, %w: memref<1296xf32>, %conv_bias: memref<16xf32>, %gamma: memref<16xf32>, %beta: memref<16xf32>, %out: memref<251983872xf32>, %rows: index, %groups: index) {
    %c123039 = arith.constant 123039 : index
    %scaled_rows_123039 = arith.muli %rows, %c123039 : index
    %y = memref.alloc() : memref<251983872xf32>
    %z = memref.alloc() : memref<251983872xf32>
    %s1 = memref.alloc() : memref<3999744xf32>
    %s2 = memref.alloc() : memref<3999744xf32>
    %c1 = memref.alloc() : memref<32256xf32>
    %c2 = memref.alloc() : memref<32256xf32>
    %mean = memref.alloc() : memref<512xf32>
    %denom = memref.alloc() : memref<512xf32>
    func.call @conv_transpose3d(%x, %w, %y, %rows) {kcert.stage = "conv"} : (memref<6291456xf32>, memref<1296xf32>, memref<251983872xf32>, index) -> ()
    func.call @z(%y, %conv_bias, %z, %scaled_rows_123039) {kcert.stage = "z"} : (memref<251983872xf32>, memref<16xf32>, memref<251983872xf32>, index) -> ()
    func.call @moments(%z, %s1, %s2, %groups) {kcert.stage = "moments"} : (memref<251983872xf32>, memref<3999744xf32>, memref<3999744xf32>, index) -> ()
    func.call @combine(%s1, %s2, %c1, %c2, %groups) {kcert.stage = "combine"} : (memref<3999744xf32>, memref<3999744xf32>, memref<32256xf32>, memref<32256xf32>, index) -> ()
    func.call @stats(%z, %c1, %c2, %mean, %denom, %groups) {kcert.stage = "stats"} : (memref<251983872xf32>, memref<32256xf32>, memref<32256xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @out(%z, %mean, %denom, %gamma, %beta, %out, %scaled_rows_123039) {kcert.stage = "out"} : (memref<251983872xf32>, memref<512xf32>, memref<512xf32>, memref<16xf32>, memref<16xf32>, memref<251983872xf32>, index) -> ()
    return
  }

  func.func @conv_transpose3d(%input: memref<6291456xf32>, %weight: memref<1296xf32>, %output: memref<251983872xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 16 : index
    %plane = arith.constant 16384 : index
    %batch_stride = arith.constant 49152 : index
    %out_length = arith.constant 123039 : index
    %terms = arith.constant 81 : index
    %taps = arith.constant 27 : index
    %kernel_h = arith.constant 3 : index
    %kernel_w = arith.constant 3 : index
    %out_h = arith.constant 63 : index
    %out_w = arith.constant 63 : index
    %stride_d = arith.constant 1024 : index
    %stride_h = arith.constant 32 : index
    %pad_d = arith.constant 1 : index
    %limit_d = arith.constant 31 : index
    %extent_d = arith.constant 32 : index
    %shift_d = arith.constant 31 : index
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
    %group_stride = arith.constant 49152 : index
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
        memref.store %sum, %output[%out_index] : memref<251983872xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @z(%y: memref<251983872xf32>, %conv_bias: memref<16xf32>, %z: memref<251983872xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c123039 = arith.constant 123039 : index
    %c16 = arith.constant 16 : index
    %f3f800000 = arith.constant 0x3F800000 : f32
    %f00000000 = arith.constant 0x00000000 : f32
    %fbf800000 = arith.constant 0xBF800000 : f32
    scf.for %i = %zero to %count step %one {
      %w1 = memref.load %y[%i] : memref<251983872xf32>
      %grp3 = arith.divui %i, %c123039 : index
      %channel2 = arith.remui %grp3, %c16 : index
      %w4 = memref.load %conv_bias[%channel2] : memref<16xf32>
      %v5 = arith.addf %w1, %w4 : f32
      %neg6 = arith.cmpf ogt, %f00000000, %v5 : f32
      %m7 = arith.mulf %v5, %fbf800000 : f32
      %t8 = arith.select %neg6, %v5, %m7 : f32
      %s9 = math.exp %t8 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %d10 = arith.addf %f3f800000, %s9 : f32
      %num11 = arith.select %neg6, %s9, %f3f800000 : f32
      %sg12 = arith.divf %num11, %d10 : f32
      %v13 = arith.mulf %v5, %sg12 : f32
      memref.store %v13, %z[%i] : memref<251983872xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @moments(%x: memref<251983872xf32>, %s1: memref<3999744xf32>, %s2: memref<3999744xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %owners = arith.constant 7812 : index
    %count = arith.constant 63 : index
    %pitch = arith.constant 63 : index
    %group_stride = arith.constant 492156 : index
    %shift_stride = arith.constant 492156 : index
    %oinner0 = arith.constant 63 : index
    %ostride0 = arith.constant 3969 : index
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
        %shift = memref.load %x[%shift_index] : memref<251983872xf32>
        %u1, %u2 = scf.for %k = %zero to %count step %one iter_args(%a = %initial, %bb = %initial) -> (f32, f32) {
          %offset = arith.muli %k, %pitch : index
          %index = arith.addi %base, %offset : index
          %v = memref.load %x[%index] : memref<251983872xf32>
          %d = arith.subf %v, %shift : f32
          %q = arith.mulf %d, %d : f32
          %a_next = arith.addf %a, %d : f32
          %b_next = arith.addf %bb, %q : f32
          scf.yield %a_next, %b_next : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %u1, %s1[%out_index] : memref<3999744xf32>
        memref.store %u2, %s2[%out_index] : memref<3999744xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @combine(%t1: memref<3999744xf32>, %t2: memref<3999744xf32>, %s1: memref<32256xf32>, %s2: memref<32256xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %owners = arith.constant 63 : index
    %count = arith.constant 124 : index
    %pitch = arith.constant 63 : index
    %group_stride = arith.constant 7812 : index
    %initial = arith.constant 0.0 : f32
    scf.for %g = %zero to %groups step %one {
      %out_base = arith.muli %g, %owners : index
      %gbase = arith.muli %g, %group_stride : index
      scf.for %j = %zero to %owners step %one {
        %base = arith.addi %gbase, %j : index
        %u1, %u2 = scf.for %k = %zero to %count step %one iter_args(%a = %initial, %bb = %initial) -> (f32, f32) {
          %offset = arith.muli %k, %pitch : index
          %index = arith.addi %base, %offset : index
          %p1 = memref.load %t1[%index] : memref<3999744xf32>
          %a_next = arith.addf %a, %p1 : f32
          %p2 = memref.load %t2[%index] : memref<3999744xf32>
          %b_next = arith.addf %bb, %p2 : f32
          scf.yield %a_next, %b_next : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %u1, %s1[%out_index] : memref<32256xf32>
        memref.store %u2, %s2[%out_index] : memref<32256xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @stats(%x: memref<251983872xf32>, %t1: memref<32256xf32>, %t2: memref<32256xf32>, %mean: memref<512xf32>, %denom: memref<512xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 63 : index
    %shift_stride = arith.constant 492156 : index
    %initial = arith.constant 0.0 : f32
    %count_f = arith.constant 492156.0 : f32
    %epsilon = arith.constant 0x3727C5AC : f32
    scf.for %g = %zero to %groups step %one {
      %base = arith.muli %g, %columns : index
      scf.for %slot = %zero to %one step %one {
        %shift_index = arith.muli %g, %shift_stride : index
        %shift = memref.load %x[%shift_index] : memref<251983872xf32>
        %u1, %u2 = scf.for %column = %zero to %columns step %one iter_args(%a = %initial, %b = %initial) -> (f32, f32) {
          %row_index = arith.addi %base, %column : index
          %index = arith.addi %row_index, %slot : index
          %p1 = memref.load %t1[%index] : memref<32256xf32>
          %a_next = arith.addf %a, %p1 : f32
          %p2 = memref.load %t2[%index] : memref<32256xf32>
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
        memref.store %average, %mean[%out_index] : memref<512xf32>
        memref.store %root, %denom[%out_index] : memref<512xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @out(%z: memref<251983872xf32>, %mean: memref<512xf32>, %denom: memref<512xf32>, %gamma: memref<16xf32>, %beta: memref<16xf32>, %out: memref<251983872xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c492156 = arith.constant 492156 : index
    %c123039 = arith.constant 123039 : index
    %c16 = arith.constant 16 : index
    %f40400000 = arith.constant 0x40400000 : f32
    %f00000000 = arith.constant 0x00000000 : f32
    %f40c00000 = arith.constant 0x40C00000 : f32
    %f3e2aaaab = arith.constant 0x3E2AAAAB : f32
    scf.for %i = %zero to %count step %one {
      %w1 = memref.load %z[%i] : memref<251983872xf32>
      %grp2 = arith.divui %i, %c492156 : index
      %w3 = memref.load %mean[%grp2] : memref<512xf32>
      %v4 = arith.subf %w1, %w3 : f32
      %w5 = memref.load %denom[%grp2] : memref<512xf32>
      %v6 = arith.divf %v4, %w5 : f32
      %grp8 = arith.divui %i, %c123039 : index
      %channel7 = arith.remui %grp8, %c16 : index
      %w9 = memref.load %gamma[%channel7] : memref<16xf32>
      %v10 = arith.mulf %v6, %w9 : f32
      %channel11 = arith.remui %grp8, %c16 : index
      %w12 = memref.load %beta[%channel11] : memref<16xf32>
      %v13 = arith.addf %v10, %w12 : f32
      %v14 = arith.addf %v13, %f40400000 : f32
      %p15 = arith.cmpf ole, %v14, %f00000000 : f32
      %v16 = arith.select %p15, %f00000000, %v14 : f32
      %p17 = arith.cmpf ole, %f40c00000, %v16 : f32
      %v18 = arith.select %p17, %f40c00000, %v16 : f32
      %product = arith.mulf %v13, %v18 : f32
      %hard = arith.mulf %product, %f3e2aaaab : f32
      memref.store %hard, %out[%i] : memref<251983872xf32>
    } {kcert.id = "elem"}
    return
  }
}
