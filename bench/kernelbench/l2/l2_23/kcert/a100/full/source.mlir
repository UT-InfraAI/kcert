module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<9437184xf32>, %w: memref<1944xf32>, %conv_bias: memref<24xf32>, %weight: memref<24xf32>, %bias: memref<24xf32>, %out: memref<128xf32>, %rows: index, %slices: index, %rows1: index, %rows2: index, %batches: index) {
    %y = memref.alloc() : memref<60825600xf32>
    %k = memref.alloc() : memref<1024xf32>
    %s1 = memref.alloc() : memref<2027520xf32>
    %s2 = memref.alloc() : memref<2027520xf32>
    %c1 = memref.alloc() : memref<30720xf32>
    %c2 = memref.alloc() : memref<30720xf32>
    %mean = memref.alloc() : memref<1024xf32>
    %denom = memref.alloc() : memref<1024xf32>
    %n1 = memref.alloc() : memref<2764800xf32>
    %n2 = memref.alloc() : memref<92160xf32>
    %n3 = memref.alloc() : memref<3840xf32>
    func.call @conv3d(%x, %w, %y, %rows) {kcert.stage = "conv"} : (memref<9437184xf32>, memref<1944xf32>, memref<60825600xf32>, index) -> ()
    func.call @gn_shift(%y, %conv_bias, %k, %slices) {kcert.stage = "shift"} : (memref<60825600xf32>, memref<24xf32>, memref<1024xf32>, index) -> ()
    func.call @gn_moments(%y, %conv_bias, %k, %s1, %s2, %slices) {kcert.stage = "moments"} : (memref<60825600xf32>, memref<24xf32>, memref<1024xf32>, memref<2027520xf32>, memref<2027520xf32>, index) -> ()
    func.call @gn_combine(%s1, %s2, %c1, %c2, %slices) {kcert.stage = "combine"} : (memref<2027520xf32>, memref<2027520xf32>, memref<30720xf32>, memref<30720xf32>, index) -> ()
    func.call @gn_stats(%k, %c1, %c2, %mean, %denom, %slices) {kcert.stage = "stats"} : (memref<1024xf32>, memref<30720xf32>, memref<30720xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @gn_sum1(%y, %conv_bias, %weight, %bias, %mean, %denom, %n1, %rows1) {kcert.stage = "nsum1"} : (memref<60825600xf32>, memref<24xf32>, memref<24xf32>, memref<24xf32>, memref<1024xf32>, memref<1024xf32>, memref<2764800xf32>, index) -> ()
    func.call @gn_sum2(%n1, %n2, %rows2) {kcert.stage = "nsum2"} : (memref<2764800xf32>, memref<92160xf32>, index) -> ()
    func.call @gn_sum3(%n2, %n3, %batches) {kcert.stage = "nsum3"} : (memref<92160xf32>, memref<3840xf32>, index) -> ()
    func.call @gn_mean(%n3, %out, %batches) {kcert.stage = "mean"} : (memref<3840xf32>, memref<128xf32>, index) -> ()
    return
  }

  func.func @conv3d(%input: memref<9437184xf32>, %weight: memref<1944xf32>, %output: memref<60825600xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 24 : index
    %plane = arith.constant 24576 : index
    %batch_stride = arith.constant 73728 : index
    %out_length = arith.constant 19800 : index
    %terms = arith.constant 81 : index
    %taps = arith.constant 27 : index
    %kernel_h = arith.constant 3 : index
    %kernel_w = arith.constant 3 : index
    %out_h = arith.constant 30 : index
    %out_w = arith.constant 30 : index
    %stride_d = arith.constant 1024 : index
    %stride_h = arith.constant 32 : index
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
          %x = memref.load %input[%address] : memref<9437184xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<1944xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<60825600xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @gn_shift(%x: memref<60825600xf32>, %bias: memref<24xf32>, %shift_k: memref<1024xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %count = arith.constant 90 : index
    %group_stride = arith.constant 59400 : index
    %sample_offset = arith.constant 10350 : index
    %gm = arith.constant 8 : index
    %gmul = arith.constant 3 : index
    %sinner0 = arith.constant 30 : index
    %sstride0 = arith.constant 19800 : index
    %initial = arith.constant 0.0 : f32
    %size = arith.constant 90.0 : f32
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
          %v = memref.load %x[%index] : memref<60825600xf32>
          %bias_index = arith.addi %bias_base, %s0 : index
          %b = memref.load %bias[%bias_index] : memref<24xf32>
          %z = arith.addf %v, %b : f32
          %next = arith.addf %acc, %z : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %mean = arith.divf %sum, %size : f32
        %out_index = arith.addi %g, %slot : index
        memref.store %mean, %shift_k[%out_index] : memref<1024xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @gn_moments(%x: memref<60825600xf32>, %bias: memref<24xf32>, %shift_k: memref<1024xf32>, %s1: memref<2027520xf32>, %s2: memref<2027520xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %owners = arith.constant 1980 : index
    %count = arith.constant 30 : index
    %pitch = arith.constant 30 : index
    %group_stride = arith.constant 59400 : index
    %gm = arith.constant 8 : index
    %gmul = arith.constant 3 : index
    %oinner0 = arith.constant 660 : index
    %ostride0 = arith.constant 19800 : index
    %oinner1 = arith.constant 30 : index
    %ostride1 = arith.constant 900 : index
    %initial = arith.constant 0.0 : f32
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
        %b = memref.load %bias[%bias_index] : memref<24xf32>
        %shift = memref.load %shift_k[%g] : memref<1024xf32>
        %u1, %u2 = scf.for %k = %zero to %count step %one iter_args(%a = %initial, %bb = %initial) -> (f32, f32) {
          %offset = arith.muli %k, %pitch : index
          %index = arith.addi %base, %offset : index
          %v = memref.load %x[%index] : memref<60825600xf32>
          %z = arith.addf %v, %b : f32
          %d = arith.subf %z, %shift : f32
          %q = arith.mulf %d, %d : f32
          %a_next = arith.addf %a, %d : f32
          %b_next = arith.addf %bb, %q : f32
          scf.yield %a_next, %b_next : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %u1, %s1[%out_index] : memref<2027520xf32>
        memref.store %u2, %s2[%out_index] : memref<2027520xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @gn_combine(%t1: memref<2027520xf32>, %t2: memref<2027520xf32>, %s1: memref<30720xf32>, %s2: memref<30720xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %owners = arith.constant 30 : index
    %count = arith.constant 66 : index
    %pitch = arith.constant 30 : index
    %group_stride = arith.constant 1980 : index
    %initial = arith.constant 0.0 : f32
    scf.for %g = %zero to %groups step %one {
      %out_base = arith.muli %g, %owners : index
      %gbase = arith.muli %g, %group_stride : index
      scf.for %j = %zero to %owners step %one {
        %base = arith.addi %gbase, %j : index
        %u1, %u2 = scf.for %k = %zero to %count step %one iter_args(%a = %initial, %bb = %initial) -> (f32, f32) {
          %offset = arith.muli %k, %pitch : index
          %index = arith.addi %base, %offset : index
          %p1 = memref.load %t1[%index] : memref<2027520xf32>
          %a_next = arith.addf %a, %p1 : f32
          %p2 = memref.load %t2[%index] : memref<2027520xf32>
          %b_next = arith.addf %bb, %p2 : f32
          scf.yield %a_next, %b_next : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %u1, %s1[%out_index] : memref<30720xf32>
        memref.store %u2, %s2[%out_index] : memref<30720xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @gn_stats(%shift_k: memref<1024xf32>, %t1: memref<30720xf32>, %t2: memref<30720xf32>, %mean: memref<1024xf32>, %denom: memref<1024xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 30 : index
    %initial = arith.constant 0.0 : f32
    %count_f = arith.constant 59400.0 : f32
    %epsilon = arith.constant 0x3727C5AC : f32
    scf.for %g = %zero to %groups step %one {
      %base = arith.muli %g, %columns : index
      scf.for %slot = %zero to %one step %one {
        %shift = memref.load %shift_k[%g] : memref<1024xf32>
        %u1, %u2 = scf.for %column = %zero to %columns step %one iter_args(%a = %initial, %b = %initial) -> (f32, f32) {
          %row_index = arith.addi %base, %column : index
          %index = arith.addi %row_index, %slot : index
          %p1 = memref.load %t1[%index] : memref<30720xf32>
          %a_next = arith.addf %a, %p1 : f32
          %p2 = memref.load %t2[%index] : memref<30720xf32>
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

  func.func @gn_sum1(%input: memref<60825600xf32>, %conv_bias: memref<24xf32>, %weight: memref<24xf32>, %bias: memref<24xf32>, %mean: memref<1024xf32>, %denom: memref<1024xf32>, %output: memref<2764800xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 900 : index
    %count = arith.constant 22 : index
    %pitch = arith.constant 900 : index
    %row_stride = arith.constant 19800 : index
    %channels = arith.constant 24 : index
    %slice_div = arith.constant 3 : index
    %initial = arith.constant 0.0 : f32
    scf.for %r = %zero to %rows step %one {
      %base = arith.muli %r, %row_stride : index
      %out_base = arith.muli %r, %columns : index
      %channel = arith.remui %r, %channels : index
      %slice = arith.divui %r, %slice_div : index
      scf.for %column = %zero to %columns step %one {
        %conv_bias_value = memref.load %conv_bias[%channel] : memref<24xf32>
        %weight_value = memref.load %weight[%channel] : memref<24xf32>
        %bias_value = memref.load %bias[%channel] : memref<24xf32>
        %mean_value = memref.load %mean[%slice] : memref<1024xf32>
        %denom_value = memref.load %denom[%slice] : memref<1024xf32>
        %folded = scf.for %k = %zero to %count step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %k, %pitch : index
          %row_index = arith.addi %base, %offset : index
          %index = arith.addi %row_index, %column : index
          %x = memref.load %input[%index] : memref<60825600xf32>
          %pre0 = arith.addf %x, %conv_bias_value : f32
          %pre1 = arith.subf %pre0, %mean_value : f32
          %pre2 = arith.divf %pre1, %denom_value : f32
          %pre3 = arith.mulf %pre2, %weight_value : f32
          %pre4 = arith.addf %pre3, %bias_value : f32
          %next = arith.addf %acc, %pre4 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %column : index
        memref.store %folded, %output[%out_index] : memref<2764800xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @gn_sum2(%input: memref<2764800xf32>, %output: memref<92160xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 30 : index
    %count = arith.constant 30 : index
    %pitch = arith.constant 30 : index
    %row_stride = arith.constant 900 : index
    %initial = arith.constant 0.0 : f32
    scf.for %r = %zero to %rows step %one {
      %base = arith.muli %r, %row_stride : index
      %out_base = arith.muli %r, %columns : index
      scf.for %column = %zero to %columns step %one {
        %folded = scf.for %k = %zero to %count step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %k, %pitch : index
          %row_index = arith.addi %base, %offset : index
          %index = arith.addi %row_index, %column : index
          %x = memref.load %input[%index] : memref<2764800xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %column : index
        memref.store %folded, %output[%out_index] : memref<92160xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @gn_sum3(%input: memref<92160xf32>, %output: memref<3840xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 30 : index
    %count = arith.constant 24 : index
    %pitch = arith.constant 30 : index
    %row_stride = arith.constant 720 : index
    %initial = arith.constant 0.0 : f32
    scf.for %r = %zero to %rows step %one {
      %base = arith.muli %r, %row_stride : index
      %out_base = arith.muli %r, %columns : index
      scf.for %column = %zero to %columns step %one {
        %folded = scf.for %k = %zero to %count step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %k, %pitch : index
          %row_index = arith.addi %base, %offset : index
          %index = arith.addi %row_index, %column : index
          %x = memref.load %input[%index] : memref<92160xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %column : index
        memref.store %folded, %output[%out_index] : memref<3840xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @gn_mean(%input: memref<3840xf32>, %output: memref<128xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 1 : index
    %count = arith.constant 30 : index
    %pitch = arith.constant 1 : index
    %row_stride = arith.constant 30 : index
    %initial = arith.constant 0.0 : f32
    %divisor = arith.constant 475200.0 : f32
    scf.for %r = %zero to %rows step %one {
      %base = arith.muli %r, %row_stride : index
      %out_base = arith.muli %r, %columns : index
      scf.for %column = %zero to %columns step %one {
        %folded = scf.for %k = %zero to %count step %one iter_args(%acc = %initial) -> (f32) {
          %offset = arith.muli %k, %pitch : index
          %row_index = arith.addi %base, %offset : index
          %index = arith.addi %row_index, %column : index
          %x = memref.load %input[%index] : memref<3840xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %averaged = arith.divf %folded, %divisor : f32
        %out_index = arith.addi %out_base, %column : index
        memref.store %averaged, %output[%out_index] : memref<128xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
