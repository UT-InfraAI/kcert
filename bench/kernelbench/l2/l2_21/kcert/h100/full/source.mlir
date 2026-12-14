module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<67108864xf32>, %w: memref<2304xf32>, %conv_bias: memref<32xf32>, %extra_bias: memref<32xf32>, %scale: memref<32xf32>, %gamma: memref<32xf32>, %beta: memref<32xf32>, %out: memref<264257536xf32>, %rows: index, %groups: index) {
    %c64516 = arith.constant 64516 : index
    %scaled_rows_64516 = arith.muli %rows, %c64516 : index
    %y = memref.alloc() : memref<264257536xf32>
    %shift = memref.alloc() : memref<1024xf32>
    %s1 = memref.alloc() : memref<1040384xf32>
    %s2 = memref.alloc() : memref<1040384xf32>
    %mean = memref.alloc() : memref<1024xf32>
    %denom = memref.alloc() : memref<1024xf32>
    func.call @conv2d(%x, %w, %y, %rows) {kcert.stage = "conv"} : (memref<67108864xf32>, memref<2304xf32>, memref<264257536xf32>, index) -> ()
    func.call @shift(%y, %conv_bias, %extra_bias, %scale, %shift, %groups) {kcert.stage = "shift"} : (memref<264257536xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<1024xf32>, index) -> ()
    func.call @moments(%y, %conv_bias, %extra_bias, %scale, %shift, %s1, %s2, %groups) {kcert.stage = "moments"} : (memref<264257536xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<1024xf32>, memref<1040384xf32>, memref<1040384xf32>, index) -> ()
    func.call @stats(%shift, %s1, %s2, %mean, %denom, %groups) {kcert.stage = "stats"} : (memref<1024xf32>, memref<1040384xf32>, memref<1040384xf32>, memref<1024xf32>, memref<1024xf32>, index) -> ()
    func.call @out(%y, %conv_bias, %extra_bias, %scale, %mean, %denom, %gamma, %beta, %out, %scaled_rows_64516) {kcert.stage = "out"} : (memref<264257536xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<1024xf32>, memref<1024xf32>, memref<32xf32>, memref<32xf32>, memref<264257536xf32>, index) -> ()
    return
  }

  func.func @conv2d(%input: memref<67108864xf32>, %weight: memref<2304xf32>, %output: memref<264257536xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 32 : index
    %plane = arith.constant 65536 : index
    %batch_stride = arith.constant 524288 : index
    %out_length = arith.constant 64516 : index
    %terms = arith.constant 72 : index
    %taps = arith.constant 9 : index
    %kernel_w = arith.constant 3 : index
    %out_w = arith.constant 254 : index
    %stride_h = arith.constant 256 : index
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
          %x = memref.load %input[%address] : memref<67108864xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<2304xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<264257536xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @shift(%x: memref<264257536xf32>, %bias: memref<32xf32>, %extra_bias: memref<32xf32>, %scale: memref<32xf32>, %shift_k: memref<1024xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %count = arith.constant 1 : index
    %group_stride = arith.constant 258064 : index
    %sample_offset = arith.constant 0 : index
    %gm = arith.constant 8 : index
    %gmul = arith.constant 4 : index
    %initial = arith.constant 0.0 : f32
    %size = arith.constant 1.0 : f32
    %f3f800000 = arith.constant 0x3F800000 : f32
    %f00000000 = arith.constant 0x00000000 : f32
    %fbf800000 = arith.constant 0xBF800000 : f32
    scf.for %g = %zero to %groups step %one {
      %gstart = arith.muli %g, %group_stride : index
      %gbase = arith.addi %gstart, %sample_offset : index
      %gmod = arith.remui %g, %gm : index
      %bias_base = arith.muli %gmod, %gmul : index
      scf.for %slot = %zero to %one step %one {
        %sum = scf.for %t = %zero to %count step %one iter_args(%acc = %initial) -> (f32) {
          %index = arith.addi %gbase, %t : index
          %v = memref.load %x[%index] : memref<264257536xf32>
          %bias_index = arith.addi %bias_base, %t : index
          %b = memref.load %bias[%bias_index] : memref<32xf32>
          %z = arith.addf %v, %b : f32
          %extra = memref.load %extra_bias[%bias_index] : memref<32xf32>
          %scale_value = memref.load %scale[%bias_index] : memref<32xf32>
          %added = arith.addf %z, %extra : f32
          %scaled = arith.mulf %added, %scale_value : f32
          %neg1 = arith.cmpf ogt, %f00000000, %scaled : f32
          %m2 = arith.mulf %scaled, %fbf800000 : f32
          %t3 = arith.select %neg1, %scaled, %m2 : f32
          %s4 = math.exp %t3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %d5 = arith.addf %f3f800000, %s4 : f32
          %num6 = arith.select %neg1, %s4, %f3f800000 : f32
          %sg7 = arith.divf %num6, %d5 : f32
          %next = arith.addf %acc, %sg7 : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %mean = arith.divf %sum, %size : f32
        %out_index = arith.addi %g, %slot : index
        memref.store %mean, %shift_k[%out_index] : memref<1024xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @moments(%x: memref<264257536xf32>, %bias: memref<32xf32>, %extra_bias: memref<32xf32>, %scale: memref<32xf32>, %shift_k: memref<1024xf32>, %s1: memref<1040384xf32>, %s2: memref<1040384xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %owners = arith.constant 1016 : index
    %count = arith.constant 254 : index
    %pitch = arith.constant 254 : index
    %group_stride = arith.constant 258064 : index
    %gm = arith.constant 8 : index
    %gmul = arith.constant 4 : index
    %oinner0 = arith.constant 254 : index
    %ostride0 = arith.constant 64516 : index
    %initial = arith.constant 0.0 : f32
    %f3f800000 = arith.constant 0x3F800000 : f32
    %f00000000 = arith.constant 0x00000000 : f32
    %fbf800000 = arith.constant 0xBF800000 : f32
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
        %b = memref.load %bias[%bias_index] : memref<32xf32>
        %shift = memref.load %shift_k[%g] : memref<1024xf32>
        %u1, %u2 = scf.for %k = %zero to %count step %one iter_args(%a = %initial, %bb = %initial) -> (f32, f32) {
          %offset = arith.muli %k, %pitch : index
          %index = arith.addi %base, %offset : index
          %v = memref.load %x[%index] : memref<264257536xf32>
          %z = arith.addf %v, %b : f32
          %extra = memref.load %extra_bias[%bias_index] : memref<32xf32>
          %scale_value = memref.load %scale[%bias_index] : memref<32xf32>
          %added = arith.addf %z, %extra : f32
          %scaled = arith.mulf %added, %scale_value : f32
          %neg1 = arith.cmpf ogt, %f00000000, %scaled : f32
          %m2 = arith.mulf %scaled, %fbf800000 : f32
          %t3 = arith.select %neg1, %scaled, %m2 : f32
          %s4 = math.exp %t3 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %d5 = arith.addf %f3f800000, %s4 : f32
          %num6 = arith.select %neg1, %s4, %f3f800000 : f32
          %sg7 = arith.divf %num6, %d5 : f32
          %d = arith.subf %sg7, %shift : f32
          %q = arith.mulf %d, %d : f32
          %a_next = arith.addf %a, %d : f32
          %b_next = arith.addf %bb, %q : f32
          scf.yield %a_next, %b_next : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %j : index
        memref.store %u1, %s1[%out_index] : memref<1040384xf32>
        memref.store %u2, %s2[%out_index] : memref<1040384xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @stats(%shift_k: memref<1024xf32>, %t1: memref<1040384xf32>, %t2: memref<1040384xf32>, %mean: memref<1024xf32>, %denom: memref<1024xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 1016 : index
    %initial = arith.constant 0.0 : f32
    %count_f = arith.constant 258064.0 : f32
    %epsilon = arith.constant 0x3727C5AC : f32
    scf.for %g = %zero to %groups step %one {
      %base = arith.muli %g, %columns : index
      scf.for %slot = %zero to %one step %one {
        %shift = memref.load %shift_k[%g] : memref<1024xf32>
        %u1, %u2 = scf.for %column = %zero to %columns step %one iter_args(%a = %initial, %b = %initial) -> (f32, f32) {
          %row_index = arith.addi %base, %column : index
          %index = arith.addi %row_index, %slot : index
          %p1 = memref.load %t1[%index] : memref<1040384xf32>
          %a_next = arith.addf %a, %p1 : f32
          %p2 = memref.load %t2[%index] : memref<1040384xf32>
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

  func.func @out(%y: memref<264257536xf32>, %conv_bias: memref<32xf32>, %extra_bias: memref<32xf32>, %scale: memref<32xf32>, %mean: memref<1024xf32>, %denom: memref<1024xf32>, %gamma: memref<32xf32>, %beta: memref<32xf32>, %out: memref<264257536xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c64516 = arith.constant 64516 : index
    %c32 = arith.constant 32 : index
    %c258064 = arith.constant 258064 : index
    %f3f800000 = arith.constant 0x3F800000 : f32
    %f00000000 = arith.constant 0x00000000 : f32
    %fbf800000 = arith.constant 0xBF800000 : f32
    scf.for %i = %zero to %count step %one {
      %w1 = memref.load %y[%i] : memref<264257536xf32>
      %grp3 = arith.divui %i, %c64516 : index
      %channel2 = arith.remui %grp3, %c32 : index
      %w4 = memref.load %conv_bias[%channel2] : memref<32xf32>
      %v5 = arith.addf %w1, %w4 : f32
      %channel6 = arith.remui %grp3, %c32 : index
      %w7 = memref.load %extra_bias[%channel6] : memref<32xf32>
      %v8 = arith.addf %v5, %w7 : f32
      %channel9 = arith.remui %grp3, %c32 : index
      %w10 = memref.load %scale[%channel9] : memref<32xf32>
      %v11 = arith.mulf %v8, %w10 : f32
      %neg12 = arith.cmpf ogt, %f00000000, %v11 : f32
      %m13 = arith.mulf %v11, %fbf800000 : f32
      %t14 = arith.select %neg12, %v11, %m13 : f32
      %s15 = math.exp %t14 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %d16 = arith.addf %f3f800000, %s15 : f32
      %num17 = arith.select %neg12, %s15, %f3f800000 : f32
      %sg18 = arith.divf %num17, %d16 : f32
      %grp19 = arith.divui %i, %c258064 : index
      %w20 = memref.load %mean[%grp19] : memref<1024xf32>
      %v21 = arith.subf %sg18, %w20 : f32
      %w22 = memref.load %denom[%grp19] : memref<1024xf32>
      %v23 = arith.divf %v21, %w22 : f32
      %channel24 = arith.remui %grp3, %c32 : index
      %w25 = memref.load %gamma[%channel24] : memref<32xf32>
      %v26 = arith.mulf %v23, %w25 : f32
      %channel27 = arith.remui %grp3, %c32 : index
      %w28 = memref.load %beta[%channel27] : memref<32xf32>
      %v29 = arith.addf %v26, %w28 : f32
      memref.store %v29, %out[%i] : memref<264257536xf32>
    } {kcert.id = "elem"}
    return
  }
}
