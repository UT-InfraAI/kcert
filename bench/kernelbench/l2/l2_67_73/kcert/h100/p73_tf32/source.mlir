module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<16777216xf32>, %w: memref<4608xf32>, %conv_bias: memref<64xf32>, %gamma: memref<64xf32>, %beta: memref<64xf32>, %rm: memref<64xf32>, %rv: memref<64xf32>, %new_rm: memref<64xf32>, %new_rv: memref<64xf32>, %out: memref<130056192xf32>, %rows: index, %groups: index) {
    %c15876 = arith.constant 15876 : index
    %scaled_rows_15876 = arith.muli %rows, %c15876 : index
    %y = memref.alloc() : memref<130056192xf32>
    %s1 = memref.alloc() : memref<1032192xf32>
    %s2 = memref.alloc() : memref<1032192xf32>
    %c1 = memref.alloc() : memref<8064xf32>
    %c2 = memref.alloc() : memref<8064xf32>
    %mean = memref.alloc() : memref<64xf32>
    %denom = memref.alloc() : memref<64xf32>
    func.call @conv2d(%x, %w, %y, %rows) {kcert.stage = "conv"} : (memref<16777216xf32>, memref<4608xf32>, memref<130056192xf32>, index) -> ()
    func.call @moments(%y, %conv_bias, %s1, %s2, %groups) {kcert.stage = "moments"} : (memref<130056192xf32>, memref<64xf32>, memref<1032192xf32>, memref<1032192xf32>, index) -> ()
    func.call @combine(%s1, %s2, %c1, %c2, %groups) {kcert.stage = "combine"} : (memref<1032192xf32>, memref<1032192xf32>, memref<8064xf32>, memref<8064xf32>, index) -> ()
    func.call @stats(%y, %conv_bias, %c1, %c2, %rm, %rv, %mean, %denom, %new_rm, %new_rv, %groups) {kcert.stage = "stats"} : (memref<130056192xf32>, memref<64xf32>, memref<8064xf32>, memref<8064xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @out(%y, %conv_bias, %mean, %denom, %gamma, %beta, %out, %scaled_rows_15876) {kcert.stage = "out"} : (memref<130056192xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<130056192xf32>, index) -> ()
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
          %cw = arith.addi %ow, %kw : index
          %offset_h = arith.muli %ch, %stride_h : index
          %column = arith.addi %offset_h, %cw : index
          %local = arith.addi %row, %column : index
          %address = arith.addi %base, %local : index
          %x = memref.load %input[%address] : memref<16777216xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<4608xf32>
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

  func.func @moments(%x: memref<130056192xf32>, %bias: memref<64xf32>, %s1: memref<1032192xf32>, %s2: memref<1032192xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %owners = arith.constant 16128 : index
    %count = arith.constant 126 : index
    %pitch = arith.constant 126 : index
    %group_stride = arith.constant 15876 : index
    %shift_stride = arith.constant 15876 : index
    %gm = arith.constant 64 : index
    %gmul = arith.constant 1 : index
    %oinner0 = arith.constant 126 : index
    %ostride0 = arith.constant 1016064 : index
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
        %ooff0 = arith.muli %o0, %ostride0 : index
        %osum1 = arith.addi %ooff0, %orest0 : index
        %base = arith.addi %gbase, %osum1 : index
        %b = memref.load %bias[%bias_base] : memref<64xf32>
        %s0 = memref.load %x[%shift_index] : memref<130056192xf32>
        %sb = memref.load %bias[%bias_base] : memref<64xf32>
        %shift = arith.addf %s0, %sb : f32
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

  func.func @combine(%t1: memref<1032192xf32>, %t2: memref<1032192xf32>, %s1: memref<8064xf32>, %s2: memref<8064xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %owners = arith.constant 126 : index
    %count = arith.constant 128 : index
    %pitch = arith.constant 126 : index
    %group_stride = arith.constant 16128 : index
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
        memref.store %u1, %s1[%out_index] : memref<8064xf32>
        memref.store %u2, %s2[%out_index] : memref<8064xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @stats(%x: memref<130056192xf32>, %bias: memref<64xf32>, %t1: memref<8064xf32>, %t2: memref<8064xf32>, %rm: memref<64xf32>, %rv: memref<64xf32>, %mean: memref<64xf32>, %denom: memref<64xf32>, %new_rm: memref<64xf32>, %new_rv: memref<64xf32>, %groups: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %columns = arith.constant 126 : index
    %shift_stride = arith.constant 15876 : index
    %gm = arith.constant 64 : index
    %gmul = arith.constant 1 : index
    %initial = arith.constant 0.0 : f32
    %count_f = arith.constant 2032128.0 : f32
    %epsilon = arith.constant 0x3727C5AC : f32
    %degrees = arith.constant 2032127.0 : f32
    %momentum = arith.constant 0x3DCCCCCD : f32
    %keep = arith.constant 0x3F666666 : f32
    scf.for %g = %zero to %groups step %one {
      %base = arith.muli %g, %columns : index
      scf.for %slot = %zero to %one step %one {
        %shift_index = arith.muli %g, %shift_stride : index
        %s0 = memref.load %x[%shift_index] : memref<130056192xf32>
        %gmod = arith.remui %g, %gm : index
        %bias_base = arith.muli %gmod, %gmul : index
        %sb = memref.load %bias[%bias_base] : memref<64xf32>
        %shift = arith.addf %s0, %sb : f32
        %u1, %u2 = scf.for %column = %zero to %columns step %one iter_args(%a = %initial, %b = %initial) -> (f32, f32) {
          %row_index = arith.addi %base, %column : index
          %index = arith.addi %row_index, %slot : index
          %p1 = memref.load %t1[%index] : memref<8064xf32>
          %a_next = arith.addf %a, %p1 : f32
          %p2 = memref.load %t2[%index] : memref<8064xf32>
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
        %old_mean = memref.load %rm[%out_index] : memref<64xf32>
        %old_var = memref.load %rv[%out_index] : memref<64xf32>
        %kept_mean = arith.mulf %old_mean, %keep : f32
        %moved_mean = arith.mulf %average, %momentum : f32
        %updated_mean = arith.addf %kept_mean, %moved_mean : f32
        %total = arith.mulf %variance, %count_f : f32
        %unbiased = arith.divf %total, %degrees : f32
        %kept_var = arith.mulf %old_var, %keep : f32
        %moved_var = arith.mulf %unbiased, %momentum : f32
        %updated_var = arith.addf %kept_var, %moved_var : f32
        memref.store %average, %mean[%out_index] : memref<64xf32>
        memref.store %root, %denom[%out_index] : memref<64xf32>
        memref.store %updated_mean, %new_rm[%out_index] : memref<64xf32>
        memref.store %updated_var, %new_rv[%out_index] : memref<64xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @out(%y: memref<130056192xf32>, %conv_bias: memref<64xf32>, %mean: memref<64xf32>, %denom: memref<64xf32>, %gamma: memref<64xf32>, %beta: memref<64xf32>, %out: memref<130056192xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c15876 = arith.constant 15876 : index
    %c64 = arith.constant 64 : index
    %f40000000 = arith.constant 0x40000000 : f32
    scf.for %i = %zero to %count step %one {
      %row = arith.divui %i, %c15876 : index
      %channel = arith.remui %row, %c64 : index
      %v = memref.load %y[%i] : memref<130056192xf32>
      %b = memref.load %conv_bias[%channel] : memref<64xf32>
      %m = memref.load %mean[%channel] : memref<64xf32>
      %d = memref.load %denom[%channel] : memref<64xf32>
      %w = memref.load %gamma[%channel] : memref<64xf32>
      %a = memref.load %beta[%channel] : memref<64xf32>
      %biased = arith.addf %v, %b : f32
      %centered = arith.subf %biased, %m : f32
      %normalized = arith.divf %centered, %d : f32
      %weighted = arith.mulf %normalized, %w : f32
      %affine = arith.addf %weighted, %a : f32
      %scaled = arith.mulf %affine, %f40000000 : f32
      memref.store %scaled, %out[%i] : memref<130056192xf32>
    } {kcert.id = "elem"}
    return
  }
}
