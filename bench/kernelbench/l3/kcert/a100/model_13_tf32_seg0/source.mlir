module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s5: memref<1xi64>, %s6: memref<268435456xf32>, %s3: memref<32xf32>, %s4: memref<32xf32>, %s0: memref<32xf32>, %s1: memref<32xf32>, %s2: memref<2048xf32>, %s12: memref<134217728xf32>) {
    %c1 = arith.constant 1 : index
    %c32 = arith.constant 32 : index
    %c268435456 = arith.constant 268435456 : index
    %c8192 = arith.constant 8192 : index
    %ws_bn_65536_a_s1 = memref.alloc() : memref<65536xf32>
    %ws_bn_65536_b_s1 = memref.alloc() : memref<65536xf32>
    %s9 = memref.alloc() : memref<32xf32>
    %s10 = memref.alloc() : memref<32xf32>
    %ws_bn_32_var_s1 = memref.alloc() : memref<32xf32>
    %s8 = memref.alloc() : memref<268435456xf32>
    %s11 = memref.alloc() : memref<536870912xf32>
    func.call @tensor_op(%s5, %c1) {kcert.stage = "s0_archived_elementwise"} : (memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted(%s6, %ws_bn_65536_a_s1, %ws_bn_65536_b_s1, %c32) {kcert.stage = "s1_archived_bn_stats_0"} : (memref<268435456xf32>, memref<65536xf32>, memref<65536xf32>, index) -> ()
    func.call @bn_reduce_shifted(%s6, %ws_bn_65536_a_s1, %ws_bn_65536_b_s1, %s9, %s10, %ws_bn_32_var_s1, %c32) {kcert.stage = "s1_archived_bn_stats_1"} : (memref<268435456xf32>, memref<65536xf32>, memref<65536xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, index) -> ()
    func.call @bn_update(%s3, %s4, %s9, %ws_bn_32_var_s1, %c32) {kcert.stage = "s1_archived_bn_stats_2"} : (memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, index) -> ()
    func.call @bn_apply(%s6, %s9, %s10, %s0, %s1, %s8, %c268435456) {kcert.stage = "s2_archived_bn_apply"} : (memref<268435456xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<268435456xf32>, index) -> ()
    func.call @conv2d(%s8, %s2, %s11, %c8192) {kcert.stage = "s4_archived_conv_tf32"} : (memref<268435456xf32>, memref<2048xf32>, memref<536870912xf32>, index) -> ()
    func.call @pool(%s11, %s12, %c8192) {kcert.stage = "s5_archived_pool"} : (memref<536870912xf32>, memref<134217728xf32>, index) -> ()
    return
  }

  func.func @tensor_op(%buf0: memref<1xi64>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %scalar = arith.constant 1 : i64
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<1xi64>
      %r = arith.addi %x0, %scalar : i64
      memref.store %r, %buf0[%i] : memref<1xi64>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_partials_shifted(%x: memref<268435456xf32>, %partial: memref<65536xf32>, %partial2: memref<65536xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 65536 : index
    %chw = arith.constant 2097152 : index
    %chunk = arith.constant 1024 : index
    %chunks = arith.constant 2048 : index
    %per_plane = arith.constant 16 : index
    %two = arith.constant 2 : index
    %three = arith.constant 3 : index
    %four = arith.constant 4 : index
    %hw4 = arith.constant 16384 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<268435456xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_q = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_q, %hw4 : index
          %p_r4 = arith.remui %p_q, %hw4 : index
          %p_r = arith.muli %p_r4, %four : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a0 = arith.addi %p_pb, %p_r : index
          %p_a1 = arith.addi %p_a0, %one : index
          %p_a2 = arith.addi %p_a0, %two : index
          %p_a3 = arith.addi %p_a0, %three : index
          %p_v0 = memref.load %x[%p_a0] : memref<268435456xf32>
          %p_v1 = memref.load %x[%p_a1] : memref<268435456xf32>
          %p_v2 = memref.load %x[%p_a2] : memref<268435456xf32>
          %p_v3 = memref.load %x[%p_a3] : memref<268435456xf32>
          %p_d0 = arith.subf %p_v0, %center : f32
          %p_p0 = arith.mulf %p_d0, %p_d0 : f32
          %p_s0 = arith.addf %acc, %p_d0 : f32
          %p_t0 = arith.addf %acc2, %p_p0 : f32
          %p_d1 = arith.subf %p_v1, %center : f32
          %p_p1 = arith.mulf %p_d1, %p_d1 : f32
          %p_s1 = arith.addf %p_s0, %p_d1 : f32
          %p_t1 = arith.addf %p_t0, %p_p1 : f32
          %p_d2 = arith.subf %p_v2, %center : f32
          %p_p2 = arith.mulf %p_d2, %p_d2 : f32
          %p_s2 = arith.addf %p_s1, %p_d2 : f32
          %p_t2 = arith.addf %p_t1, %p_p2 : f32
          %p_d3 = arith.subf %p_v3, %center : f32
          %p_p3 = arith.mulf %p_d3, %p_d3 : f32
          %p_next = arith.addf %p_s2, %p_d3 : f32
          %p_next2 = arith.addf %p_t2, %p_p3 : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<65536xf32>
        memref.store %t2, %partial2[%out_index] : memref<65536xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted(%x: memref<268435456xf32>, %partial: memref<65536xf32>, %partial2: memref<65536xf32>, %save_mean: memref<32xf32>, %save_invstd: memref<32xf32>, %variance: memref<32xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 2048 : index
    %hw = arith.constant 65536 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x4B000000 : f32
    %fdegrees = arith.constant 0x4AFFFFFE : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %row_base = arith.muli %channel, %chunks : index
      scf.for %slot = %zero to %one step %one {
        %plane = arith.muli %channel, %hw : index
        %shift = memref.load %x[%plane] : memref<268435456xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<65536xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<65536xf32>
          %r_next2 = arith.addf %acc2, %r_v2 : f32
          scf.yield %r_next, %r_next2 : f32, f32
        } {kcert.id = "k"}
        %m1 = arith.divf %u, %fcount : f32
        %second = arith.divf %u2, %fcount : f32
        %square = arith.mulf %m1, %m1 : f32
        %raw = arith.subf %second, %square : f32
        %nonpositive = arith.cmpf ole, %raw, %fzero : f32
        %var = arith.select %nonpositive, %fzero, %raw : f32
        %mean = arith.addf %shift, %m1 : f32
        %shifted = arith.addf %var, %feps : f32
        %root = math.sqrt %shifted : f32
        %invstd = arith.divf %fone, %root : f32
        %slot_index = arith.addi %channel, %slot : index
        memref.store %mean, %save_mean[%slot_index] : memref<32xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<32xf32>
        memref.store %var, %variance[%slot_index] : memref<32xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_update(%running_mean: memref<32xf32>, %running_var: memref<32xf32>, %save_mean: memref<32xf32>, %variance: memref<32xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x4B000000 : f32
    %fdegrees = arith.constant 0x4AFFFFFE : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %i = %zero to %count step %one {
      %var = memref.load %variance[%i] : memref<32xf32>
      %mean = memref.load %save_mean[%i] : memref<32xf32>
      %total_var = arith.mulf %var, %fcount : f32
      %unbiased = arith.divf %total_var, %fdegrees : f32
      %old_mean = memref.load %running_mean[%i] : memref<32xf32>
      %kept_mean = arith.mulf %old_mean, %fkeep : f32
      %moved_mean = arith.mulf %mean, %fmomentum : f32
      %new_mean = arith.addf %kept_mean, %moved_mean : f32
      memref.store %new_mean, %running_mean[%i] : memref<32xf32>
      %old_var = memref.load %running_var[%i] : memref<32xf32>
      %kept_var = arith.mulf %old_var, %fkeep : f32
      %moved_var = arith.mulf %unbiased, %fmomentum : f32
      %new_var = arith.addf %kept_var, %moved_var : f32
      memref.store %new_var, %running_var[%i] : memref<32xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_apply(%x: memref<268435456xf32>, %save_mean: memref<32xf32>, %save_invstd: memref<32xf32>, %weight: memref<32xf32>, %bias: memref<32xf32>, %y: memref<268435456xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 65536 : index
    %channels = arith.constant 32 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<268435456xf32>
      %mean = memref.load %save_mean[%channel] : memref<32xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<32xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<32xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<32xf32>
      %affine = arith.addf %scaled, %b : f32
      %t0_r_p = arith.cmpf ole, %affine, %k0_f0 : f32
      %tail0 = arith.select %t0_r_p, %k0_f0, %affine : f32
      memref.store %tail0, %y[%i] : memref<268435456xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d(%input: memref<268435456xf32>, %weight: memref<2048xf32>, %output: memref<536870912xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 65536 : index
    %batch_stride = arith.constant 2097152 : index
    %out_length = arith.constant 65536 : index
    %terms = arith.constant 32 : index
    %taps = arith.constant 1 : index
    %kernel_w = arith.constant 1 : index
    %out_w = arith.constant 256 : index
    %stride_h = arith.constant 256 : index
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
          %x = memref.load %input[%address] : memref<268435456xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<2048xf32>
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
        memref.store %sum, %output[%out_index] : memref<536870912xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @pool(%input: memref<536870912xf32>, %output: memref<134217728xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %height = arith.constant 256 : index
    %width = arith.constant 256 : index
    %plane = arith.constant 65536 : index
    %outputs = arith.constant 16384 : index
    %inner = arith.constant 16384 : index
    %outer_pitch = arith.constant 65536 : index
    %output_width = arith.constant 128 : index
    %window_width = arith.constant 2 : index
    %window_count = arith.constant 4 : index
    %stride_h = arith.constant 2 : index
    %stride_w = arith.constant 2 : index
    %dilation_h = arith.constant 1 : index
    %dilation_w = arith.constant 1 : index
    %zero_float = arith.constant 0x00000000 : f32
    %divisor = arith.constant 0x40800000 : f32
    scf.for %outer = %zero to %count step %one {
      %base = arith.muli %outer, %outer_pitch : index
      %out_base = arith.muli %outer, %inner : index
      scf.for %position = %zero to %inner step %one {
        %sum = scf.for %lane = %zero to %window_count step %one iter_args(%acc = %zero_float) -> (f32) {
          %row = arith.divui %position, %output_width : index
          %column = arith.remui %position, %output_width : index
          %lane_row = arith.divui %lane, %window_width : index
          %lane_column = arith.remui %lane, %window_width : index
          %start_h = arith.muli %row, %stride_h : index
          %start_w = arith.muli %column, %stride_w : index
          %offset_h = arith.muli %lane_row, %dilation_h : index
          %offset_w = arith.muli %lane_column, %dilation_w : index
          %y = arith.addi %start_h, %offset_h : index
          %x = arith.addi %start_w, %offset_w : index
          %row_base = arith.muli %y, %width : index
          %local = arith.addi %row_base, %x : index
          %address = arith.addi %base, %local : index
          %loaded = memref.load %input[%address] : memref<536870912xf32>
          %next = arith.addf %acc, %loaded : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %result = arith.divf %sum, %divisor : f32
        %out_index = arith.addi %out_base, %position : index
        memref.store %result, %output[%out_index] : memref<134217728xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
