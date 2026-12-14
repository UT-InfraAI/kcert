module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s18: memref<1505280xf32>, %s0: memref<1728xf32>, %s11: memref<1xi64>, %s14: memref<1xi64>, %s17: memref<1xi64>, %s9: memref<64xf32>, %s10: memref<64xf32>, %s1: memref<64xf32>, %s2: memref<64xf32>, %s3: memref<36864xf32>, %s12: memref<64xf32>, %s13: memref<64xf32>, %s4: memref<64xf32>, %s5: memref<64xf32>, %s26: memref<32112640xf32>, %s6: memref<192xf32>, %s15: memref<64xf32>, %s16: memref<64xf32>, %s7: memref<64xf32>, %s8: memref<64xf32>) {
    %c640 = arith.constant 640 : index
    %c1 = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c32112640 = arith.constant 32112640 : index
    %c501760 = arith.constant 501760 : index
    %s19 = memref.alloc() : memref<32112640xf32>
    %ws_bn_65536_a_s2 = memref.alloc() : memref<65536xf32>
    %ws_bn_65536_b_s2 = memref.alloc() : memref<65536xf32>
    %s22 = memref.alloc() : memref<64xf32>
    %s23 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s2 = memref.alloc() : memref<64xf32>
    %s21 = memref.alloc() : memref<32112640xf32>
    %ws_conv_wgmma_nhwc_32112640_s5 = memref.alloc() : memref<32112640xf32>
    %ws_conv_wgmma_krsc_36864_s5 = memref.alloc() : memref<36864xf32>
    %s24 = memref.alloc() : memref<32112640xf32>
    %ws_bn_65536_a_s6 = memref.alloc() : memref<65536xf32>
    %ws_bn_65536_b_s6 = memref.alloc() : memref<65536xf32>
    %s27 = memref.alloc() : memref<64xf32>
    %s28 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s6 = memref.alloc() : memref<64xf32>
    %s29 = memref.alloc() : memref<32112640xf32>
    %ws_bn_65536_a_s9 = memref.alloc() : memref<65536xf32>
    %ws_bn_65536_b_s9 = memref.alloc() : memref<65536xf32>
    %s32 = memref.alloc() : memref<64xf32>
    %s33 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s9 = memref.alloc() : memref<64xf32>
    %s31 = memref.alloc() : memref<32112640xf32>
    func.call @conv2d(%s18, %s0, %s19, %c640) {kcert.stage = "s0_archived_conv_tf32"} : (memref<1505280xf32>, memref<1728xf32>, memref<32112640xf32>, index) -> ()
    func.call @tensor_op(%s11, %s14, %s17, %c1) {kcert.stage = "s1_archived_elementwise"} : (memref<1xi64>, memref<1xi64>, memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted(%s19, %ws_bn_65536_a_s2, %ws_bn_65536_b_s2, %c64) {kcert.stage = "s2_archived_bn_stats_0"} : (memref<32112640xf32>, memref<65536xf32>, memref<65536xf32>, index) -> ()
    func.call @bn_reduce_shifted(%s19, %ws_bn_65536_a_s2, %ws_bn_65536_b_s2, %s22, %s23, %ws_bn_64_var_s2, %s9, %s10, %c64) {kcert.stage = "s2_archived_bn_stats_1"} : (memref<32112640xf32>, memref<65536xf32>, memref<65536xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply(%s19, %s22, %s23, %s1, %s2, %s21, %c32112640) {kcert.stage = "s3_archived_bn_apply"} : (memref<32112640xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<32112640xf32>, index) -> ()
    func.call @to_nhwc(%s21, %ws_conv_wgmma_nhwc_32112640_s5, %c501760) {kcert.stage = "s5_archived_conv_wgmma_0"} : (memref<32112640xf32>, memref<32112640xf32>, index) -> ()
    func.call @to_krsc(%s3, %ws_conv_wgmma_krsc_36864_s5) {kcert.stage = "s5_archived_conv_wgmma_1"} : (memref<36864xf32>, memref<36864xf32>) -> ()
    func.call @conv2d_0(%ws_conv_wgmma_nhwc_32112640_s5, %ws_conv_wgmma_krsc_36864_s5, %s24, %c640) {kcert.stage = "s5_archived_conv_wgmma_2"} : (memref<32112640xf32>, memref<36864xf32>, memref<32112640xf32>, index) -> ()
    func.call @bn_partials_shifted(%s24, %ws_bn_65536_a_s6, %ws_bn_65536_b_s6, %c64) {kcert.stage = "s6_archived_bn_stats_0"} : (memref<32112640xf32>, memref<65536xf32>, memref<65536xf32>, index) -> ()
    func.call @bn_reduce_shifted(%s24, %ws_bn_65536_a_s6, %ws_bn_65536_b_s6, %s27, %s28, %ws_bn_64_var_s6, %s12, %s13, %c64) {kcert.stage = "s6_archived_bn_stats_1"} : (memref<32112640xf32>, memref<65536xf32>, memref<65536xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply_0(%s24, %s27, %s28, %s4, %s5, %s26, %c32112640) {kcert.stage = "s7_archived_bn_apply"} : (memref<32112640xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<32112640xf32>, index) -> ()
    func.call @conv2d_1(%s18, %s6, %s29, %c640) {kcert.stage = "s8_archived_conv_direct"} : (memref<1505280xf32>, memref<192xf32>, memref<32112640xf32>, index) -> ()
    func.call @bn_partials_shifted(%s29, %ws_bn_65536_a_s9, %ws_bn_65536_b_s9, %c64) {kcert.stage = "s9_archived_bn_stats_0"} : (memref<32112640xf32>, memref<65536xf32>, memref<65536xf32>, index) -> ()
    func.call @bn_reduce_shifted(%s29, %ws_bn_65536_a_s9, %ws_bn_65536_b_s9, %s32, %s33, %ws_bn_64_var_s9, %s15, %s16, %c64) {kcert.stage = "s9_archived_bn_stats_1"} : (memref<32112640xf32>, memref<65536xf32>, memref<65536xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply_0(%s29, %s32, %s33, %s7, %s8, %s31, %c32112640) {kcert.stage = "s10_archived_bn_apply"} : (memref<32112640xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<32112640xf32>, index) -> ()
    func.call @tensor_op_0(%s26, %s31, %c32112640) {kcert.stage = "s11_archived_elementwise"} : (memref<32112640xf32>, memref<32112640xf32>, index) -> ()
    return
  }

  func.func @conv2d(%input: memref<1505280xf32>, %weight: memref<1728xf32>, %output: memref<32112640xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 50176 : index
    %batch_stride = arith.constant 150528 : index
    %out_length = arith.constant 50176 : index
    %terms = arith.constant 27 : index
    %taps = arith.constant 9 : index
    %kernel_w = arith.constant 3 : index
    %out_w = arith.constant 224 : index
    %stride_h = arith.constant 224 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 224 : index
    %extent_h = arith.constant 224 : index
    %shift_h = arith.constant 223 : index
    %pad_w = arith.constant 1 : index
    %limit_w = arith.constant 224 : index
    %extent_w = arith.constant 224 : index
    %shift_w = arith.constant 223 : index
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
          %padded_h = arith.addi %oh, %kh : index
          %low_h = arith.cmpi uge, %padded_h, %pad_h : index
          %high_h = arith.cmpi ule, %padded_h, %limit_h : index
          %inside_h = arith.andi %low_h, %high_h : i1
          %shifted_h = arith.addi %padded_h, %shift_h : index
          %ch = arith.remui %shifted_h, %extent_h : index
          %padded_w = arith.addi %ow, %kw : index
          %low_w = arith.cmpi uge, %padded_w, %pad_w : index
          %high_w = arith.cmpi ule, %padded_w, %limit_w : index
          %inside_w = arith.andi %low_w, %high_w : i1
          %shifted_w = arith.addi %padded_w, %shift_w : index
          %cw = arith.remui %shifted_w, %extent_w : index
          %inside = arith.andi %inside_h, %inside_w : i1
          %offset_h = arith.muli %ch, %stride_h : index
          %column = arith.addi %offset_h, %cw : index
          %local = arith.addi %row, %column : index
          %address = arith.addi %base, %local : index
          %x = memref.load %input[%address] : memref<1505280xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<1728xf32>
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
          %product = math.fma %wr, %xr, %acc : f32
          %next = arith.select %inside, %product, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<32112640xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op(%buf0: memref<1xi64>, %buf1: memref<1xi64>, %buf2: memref<1xi64>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %scalar0 = arith.constant 1 : i64
    %scalar1 = arith.constant 1 : i64
    %scalar2 = arith.constant 1 : i64
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<1xi64>
      %r0 = arith.addi %x0, %scalar0 : i64
      memref.store %r0, %buf0[%i] : memref<1xi64>
      %x1 = memref.load %buf1[%i] : memref<1xi64>
      %r1 = arith.addi %x1, %scalar1 : i64
      memref.store %r1, %buf1[%i] : memref<1xi64>
      %x2 = memref.load %buf2[%i] : memref<1xi64>
      %r2 = arith.addi %x2, %scalar2 : i64
      memref.store %r2, %buf2[%i] : memref<1xi64>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_partials_shifted(%x: memref<32112640xf32>, %partial: memref<65536xf32>, %partial2: memref<65536xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 50176 : index
    %chw = arith.constant 3211264 : index
    %chunk = arith.constant 490 : index
    %chunks = arith.constant 1024 : index
    %per_plane = arith.constant 102 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<32112640xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<32112640xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<65536xf32>
        memref.store %t2, %partial2[%out_index] : memref<65536xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted(%x: memref<32112640xf32>, %partial: memref<65536xf32>, %partial2: memref<65536xf32>, %save_mean: memref<64xf32>, %save_invstd: memref<64xf32>, %variance: memref<64xf32>, %running_mean: memref<64xf32>, %running_var: memref<64xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 1024 : index
    %hw = arith.constant 50176 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x48F50000 : f32
    %fdegrees = arith.constant 0x48F4FFE0 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %row_base = arith.muli %channel, %chunks : index
      scf.for %slot = %zero to %one step %one {
        %plane = arith.muli %channel, %hw : index
        %shift = memref.load %x[%plane] : memref<32112640xf32>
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
        memref.store %mean, %save_mean[%slot_index] : memref<64xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<64xf32>
        memref.store %var, %variance[%slot_index] : memref<64xf32>
        %total_var = arith.mulf %var, %fcount : f32
        %unbiased = arith.divf %total_var, %fdegrees : f32
        %old_mean = memref.load %running_mean[%slot_index] : memref<64xf32>
        %kept_mean = arith.mulf %old_mean, %fkeep : f32
        %moved_mean = arith.mulf %mean, %fmomentum : f32
        %new_mean = arith.addf %kept_mean, %moved_mean : f32
        memref.store %new_mean, %running_mean[%slot_index] : memref<64xf32>
        %old_var = memref.load %running_var[%slot_index] : memref<64xf32>
        %kept_var = arith.mulf %old_var, %fkeep : f32
        %moved_var = arith.mulf %unbiased, %fmomentum : f32
        %new_var = arith.addf %kept_var, %moved_var : f32
        memref.store %new_var, %running_var[%slot_index] : memref<64xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply(%x: memref<32112640xf32>, %save_mean: memref<64xf32>, %save_invstd: memref<64xf32>, %weight: memref<64xf32>, %bias: memref<64xf32>, %y: memref<32112640xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 50176 : index
    %channels = arith.constant 64 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<32112640xf32>
      %mean = memref.load %save_mean[%channel] : memref<64xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<64xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<64xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<64xf32>
      %affine = arith.addf %scaled, %b : f32
      %t0_r_p = arith.cmpf ole, %affine, %k0_f0 : f32
      %tail0 = arith.select %t0_r_p, %k0_f0, %affine : f32
      memref.store %tail0, %y[%i] : memref<32112640xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @to_nhwc(%input: memref<32112640xf32>, %nhwc: memref<32112640xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %pixels = arith.constant 50176 : index
    %bstride = arith.constant 3211264 : index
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
          %x = memref.load %input[%addr] : memref<32112640xf32>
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
        memref.store %v, %nhwc[%outidx] : memref<32112640xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @to_krsc(%weight: memref<36864xf32>, %krsc: memref<36864xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %count = arith.constant 36864 : index
    %channels = arith.constant 64 : index
    %taps = arith.constant 9 : index
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %rest = arith.divui %i, %channels : index
      %tap = arith.remui %rest, %taps : index
      %oc = arith.divui %rest, %taps : index
      %row0 = arith.muli %oc, %channels : index
      %row = arith.addi %row0, %channel : index
      %base = arith.muli %row, %taps : index
      %index = arith.addi %base, %tap : index
      %w = memref.load %weight[%index] : memref<36864xf32>
      %wb = arith.bitcast %w : f32 to i32
      %wm = arith.andi %wb, %magnitude : i32
      %wn = arith.cmpi ugt, %wm, %infinity : i32
      %wa = arith.addi %wb, %half : i32
      %wk = arith.andi %wa, %keep : i32
      %ws = arith.select %wn, %canonical, %wk : i32
      %wr = arith.bitcast %ws : i32 to f32
      memref.store %wr, %krsc[%i] : memref<36864xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_0(%input: memref<32112640xf32>, %weight: memref<36864xf32>, %output: memref<32112640xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 3211264 : index
    %batch_stride = arith.constant 3211264 : index
    %out_length = arith.constant 50176 : index
    %terms = arith.constant 576 : index
    %taps = arith.constant 576 : index
    %kernel_w = arith.constant 192 : index
    %out_w = arith.constant 224 : index
    %stride_h = arith.constant 14336 : index
    %step_w = arith.constant 64 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 224 : index
    %extent_h = arith.constant 224 : index
    %shift_h = arith.constant 223 : index
    %pad_w = arith.constant 64 : index
    %limit_w = arith.constant 14399 : index
    %extent_w = arith.constant 14336 : index
    %shift_w = arith.constant 14272 : index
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
          %padded_h = arith.addi %oh, %kh : index
          %low_h = arith.cmpi uge, %padded_h, %pad_h : index
          %high_h = arith.cmpi ule, %padded_h, %limit_h : index
          %inside_h = arith.andi %low_h, %high_h : i1
          %shifted_h = arith.addi %padded_h, %shift_h : index
          %ch = arith.remui %shifted_h, %extent_h : index
          %scaled_w = arith.muli %ow, %step_w : index
          %padded_w = arith.addi %scaled_w, %kw : index
          %low_w = arith.cmpi uge, %padded_w, %pad_w : index
          %high_w = arith.cmpi ule, %padded_w, %limit_w : index
          %inside_w = arith.andi %low_w, %high_w : i1
          %shifted_w = arith.addi %padded_w, %shift_w : index
          %cw = arith.remui %shifted_w, %extent_w : index
          %inside = arith.andi %inside_h, %inside_w : i1
          %offset_h = arith.muli %ch, %stride_h : index
          %column = arith.addi %offset_h, %cw : index
          %local = arith.addi %row, %column : index
          %address = arith.addi %base, %local : index
          %x = memref.load %input[%address] : memref<32112640xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<36864xf32>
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
          %product = math.fma %wr, %xr, %acc : f32
          %next = arith.select %inside, %product, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<32112640xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_0(%x: memref<32112640xf32>, %save_mean: memref<64xf32>, %save_invstd: memref<64xf32>, %weight: memref<64xf32>, %bias: memref<64xf32>, %y: memref<32112640xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 50176 : index
    %channels = arith.constant 64 : index
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<32112640xf32>
      %mean = memref.load %save_mean[%channel] : memref<64xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<64xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<64xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<64xf32>
      %affine = arith.addf %scaled, %b : f32
      memref.store %affine, %y[%i] : memref<32112640xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_1(%input: memref<1505280xf32>, %weight: memref<192xf32>, %output: memref<32112640xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 50176 : index
    %batch_stride = arith.constant 150528 : index
    %out_length = arith.constant 50176 : index
    %terms = arith.constant 3 : index
    %taps = arith.constant 1 : index
    %kernel_w = arith.constant 1 : index
    %out_w = arith.constant 224 : index
    %stride_h = arith.constant 224 : index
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
          %x = memref.load %input[%address] : memref<1505280xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<192xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<32112640xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_0(%buf0: memref<32112640xf32>, %buf1: memref<32112640xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<32112640xf32>
      %x1 = memref.load %buf1[%i] : memref<32112640xf32>
      %r = arith.addf %x0, %x1 : f32
      %t0_r_p = arith.cmpf ole, %r, %k0_f0 : f32
      %tail0 = arith.select %t0_r_p, %k0_f0, %r : f32
      memref.store %tail0, %buf0[%i] : memref<32112640xf32>
    } {kcert.id = "elem"}
    return
  }
}
