module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s18: memref<1505280xf32>, %s0: memref<1728xf32>, %s11: memref<1xi64>, %s9: memref<64xf32>, %s10: memref<64xf32>, %s1: memref<64xf32>, %s2: memref<64xf32>, %s3: memref<36864xf32>, %s14: memref<1xi64>, %s12: memref<64xf32>, %s13: memref<64xf32>, %s4: memref<64xf32>, %s5: memref<64xf32>, %s26: memref<32112640xf32>, %s6: memref<192xf32>, %s17: memref<1xi64>, %s15: memref<64xf32>, %s16: memref<64xf32>, %s7: memref<64xf32>, %s8: memref<64xf32>) {
    %c1532280 = arith.constant 1532280 : index
    %c640 = arith.constant 640 : index
    %c1 = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c32112640 = arith.constant 32112640 : index
    %c36864 = arith.constant 36864 : index
    %c0 = arith.constant 0 : index
    %c320 = arith.constant 320 : index
    %c18432 = arith.constant 18432 : index
    %c16056320 = arith.constant 16056320 : index
    %ws_conv_pad_1532280_s0 = memref.alloc() : memref<1532280xf32>
    %s19 = memref.alloc() : memref<32112640xf32>
    %ws_bn_65536_a_s2 = memref.alloc() : memref<65536xf32>
    %ws_bn_65536_b_s2 = memref.alloc() : memref<65536xf32>
    %s22 = memref.alloc() : memref<64xf32>
    %s23 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s2 = memref.alloc() : memref<64xf32>
    %s21 = memref.alloc() : memref<32112640xf32>
    %ws_conv_wgw_36864_s5 = memref.alloc() : memref<36864xf32>
    %ws_conv_wgy_32112640_s5 = memref.alloc() : memref<32112640xf32>
    %s24 = memref.alloc() : memref<32112640xf32>
    %ws_bn_65536_a_s7 = memref.alloc() : memref<65536xf32>
    %ws_bn_65536_b_s7 = memref.alloc() : memref<65536xf32>
    %s27 = memref.alloc() : memref<64xf32>
    %s28 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s7 = memref.alloc() : memref<64xf32>
    %s29 = memref.alloc() : memref<32112640xf32>
    %ws_bn_65536_a_s11 = memref.alloc() : memref<65536xf32>
    %ws_bn_65536_b_s11 = memref.alloc() : memref<65536xf32>
    %s32 = memref.alloc() : memref<64xf32>
    %s33 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s11 = memref.alloc() : memref<64xf32>
    %sv_ws_conv_wgw_36864_s5_0 = memref.subview %ws_conv_wgw_36864_s5[%c0][18432][1] : memref<36864xf32> to memref<18432xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgy_32112640_s5_0 = memref.subview %ws_conv_wgy_32112640_s5[%c0][16056320][1] : memref<32112640xf32> to memref<16056320xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgw_36864_s5_18432 = memref.subview %ws_conv_wgw_36864_s5[%c18432][18432][1] : memref<36864xf32> to memref<18432xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgy_32112640_s5_16056320 = memref.subview %ws_conv_wgy_32112640_s5[%c16056320][16056320][1] : memref<32112640xf32> to memref<16056320xf32, strided<[1], offset: ?>>
    func.call @conv_pad(%s18, %ws_conv_pad_1532280_s0, %c1532280) {kcert.stage = "s0_archived_conv_direct_0"} : (memref<1505280xf32>, memref<1532280xf32>, index) -> ()
    func.call @conv2d(%ws_conv_pad_1532280_s0, %s0, %s19, %c640) {kcert.stage = "s0_archived_conv_direct_1"} : (memref<1532280xf32>, memref<1728xf32>, memref<32112640xf32>, index) -> ()
    func.call @tensor_op(%s11, %c1) {kcert.stage = "s1_archived_elementwise"} : (memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted(%s19, %ws_bn_65536_a_s2, %ws_bn_65536_b_s2, %c64) {kcert.stage = "s2_archived_bn_stats_0"} : (memref<32112640xf32>, memref<65536xf32>, memref<65536xf32>, index) -> ()
    func.call @bn_reduce_shifted(%s19, %ws_bn_65536_a_s2, %ws_bn_65536_b_s2, %s22, %s23, %ws_bn_64_var_s2, %c64) {kcert.stage = "s2_archived_bn_stats_1"} : (memref<32112640xf32>, memref<65536xf32>, memref<65536xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_update(%s9, %s10, %s22, %ws_bn_64_var_s2, %c64) {kcert.stage = "s2_archived_bn_stats_2"} : (memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply(%s19, %s22, %s23, %s1, %s2, %s21, %c32112640) {kcert.stage = "s3_archived_bn_apply"} : (memref<32112640xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<32112640xf32>, index) -> ()
    func.call @conv_winograd_weight(%s3, %ws_conv_wgw_36864_s5, %c36864) {kcert.stage = "s5_archived_conv_winograd_0"} : (memref<36864xf32>, memref<36864xf32>, index) -> ()
    func.call @conv_transpose2d_winograd(%s21, %sv_ws_conv_wgw_36864_s5_0, %sv_ws_conv_wgy_32112640_s5_0, %c320) {kcert.stage = "s5_archived_conv_winograd_1"} : (memref<32112640xf32>, memref<18432xf32, strided<[1], offset: ?>>, memref<16056320xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @conv_transpose2d_winograd(%s21, %sv_ws_conv_wgw_36864_s5_18432, %sv_ws_conv_wgy_32112640_s5_16056320, %c320) {kcert.stage = "s5_archived_conv_winograd_2"} : (memref<32112640xf32>, memref<18432xf32, strided<[1], offset: ?>>, memref<16056320xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @conv_winograd_gather(%ws_conv_wgy_32112640_s5, %s24, %c32112640) {kcert.stage = "s5_archived_conv_winograd_3"} : (memref<32112640xf32>, memref<32112640xf32>, index) -> ()
    func.call @tensor_op(%s14, %c1) {kcert.stage = "s6_archived_elementwise"} : (memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted(%s24, %ws_bn_65536_a_s7, %ws_bn_65536_b_s7, %c64) {kcert.stage = "s7_archived_bn_stats_0"} : (memref<32112640xf32>, memref<65536xf32>, memref<65536xf32>, index) -> ()
    func.call @bn_reduce_shifted(%s24, %ws_bn_65536_a_s7, %ws_bn_65536_b_s7, %s27, %s28, %ws_bn_64_var_s7, %c64) {kcert.stage = "s7_archived_bn_stats_1"} : (memref<32112640xf32>, memref<65536xf32>, memref<65536xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_update(%s12, %s13, %s27, %ws_bn_64_var_s7, %c64) {kcert.stage = "s7_archived_bn_stats_2"} : (memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply_0(%s24, %s27, %s28, %s4, %s5, %s26, %c32112640) {kcert.stage = "s8_archived_bn_apply"} : (memref<32112640xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<32112640xf32>, index) -> ()
    func.call @conv2d_0(%s18, %s6, %s29, %c640) {kcert.stage = "s9_archived_conv_direct"} : (memref<1505280xf32>, memref<192xf32>, memref<32112640xf32>, index) -> ()
    func.call @tensor_op(%s17, %c1) {kcert.stage = "s10_archived_elementwise"} : (memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted(%s29, %ws_bn_65536_a_s11, %ws_bn_65536_b_s11, %c64) {kcert.stage = "s11_archived_bn_stats_0"} : (memref<32112640xf32>, memref<65536xf32>, memref<65536xf32>, index) -> ()
    func.call @bn_reduce_shifted(%s29, %ws_bn_65536_a_s11, %ws_bn_65536_b_s11, %s32, %s33, %ws_bn_64_var_s11, %c64) {kcert.stage = "s11_archived_bn_stats_1"} : (memref<32112640xf32>, memref<65536xf32>, memref<65536xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_update(%s15, %s16, %s32, %ws_bn_64_var_s11, %c64) {kcert.stage = "s11_archived_bn_stats_2"} : (memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply_1(%s29, %s32, %s33, %s7, %s8, %s26, %c32112640) {kcert.stage = "s12_archived_bn_apply"} : (memref<32112640xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<32112640xf32>, index) -> ()
    return
  }

  func.func @conv_pad(%input: memref<1505280xf32>, %output: memref<1532280xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c51076 = arith.constant 51076 : index
    %c226 = arith.constant 226 : index
    %c1 = arith.constant 1 : index
    %c225 = arith.constant 225 : index
    %c223 = arith.constant 223 : index
    %c224 = arith.constant 224 : index
    %c50176 = arith.constant 50176 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %bc = arith.divui %i, %c51076 : index
      %rest = arith.remui %i, %c51076 : index
      %oh = arith.divui %rest, %c226 : index
      %ow = arith.remui %rest, %c226 : index
      %pc_h = arith.addi %oh, %zero : index
      %lo_h = arith.cmpi uge, %pc_h, %c1 : index
      %hi_h = arith.cmpi ult, %pc_h, %c225 : index
      %in_h = arith.andi %lo_h, %hi_h : i1
      %sh_h = arith.addi %pc_h, %c223 : index
      %ic_h = arith.remui %sh_h, %c224 : index
      %pc_w = arith.addi %ow, %zero : index
      %lo_w = arith.cmpi uge, %pc_w, %c1 : index
      %hi_w = arith.cmpi ult, %pc_w, %c225 : index
      %in_w = arith.andi %lo_w, %hi_w : i1
      %sh_w = arith.addi %pc_w, %c223 : index
      %ic_w = arith.remui %sh_w, %c224 : index
      %inside = arith.andi %in_h, %in_w : i1
      %chan = arith.muli %bc, %c50176 : index
      %rowo = arith.muli %ic_h, %c224 : index
      %a1 = arith.addi %chan, %rowo : index
      %address = arith.addi %a1, %ic_w : index
      %xl = memref.load %input[%address] : memref<1505280xf32>
      %x = arith.select %inside, %xl, %f00000000 : f32
      memref.store %x, %output[%i] : memref<1532280xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d(%input: memref<1532280xf32>, %weight: memref<1728xf32>, %output: memref<32112640xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 51076 : index
    %batch_stride = arith.constant 153228 : index
    %out_length = arith.constant 50176 : index
    %terms = arith.constant 27 : index
    %taps = arith.constant 9 : index
    %kernel_w = arith.constant 3 : index
    %out_w = arith.constant 224 : index
    %stride_h = arith.constant 226 : index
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
          %x = memref.load %input[%address] : memref<1532280xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<1728xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<32112640xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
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

  func.func @bn_reduce_shifted(%x: memref<32112640xf32>, %partial: memref<65536xf32>, %partial2: memref<65536xf32>, %save_mean: memref<64xf32>, %save_invstd: memref<64xf32>, %variance: memref<64xf32>, %count: index) {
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
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_update(%running_mean: memref<64xf32>, %running_var: memref<64xf32>, %save_mean: memref<64xf32>, %variance: memref<64xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x48F50000 : f32
    %fdegrees = arith.constant 0x48F4FFE0 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %i = %zero to %count step %one {
      %var = memref.load %variance[%i] : memref<64xf32>
      %mean = memref.load %save_mean[%i] : memref<64xf32>
      %total_var = arith.mulf %var, %fcount : f32
      %unbiased = arith.divf %total_var, %fdegrees : f32
      %old_mean = memref.load %running_mean[%i] : memref<64xf32>
      %kept_mean = arith.mulf %old_mean, %fkeep : f32
      %moved_mean = arith.mulf %mean, %fmomentum : f32
      %new_mean = arith.addf %kept_mean, %moved_mean : f32
      memref.store %new_mean, %running_mean[%i] : memref<64xf32>
      %old_var = memref.load %running_var[%i] : memref<64xf32>
      %kept_var = arith.mulf %old_var, %fkeep : f32
      %moved_var = arith.mulf %unbiased, %fmomentum : f32
      %new_var = arith.addf %kept_var, %moved_var : f32
      memref.store %new_var, %running_var[%i] : memref<64xf32>
    } {kcert.id = "elem"}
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

  func.func @conv_winograd_weight(%input: memref<36864xf32>, %output: memref<36864xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c32 = arith.constant 32 : index
    %c9 = arith.constant 9 : index
    %c64 = arith.constant 64 : index
    %c8 = arith.constant 8 : index
    scf.for %i = %zero to %count step %one {
      %t = arith.remui %i, %c9 : index
      %r1 = arith.divui %i, %c9 : index
      %o = arith.remui %r1, %c32 : index
      %r2 = arith.divui %r1, %c32 : index
      %icl = arith.remui %r2, %c64 : index
      %s = arith.divui %r2, %c64 : index
      %oc0 = arith.muli %s, %c32 : index
      %oc = arith.addi %oc0, %o : index
      %a0 = arith.muli %oc, %c64 : index
      %a1 = arith.addi %a0, %icl : index
      %a2 = arith.muli %a1, %c9 : index
      %t1 = arith.addi %t, %one : index
      %t8 = arith.muli %t1, %c8 : index
      %ft = arith.remui %t8, %c9 : index
      %src = arith.addi %a2, %ft : index
      %v = memref.load %input[%src] : memref<36864xf32>
      memref.store %v, %output[%i] : memref<36864xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_transpose2d_winograd(%input: memref<32112640xf32>, %weight: memref<18432xf32, strided<[1], offset: ?>>, %output: memref<16056320xf32, strided<[1], offset: ?>>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %two = arith.constant 2 : index
    %three = arith.constant 3 : index
    %out_channels = arith.constant 32 : index
    %in_channels = arith.constant 64 : index
    %plane = arith.constant 50176 : index
    %width = arith.constant 224 : index
    %batch_stride = arith.constant 3211264 : index
    %out_length = arith.constant 50176 : index
    %out_w = arith.constant 224 : index
    %taps = arith.constant 9 : index
    %weight_stride = arith.constant 288 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 224 : index
    %extent_h = arith.constant 224 : index
    %shift_h = arith.constant 223 : index
    %pad_w = arith.constant 1 : index
    %limit_w = arith.constant 224 : index
    %extent_w = arith.constant 224 : index
    %shift_w = arith.constant 223 : index
    %tap4 = arith.constant 4 : index
    %tap5 = arith.constant 5 : index
    %tap6 = arith.constant 6 : index
    %tap7 = arith.constant 7 : index
    %tap8 = arith.constant 8 : index
    %zero_float = arith.constant 0.0 : f32
    %half = arith.constant 0.5 : f32
    scf.for %r = %zero to %rows step %one {
      %batch = arith.divui %r, %out_channels : index
      %channel = arith.remui %r, %out_channels : index
      %base = arith.muli %batch, %batch_stride : index
      %weight_base = arith.muli %channel, %taps : index
      %out_base = arith.muli %r, %out_length : index
      scf.for %position = %zero to %out_length step %one {
        %ow = arith.remui %position, %out_w : index
        %oh = arith.divui %position, %out_w : index
        %th = arith.divui %oh, %two : index
        %h0 = arith.muli %th, %two : index
        %tw = arith.divui %ow, %two : index
        %w0 = arith.muli %tw, %two : index
        %ph0 = arith.addi %h0, %zero : index
        %loh0 = arith.cmpi uge, %ph0, %pad_h : index
        %hih0 = arith.cmpi ule, %ph0, %limit_h : index
        %inh0 = arith.andi %loh0, %hih0 : i1
        %sh0 = arith.addi %ph0, %shift_h : index
        %ch0 = arith.remui %sh0, %extent_h : index
        %oh0 = arith.muli %ch0, %width : index
        %ph1 = arith.addi %h0, %one : index
        %loh1 = arith.cmpi uge, %ph1, %pad_h : index
        %hih1 = arith.cmpi ule, %ph1, %limit_h : index
        %inh1 = arith.andi %loh1, %hih1 : i1
        %sh1 = arith.addi %ph1, %shift_h : index
        %ch1 = arith.remui %sh1, %extent_h : index
        %oh1 = arith.muli %ch1, %width : index
        %ph2 = arith.addi %h0, %two : index
        %loh2 = arith.cmpi uge, %ph2, %pad_h : index
        %hih2 = arith.cmpi ule, %ph2, %limit_h : index
        %inh2 = arith.andi %loh2, %hih2 : i1
        %sh2 = arith.addi %ph2, %shift_h : index
        %ch2 = arith.remui %sh2, %extent_h : index
        %oh2 = arith.muli %ch2, %width : index
        %ph3 = arith.addi %h0, %three : index
        %loh3 = arith.cmpi uge, %ph3, %pad_h : index
        %hih3 = arith.cmpi ule, %ph3, %limit_h : index
        %inh3 = arith.andi %loh3, %hih3 : i1
        %sh3 = arith.addi %ph3, %shift_h : index
        %ch3 = arith.remui %sh3, %extent_h : index
        %oh3 = arith.muli %ch3, %width : index
        %pw0 = arith.addi %w0, %zero : index
        %low0 = arith.cmpi uge, %pw0, %pad_w : index
        %hiw0 = arith.cmpi ule, %pw0, %limit_w : index
        %inw0 = arith.andi %low0, %hiw0 : i1
        %sw0 = arith.addi %pw0, %shift_w : index
        %cw0 = arith.remui %sw0, %extent_w : index
        %pw1 = arith.addi %w0, %one : index
        %low1 = arith.cmpi uge, %pw1, %pad_w : index
        %hiw1 = arith.cmpi ule, %pw1, %limit_w : index
        %inw1 = arith.andi %low1, %hiw1 : i1
        %sw1 = arith.addi %pw1, %shift_w : index
        %cw1 = arith.remui %sw1, %extent_w : index
        %pw2 = arith.addi %w0, %two : index
        %low2 = arith.cmpi uge, %pw2, %pad_w : index
        %hiw2 = arith.cmpi ule, %pw2, %limit_w : index
        %inw2 = arith.andi %low2, %hiw2 : i1
        %sw2 = arith.addi %pw2, %shift_w : index
        %cw2 = arith.remui %sw2, %extent_w : index
        %pw3 = arith.addi %w0, %three : index
        %low3 = arith.cmpi uge, %pw3, %pad_w : index
        %hiw3 = arith.cmpi ule, %pw3, %limit_w : index
        %inw3 = arith.andi %low3, %hiw3 : i1
        %sw3 = arith.addi %pw3, %shift_w : index
        %cw3 = arith.remui %sw3, %extent_w : index
        %in00 = arith.andi %inh0, %inw0 : i1
        %off00 = arith.addi %oh0, %cw0 : index
        %in01 = arith.andi %inh0, %inw1 : i1
        %off01 = arith.addi %oh0, %cw1 : index
        %in02 = arith.andi %inh0, %inw2 : i1
        %off02 = arith.addi %oh0, %cw2 : index
        %in03 = arith.andi %inh0, %inw3 : i1
        %off03 = arith.addi %oh0, %cw3 : index
        %in10 = arith.andi %inh1, %inw0 : i1
        %off10 = arith.addi %oh1, %cw0 : index
        %in11 = arith.andi %inh1, %inw1 : i1
        %off11 = arith.addi %oh1, %cw1 : index
        %in12 = arith.andi %inh1, %inw2 : i1
        %off12 = arith.addi %oh1, %cw2 : index
        %in13 = arith.andi %inh1, %inw3 : i1
        %off13 = arith.addi %oh1, %cw3 : index
        %in20 = arith.andi %inh2, %inw0 : i1
        %off20 = arith.addi %oh2, %cw0 : index
        %in21 = arith.andi %inh2, %inw1 : i1
        %off21 = arith.addi %oh2, %cw1 : index
        %in22 = arith.andi %inh2, %inw2 : i1
        %off22 = arith.addi %oh2, %cw2 : index
        %in23 = arith.andi %inh2, %inw3 : i1
        %off23 = arith.addi %oh2, %cw3 : index
        %in30 = arith.andi %inh3, %inw0 : i1
        %off30 = arith.addi %oh3, %cw0 : index
        %in31 = arith.andi %inh3, %inw1 : i1
        %off31 = arith.addi %oh3, %cw1 : index
        %in32 = arith.andi %inh3, %inw2 : i1
        %off32 = arith.addi %oh3, %cw2 : index
        %in33 = arith.andi %inh3, %inw3 : i1
        %off33 = arith.addi %oh3, %cw3 : index
        %m00, %m01, %m02, %m03, %m10, %m11, %m12, %m13, %m20, %m21, %m22, %m23, %m30, %m31, %m32, %m33 = scf.for %ic = %zero to %in_channels step %one iter_args(%acc00 = %zero_float, %acc01 = %zero_float, %acc02 = %zero_float, %acc03 = %zero_float, %acc10 = %zero_float, %acc11 = %zero_float, %acc12 = %zero_float, %acc13 = %zero_float, %acc20 = %zero_float, %acc21 = %zero_float, %acc22 = %zero_float, %acc23 = %zero_float, %acc30 = %zero_float, %acc31 = %zero_float, %acc32 = %zero_float, %acc33 = %zero_float) -> (f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32) {
          %xr = arith.muli %ic, %plane : index
          %xb = arith.addi %base, %xr : index
          %wr = arith.muli %ic, %weight_stride : index
          %wb = arith.addi %weight_base, %wr : index
          %a00 = arith.addi %xb, %off00 : index
          %l00 = memref.load %input[%a00] : memref<32112640xf32>
          %d00 = arith.select %in00, %l00, %zero_float : f32
          %a01 = arith.addi %xb, %off01 : index
          %l01 = memref.load %input[%a01] : memref<32112640xf32>
          %d01 = arith.select %in01, %l01, %zero_float : f32
          %a02 = arith.addi %xb, %off02 : index
          %l02 = memref.load %input[%a02] : memref<32112640xf32>
          %d02 = arith.select %in02, %l02, %zero_float : f32
          %a03 = arith.addi %xb, %off03 : index
          %l03 = memref.load %input[%a03] : memref<32112640xf32>
          %d03 = arith.select %in03, %l03, %zero_float : f32
          %a10 = arith.addi %xb, %off10 : index
          %l10 = memref.load %input[%a10] : memref<32112640xf32>
          %d10 = arith.select %in10, %l10, %zero_float : f32
          %a11 = arith.addi %xb, %off11 : index
          %l11 = memref.load %input[%a11] : memref<32112640xf32>
          %d11 = arith.select %in11, %l11, %zero_float : f32
          %a12 = arith.addi %xb, %off12 : index
          %l12 = memref.load %input[%a12] : memref<32112640xf32>
          %d12 = arith.select %in12, %l12, %zero_float : f32
          %a13 = arith.addi %xb, %off13 : index
          %l13 = memref.load %input[%a13] : memref<32112640xf32>
          %d13 = arith.select %in13, %l13, %zero_float : f32
          %a20 = arith.addi %xb, %off20 : index
          %l20 = memref.load %input[%a20] : memref<32112640xf32>
          %d20 = arith.select %in20, %l20, %zero_float : f32
          %a21 = arith.addi %xb, %off21 : index
          %l21 = memref.load %input[%a21] : memref<32112640xf32>
          %d21 = arith.select %in21, %l21, %zero_float : f32
          %a22 = arith.addi %xb, %off22 : index
          %l22 = memref.load %input[%a22] : memref<32112640xf32>
          %d22 = arith.select %in22, %l22, %zero_float : f32
          %a23 = arith.addi %xb, %off23 : index
          %l23 = memref.load %input[%a23] : memref<32112640xf32>
          %d23 = arith.select %in23, %l23, %zero_float : f32
          %a30 = arith.addi %xb, %off30 : index
          %l30 = memref.load %input[%a30] : memref<32112640xf32>
          %d30 = arith.select %in30, %l30, %zero_float : f32
          %a31 = arith.addi %xb, %off31 : index
          %l31 = memref.load %input[%a31] : memref<32112640xf32>
          %d31 = arith.select %in31, %l31, %zero_float : f32
          %a32 = arith.addi %xb, %off32 : index
          %l32 = memref.load %input[%a32] : memref<32112640xf32>
          %d32 = arith.select %in32, %l32, %zero_float : f32
          %a33 = arith.addi %xb, %off33 : index
          %l33 = memref.load %input[%a33] : memref<32112640xf32>
          %d33 = arith.select %in33, %l33, %zero_float : f32
          %s00 = arith.subf %d00, %d20 : f32
          %s01 = arith.subf %d01, %d21 : f32
          %s02 = arith.subf %d02, %d22 : f32
          %s03 = arith.subf %d03, %d23 : f32
          %s10 = arith.addf %d10, %d20 : f32
          %s11 = arith.addf %d11, %d21 : f32
          %s12 = arith.addf %d12, %d22 : f32
          %s13 = arith.addf %d13, %d23 : f32
          %s20 = arith.subf %d20, %d10 : f32
          %s21 = arith.subf %d21, %d11 : f32
          %s22 = arith.subf %d22, %d12 : f32
          %s23 = arith.subf %d23, %d13 : f32
          %s30 = arith.subf %d10, %d30 : f32
          %s31 = arith.subf %d11, %d31 : f32
          %s32 = arith.subf %d12, %d32 : f32
          %s33 = arith.subf %d13, %d33 : f32
          %v00 = arith.subf %s00, %s02 : f32
          %v01 = arith.addf %s01, %s02 : f32
          %v02 = arith.subf %s02, %s01 : f32
          %v03 = arith.subf %s01, %s03 : f32
          %v10 = arith.subf %s10, %s12 : f32
          %v11 = arith.addf %s11, %s12 : f32
          %v12 = arith.subf %s12, %s11 : f32
          %v13 = arith.subf %s11, %s13 : f32
          %v20 = arith.subf %s20, %s22 : f32
          %v21 = arith.addf %s21, %s22 : f32
          %v22 = arith.subf %s22, %s21 : f32
          %v23 = arith.subf %s21, %s23 : f32
          %v30 = arith.subf %s30, %s32 : f32
          %v31 = arith.addf %s31, %s32 : f32
          %v32 = arith.subf %s32, %s31 : f32
          %v33 = arith.subf %s31, %s33 : f32
          %ga00 = arith.addi %wb, %tap8 : index
          %g00 = memref.load %weight[%ga00] : memref<18432xf32, strided<[1], offset: ?>>
          %ga01 = arith.addi %wb, %tap7 : index
          %g01 = memref.load %weight[%ga01] : memref<18432xf32, strided<[1], offset: ?>>
          %ga02 = arith.addi %wb, %tap6 : index
          %g02 = memref.load %weight[%ga02] : memref<18432xf32, strided<[1], offset: ?>>
          %ga10 = arith.addi %wb, %tap5 : index
          %g10 = memref.load %weight[%ga10] : memref<18432xf32, strided<[1], offset: ?>>
          %ga11 = arith.addi %wb, %tap4 : index
          %g11 = memref.load %weight[%ga11] : memref<18432xf32, strided<[1], offset: ?>>
          %ga12 = arith.addi %wb, %three : index
          %g12 = memref.load %weight[%ga12] : memref<18432xf32, strided<[1], offset: ?>>
          %ga20 = arith.addi %wb, %two : index
          %g20 = memref.load %weight[%ga20] : memref<18432xf32, strided<[1], offset: ?>>
          %ga21 = arith.addi %wb, %one : index
          %g21 = memref.load %weight[%ga21] : memref<18432xf32, strided<[1], offset: ?>>
          %ga22 = arith.addi %wb, %zero : index
          %g22 = memref.load %weight[%ga22] : memref<18432xf32, strided<[1], offset: ?>>
          %te0 = arith.addf %g00, %g20 : f32
          %tf10 = arith.addf %te0, %g10 : f32
          %t10 = arith.mulf %tf10, %half : f32
          %tf20 = arith.subf %te0, %g10 : f32
          %t20 = arith.mulf %tf20, %half : f32
          %te1 = arith.addf %g01, %g21 : f32
          %tf11 = arith.addf %te1, %g11 : f32
          %t11 = arith.mulf %tf11, %half : f32
          %tf21 = arith.subf %te1, %g11 : f32
          %t21 = arith.mulf %tf21, %half : f32
          %te2 = arith.addf %g02, %g22 : f32
          %tf12 = arith.addf %te2, %g12 : f32
          %t12 = arith.mulf %tf12, %half : f32
          %tf22 = arith.subf %te2, %g12 : f32
          %t22 = arith.mulf %tf22, %half : f32
          %ue0 = arith.addf %g00, %g02 : f32
          %uf01 = arith.addf %ue0, %g01 : f32
          %u01 = arith.mulf %uf01, %half : f32
          %uf02 = arith.subf %ue0, %g01 : f32
          %u02 = arith.mulf %uf02, %half : f32
          %ue1 = arith.addf %t10, %t12 : f32
          %uf11 = arith.addf %ue1, %t11 : f32
          %u11 = arith.mulf %uf11, %half : f32
          %uf12 = arith.subf %ue1, %t11 : f32
          %u12 = arith.mulf %uf12, %half : f32
          %ue2 = arith.addf %t20, %t22 : f32
          %uf21 = arith.addf %ue2, %t21 : f32
          %u21 = arith.mulf %uf21, %half : f32
          %uf22 = arith.subf %ue2, %t21 : f32
          %u22 = arith.mulf %uf22, %half : f32
          %ue3 = arith.addf %g20, %g22 : f32
          %uf31 = arith.addf %ue3, %g21 : f32
          %u31 = arith.mulf %uf31, %half : f32
          %uf32 = arith.subf %ue3, %g21 : f32
          %u32 = arith.mulf %uf32, %half : f32
          %n00 = math.fma %v00, %g00, %acc00 : f32
          %n01 = math.fma %v01, %u01, %acc01 : f32
          %n02 = math.fma %v02, %u02, %acc02 : f32
          %n03 = math.fma %v03, %g02, %acc03 : f32
          %n10 = math.fma %v10, %t10, %acc10 : f32
          %n11 = math.fma %v11, %u11, %acc11 : f32
          %n12 = math.fma %v12, %u12, %acc12 : f32
          %n13 = math.fma %v13, %t12, %acc13 : f32
          %n20 = math.fma %v20, %t20, %acc20 : f32
          %n21 = math.fma %v21, %u21, %acc21 : f32
          %n22 = math.fma %v22, %u22, %acc22 : f32
          %n23 = math.fma %v23, %t22, %acc23 : f32
          %n30 = math.fma %v30, %g20, %acc30 : f32
          %n31 = math.fma %v31, %u31, %acc31 : f32
          %n32 = math.fma %v32, %u32, %acc32 : f32
          %n33 = math.fma %v33, %g22, %acc33 : f32
          scf.yield %n00, %n01, %n02, %n03, %n10, %n11, %n12, %n13, %n20, %n21, %n22, %n23, %n30, %n31, %n32, %n33 : f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32, f32
        } {kcert.id = "k"}
        %r0e0 = arith.addf %m00, %m10 : f32
        %r00 = arith.addf %r0e0, %m20 : f32
        %r1e0 = arith.subf %m10, %m20 : f32
        %r10 = arith.subf %r1e0, %m30 : f32
        %r0e1 = arith.addf %m01, %m11 : f32
        %r01 = arith.addf %r0e1, %m21 : f32
        %r1e1 = arith.subf %m11, %m21 : f32
        %r11 = arith.subf %r1e1, %m31 : f32
        %r0e2 = arith.addf %m02, %m12 : f32
        %r02 = arith.addf %r0e2, %m22 : f32
        %r1e2 = arith.subf %m12, %m22 : f32
        %r12 = arith.subf %r1e2, %m32 : f32
        %r0e3 = arith.addf %m03, %m13 : f32
        %r03 = arith.addf %r0e3, %m23 : f32
        %r1e3 = arith.subf %m13, %m23 : f32
        %r13 = arith.subf %r1e3, %m33 : f32
        %y00e = arith.addf %r00, %r01 : f32
        %y00 = arith.addf %y00e, %r02 : f32
        %y01e = arith.subf %r01, %r02 : f32
        %y01 = arith.subf %y01e, %r03 : f32
        %y10e = arith.addf %r10, %r11 : f32
        %y10 = arith.addf %y10e, %r12 : f32
        %y11e = arith.subf %r11, %r12 : f32
        %y11 = arith.subf %y11e, %r13 : f32
        %pr = arith.remui %oh, %two : index
        %qr = arith.remui %ow, %two : index
        %p0 = arith.cmpi eq, %pr, %zero : index
        %q0 = arith.cmpi eq, %qr, %zero : index
        %yr0 = arith.select %q0, %y00, %y01 : f32
        %yr1 = arith.select %q0, %y10, %y11 : f32
        %y = arith.select %p0, %yr0, %yr1 : f32
        %out_index = arith.addi %out_base, %position : index
        memref.store %y, %output[%out_index] : memref<16056320xf32, strided<[1], offset: ?>>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_winograd_gather(%y: memref<32112640xf32>, %out: memref<32112640xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c224 = arith.constant 224 : index
    %c64 = arith.constant 64 : index
    %c32 = arith.constant 32 : index
    %c320 = arith.constant 320 : index
    %c50176 = arith.constant 50176 : index
    scf.for %i = %zero to %count step %one {
      %ow = arith.remui %i, %c224 : index
      %r1 = arith.divui %i, %c224 : index
      %oh = arith.remui %r1, %c224 : index
      %r2 = arith.divui %r1, %c224 : index
      %channel = arith.remui %r2, %c64 : index
      %b = arith.divui %r2, %c64 : index
      %s = arith.divui %channel, %c32 : index
      %o = arith.remui %channel, %c32 : index
      %q0 = arith.muli %s, %c320 : index
      %q1 = arith.muli %b, %c32 : index
      %q2 = arith.addi %q0, %q1 : index
      %row = arith.addi %q2, %o : index
      %p0 = arith.muli %row, %c50176 : index
      %p1 = arith.muli %oh, %c224 : index
      %p2 = arith.addi %p0, %p1 : index
      %src = arith.addi %p2, %ow : index
      %v = memref.load %y[%src] : memref<32112640xf32>
      memref.store %v, %out[%i] : memref<32112640xf32>
    } {kcert.id = "elem"}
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

  func.func @conv2d_0(%input: memref<1505280xf32>, %weight: memref<192xf32>, %output: memref<32112640xf32>, %rows: index) {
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

  func.func @bn_apply_1(%x: memref<32112640xf32>, %save_mean: memref<64xf32>, %save_invstd: memref<64xf32>, %weight: memref<64xf32>, %bias: memref<64xf32>, %y: memref<32112640xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 50176 : index
    %channels = arith.constant 64 : index
    %k1_f0 = arith.constant 0x00000000 : f32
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
      %other0 = memref.load %y[%i] : memref<32112640xf32>
      %tail0 = arith.addf %other0, %affine : f32
      %t1_r_p = arith.cmpf ole, %tail0, %k1_f0 : f32
      %tail1 = arith.select %t1_r_p, %k1_f0, %tail0 : f32
      memref.store %tail1, %y[%i] : memref<32112640xf32>
    } {kcert.id = "elem"}
    return
  }
}
