module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s20: memref<1xi64>, %s36: memref<16056320xf32>, %s18: memref<32xf32>, %s19: memref<32xf32>, %s0: memref<32xf32>, %s1: memref<32xf32>, %s38: memref<16056320xf32>, %s2: memref<9216xf32>, %s23: memref<1xi64>, %s21: memref<64xf32>, %s22: memref<64xf32>, %s3: memref<64xf32>, %s4: memref<64xf32>, %s44: memref<32112640xf32>, %s5: memref<18432xf32>, %s26: memref<1xi64>, %s24: memref<96xf32>, %s25: memref<96xf32>, %s6: memref<96xf32>, %s7: memref<96xf32>, %s50: memref<48168960xf32>, %s8: memref<27648xf32>, %s29: memref<1xi64>, %s27: memref<128xf32>, %s28: memref<128xf32>, %s9: memref<128xf32>, %s10: memref<128xf32>, %s56: memref<64225280xf32>, %s11: memref<36864xf32>, %s32: memref<1xi64>, %s30: memref<160xf32>, %s31: memref<160xf32>, %s12: memref<160xf32>, %s13: memref<160xf32>, %s62: memref<80281600xf32>, %s14: memref<46080xf32>, %s35: memref<1xi64>, %s33: memref<192xf32>, %s34: memref<192xf32>, %s15: memref<192xf32>, %s16: memref<192xf32>, %s68: memref<96337920xf32>, %s17: memref<55296xf32>, %s72: memref<112394240xf32>) {
    %c1 = arith.constant 1 : index
    %c32 = arith.constant 32 : index
    %c16056320 = arith.constant 16056320 : index
    %c320 = arith.constant 320 : index
    %c32112640 = arith.constant 32112640 : index
    %c64 = arith.constant 64 : index
    %c48168960 = arith.constant 48168960 : index
    %c96 = arith.constant 96 : index
    %c64225280 = arith.constant 64225280 : index
    %c128 = arith.constant 128 : index
    %c80281600 = arith.constant 80281600 : index
    %c160 = arith.constant 160 : index
    %c96337920 = arith.constant 96337920 : index
    %c192 = arith.constant 192 : index
    %c112394240 = arith.constant 112394240 : index
    %ws_bn_32768_a_s1 = memref.alloc() : memref<32768xf32>
    %ws_bn_32768_b_s1 = memref.alloc() : memref<32768xf32>
    %s39 = memref.alloc() : memref<32xf32>
    %s40 = memref.alloc() : memref<32xf32>
    %ws_bn_32_var_s1 = memref.alloc() : memref<32xf32>
    %s41 = memref.alloc() : memref<16056320xf32>
    %s42 = memref.alloc() : memref<32112640xf32>
    %ws_bn_65536_a_s7 = memref.alloc() : memref<65536xf32>
    %ws_bn_65536_b_s7 = memref.alloc() : memref<65536xf32>
    %s45 = memref.alloc() : memref<64xf32>
    %s46 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s7 = memref.alloc() : memref<64xf32>
    %s47 = memref.alloc() : memref<16056320xf32>
    %s48 = memref.alloc() : memref<48168960xf32>
    %ws_bn_98304_a_s13 = memref.alloc() : memref<98304xf32>
    %ws_bn_98304_b_s13 = memref.alloc() : memref<98304xf32>
    %s51 = memref.alloc() : memref<96xf32>
    %s52 = memref.alloc() : memref<96xf32>
    %ws_bn_96_var_s13 = memref.alloc() : memref<96xf32>
    %s53 = memref.alloc() : memref<16056320xf32>
    %s54 = memref.alloc() : memref<64225280xf32>
    %ws_bn_32768_a_s19 = memref.alloc() : memref<32768xf32>
    %ws_bn_32768_b_s19 = memref.alloc() : memref<32768xf32>
    %s57 = memref.alloc() : memref<128xf32>
    %s58 = memref.alloc() : memref<128xf32>
    %ws_bn_128_var_s19 = memref.alloc() : memref<128xf32>
    %s59 = memref.alloc() : memref<16056320xf32>
    %s60 = memref.alloc() : memref<80281600xf32>
    %ws_bn_40960_a_s25 = memref.alloc() : memref<40960xf32>
    %ws_bn_40960_b_s25 = memref.alloc() : memref<40960xf32>
    %s63 = memref.alloc() : memref<160xf32>
    %s64 = memref.alloc() : memref<160xf32>
    %ws_bn_160_var_s25 = memref.alloc() : memref<160xf32>
    %s65 = memref.alloc() : memref<16056320xf32>
    %s66 = memref.alloc() : memref<96337920xf32>
    %ws_bn_49152_a_s31 = memref.alloc() : memref<49152xf32>
    %ws_bn_49152_b_s31 = memref.alloc() : memref<49152xf32>
    %s69 = memref.alloc() : memref<192xf32>
    %s70 = memref.alloc() : memref<192xf32>
    %ws_bn_192_var_s31 = memref.alloc() : memref<192xf32>
    %s71 = memref.alloc() : memref<16056320xf32>
    func.call @tensor_op(%s20, %c1) {kcert.stage = "s0_archived_elementwise"} : (memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted(%s36, %ws_bn_32768_a_s1, %ws_bn_32768_b_s1, %c32) {kcert.stage = "s1_archived_bn_stats_0"} : (memref<16056320xf32>, memref<32768xf32>, memref<32768xf32>, index) -> ()
    func.call @bn_reduce_shifted(%s36, %ws_bn_32768_a_s1, %ws_bn_32768_b_s1, %s39, %s40, %ws_bn_32_var_s1, %c32) {kcert.stage = "s1_archived_bn_stats_1"} : (memref<16056320xf32>, memref<32768xf32>, memref<32768xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, index) -> ()
    func.call @bn_update(%s18, %s19, %s39, %ws_bn_32_var_s1, %c32) {kcert.stage = "s1_archived_bn_stats_2"} : (memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, index) -> ()
    func.call @bn_apply(%s36, %s39, %s40, %s0, %s1, %s38, %c16056320) {kcert.stage = "s2_archived_bn_apply"} : (memref<16056320xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<32xf32>, memref<16056320xf32>, index) -> ()
    func.call @conv2d(%s38, %s2, %s41, %c320) {kcert.stage = "s4_archived_conv_tf32"} : (memref<16056320xf32>, memref<9216xf32>, memref<16056320xf32>, index) -> ()
    func.call @cat(%s36, %s41, %s42, %c32112640) {kcert.stage = "s5_archived_cat"} : (memref<16056320xf32>, memref<16056320xf32>, memref<32112640xf32>, index) -> ()
    func.call @tensor_op(%s23, %c1) {kcert.stage = "s6_archived_elementwise"} : (memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted_0(%s42, %ws_bn_65536_a_s7, %ws_bn_65536_b_s7, %c64) {kcert.stage = "s7_archived_bn_stats_0"} : (memref<32112640xf32>, memref<65536xf32>, memref<65536xf32>, index) -> ()
    func.call @bn_reduce_shifted_0(%s42, %ws_bn_65536_a_s7, %ws_bn_65536_b_s7, %s45, %s46, %ws_bn_64_var_s7, %c64) {kcert.stage = "s7_archived_bn_stats_1"} : (memref<32112640xf32>, memref<65536xf32>, memref<65536xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_update_0(%s21, %s22, %s45, %ws_bn_64_var_s7, %c64) {kcert.stage = "s7_archived_bn_stats_2"} : (memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply_0(%s42, %s45, %s46, %s3, %s4, %s44, %c32112640) {kcert.stage = "s8_archived_bn_apply"} : (memref<32112640xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<32112640xf32>, index) -> ()
    func.call @conv2d_0(%s44, %s5, %s47, %c320) {kcert.stage = "s10_archived_conv_tf32"} : (memref<32112640xf32>, memref<18432xf32>, memref<16056320xf32>, index) -> ()
    func.call @cat_0(%s36, %s41, %s47, %s48, %c48168960) {kcert.stage = "s11_archived_cat"} : (memref<16056320xf32>, memref<16056320xf32>, memref<16056320xf32>, memref<48168960xf32>, index) -> ()
    func.call @tensor_op(%s26, %c1) {kcert.stage = "s12_archived_elementwise"} : (memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted_1(%s48, %ws_bn_98304_a_s13, %ws_bn_98304_b_s13, %c96) {kcert.stage = "s13_archived_bn_stats_0"} : (memref<48168960xf32>, memref<98304xf32>, memref<98304xf32>, index) -> ()
    func.call @bn_reduce_shifted_1(%s48, %ws_bn_98304_a_s13, %ws_bn_98304_b_s13, %s51, %s52, %ws_bn_96_var_s13, %c96) {kcert.stage = "s13_archived_bn_stats_1"} : (memref<48168960xf32>, memref<98304xf32>, memref<98304xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, index) -> ()
    func.call @bn_update_1(%s24, %s25, %s51, %ws_bn_96_var_s13, %c96) {kcert.stage = "s13_archived_bn_stats_2"} : (memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, index) -> ()
    func.call @bn_apply_1(%s48, %s51, %s52, %s6, %s7, %s50, %c48168960) {kcert.stage = "s14_archived_bn_apply"} : (memref<48168960xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<96xf32>, memref<48168960xf32>, index) -> ()
    func.call @conv2d_1(%s50, %s8, %s53, %c320) {kcert.stage = "s16_archived_conv_tf32"} : (memref<48168960xf32>, memref<27648xf32>, memref<16056320xf32>, index) -> ()
    func.call @cat_1(%s36, %s41, %s47, %s53, %s54, %c64225280) {kcert.stage = "s17_archived_cat"} : (memref<16056320xf32>, memref<16056320xf32>, memref<16056320xf32>, memref<16056320xf32>, memref<64225280xf32>, index) -> ()
    func.call @tensor_op(%s29, %c1) {kcert.stage = "s18_archived_elementwise"} : (memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted_2(%s54, %ws_bn_32768_a_s19, %ws_bn_32768_b_s19, %c128) {kcert.stage = "s19_archived_bn_stats_0"} : (memref<64225280xf32>, memref<32768xf32>, memref<32768xf32>, index) -> ()
    func.call @bn_reduce_shifted_2(%s54, %ws_bn_32768_a_s19, %ws_bn_32768_b_s19, %s57, %s58, %ws_bn_128_var_s19, %c128) {kcert.stage = "s19_archived_bn_stats_1"} : (memref<64225280xf32>, memref<32768xf32>, memref<32768xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_update_2(%s27, %s28, %s57, %ws_bn_128_var_s19, %c128) {kcert.stage = "s19_archived_bn_stats_2"} : (memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_apply_2(%s54, %s57, %s58, %s9, %s10, %s56, %c64225280) {kcert.stage = "s20_archived_bn_apply"} : (memref<64225280xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<64225280xf32>, index) -> ()
    func.call @conv2d_2(%s56, %s11, %s59, %c320) {kcert.stage = "s22_archived_conv_tf32"} : (memref<64225280xf32>, memref<36864xf32>, memref<16056320xf32>, index) -> ()
    func.call @cat_2(%s36, %s41, %s47, %s53, %s59, %s60, %c80281600) {kcert.stage = "s23_archived_cat"} : (memref<16056320xf32>, memref<16056320xf32>, memref<16056320xf32>, memref<16056320xf32>, memref<16056320xf32>, memref<80281600xf32>, index) -> ()
    func.call @tensor_op(%s32, %c1) {kcert.stage = "s24_archived_elementwise"} : (memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted_3(%s60, %ws_bn_40960_a_s25, %ws_bn_40960_b_s25, %c160) {kcert.stage = "s25_archived_bn_stats_0"} : (memref<80281600xf32>, memref<40960xf32>, memref<40960xf32>, index) -> ()
    func.call @bn_reduce_shifted_3(%s60, %ws_bn_40960_a_s25, %ws_bn_40960_b_s25, %s63, %s64, %ws_bn_160_var_s25, %c160) {kcert.stage = "s25_archived_bn_stats_1"} : (memref<80281600xf32>, memref<40960xf32>, memref<40960xf32>, memref<160xf32>, memref<160xf32>, memref<160xf32>, index) -> ()
    func.call @bn_update_3(%s30, %s31, %s63, %ws_bn_160_var_s25, %c160) {kcert.stage = "s25_archived_bn_stats_2"} : (memref<160xf32>, memref<160xf32>, memref<160xf32>, memref<160xf32>, index) -> ()
    func.call @bn_apply_3(%s60, %s63, %s64, %s12, %s13, %s62, %c80281600) {kcert.stage = "s26_archived_bn_apply"} : (memref<80281600xf32>, memref<160xf32>, memref<160xf32>, memref<160xf32>, memref<160xf32>, memref<80281600xf32>, index) -> ()
    func.call @conv2d_3(%s62, %s14, %s65, %c320) {kcert.stage = "s28_archived_conv_tf32"} : (memref<80281600xf32>, memref<46080xf32>, memref<16056320xf32>, index) -> ()
    func.call @cat_3(%s36, %s41, %s47, %s53, %s59, %s65, %s66, %c96337920) {kcert.stage = "s29_archived_cat"} : (memref<16056320xf32>, memref<16056320xf32>, memref<16056320xf32>, memref<16056320xf32>, memref<16056320xf32>, memref<16056320xf32>, memref<96337920xf32>, index) -> ()
    func.call @tensor_op(%s35, %c1) {kcert.stage = "s30_archived_elementwise"} : (memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted_4(%s66, %ws_bn_49152_a_s31, %ws_bn_49152_b_s31, %c192) {kcert.stage = "s31_archived_bn_stats_0"} : (memref<96337920xf32>, memref<49152xf32>, memref<49152xf32>, index) -> ()
    func.call @bn_reduce_shifted_4(%s66, %ws_bn_49152_a_s31, %ws_bn_49152_b_s31, %s69, %s70, %ws_bn_192_var_s31, %c192) {kcert.stage = "s31_archived_bn_stats_1"} : (memref<96337920xf32>, memref<49152xf32>, memref<49152xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, index) -> ()
    func.call @bn_update_4(%s33, %s34, %s69, %ws_bn_192_var_s31, %c192) {kcert.stage = "s31_archived_bn_stats_2"} : (memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, index) -> ()
    func.call @bn_apply_4(%s66, %s69, %s70, %s15, %s16, %s68, %c96337920) {kcert.stage = "s32_archived_bn_apply"} : (memref<96337920xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<192xf32>, memref<96337920xf32>, index) -> ()
    func.call @conv2d_4(%s68, %s17, %s71, %c320) {kcert.stage = "s34_archived_conv_tf32"} : (memref<96337920xf32>, memref<55296xf32>, memref<16056320xf32>, index) -> ()
    func.call @cat_4(%s36, %s41, %s47, %s53, %s59, %s65, %s71, %s72, %c112394240) {kcert.stage = "s35_archived_cat"} : (memref<16056320xf32>, memref<16056320xf32>, memref<16056320xf32>, memref<16056320xf32>, memref<16056320xf32>, memref<16056320xf32>, memref<16056320xf32>, memref<112394240xf32>, index) -> ()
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

  func.func @bn_partials_shifted(%x: memref<16056320xf32>, %partial: memref<32768xf32>, %partial2: memref<32768xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 50176 : index
    %chw = arith.constant 1605632 : index
    %chunk = arith.constant 490 : index
    %chunks = arith.constant 1024 : index
    %per_plane = arith.constant 102 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<16056320xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<16056320xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<32768xf32>
        memref.store %t2, %partial2[%out_index] : memref<32768xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted(%x: memref<16056320xf32>, %partial: memref<32768xf32>, %partial2: memref<32768xf32>, %save_mean: memref<32xf32>, %save_invstd: memref<32xf32>, %variance: memref<32xf32>, %count: index) {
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
        %shift = memref.load %x[%plane] : memref<16056320xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<32768xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<32768xf32>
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
    %fcount = arith.constant 0x48F50000 : f32
    %fdegrees = arith.constant 0x48F4FFE0 : f32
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

  func.func @bn_apply(%x: memref<16056320xf32>, %save_mean: memref<32xf32>, %save_invstd: memref<32xf32>, %weight: memref<32xf32>, %bias: memref<32xf32>, %y: memref<16056320xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 50176 : index
    %channels = arith.constant 32 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<16056320xf32>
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
      memref.store %tail0, %y[%i] : memref<16056320xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d(%input: memref<16056320xf32>, %weight: memref<9216xf32>, %output: memref<16056320xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 32 : index
    %plane = arith.constant 50176 : index
    %batch_stride = arith.constant 1605632 : index
    %out_length = arith.constant 50176 : index
    %terms = arith.constant 288 : index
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
          %x = memref.load %input[%address] : memref<16056320xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<9216xf32>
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
        memref.store %sum, %output[%out_index] : memref<16056320xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @cat(%in_0: memref<16056320xf32>, %in_1: memref<16056320xf32>, %output: memref<32112640xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c3211264 = arith.constant 3211264 : index
    %c50176 = arith.constant 50176 : index
    %c64 = arith.constant 64 : index
    %c32 = arith.constant 32 : index
    %c1605632 = arith.constant 1605632 : index
    scf.for %i = %zero to %count step %one {
      %q = arith.divui %i, %c3211264 : index
      %cr = arith.divui %i, %c50176 : index
      %c = arith.remui %cr, %c64 : index
      %r = arith.remui %i, %c50176 : index
      %sh0 = arith.addi %c, %zero : index
      %lc0 = arith.remui %sh0, %c32 : index
      %cb0 = arith.muli %lc0, %c50176 : index
      %qb0 = arith.muli %q, %c1605632 : index
      %ab0 = arith.addi %qb0, %cb0 : index
      %ad0 = arith.addi %ab0, %r : index
      %x0 = memref.load %in_0[%ad0] : memref<16056320xf32>
      %sh1 = arith.addi %c, %zero : index
      %lc1 = arith.remui %sh1, %c32 : index
      %cb1 = arith.muli %lc1, %c50176 : index
      %qb1 = arith.muli %q, %c1605632 : index
      %ab1 = arith.addi %qb1, %cb1 : index
      %ad1 = arith.addi %ab1, %r : index
      %x1 = memref.load %in_1[%ad1] : memref<16056320xf32>
      %lt0 = arith.cmpi ult, %c, %c32 : index
      %v0 = arith.select %lt0, %x0, %x1 : f32
      memref.store %v0, %output[%i] : memref<32112640xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_partials_shifted_0(%x: memref<32112640xf32>, %partial: memref<65536xf32>, %partial2: memref<65536xf32>, %count: index) {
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

  func.func @bn_reduce_shifted_0(%x: memref<32112640xf32>, %partial: memref<65536xf32>, %partial2: memref<65536xf32>, %save_mean: memref<64xf32>, %save_invstd: memref<64xf32>, %variance: memref<64xf32>, %count: index) {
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

  func.func @bn_update_0(%running_mean: memref<64xf32>, %running_var: memref<64xf32>, %save_mean: memref<64xf32>, %variance: memref<64xf32>, %count: index) {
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

  func.func @bn_apply_0(%x: memref<32112640xf32>, %save_mean: memref<64xf32>, %save_invstd: memref<64xf32>, %weight: memref<64xf32>, %bias: memref<64xf32>, %y: memref<32112640xf32>, %count: index) {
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

  func.func @conv2d_0(%input: memref<32112640xf32>, %weight: memref<18432xf32>, %output: memref<16056320xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 32 : index
    %plane = arith.constant 50176 : index
    %batch_stride = arith.constant 3211264 : index
    %out_length = arith.constant 50176 : index
    %terms = arith.constant 576 : index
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
          %x = memref.load %input[%address] : memref<32112640xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<18432xf32>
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
        memref.store %sum, %output[%out_index] : memref<16056320xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @cat_0(%in_0: memref<16056320xf32>, %in_1: memref<16056320xf32>, %in_2: memref<16056320xf32>, %output: memref<48168960xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4816896 = arith.constant 4816896 : index
    %c50176 = arith.constant 50176 : index
    %c96 = arith.constant 96 : index
    %c32 = arith.constant 32 : index
    %c1605632 = arith.constant 1605632 : index
    %c64 = arith.constant 64 : index
    scf.for %i = %zero to %count step %one {
      %q = arith.divui %i, %c4816896 : index
      %cr = arith.divui %i, %c50176 : index
      %c = arith.remui %cr, %c96 : index
      %r = arith.remui %i, %c50176 : index
      %sh0 = arith.addi %c, %zero : index
      %lc0 = arith.remui %sh0, %c32 : index
      %cb0 = arith.muli %lc0, %c50176 : index
      %qb0 = arith.muli %q, %c1605632 : index
      %ab0 = arith.addi %qb0, %cb0 : index
      %ad0 = arith.addi %ab0, %r : index
      %x0 = memref.load %in_0[%ad0] : memref<16056320xf32>
      %sh1 = arith.addi %c, %zero : index
      %lc1 = arith.remui %sh1, %c32 : index
      %cb1 = arith.muli %lc1, %c50176 : index
      %qb1 = arith.muli %q, %c1605632 : index
      %ab1 = arith.addi %qb1, %cb1 : index
      %ad1 = arith.addi %ab1, %r : index
      %x1 = memref.load %in_1[%ad1] : memref<16056320xf32>
      %sh2 = arith.addi %c, %zero : index
      %lc2 = arith.remui %sh2, %c32 : index
      %cb2 = arith.muli %lc2, %c50176 : index
      %qb2 = arith.muli %q, %c1605632 : index
      %ab2 = arith.addi %qb2, %cb2 : index
      %ad2 = arith.addi %ab2, %r : index
      %x2 = memref.load %in_2[%ad2] : memref<16056320xf32>
      %lt1 = arith.cmpi ult, %c, %c64 : index
      %v1 = arith.select %lt1, %x1, %x2 : f32
      %lt0 = arith.cmpi ult, %c, %c32 : index
      %v0 = arith.select %lt0, %x0, %v1 : f32
      memref.store %v0, %output[%i] : memref<48168960xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_partials_shifted_1(%x: memref<48168960xf32>, %partial: memref<98304xf32>, %partial2: memref<98304xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 50176 : index
    %chw = arith.constant 4816896 : index
    %chunk = arith.constant 490 : index
    %chunks = arith.constant 1024 : index
    %per_plane = arith.constant 102 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<48168960xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<48168960xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<98304xf32>
        memref.store %t2, %partial2[%out_index] : memref<98304xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_1(%x: memref<48168960xf32>, %partial: memref<98304xf32>, %partial2: memref<98304xf32>, %save_mean: memref<96xf32>, %save_invstd: memref<96xf32>, %variance: memref<96xf32>, %count: index) {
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
        %shift = memref.load %x[%plane] : memref<48168960xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<98304xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<98304xf32>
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
        memref.store %mean, %save_mean[%slot_index] : memref<96xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<96xf32>
        memref.store %var, %variance[%slot_index] : memref<96xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_update_1(%running_mean: memref<96xf32>, %running_var: memref<96xf32>, %save_mean: memref<96xf32>, %variance: memref<96xf32>, %count: index) {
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
      %var = memref.load %variance[%i] : memref<96xf32>
      %mean = memref.load %save_mean[%i] : memref<96xf32>
      %total_var = arith.mulf %var, %fcount : f32
      %unbiased = arith.divf %total_var, %fdegrees : f32
      %old_mean = memref.load %running_mean[%i] : memref<96xf32>
      %kept_mean = arith.mulf %old_mean, %fkeep : f32
      %moved_mean = arith.mulf %mean, %fmomentum : f32
      %new_mean = arith.addf %kept_mean, %moved_mean : f32
      memref.store %new_mean, %running_mean[%i] : memref<96xf32>
      %old_var = memref.load %running_var[%i] : memref<96xf32>
      %kept_var = arith.mulf %old_var, %fkeep : f32
      %moved_var = arith.mulf %unbiased, %fmomentum : f32
      %new_var = arith.addf %kept_var, %moved_var : f32
      memref.store %new_var, %running_var[%i] : memref<96xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_apply_1(%x: memref<48168960xf32>, %save_mean: memref<96xf32>, %save_invstd: memref<96xf32>, %weight: memref<96xf32>, %bias: memref<96xf32>, %y: memref<48168960xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 50176 : index
    %channels = arith.constant 96 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<48168960xf32>
      %mean = memref.load %save_mean[%channel] : memref<96xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<96xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<96xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<96xf32>
      %affine = arith.addf %scaled, %b : f32
      %t0_r_p = arith.cmpf ole, %affine, %k0_f0 : f32
      %tail0 = arith.select %t0_r_p, %k0_f0, %affine : f32
      memref.store %tail0, %y[%i] : memref<48168960xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_1(%input: memref<48168960xf32>, %weight: memref<27648xf32>, %output: memref<16056320xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 32 : index
    %plane = arith.constant 50176 : index
    %batch_stride = arith.constant 4816896 : index
    %out_length = arith.constant 50176 : index
    %terms = arith.constant 864 : index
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
          %x = memref.load %input[%address] : memref<48168960xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<27648xf32>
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
        memref.store %sum, %output[%out_index] : memref<16056320xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @cat_1(%in_0: memref<16056320xf32>, %in_1: memref<16056320xf32>, %in_2: memref<16056320xf32>, %in_3: memref<16056320xf32>, %output: memref<64225280xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c6422528 = arith.constant 6422528 : index
    %c50176 = arith.constant 50176 : index
    %c128 = arith.constant 128 : index
    %c32 = arith.constant 32 : index
    %c1605632 = arith.constant 1605632 : index
    %c96 = arith.constant 96 : index
    %c64 = arith.constant 64 : index
    scf.for %i = %zero to %count step %one {
      %q = arith.divui %i, %c6422528 : index
      %cr = arith.divui %i, %c50176 : index
      %c = arith.remui %cr, %c128 : index
      %r = arith.remui %i, %c50176 : index
      %sh0 = arith.addi %c, %zero : index
      %lc0 = arith.remui %sh0, %c32 : index
      %cb0 = arith.muli %lc0, %c50176 : index
      %qb0 = arith.muli %q, %c1605632 : index
      %ab0 = arith.addi %qb0, %cb0 : index
      %ad0 = arith.addi %ab0, %r : index
      %x0 = memref.load %in_0[%ad0] : memref<16056320xf32>
      %sh1 = arith.addi %c, %zero : index
      %lc1 = arith.remui %sh1, %c32 : index
      %cb1 = arith.muli %lc1, %c50176 : index
      %qb1 = arith.muli %q, %c1605632 : index
      %ab1 = arith.addi %qb1, %cb1 : index
      %ad1 = arith.addi %ab1, %r : index
      %x1 = memref.load %in_1[%ad1] : memref<16056320xf32>
      %sh2 = arith.addi %c, %zero : index
      %lc2 = arith.remui %sh2, %c32 : index
      %cb2 = arith.muli %lc2, %c50176 : index
      %qb2 = arith.muli %q, %c1605632 : index
      %ab2 = arith.addi %qb2, %cb2 : index
      %ad2 = arith.addi %ab2, %r : index
      %x2 = memref.load %in_2[%ad2] : memref<16056320xf32>
      %sh3 = arith.addi %c, %zero : index
      %lc3 = arith.remui %sh3, %c32 : index
      %cb3 = arith.muli %lc3, %c50176 : index
      %qb3 = arith.muli %q, %c1605632 : index
      %ab3 = arith.addi %qb3, %cb3 : index
      %ad3 = arith.addi %ab3, %r : index
      %x3 = memref.load %in_3[%ad3] : memref<16056320xf32>
      %lt2 = arith.cmpi ult, %c, %c96 : index
      %v2 = arith.select %lt2, %x2, %x3 : f32
      %lt1 = arith.cmpi ult, %c, %c64 : index
      %v1 = arith.select %lt1, %x1, %v2 : f32
      %lt0 = arith.cmpi ult, %c, %c32 : index
      %v0 = arith.select %lt0, %x0, %v1 : f32
      memref.store %v0, %output[%i] : memref<64225280xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_partials_shifted_2(%x: memref<64225280xf32>, %partial: memref<32768xf32>, %partial2: memref<32768xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 50176 : index
    %chw = arith.constant 6422528 : index
    %chunk = arith.constant 1960 : index
    %chunks = arith.constant 256 : index
    %per_plane = arith.constant 25 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<64225280xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<64225280xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<32768xf32>
        memref.store %t2, %partial2[%out_index] : memref<32768xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_2(%x: memref<64225280xf32>, %partial: memref<32768xf32>, %partial2: memref<32768xf32>, %save_mean: memref<128xf32>, %save_invstd: memref<128xf32>, %variance: memref<128xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 256 : index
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
        %shift = memref.load %x[%plane] : memref<64225280xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<32768xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<32768xf32>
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
        memref.store %mean, %save_mean[%slot_index] : memref<128xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<128xf32>
        memref.store %var, %variance[%slot_index] : memref<128xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_update_2(%running_mean: memref<128xf32>, %running_var: memref<128xf32>, %save_mean: memref<128xf32>, %variance: memref<128xf32>, %count: index) {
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
      %var = memref.load %variance[%i] : memref<128xf32>
      %mean = memref.load %save_mean[%i] : memref<128xf32>
      %total_var = arith.mulf %var, %fcount : f32
      %unbiased = arith.divf %total_var, %fdegrees : f32
      %old_mean = memref.load %running_mean[%i] : memref<128xf32>
      %kept_mean = arith.mulf %old_mean, %fkeep : f32
      %moved_mean = arith.mulf %mean, %fmomentum : f32
      %new_mean = arith.addf %kept_mean, %moved_mean : f32
      memref.store %new_mean, %running_mean[%i] : memref<128xf32>
      %old_var = memref.load %running_var[%i] : memref<128xf32>
      %kept_var = arith.mulf %old_var, %fkeep : f32
      %moved_var = arith.mulf %unbiased, %fmomentum : f32
      %new_var = arith.addf %kept_var, %moved_var : f32
      memref.store %new_var, %running_var[%i] : memref<128xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_apply_2(%x: memref<64225280xf32>, %save_mean: memref<128xf32>, %save_invstd: memref<128xf32>, %weight: memref<128xf32>, %bias: memref<128xf32>, %y: memref<64225280xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 50176 : index
    %channels = arith.constant 128 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<64225280xf32>
      %mean = memref.load %save_mean[%channel] : memref<128xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<128xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<128xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<128xf32>
      %affine = arith.addf %scaled, %b : f32
      %t0_r_p = arith.cmpf ole, %affine, %k0_f0 : f32
      %tail0 = arith.select %t0_r_p, %k0_f0, %affine : f32
      memref.store %tail0, %y[%i] : memref<64225280xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_2(%input: memref<64225280xf32>, %weight: memref<36864xf32>, %output: memref<16056320xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 32 : index
    %plane = arith.constant 50176 : index
    %batch_stride = arith.constant 6422528 : index
    %out_length = arith.constant 50176 : index
    %terms = arith.constant 1152 : index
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
          %x = memref.load %input[%address] : memref<64225280xf32>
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
        memref.store %sum, %output[%out_index] : memref<16056320xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @cat_2(%in_0: memref<16056320xf32>, %in_1: memref<16056320xf32>, %in_2: memref<16056320xf32>, %in_3: memref<16056320xf32>, %in_4: memref<16056320xf32>, %output: memref<80281600xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c8028160 = arith.constant 8028160 : index
    %c50176 = arith.constant 50176 : index
    %c160 = arith.constant 160 : index
    %c32 = arith.constant 32 : index
    %c1605632 = arith.constant 1605632 : index
    %c128 = arith.constant 128 : index
    %c96 = arith.constant 96 : index
    %c64 = arith.constant 64 : index
    scf.for %i = %zero to %count step %one {
      %q = arith.divui %i, %c8028160 : index
      %cr = arith.divui %i, %c50176 : index
      %c = arith.remui %cr, %c160 : index
      %r = arith.remui %i, %c50176 : index
      %sh0 = arith.addi %c, %zero : index
      %lc0 = arith.remui %sh0, %c32 : index
      %cb0 = arith.muli %lc0, %c50176 : index
      %qb0 = arith.muli %q, %c1605632 : index
      %ab0 = arith.addi %qb0, %cb0 : index
      %ad0 = arith.addi %ab0, %r : index
      %x0 = memref.load %in_0[%ad0] : memref<16056320xf32>
      %sh1 = arith.addi %c, %zero : index
      %lc1 = arith.remui %sh1, %c32 : index
      %cb1 = arith.muli %lc1, %c50176 : index
      %qb1 = arith.muli %q, %c1605632 : index
      %ab1 = arith.addi %qb1, %cb1 : index
      %ad1 = arith.addi %ab1, %r : index
      %x1 = memref.load %in_1[%ad1] : memref<16056320xf32>
      %sh2 = arith.addi %c, %zero : index
      %lc2 = arith.remui %sh2, %c32 : index
      %cb2 = arith.muli %lc2, %c50176 : index
      %qb2 = arith.muli %q, %c1605632 : index
      %ab2 = arith.addi %qb2, %cb2 : index
      %ad2 = arith.addi %ab2, %r : index
      %x2 = memref.load %in_2[%ad2] : memref<16056320xf32>
      %sh3 = arith.addi %c, %zero : index
      %lc3 = arith.remui %sh3, %c32 : index
      %cb3 = arith.muli %lc3, %c50176 : index
      %qb3 = arith.muli %q, %c1605632 : index
      %ab3 = arith.addi %qb3, %cb3 : index
      %ad3 = arith.addi %ab3, %r : index
      %x3 = memref.load %in_3[%ad3] : memref<16056320xf32>
      %sh4 = arith.addi %c, %zero : index
      %lc4 = arith.remui %sh4, %c32 : index
      %cb4 = arith.muli %lc4, %c50176 : index
      %qb4 = arith.muli %q, %c1605632 : index
      %ab4 = arith.addi %qb4, %cb4 : index
      %ad4 = arith.addi %ab4, %r : index
      %x4 = memref.load %in_4[%ad4] : memref<16056320xf32>
      %lt3 = arith.cmpi ult, %c, %c128 : index
      %v3 = arith.select %lt3, %x3, %x4 : f32
      %lt2 = arith.cmpi ult, %c, %c96 : index
      %v2 = arith.select %lt2, %x2, %v3 : f32
      %lt1 = arith.cmpi ult, %c, %c64 : index
      %v1 = arith.select %lt1, %x1, %v2 : f32
      %lt0 = arith.cmpi ult, %c, %c32 : index
      %v0 = arith.select %lt0, %x0, %v1 : f32
      memref.store %v0, %output[%i] : memref<80281600xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_partials_shifted_3(%x: memref<80281600xf32>, %partial: memref<40960xf32>, %partial2: memref<40960xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 50176 : index
    %chw = arith.constant 8028160 : index
    %chunk = arith.constant 1960 : index
    %chunks = arith.constant 256 : index
    %per_plane = arith.constant 25 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<80281600xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<80281600xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<40960xf32>
        memref.store %t2, %partial2[%out_index] : memref<40960xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_3(%x: memref<80281600xf32>, %partial: memref<40960xf32>, %partial2: memref<40960xf32>, %save_mean: memref<160xf32>, %save_invstd: memref<160xf32>, %variance: memref<160xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 256 : index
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
        %shift = memref.load %x[%plane] : memref<80281600xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<40960xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<40960xf32>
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
        memref.store %mean, %save_mean[%slot_index] : memref<160xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<160xf32>
        memref.store %var, %variance[%slot_index] : memref<160xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_update_3(%running_mean: memref<160xf32>, %running_var: memref<160xf32>, %save_mean: memref<160xf32>, %variance: memref<160xf32>, %count: index) {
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
      %var = memref.load %variance[%i] : memref<160xf32>
      %mean = memref.load %save_mean[%i] : memref<160xf32>
      %total_var = arith.mulf %var, %fcount : f32
      %unbiased = arith.divf %total_var, %fdegrees : f32
      %old_mean = memref.load %running_mean[%i] : memref<160xf32>
      %kept_mean = arith.mulf %old_mean, %fkeep : f32
      %moved_mean = arith.mulf %mean, %fmomentum : f32
      %new_mean = arith.addf %kept_mean, %moved_mean : f32
      memref.store %new_mean, %running_mean[%i] : memref<160xf32>
      %old_var = memref.load %running_var[%i] : memref<160xf32>
      %kept_var = arith.mulf %old_var, %fkeep : f32
      %moved_var = arith.mulf %unbiased, %fmomentum : f32
      %new_var = arith.addf %kept_var, %moved_var : f32
      memref.store %new_var, %running_var[%i] : memref<160xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_apply_3(%x: memref<80281600xf32>, %save_mean: memref<160xf32>, %save_invstd: memref<160xf32>, %weight: memref<160xf32>, %bias: memref<160xf32>, %y: memref<80281600xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 50176 : index
    %channels = arith.constant 160 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<80281600xf32>
      %mean = memref.load %save_mean[%channel] : memref<160xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<160xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<160xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<160xf32>
      %affine = arith.addf %scaled, %b : f32
      %t0_r_p = arith.cmpf ole, %affine, %k0_f0 : f32
      %tail0 = arith.select %t0_r_p, %k0_f0, %affine : f32
      memref.store %tail0, %y[%i] : memref<80281600xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_3(%input: memref<80281600xf32>, %weight: memref<46080xf32>, %output: memref<16056320xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 32 : index
    %plane = arith.constant 50176 : index
    %batch_stride = arith.constant 8028160 : index
    %out_length = arith.constant 50176 : index
    %terms = arith.constant 1440 : index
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
          %x = memref.load %input[%address] : memref<80281600xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<46080xf32>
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
        memref.store %sum, %output[%out_index] : memref<16056320xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @cat_3(%in_0: memref<16056320xf32>, %in_1: memref<16056320xf32>, %in_2: memref<16056320xf32>, %in_3: memref<16056320xf32>, %in_4: memref<16056320xf32>, %in_5: memref<16056320xf32>, %output: memref<96337920xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c9633792 = arith.constant 9633792 : index
    %c50176 = arith.constant 50176 : index
    %c192 = arith.constant 192 : index
    %c32 = arith.constant 32 : index
    %c1605632 = arith.constant 1605632 : index
    %c160 = arith.constant 160 : index
    %c128 = arith.constant 128 : index
    %c96 = arith.constant 96 : index
    %c64 = arith.constant 64 : index
    scf.for %i = %zero to %count step %one {
      %q = arith.divui %i, %c9633792 : index
      %cr = arith.divui %i, %c50176 : index
      %c = arith.remui %cr, %c192 : index
      %r = arith.remui %i, %c50176 : index
      %sh0 = arith.addi %c, %zero : index
      %lc0 = arith.remui %sh0, %c32 : index
      %cb0 = arith.muli %lc0, %c50176 : index
      %qb0 = arith.muli %q, %c1605632 : index
      %ab0 = arith.addi %qb0, %cb0 : index
      %ad0 = arith.addi %ab0, %r : index
      %x0 = memref.load %in_0[%ad0] : memref<16056320xf32>
      %sh1 = arith.addi %c, %zero : index
      %lc1 = arith.remui %sh1, %c32 : index
      %cb1 = arith.muli %lc1, %c50176 : index
      %qb1 = arith.muli %q, %c1605632 : index
      %ab1 = arith.addi %qb1, %cb1 : index
      %ad1 = arith.addi %ab1, %r : index
      %x1 = memref.load %in_1[%ad1] : memref<16056320xf32>
      %sh2 = arith.addi %c, %zero : index
      %lc2 = arith.remui %sh2, %c32 : index
      %cb2 = arith.muli %lc2, %c50176 : index
      %qb2 = arith.muli %q, %c1605632 : index
      %ab2 = arith.addi %qb2, %cb2 : index
      %ad2 = arith.addi %ab2, %r : index
      %x2 = memref.load %in_2[%ad2] : memref<16056320xf32>
      %sh3 = arith.addi %c, %zero : index
      %lc3 = arith.remui %sh3, %c32 : index
      %cb3 = arith.muli %lc3, %c50176 : index
      %qb3 = arith.muli %q, %c1605632 : index
      %ab3 = arith.addi %qb3, %cb3 : index
      %ad3 = arith.addi %ab3, %r : index
      %x3 = memref.load %in_3[%ad3] : memref<16056320xf32>
      %sh4 = arith.addi %c, %zero : index
      %lc4 = arith.remui %sh4, %c32 : index
      %cb4 = arith.muli %lc4, %c50176 : index
      %qb4 = arith.muli %q, %c1605632 : index
      %ab4 = arith.addi %qb4, %cb4 : index
      %ad4 = arith.addi %ab4, %r : index
      %x4 = memref.load %in_4[%ad4] : memref<16056320xf32>
      %sh5 = arith.addi %c, %zero : index
      %lc5 = arith.remui %sh5, %c32 : index
      %cb5 = arith.muli %lc5, %c50176 : index
      %qb5 = arith.muli %q, %c1605632 : index
      %ab5 = arith.addi %qb5, %cb5 : index
      %ad5 = arith.addi %ab5, %r : index
      %x5 = memref.load %in_5[%ad5] : memref<16056320xf32>
      %lt4 = arith.cmpi ult, %c, %c160 : index
      %v4 = arith.select %lt4, %x4, %x5 : f32
      %lt3 = arith.cmpi ult, %c, %c128 : index
      %v3 = arith.select %lt3, %x3, %v4 : f32
      %lt2 = arith.cmpi ult, %c, %c96 : index
      %v2 = arith.select %lt2, %x2, %v3 : f32
      %lt1 = arith.cmpi ult, %c, %c64 : index
      %v1 = arith.select %lt1, %x1, %v2 : f32
      %lt0 = arith.cmpi ult, %c, %c32 : index
      %v0 = arith.select %lt0, %x0, %v1 : f32
      memref.store %v0, %output[%i] : memref<96337920xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_partials_shifted_4(%x: memref<96337920xf32>, %partial: memref<49152xf32>, %partial2: memref<49152xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 50176 : index
    %chw = arith.constant 9633792 : index
    %chunk = arith.constant 1960 : index
    %chunks = arith.constant 256 : index
    %per_plane = arith.constant 25 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<96337920xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<96337920xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<49152xf32>
        memref.store %t2, %partial2[%out_index] : memref<49152xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_4(%x: memref<96337920xf32>, %partial: memref<49152xf32>, %partial2: memref<49152xf32>, %save_mean: memref<192xf32>, %save_invstd: memref<192xf32>, %variance: memref<192xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 256 : index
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
        %shift = memref.load %x[%plane] : memref<96337920xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<49152xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<49152xf32>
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
        memref.store %mean, %save_mean[%slot_index] : memref<192xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<192xf32>
        memref.store %var, %variance[%slot_index] : memref<192xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_update_4(%running_mean: memref<192xf32>, %running_var: memref<192xf32>, %save_mean: memref<192xf32>, %variance: memref<192xf32>, %count: index) {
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
      %var = memref.load %variance[%i] : memref<192xf32>
      %mean = memref.load %save_mean[%i] : memref<192xf32>
      %total_var = arith.mulf %var, %fcount : f32
      %unbiased = arith.divf %total_var, %fdegrees : f32
      %old_mean = memref.load %running_mean[%i] : memref<192xf32>
      %kept_mean = arith.mulf %old_mean, %fkeep : f32
      %moved_mean = arith.mulf %mean, %fmomentum : f32
      %new_mean = arith.addf %kept_mean, %moved_mean : f32
      memref.store %new_mean, %running_mean[%i] : memref<192xf32>
      %old_var = memref.load %running_var[%i] : memref<192xf32>
      %kept_var = arith.mulf %old_var, %fkeep : f32
      %moved_var = arith.mulf %unbiased, %fmomentum : f32
      %new_var = arith.addf %kept_var, %moved_var : f32
      memref.store %new_var, %running_var[%i] : memref<192xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_apply_4(%x: memref<96337920xf32>, %save_mean: memref<192xf32>, %save_invstd: memref<192xf32>, %weight: memref<192xf32>, %bias: memref<192xf32>, %y: memref<96337920xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 50176 : index
    %channels = arith.constant 192 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<96337920xf32>
      %mean = memref.load %save_mean[%channel] : memref<192xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<192xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<192xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<192xf32>
      %affine = arith.addf %scaled, %b : f32
      %t0_r_p = arith.cmpf ole, %affine, %k0_f0 : f32
      %tail0 = arith.select %t0_r_p, %k0_f0, %affine : f32
      memref.store %tail0, %y[%i] : memref<96337920xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_4(%input: memref<96337920xf32>, %weight: memref<55296xf32>, %output: memref<16056320xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 32 : index
    %plane = arith.constant 50176 : index
    %batch_stride = arith.constant 9633792 : index
    %out_length = arith.constant 50176 : index
    %terms = arith.constant 1728 : index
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
          %x = memref.load %input[%address] : memref<96337920xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<55296xf32>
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
        memref.store %sum, %output[%out_index] : memref<16056320xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @cat_4(%in_0: memref<16056320xf32>, %in_1: memref<16056320xf32>, %in_2: memref<16056320xf32>, %in_3: memref<16056320xf32>, %in_4: memref<16056320xf32>, %in_5: memref<16056320xf32>, %in_6: memref<16056320xf32>, %output: memref<112394240xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c11239424 = arith.constant 11239424 : index
    %c50176 = arith.constant 50176 : index
    %c224 = arith.constant 224 : index
    %c32 = arith.constant 32 : index
    %c1605632 = arith.constant 1605632 : index
    %c192 = arith.constant 192 : index
    %c160 = arith.constant 160 : index
    %c128 = arith.constant 128 : index
    %c96 = arith.constant 96 : index
    %c64 = arith.constant 64 : index
    scf.for %i = %zero to %count step %one {
      %q = arith.divui %i, %c11239424 : index
      %cr = arith.divui %i, %c50176 : index
      %c = arith.remui %cr, %c224 : index
      %r = arith.remui %i, %c50176 : index
      %sh0 = arith.addi %c, %zero : index
      %lc0 = arith.remui %sh0, %c32 : index
      %cb0 = arith.muli %lc0, %c50176 : index
      %qb0 = arith.muli %q, %c1605632 : index
      %ab0 = arith.addi %qb0, %cb0 : index
      %ad0 = arith.addi %ab0, %r : index
      %x0 = memref.load %in_0[%ad0] : memref<16056320xf32>
      %sh1 = arith.addi %c, %zero : index
      %lc1 = arith.remui %sh1, %c32 : index
      %cb1 = arith.muli %lc1, %c50176 : index
      %qb1 = arith.muli %q, %c1605632 : index
      %ab1 = arith.addi %qb1, %cb1 : index
      %ad1 = arith.addi %ab1, %r : index
      %x1 = memref.load %in_1[%ad1] : memref<16056320xf32>
      %sh2 = arith.addi %c, %zero : index
      %lc2 = arith.remui %sh2, %c32 : index
      %cb2 = arith.muli %lc2, %c50176 : index
      %qb2 = arith.muli %q, %c1605632 : index
      %ab2 = arith.addi %qb2, %cb2 : index
      %ad2 = arith.addi %ab2, %r : index
      %x2 = memref.load %in_2[%ad2] : memref<16056320xf32>
      %sh3 = arith.addi %c, %zero : index
      %lc3 = arith.remui %sh3, %c32 : index
      %cb3 = arith.muli %lc3, %c50176 : index
      %qb3 = arith.muli %q, %c1605632 : index
      %ab3 = arith.addi %qb3, %cb3 : index
      %ad3 = arith.addi %ab3, %r : index
      %x3 = memref.load %in_3[%ad3] : memref<16056320xf32>
      %sh4 = arith.addi %c, %zero : index
      %lc4 = arith.remui %sh4, %c32 : index
      %cb4 = arith.muli %lc4, %c50176 : index
      %qb4 = arith.muli %q, %c1605632 : index
      %ab4 = arith.addi %qb4, %cb4 : index
      %ad4 = arith.addi %ab4, %r : index
      %x4 = memref.load %in_4[%ad4] : memref<16056320xf32>
      %sh5 = arith.addi %c, %zero : index
      %lc5 = arith.remui %sh5, %c32 : index
      %cb5 = arith.muli %lc5, %c50176 : index
      %qb5 = arith.muli %q, %c1605632 : index
      %ab5 = arith.addi %qb5, %cb5 : index
      %ad5 = arith.addi %ab5, %r : index
      %x5 = memref.load %in_5[%ad5] : memref<16056320xf32>
      %sh6 = arith.addi %c, %zero : index
      %lc6 = arith.remui %sh6, %c32 : index
      %cb6 = arith.muli %lc6, %c50176 : index
      %qb6 = arith.muli %q, %c1605632 : index
      %ab6 = arith.addi %qb6, %cb6 : index
      %ad6 = arith.addi %ab6, %r : index
      %x6 = memref.load %in_6[%ad6] : memref<16056320xf32>
      %lt5 = arith.cmpi ult, %c, %c192 : index
      %v5 = arith.select %lt5, %x5, %x6 : f32
      %lt4 = arith.cmpi ult, %c, %c160 : index
      %v4 = arith.select %lt4, %x4, %v5 : f32
      %lt3 = arith.cmpi ult, %c, %c128 : index
      %v3 = arith.select %lt3, %x3, %v4 : f32
      %lt2 = arith.cmpi ult, %c, %c96 : index
      %v2 = arith.select %lt2, %x2, %v3 : f32
      %lt1 = arith.cmpi ult, %c, %c64 : index
      %v1 = arith.select %lt1, %x1, %v2 : f32
      %lt0 = arith.cmpi ult, %c, %c32 : index
      %v0 = arith.select %lt0, %x0, %v1 : f32
      memref.store %v0, %output[%i] : memref<112394240xf32>
    } {kcert.id = "elem"}
    return
  }
}
