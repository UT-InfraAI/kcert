module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s44: memref<1204224xf32>, %s0: memref<1728xf32>, %s1: memref<64xf32>, %s28: memref<1xi64>, %s31: memref<1xi64>, %s34: memref<1xi64>, %s37: memref<1xi64>, %s40: memref<1xi64>, %s43: memref<1xi64>, %s26: memref<64xf32>, %s27: memref<64xf32>, %s2: memref<64xf32>, %s3: memref<64xf32>, %s4: memref<36864xf32>, %s5: memref<64xf32>, %s29: memref<64xf32>, %s30: memref<64xf32>, %s6: memref<64xf32>, %s7: memref<64xf32>, %s8: memref<73728xf32>, %s9: memref<128xf32>, %s32: memref<128xf32>, %s33: memref<128xf32>, %s10: memref<128xf32>, %s11: memref<128xf32>, %s12: memref<147456xf32>, %s13: memref<128xf32>, %s35: memref<128xf32>, %s36: memref<128xf32>, %s14: memref<128xf32>, %s15: memref<128xf32>, %s16: memref<294912xf32>, %s17: memref<256xf32>, %s38: memref<256xf32>, %s39: memref<256xf32>, %s18: memref<256xf32>, %s19: memref<256xf32>, %s20: memref<589824xf32>, %s21: memref<256xf32>, %s41: memref<256xf32>, %s42: memref<256xf32>, %s22: memref<256xf32>, %s23: memref<256xf32>, %s24: memref<2560xf32>, %s88: memref<80xf32>, %s25: memref<10xf32>) {
    %c1225824 = arith.constant 1225824 : index
    %c512 = arith.constant 512 : index
    %c25690112 = arith.constant 25690112 : index
    %c1 = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c36864 = arith.constant 36864 : index
    %c0 = arith.constant 0 : index
    %c256 = arith.constant 256 : index
    %c18432 = arith.constant 18432 : index
    %c12845056 = arith.constant 12845056 : index
    %c8192 = arith.constant 8192 : index
    %c1605632 = arith.constant 1605632 : index
    %c128 = arith.constant 128 : index
    %c25088 = arith.constant 25088 : index
    %c16384 = arith.constant 16384 : index
    %c3211264 = arith.constant 3211264 : index
    %c1024 = arith.constant 1024 : index
    %c524288 = arith.constant 524288 : index
    %c4096 = arith.constant 4096 : index
    %c6272 = arith.constant 6272 : index
    %c6422528 = arith.constant 6422528 : index
    %c1048576 = arith.constant 1048576 : index
    %c2048 = arith.constant 2048 : index
    %c8 = arith.constant 8 : index
    %c10 = arith.constant 10 : index
    %ws_conv_pad_1225824_s0 = memref.alloc() : memref<1225824xf32>
    %s45 = memref.alloc() : memref<25690112xf32>
    %ws_bn_65536_a_s2 = memref.alloc() : memref<65536xf32>
    %ws_bn_65536_b_s2 = memref.alloc() : memref<65536xf32>
    %s48 = memref.alloc() : memref<64xf32>
    %s49 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s2 = memref.alloc() : memref<64xf32>
    %s50 = memref.alloc() : memref<25690112xf32>
    %ws_conv_wgw_36864_s5 = memref.alloc() : memref<36864xf32>
    %ws_conv_wgy_25690112_s5 = memref.alloc() : memref<25690112xf32>
    %s51 = memref.alloc() : memref<25690112xf32>
    %ws_bn_65536_a_s6 = memref.alloc() : memref<65536xf32>
    %ws_bn_65536_b_s6 = memref.alloc() : memref<65536xf32>
    %s54 = memref.alloc() : memref<64xf32>
    %s55 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s6 = memref.alloc() : memref<64xf32>
    %s56 = memref.alloc() : memref<25690112xf32>
    %s57 = memref.alloc() : memref<6422528xf32>
    %ws_conv_wgg_u_0_8192_s10 = memref.alloc() : memref<8192xf32>
    %ws_conv_wgg_u_1_8192_s10 = memref.alloc() : memref<8192xf32>
    %ws_conv_wgg_u_2_8192_s10 = memref.alloc() : memref<8192xf32>
    %ws_conv_wgg_u_3_8192_s10 = memref.alloc() : memref<8192xf32>
    %ws_conv_wgg_u_4_8192_s10 = memref.alloc() : memref<8192xf32>
    %ws_conv_wgg_u_5_8192_s10 = memref.alloc() : memref<8192xf32>
    %ws_conv_wgg_u_6_8192_s10 = memref.alloc() : memref<8192xf32>
    %ws_conv_wgg_u_7_8192_s10 = memref.alloc() : memref<8192xf32>
    %ws_conv_wgg_u_8_8192_s10 = memref.alloc() : memref<8192xf32>
    %ws_conv_wgg_u_9_8192_s10 = memref.alloc() : memref<8192xf32>
    %ws_conv_wgg_u_10_8192_s10 = memref.alloc() : memref<8192xf32>
    %ws_conv_wgg_u_11_8192_s10 = memref.alloc() : memref<8192xf32>
    %ws_conv_wgg_u_12_8192_s10 = memref.alloc() : memref<8192xf32>
    %ws_conv_wgg_u_13_8192_s10 = memref.alloc() : memref<8192xf32>
    %ws_conv_wgg_u_14_8192_s10 = memref.alloc() : memref<8192xf32>
    %ws_conv_wgg_u_15_8192_s10 = memref.alloc() : memref<8192xf32>
    %ws_conv_wgg_v_0_1605632_s10 = memref.alloc() : memref<1605632xf32>
    %ws_conv_wgg_v_1_1605632_s10 = memref.alloc() : memref<1605632xf32>
    %ws_conv_wgg_v_2_1605632_s10 = memref.alloc() : memref<1605632xf32>
    %ws_conv_wgg_v_3_1605632_s10 = memref.alloc() : memref<1605632xf32>
    %ws_conv_wgg_v_4_1605632_s10 = memref.alloc() : memref<1605632xf32>
    %ws_conv_wgg_v_5_1605632_s10 = memref.alloc() : memref<1605632xf32>
    %ws_conv_wgg_v_6_1605632_s10 = memref.alloc() : memref<1605632xf32>
    %ws_conv_wgg_v_7_1605632_s10 = memref.alloc() : memref<1605632xf32>
    %ws_conv_wgg_v_8_1605632_s10 = memref.alloc() : memref<1605632xf32>
    %ws_conv_wgg_v_9_1605632_s10 = memref.alloc() : memref<1605632xf32>
    %ws_conv_wgg_v_10_1605632_s10 = memref.alloc() : memref<1605632xf32>
    %ws_conv_wgg_v_11_1605632_s10 = memref.alloc() : memref<1605632xf32>
    %ws_conv_wgg_v_12_1605632_s10 = memref.alloc() : memref<1605632xf32>
    %ws_conv_wgg_v_13_1605632_s10 = memref.alloc() : memref<1605632xf32>
    %ws_conv_wgg_v_14_1605632_s10 = memref.alloc() : memref<1605632xf32>
    %ws_conv_wgg_v_15_1605632_s10 = memref.alloc() : memref<1605632xf32>
    %ws_conv_wgg_m_0_3211264_s10 = memref.alloc() : memref<3211264xf32>
    %ws_conv_wgg_m_1_3211264_s10 = memref.alloc() : memref<3211264xf32>
    %ws_conv_wgg_m_2_3211264_s10 = memref.alloc() : memref<3211264xf32>
    %ws_conv_wgg_m_3_3211264_s10 = memref.alloc() : memref<3211264xf32>
    %ws_conv_wgg_m_4_3211264_s10 = memref.alloc() : memref<3211264xf32>
    %ws_conv_wgg_m_5_3211264_s10 = memref.alloc() : memref<3211264xf32>
    %ws_conv_wgg_m_6_3211264_s10 = memref.alloc() : memref<3211264xf32>
    %ws_conv_wgg_m_7_3211264_s10 = memref.alloc() : memref<3211264xf32>
    %ws_conv_wgg_m_8_3211264_s10 = memref.alloc() : memref<3211264xf32>
    %ws_conv_wgg_m_9_3211264_s10 = memref.alloc() : memref<3211264xf32>
    %ws_conv_wgg_m_10_3211264_s10 = memref.alloc() : memref<3211264xf32>
    %ws_conv_wgg_m_11_3211264_s10 = memref.alloc() : memref<3211264xf32>
    %ws_conv_wgg_m_12_3211264_s10 = memref.alloc() : memref<3211264xf32>
    %ws_conv_wgg_m_13_3211264_s10 = memref.alloc() : memref<3211264xf32>
    %ws_conv_wgg_m_14_3211264_s10 = memref.alloc() : memref<3211264xf32>
    %ws_conv_wgg_m_15_3211264_s10 = memref.alloc() : memref<3211264xf32>
    %s59 = memref.alloc() : memref<12845056xf32>
    %ws_bn_32768_a_s11 = memref.alloc() : memref<32768xf32>
    %ws_bn_32768_b_s11 = memref.alloc() : memref<32768xf32>
    %s62 = memref.alloc() : memref<128xf32>
    %s63 = memref.alloc() : memref<128xf32>
    %ws_bn_128_var_s11 = memref.alloc() : memref<128xf32>
    %s64 = memref.alloc() : memref<12845056xf32>
    %ws_conv_wgg_u_0_16384_s14 = memref.alloc() : memref<16384xf32>
    %ws_conv_wgg_u_1_16384_s14 = memref.alloc() : memref<16384xf32>
    %ws_conv_wgg_u_2_16384_s14 = memref.alloc() : memref<16384xf32>
    %ws_conv_wgg_u_3_16384_s14 = memref.alloc() : memref<16384xf32>
    %ws_conv_wgg_u_4_16384_s14 = memref.alloc() : memref<16384xf32>
    %ws_conv_wgg_u_5_16384_s14 = memref.alloc() : memref<16384xf32>
    %ws_conv_wgg_u_6_16384_s14 = memref.alloc() : memref<16384xf32>
    %ws_conv_wgg_u_7_16384_s14 = memref.alloc() : memref<16384xf32>
    %ws_conv_wgg_u_8_16384_s14 = memref.alloc() : memref<16384xf32>
    %ws_conv_wgg_u_9_16384_s14 = memref.alloc() : memref<16384xf32>
    %ws_conv_wgg_u_10_16384_s14 = memref.alloc() : memref<16384xf32>
    %ws_conv_wgg_u_11_16384_s14 = memref.alloc() : memref<16384xf32>
    %ws_conv_wgg_u_12_16384_s14 = memref.alloc() : memref<16384xf32>
    %ws_conv_wgg_u_13_16384_s14 = memref.alloc() : memref<16384xf32>
    %ws_conv_wgg_u_14_16384_s14 = memref.alloc() : memref<16384xf32>
    %ws_conv_wgg_u_15_16384_s14 = memref.alloc() : memref<16384xf32>
    %ws_conv_wgg_v_0_3211264_s14 = memref.alloc() : memref<3211264xf32>
    %ws_conv_wgg_v_1_3211264_s14 = memref.alloc() : memref<3211264xf32>
    %ws_conv_wgg_v_2_3211264_s14 = memref.alloc() : memref<3211264xf32>
    %ws_conv_wgg_v_3_3211264_s14 = memref.alloc() : memref<3211264xf32>
    %ws_conv_wgg_v_4_3211264_s14 = memref.alloc() : memref<3211264xf32>
    %ws_conv_wgg_v_5_3211264_s14 = memref.alloc() : memref<3211264xf32>
    %ws_conv_wgg_v_6_3211264_s14 = memref.alloc() : memref<3211264xf32>
    %ws_conv_wgg_v_7_3211264_s14 = memref.alloc() : memref<3211264xf32>
    %ws_conv_wgg_v_8_3211264_s14 = memref.alloc() : memref<3211264xf32>
    %ws_conv_wgg_v_9_3211264_s14 = memref.alloc() : memref<3211264xf32>
    %ws_conv_wgg_v_10_3211264_s14 = memref.alloc() : memref<3211264xf32>
    %ws_conv_wgg_v_11_3211264_s14 = memref.alloc() : memref<3211264xf32>
    %ws_conv_wgg_v_12_3211264_s14 = memref.alloc() : memref<3211264xf32>
    %ws_conv_wgg_v_13_3211264_s14 = memref.alloc() : memref<3211264xf32>
    %ws_conv_wgg_v_14_3211264_s14 = memref.alloc() : memref<3211264xf32>
    %ws_conv_wgg_v_15_3211264_s14 = memref.alloc() : memref<3211264xf32>
    %ws_conv_wgg_m_0_3211264_s14 = memref.alloc() : memref<3211264xf32>
    %ws_conv_wgg_m_1_3211264_s14 = memref.alloc() : memref<3211264xf32>
    %ws_conv_wgg_m_2_3211264_s14 = memref.alloc() : memref<3211264xf32>
    %ws_conv_wgg_m_3_3211264_s14 = memref.alloc() : memref<3211264xf32>
    %ws_conv_wgg_m_4_3211264_s14 = memref.alloc() : memref<3211264xf32>
    %ws_conv_wgg_m_5_3211264_s14 = memref.alloc() : memref<3211264xf32>
    %ws_conv_wgg_m_6_3211264_s14 = memref.alloc() : memref<3211264xf32>
    %ws_conv_wgg_m_7_3211264_s14 = memref.alloc() : memref<3211264xf32>
    %ws_conv_wgg_m_8_3211264_s14 = memref.alloc() : memref<3211264xf32>
    %ws_conv_wgg_m_9_3211264_s14 = memref.alloc() : memref<3211264xf32>
    %ws_conv_wgg_m_10_3211264_s14 = memref.alloc() : memref<3211264xf32>
    %ws_conv_wgg_m_11_3211264_s14 = memref.alloc() : memref<3211264xf32>
    %ws_conv_wgg_m_12_3211264_s14 = memref.alloc() : memref<3211264xf32>
    %ws_conv_wgg_m_13_3211264_s14 = memref.alloc() : memref<3211264xf32>
    %ws_conv_wgg_m_14_3211264_s14 = memref.alloc() : memref<3211264xf32>
    %ws_conv_wgg_m_15_3211264_s14 = memref.alloc() : memref<3211264xf32>
    %s65 = memref.alloc() : memref<12845056xf32>
    %ws_bn_32768_a_s15 = memref.alloc() : memref<32768xf32>
    %ws_bn_32768_b_s15 = memref.alloc() : memref<32768xf32>
    %s68 = memref.alloc() : memref<128xf32>
    %s69 = memref.alloc() : memref<128xf32>
    %ws_bn_128_var_s15 = memref.alloc() : memref<128xf32>
    %s70 = memref.alloc() : memref<12845056xf32>
    %s71 = memref.alloc() : memref<3211264xf32>
    %ws_conv_wgg_u_524288_s19 = memref.alloc() : memref<524288xf32>
    %ws_conv_wgg_v_12845056_s19 = memref.alloc() : memref<12845056xf32>
    %ws_conv_wgg_m_25690112_s19 = memref.alloc() : memref<25690112xf32>
    %s73 = memref.alloc() : memref<6422528xf32>
    %ws_bn_65536_a_s20 = memref.alloc() : memref<65536xf32>
    %ws_bn_65536_b_s20 = memref.alloc() : memref<65536xf32>
    %s76 = memref.alloc() : memref<256xf32>
    %s77 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s20 = memref.alloc() : memref<256xf32>
    %s78 = memref.alloc() : memref<6422528xf32>
    %ws_conv_wgg_u_1048576_s23 = memref.alloc() : memref<1048576xf32>
    %ws_conv_wgg_v_25690112_s23 = memref.alloc() : memref<25690112xf32>
    %ws_conv_wgg_m_25690112_s23 = memref.alloc() : memref<25690112xf32>
    %s79 = memref.alloc() : memref<6422528xf32>
    %ws_bn_65536_a_s24 = memref.alloc() : memref<65536xf32>
    %ws_bn_65536_b_s24 = memref.alloc() : memref<65536xf32>
    %s82 = memref.alloc() : memref<256xf32>
    %s83 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s24 = memref.alloc() : memref<256xf32>
    %s84 = memref.alloc() : memref<6422528xf32>
    %s85 = memref.alloc() : memref<1605632xf32>
    %s87 = memref.alloc() : memref<2048xf32>
    %sv_ws_conv_wgw_36864_s5_0 = memref.subview %ws_conv_wgw_36864_s5[%c0][18432][1] : memref<36864xf32> to memref<18432xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgy_25690112_s5_0 = memref.subview %ws_conv_wgy_25690112_s5[%c0][12845056][1] : memref<25690112xf32> to memref<12845056xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgw_36864_s5_18432 = memref.subview %ws_conv_wgw_36864_s5[%c18432][18432][1] : memref<36864xf32> to memref<18432xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgy_25690112_s5_12845056 = memref.subview %ws_conv_wgy_25690112_s5[%c12845056][12845056][1] : memref<25690112xf32> to memref<12845056xf32, strided<[1], offset: ?>>
    func.call @conv_pad(%s44, %ws_conv_pad_1225824_s0, %c1225824) {kcert.stage = "s0_archived_conv_direct_0"} : (memref<1204224xf32>, memref<1225824xf32>, index) -> ()
    func.call @conv2d(%ws_conv_pad_1225824_s0, %s0, %s45, %c512) {kcert.stage = "s0_archived_conv_direct_1"} : (memref<1225824xf32>, memref<1728xf32>, memref<25690112xf32>, index) -> ()
    func.call @conv_epilogue(%s45, %s1, %c25690112) {kcert.stage = "s0_archived_conv_direct_2"} : (memref<25690112xf32>, memref<64xf32>, index) -> ()
    func.call @tensor_op(%s28, %s31, %s34, %s37, %s40, %s43, %c1) {kcert.stage = "s1_archived_elementwise"} : (memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted(%s45, %ws_bn_65536_a_s2, %ws_bn_65536_b_s2, %c64) {kcert.stage = "s2_archived_bn_stats_0"} : (memref<25690112xf32>, memref<65536xf32>, memref<65536xf32>, index) -> ()
    func.call @bn_reduce_shifted(%s45, %ws_bn_65536_a_s2, %ws_bn_65536_b_s2, %s48, %s49, %ws_bn_64_var_s2, %c64) {kcert.stage = "s2_archived_bn_stats_1"} : (memref<25690112xf32>, memref<65536xf32>, memref<65536xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_update(%s26, %s27, %s48, %ws_bn_64_var_s2, %c64) {kcert.stage = "s2_archived_bn_stats_2"} : (memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply(%s45, %s48, %s49, %s2, %s3, %s50, %c25690112) {kcert.stage = "s3_archived_bn_apply"} : (memref<25690112xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<25690112xf32>, index) -> ()
    func.call @conv_winograd_weight(%s4, %ws_conv_wgw_36864_s5, %c36864) {kcert.stage = "s5_archived_conv_winograd_0"} : (memref<36864xf32>, memref<36864xf32>, index) -> ()
    func.call @conv_transpose2d_winograd(%s50, %sv_ws_conv_wgw_36864_s5_0, %sv_ws_conv_wgy_25690112_s5_0, %c256) {kcert.stage = "s5_archived_conv_winograd_1"} : (memref<25690112xf32>, memref<18432xf32, strided<[1], offset: ?>>, memref<12845056xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @conv_transpose2d_winograd(%s50, %sv_ws_conv_wgw_36864_s5_18432, %sv_ws_conv_wgy_25690112_s5_12845056, %c256) {kcert.stage = "s5_archived_conv_winograd_2"} : (memref<25690112xf32>, memref<18432xf32, strided<[1], offset: ?>>, memref<12845056xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @conv_winograd_gather(%ws_conv_wgy_25690112_s5, %s51, %s5, %c25690112) {kcert.stage = "s5_archived_conv_winograd_3"} : (memref<25690112xf32>, memref<25690112xf32>, memref<64xf32>, index) -> ()
    func.call @bn_partials_shifted(%s51, %ws_bn_65536_a_s6, %ws_bn_65536_b_s6, %c64) {kcert.stage = "s6_archived_bn_stats_0"} : (memref<25690112xf32>, memref<65536xf32>, memref<65536xf32>, index) -> ()
    func.call @bn_reduce_shifted(%s51, %ws_bn_65536_a_s6, %ws_bn_65536_b_s6, %s54, %s55, %ws_bn_64_var_s6, %c64) {kcert.stage = "s6_archived_bn_stats_1"} : (memref<25690112xf32>, memref<65536xf32>, memref<65536xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_update(%s29, %s30, %s54, %ws_bn_64_var_s6, %c64) {kcert.stage = "s6_archived_bn_stats_2"} : (memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply(%s51, %s54, %s55, %s6, %s7, %s56, %c25690112) {kcert.stage = "s7_archived_bn_apply"} : (memref<25690112xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<25690112xf32>, index) -> ()
    func.call @pool(%s56, %s57, %c512) {kcert.stage = "s9_archived_pool"} : (memref<25690112xf32>, memref<6422528xf32>, index) -> ()
    func.call @conv_wgg_weight(%s8, %ws_conv_wgg_u_0_8192_s10, %ws_conv_wgg_u_1_8192_s10, %ws_conv_wgg_u_2_8192_s10, %ws_conv_wgg_u_3_8192_s10, %ws_conv_wgg_u_4_8192_s10, %ws_conv_wgg_u_5_8192_s10, %ws_conv_wgg_u_6_8192_s10, %ws_conv_wgg_u_7_8192_s10, %ws_conv_wgg_u_8_8192_s10, %ws_conv_wgg_u_9_8192_s10, %ws_conv_wgg_u_10_8192_s10, %ws_conv_wgg_u_11_8192_s10, %ws_conv_wgg_u_12_8192_s10, %ws_conv_wgg_u_13_8192_s10, %ws_conv_wgg_u_14_8192_s10, %ws_conv_wgg_u_15_8192_s10, %c8192) {kcert.stage = "s10_archived_conv_winograd_gemm_0"} : (memref<73728xf32>, memref<8192xf32>, memref<8192xf32>, memref<8192xf32>, memref<8192xf32>, memref<8192xf32>, memref<8192xf32>, memref<8192xf32>, memref<8192xf32>, memref<8192xf32>, memref<8192xf32>, memref<8192xf32>, memref<8192xf32>, memref<8192xf32>, memref<8192xf32>, memref<8192xf32>, memref<8192xf32>, index) -> ()
    func.call @conv_wgg_input(%s57, %ws_conv_wgg_v_0_1605632_s10, %ws_conv_wgg_v_1_1605632_s10, %ws_conv_wgg_v_2_1605632_s10, %ws_conv_wgg_v_3_1605632_s10, %ws_conv_wgg_v_4_1605632_s10, %ws_conv_wgg_v_5_1605632_s10, %ws_conv_wgg_v_6_1605632_s10, %ws_conv_wgg_v_7_1605632_s10, %ws_conv_wgg_v_8_1605632_s10, %ws_conv_wgg_v_9_1605632_s10, %ws_conv_wgg_v_10_1605632_s10, %ws_conv_wgg_v_11_1605632_s10, %ws_conv_wgg_v_12_1605632_s10, %ws_conv_wgg_v_13_1605632_s10, %ws_conv_wgg_v_14_1605632_s10, %ws_conv_wgg_v_15_1605632_s10, %c1605632) {kcert.stage = "s10_archived_conv_winograd_gemm_1"} : (memref<6422528xf32>, memref<1605632xf32>, memref<1605632xf32>, memref<1605632xf32>, memref<1605632xf32>, memref<1605632xf32>, memref<1605632xf32>, memref<1605632xf32>, memref<1605632xf32>, memref<1605632xf32>, memref<1605632xf32>, memref<1605632xf32>, memref<1605632xf32>, memref<1605632xf32>, memref<1605632xf32>, memref<1605632xf32>, memref<1605632xf32>, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_0_8192_s10, %ws_conv_wgg_v_0_1605632_s10, %ws_conv_wgg_m_0_3211264_s10, %c128, %c25088, %c64) {kcert.stage = "s10_archived_conv_winograd_gemm_2"} : (memref<8192xf32>, memref<1605632xf32>, memref<3211264xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_1_8192_s10, %ws_conv_wgg_v_1_1605632_s10, %ws_conv_wgg_m_1_3211264_s10, %c128, %c25088, %c64) {kcert.stage = "s10_archived_conv_winograd_gemm_3"} : (memref<8192xf32>, memref<1605632xf32>, memref<3211264xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_2_8192_s10, %ws_conv_wgg_v_2_1605632_s10, %ws_conv_wgg_m_2_3211264_s10, %c128, %c25088, %c64) {kcert.stage = "s10_archived_conv_winograd_gemm_4"} : (memref<8192xf32>, memref<1605632xf32>, memref<3211264xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_3_8192_s10, %ws_conv_wgg_v_3_1605632_s10, %ws_conv_wgg_m_3_3211264_s10, %c128, %c25088, %c64) {kcert.stage = "s10_archived_conv_winograd_gemm_5"} : (memref<8192xf32>, memref<1605632xf32>, memref<3211264xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_4_8192_s10, %ws_conv_wgg_v_4_1605632_s10, %ws_conv_wgg_m_4_3211264_s10, %c128, %c25088, %c64) {kcert.stage = "s10_archived_conv_winograd_gemm_6"} : (memref<8192xf32>, memref<1605632xf32>, memref<3211264xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_5_8192_s10, %ws_conv_wgg_v_5_1605632_s10, %ws_conv_wgg_m_5_3211264_s10, %c128, %c25088, %c64) {kcert.stage = "s10_archived_conv_winograd_gemm_7"} : (memref<8192xf32>, memref<1605632xf32>, memref<3211264xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_6_8192_s10, %ws_conv_wgg_v_6_1605632_s10, %ws_conv_wgg_m_6_3211264_s10, %c128, %c25088, %c64) {kcert.stage = "s10_archived_conv_winograd_gemm_8"} : (memref<8192xf32>, memref<1605632xf32>, memref<3211264xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_7_8192_s10, %ws_conv_wgg_v_7_1605632_s10, %ws_conv_wgg_m_7_3211264_s10, %c128, %c25088, %c64) {kcert.stage = "s10_archived_conv_winograd_gemm_9"} : (memref<8192xf32>, memref<1605632xf32>, memref<3211264xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_8_8192_s10, %ws_conv_wgg_v_8_1605632_s10, %ws_conv_wgg_m_8_3211264_s10, %c128, %c25088, %c64) {kcert.stage = "s10_archived_conv_winograd_gemm_10"} : (memref<8192xf32>, memref<1605632xf32>, memref<3211264xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_9_8192_s10, %ws_conv_wgg_v_9_1605632_s10, %ws_conv_wgg_m_9_3211264_s10, %c128, %c25088, %c64) {kcert.stage = "s10_archived_conv_winograd_gemm_11"} : (memref<8192xf32>, memref<1605632xf32>, memref<3211264xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_10_8192_s10, %ws_conv_wgg_v_10_1605632_s10, %ws_conv_wgg_m_10_3211264_s10, %c128, %c25088, %c64) {kcert.stage = "s10_archived_conv_winograd_gemm_12"} : (memref<8192xf32>, memref<1605632xf32>, memref<3211264xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_11_8192_s10, %ws_conv_wgg_v_11_1605632_s10, %ws_conv_wgg_m_11_3211264_s10, %c128, %c25088, %c64) {kcert.stage = "s10_archived_conv_winograd_gemm_13"} : (memref<8192xf32>, memref<1605632xf32>, memref<3211264xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_12_8192_s10, %ws_conv_wgg_v_12_1605632_s10, %ws_conv_wgg_m_12_3211264_s10, %c128, %c25088, %c64) {kcert.stage = "s10_archived_conv_winograd_gemm_14"} : (memref<8192xf32>, memref<1605632xf32>, memref<3211264xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_13_8192_s10, %ws_conv_wgg_v_13_1605632_s10, %ws_conv_wgg_m_13_3211264_s10, %c128, %c25088, %c64) {kcert.stage = "s10_archived_conv_winograd_gemm_15"} : (memref<8192xf32>, memref<1605632xf32>, memref<3211264xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_14_8192_s10, %ws_conv_wgg_v_14_1605632_s10, %ws_conv_wgg_m_14_3211264_s10, %c128, %c25088, %c64) {kcert.stage = "s10_archived_conv_winograd_gemm_16"} : (memref<8192xf32>, memref<1605632xf32>, memref<3211264xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_15_8192_s10, %ws_conv_wgg_v_15_1605632_s10, %ws_conv_wgg_m_15_3211264_s10, %c128, %c25088, %c64) {kcert.stage = "s10_archived_conv_winograd_gemm_17"} : (memref<8192xf32>, memref<1605632xf32>, memref<3211264xf32>, index, index, index) -> ()
    func.call @conv_wgg_output(%ws_conv_wgg_m_0_3211264_s10, %ws_conv_wgg_m_1_3211264_s10, %ws_conv_wgg_m_2_3211264_s10, %ws_conv_wgg_m_3_3211264_s10, %ws_conv_wgg_m_4_3211264_s10, %ws_conv_wgg_m_5_3211264_s10, %ws_conv_wgg_m_6_3211264_s10, %ws_conv_wgg_m_7_3211264_s10, %ws_conv_wgg_m_8_3211264_s10, %ws_conv_wgg_m_9_3211264_s10, %ws_conv_wgg_m_10_3211264_s10, %ws_conv_wgg_m_11_3211264_s10, %ws_conv_wgg_m_12_3211264_s10, %ws_conv_wgg_m_13_3211264_s10, %ws_conv_wgg_m_14_3211264_s10, %ws_conv_wgg_m_15_3211264_s10, %s59, %s9, %c12845056) {kcert.stage = "s10_archived_conv_winograd_gemm_18"} : (memref<3211264xf32>, memref<3211264xf32>, memref<3211264xf32>, memref<3211264xf32>, memref<3211264xf32>, memref<3211264xf32>, memref<3211264xf32>, memref<3211264xf32>, memref<3211264xf32>, memref<3211264xf32>, memref<3211264xf32>, memref<3211264xf32>, memref<3211264xf32>, memref<3211264xf32>, memref<3211264xf32>, memref<3211264xf32>, memref<12845056xf32>, memref<128xf32>, index) -> ()
    func.call @bn_partials_shifted_0(%s59, %ws_bn_32768_a_s11, %ws_bn_32768_b_s11, %c128) {kcert.stage = "s11_archived_bn_stats_0"} : (memref<12845056xf32>, memref<32768xf32>, memref<32768xf32>, index) -> ()
    func.call @bn_reduce_shifted_0(%s59, %ws_bn_32768_a_s11, %ws_bn_32768_b_s11, %s62, %s63, %ws_bn_128_var_s11, %c128) {kcert.stage = "s11_archived_bn_stats_1"} : (memref<12845056xf32>, memref<32768xf32>, memref<32768xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_update_0(%s32, %s33, %s62, %ws_bn_128_var_s11, %c128) {kcert.stage = "s11_archived_bn_stats_2"} : (memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_apply_0(%s59, %s62, %s63, %s10, %s11, %s64, %c12845056) {kcert.stage = "s12_archived_bn_apply"} : (memref<12845056xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<12845056xf32>, index) -> ()
    func.call @conv_wgg_weight_0(%s12, %ws_conv_wgg_u_0_16384_s14, %ws_conv_wgg_u_1_16384_s14, %ws_conv_wgg_u_2_16384_s14, %ws_conv_wgg_u_3_16384_s14, %ws_conv_wgg_u_4_16384_s14, %ws_conv_wgg_u_5_16384_s14, %ws_conv_wgg_u_6_16384_s14, %ws_conv_wgg_u_7_16384_s14, %ws_conv_wgg_u_8_16384_s14, %ws_conv_wgg_u_9_16384_s14, %ws_conv_wgg_u_10_16384_s14, %ws_conv_wgg_u_11_16384_s14, %ws_conv_wgg_u_12_16384_s14, %ws_conv_wgg_u_13_16384_s14, %ws_conv_wgg_u_14_16384_s14, %ws_conv_wgg_u_15_16384_s14, %c16384) {kcert.stage = "s14_archived_conv_winograd_gemm_0"} : (memref<147456xf32>, memref<16384xf32>, memref<16384xf32>, memref<16384xf32>, memref<16384xf32>, memref<16384xf32>, memref<16384xf32>, memref<16384xf32>, memref<16384xf32>, memref<16384xf32>, memref<16384xf32>, memref<16384xf32>, memref<16384xf32>, memref<16384xf32>, memref<16384xf32>, memref<16384xf32>, memref<16384xf32>, index) -> ()
    func.call @conv_wgg_input_0(%s64, %ws_conv_wgg_v_0_3211264_s14, %ws_conv_wgg_v_1_3211264_s14, %ws_conv_wgg_v_2_3211264_s14, %ws_conv_wgg_v_3_3211264_s14, %ws_conv_wgg_v_4_3211264_s14, %ws_conv_wgg_v_5_3211264_s14, %ws_conv_wgg_v_6_3211264_s14, %ws_conv_wgg_v_7_3211264_s14, %ws_conv_wgg_v_8_3211264_s14, %ws_conv_wgg_v_9_3211264_s14, %ws_conv_wgg_v_10_3211264_s14, %ws_conv_wgg_v_11_3211264_s14, %ws_conv_wgg_v_12_3211264_s14, %ws_conv_wgg_v_13_3211264_s14, %ws_conv_wgg_v_14_3211264_s14, %ws_conv_wgg_v_15_3211264_s14, %c3211264) {kcert.stage = "s14_archived_conv_winograd_gemm_1"} : (memref<12845056xf32>, memref<3211264xf32>, memref<3211264xf32>, memref<3211264xf32>, memref<3211264xf32>, memref<3211264xf32>, memref<3211264xf32>, memref<3211264xf32>, memref<3211264xf32>, memref<3211264xf32>, memref<3211264xf32>, memref<3211264xf32>, memref<3211264xf32>, memref<3211264xf32>, memref<3211264xf32>, memref<3211264xf32>, memref<3211264xf32>, index) -> ()
    func.call @conv_wgg_gemm_plane_0(%ws_conv_wgg_u_0_16384_s14, %ws_conv_wgg_v_0_3211264_s14, %ws_conv_wgg_m_0_3211264_s14, %c128, %c25088, %c128) {kcert.stage = "s14_archived_conv_winograd_gemm_2"} : (memref<16384xf32>, memref<3211264xf32>, memref<3211264xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_0(%ws_conv_wgg_u_1_16384_s14, %ws_conv_wgg_v_1_3211264_s14, %ws_conv_wgg_m_1_3211264_s14, %c128, %c25088, %c128) {kcert.stage = "s14_archived_conv_winograd_gemm_3"} : (memref<16384xf32>, memref<3211264xf32>, memref<3211264xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_0(%ws_conv_wgg_u_2_16384_s14, %ws_conv_wgg_v_2_3211264_s14, %ws_conv_wgg_m_2_3211264_s14, %c128, %c25088, %c128) {kcert.stage = "s14_archived_conv_winograd_gemm_4"} : (memref<16384xf32>, memref<3211264xf32>, memref<3211264xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_0(%ws_conv_wgg_u_3_16384_s14, %ws_conv_wgg_v_3_3211264_s14, %ws_conv_wgg_m_3_3211264_s14, %c128, %c25088, %c128) {kcert.stage = "s14_archived_conv_winograd_gemm_5"} : (memref<16384xf32>, memref<3211264xf32>, memref<3211264xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_0(%ws_conv_wgg_u_4_16384_s14, %ws_conv_wgg_v_4_3211264_s14, %ws_conv_wgg_m_4_3211264_s14, %c128, %c25088, %c128) {kcert.stage = "s14_archived_conv_winograd_gemm_6"} : (memref<16384xf32>, memref<3211264xf32>, memref<3211264xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_0(%ws_conv_wgg_u_5_16384_s14, %ws_conv_wgg_v_5_3211264_s14, %ws_conv_wgg_m_5_3211264_s14, %c128, %c25088, %c128) {kcert.stage = "s14_archived_conv_winograd_gemm_7"} : (memref<16384xf32>, memref<3211264xf32>, memref<3211264xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_0(%ws_conv_wgg_u_6_16384_s14, %ws_conv_wgg_v_6_3211264_s14, %ws_conv_wgg_m_6_3211264_s14, %c128, %c25088, %c128) {kcert.stage = "s14_archived_conv_winograd_gemm_8"} : (memref<16384xf32>, memref<3211264xf32>, memref<3211264xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_0(%ws_conv_wgg_u_7_16384_s14, %ws_conv_wgg_v_7_3211264_s14, %ws_conv_wgg_m_7_3211264_s14, %c128, %c25088, %c128) {kcert.stage = "s14_archived_conv_winograd_gemm_9"} : (memref<16384xf32>, memref<3211264xf32>, memref<3211264xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_0(%ws_conv_wgg_u_8_16384_s14, %ws_conv_wgg_v_8_3211264_s14, %ws_conv_wgg_m_8_3211264_s14, %c128, %c25088, %c128) {kcert.stage = "s14_archived_conv_winograd_gemm_10"} : (memref<16384xf32>, memref<3211264xf32>, memref<3211264xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_0(%ws_conv_wgg_u_9_16384_s14, %ws_conv_wgg_v_9_3211264_s14, %ws_conv_wgg_m_9_3211264_s14, %c128, %c25088, %c128) {kcert.stage = "s14_archived_conv_winograd_gemm_11"} : (memref<16384xf32>, memref<3211264xf32>, memref<3211264xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_0(%ws_conv_wgg_u_10_16384_s14, %ws_conv_wgg_v_10_3211264_s14, %ws_conv_wgg_m_10_3211264_s14, %c128, %c25088, %c128) {kcert.stage = "s14_archived_conv_winograd_gemm_12"} : (memref<16384xf32>, memref<3211264xf32>, memref<3211264xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_0(%ws_conv_wgg_u_11_16384_s14, %ws_conv_wgg_v_11_3211264_s14, %ws_conv_wgg_m_11_3211264_s14, %c128, %c25088, %c128) {kcert.stage = "s14_archived_conv_winograd_gemm_13"} : (memref<16384xf32>, memref<3211264xf32>, memref<3211264xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_0(%ws_conv_wgg_u_12_16384_s14, %ws_conv_wgg_v_12_3211264_s14, %ws_conv_wgg_m_12_3211264_s14, %c128, %c25088, %c128) {kcert.stage = "s14_archived_conv_winograd_gemm_14"} : (memref<16384xf32>, memref<3211264xf32>, memref<3211264xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_0(%ws_conv_wgg_u_13_16384_s14, %ws_conv_wgg_v_13_3211264_s14, %ws_conv_wgg_m_13_3211264_s14, %c128, %c25088, %c128) {kcert.stage = "s14_archived_conv_winograd_gemm_15"} : (memref<16384xf32>, memref<3211264xf32>, memref<3211264xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_0(%ws_conv_wgg_u_14_16384_s14, %ws_conv_wgg_v_14_3211264_s14, %ws_conv_wgg_m_14_3211264_s14, %c128, %c25088, %c128) {kcert.stage = "s14_archived_conv_winograd_gemm_16"} : (memref<16384xf32>, memref<3211264xf32>, memref<3211264xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_0(%ws_conv_wgg_u_15_16384_s14, %ws_conv_wgg_v_15_3211264_s14, %ws_conv_wgg_m_15_3211264_s14, %c128, %c25088, %c128) {kcert.stage = "s14_archived_conv_winograd_gemm_17"} : (memref<16384xf32>, memref<3211264xf32>, memref<3211264xf32>, index, index, index) -> ()
    func.call @conv_wgg_output(%ws_conv_wgg_m_0_3211264_s14, %ws_conv_wgg_m_1_3211264_s14, %ws_conv_wgg_m_2_3211264_s14, %ws_conv_wgg_m_3_3211264_s14, %ws_conv_wgg_m_4_3211264_s14, %ws_conv_wgg_m_5_3211264_s14, %ws_conv_wgg_m_6_3211264_s14, %ws_conv_wgg_m_7_3211264_s14, %ws_conv_wgg_m_8_3211264_s14, %ws_conv_wgg_m_9_3211264_s14, %ws_conv_wgg_m_10_3211264_s14, %ws_conv_wgg_m_11_3211264_s14, %ws_conv_wgg_m_12_3211264_s14, %ws_conv_wgg_m_13_3211264_s14, %ws_conv_wgg_m_14_3211264_s14, %ws_conv_wgg_m_15_3211264_s14, %s65, %s13, %c12845056) {kcert.stage = "s14_archived_conv_winograd_gemm_18"} : (memref<3211264xf32>, memref<3211264xf32>, memref<3211264xf32>, memref<3211264xf32>, memref<3211264xf32>, memref<3211264xf32>, memref<3211264xf32>, memref<3211264xf32>, memref<3211264xf32>, memref<3211264xf32>, memref<3211264xf32>, memref<3211264xf32>, memref<3211264xf32>, memref<3211264xf32>, memref<3211264xf32>, memref<3211264xf32>, memref<12845056xf32>, memref<128xf32>, index) -> ()
    func.call @bn_partials_shifted_0(%s65, %ws_bn_32768_a_s15, %ws_bn_32768_b_s15, %c128) {kcert.stage = "s15_archived_bn_stats_0"} : (memref<12845056xf32>, memref<32768xf32>, memref<32768xf32>, index) -> ()
    func.call @bn_reduce_shifted_0(%s65, %ws_bn_32768_a_s15, %ws_bn_32768_b_s15, %s68, %s69, %ws_bn_128_var_s15, %c128) {kcert.stage = "s15_archived_bn_stats_1"} : (memref<12845056xf32>, memref<32768xf32>, memref<32768xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_update_0(%s35, %s36, %s68, %ws_bn_128_var_s15, %c128) {kcert.stage = "s15_archived_bn_stats_2"} : (memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_apply_0(%s65, %s68, %s69, %s14, %s15, %s70, %c12845056) {kcert.stage = "s16_archived_bn_apply"} : (memref<12845056xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<12845056xf32>, index) -> ()
    func.call @pool_0(%s70, %s71, %c1024) {kcert.stage = "s18_archived_pool"} : (memref<12845056xf32>, memref<3211264xf32>, index) -> ()
    func.call @conv_wgg_weight_1(%s16, %ws_conv_wgg_u_524288_s19, %c524288) {kcert.stage = "s19_archived_conv_winograd_gemm_0"} : (memref<294912xf32>, memref<524288xf32>, index) -> ()
    func.call @conv_wgg_input_1(%s71, %ws_conv_wgg_v_12845056_s19, %c12845056) {kcert.stage = "s19_archived_conv_winograd_gemm_1"} : (memref<3211264xf32>, memref<12845056xf32>, index) -> ()
    func.call @conv_wgg_gemm(%ws_conv_wgg_u_524288_s19, %ws_conv_wgg_v_12845056_s19, %ws_conv_wgg_m_25690112_s19, %c4096, %c6272, %c128) {kcert.stage = "s19_archived_conv_winograd_gemm_2"} : (memref<524288xf32>, memref<12845056xf32>, memref<25690112xf32>, index, index, index) -> ()
    func.call @conv_wgg_output_0(%ws_conv_wgg_m_25690112_s19, %s73, %s17, %c6422528) {kcert.stage = "s19_archived_conv_winograd_gemm_3"} : (memref<25690112xf32>, memref<6422528xf32>, memref<256xf32>, index) -> ()
    func.call @bn_partials_shifted_1(%s73, %ws_bn_65536_a_s20, %ws_bn_65536_b_s20, %c256) {kcert.stage = "s20_archived_bn_stats_0"} : (memref<6422528xf32>, memref<65536xf32>, memref<65536xf32>, index) -> ()
    func.call @bn_reduce_shifted_1(%s73, %ws_bn_65536_a_s20, %ws_bn_65536_b_s20, %s76, %s77, %ws_bn_256_var_s20, %c256) {kcert.stage = "s20_archived_bn_stats_1"} : (memref<6422528xf32>, memref<65536xf32>, memref<65536xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_update_1(%s38, %s39, %s76, %ws_bn_256_var_s20, %c256) {kcert.stage = "s20_archived_bn_stats_2"} : (memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_1(%s73, %s76, %s77, %s18, %s19, %s78, %c6422528) {kcert.stage = "s21_archived_bn_apply"} : (memref<6422528xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<6422528xf32>, index) -> ()
    func.call @conv_wgg_weight_2(%s20, %ws_conv_wgg_u_1048576_s23, %c1048576) {kcert.stage = "s23_archived_conv_winograd_gemm_0"} : (memref<589824xf32>, memref<1048576xf32>, index) -> ()
    func.call @conv_wgg_input_2(%s78, %ws_conv_wgg_v_25690112_s23, %c25690112) {kcert.stage = "s23_archived_conv_winograd_gemm_1"} : (memref<6422528xf32>, memref<25690112xf32>, index) -> ()
    func.call @conv_wgg_gemm_0(%ws_conv_wgg_u_1048576_s23, %ws_conv_wgg_v_25690112_s23, %ws_conv_wgg_m_25690112_s23, %c4096, %c6272, %c256) {kcert.stage = "s23_archived_conv_winograd_gemm_2"} : (memref<1048576xf32>, memref<25690112xf32>, memref<25690112xf32>, index, index, index) -> ()
    func.call @conv_wgg_output_0(%ws_conv_wgg_m_25690112_s23, %s79, %s21, %c6422528) {kcert.stage = "s23_archived_conv_winograd_gemm_3"} : (memref<25690112xf32>, memref<6422528xf32>, memref<256xf32>, index) -> ()
    func.call @bn_partials_shifted_1(%s79, %ws_bn_65536_a_s24, %ws_bn_65536_b_s24, %c256) {kcert.stage = "s24_archived_bn_stats_0"} : (memref<6422528xf32>, memref<65536xf32>, memref<65536xf32>, index) -> ()
    func.call @bn_reduce_shifted_1(%s79, %ws_bn_65536_a_s24, %ws_bn_65536_b_s24, %s82, %s83, %ws_bn_256_var_s24, %c256) {kcert.stage = "s24_archived_bn_stats_1"} : (memref<6422528xf32>, memref<65536xf32>, memref<65536xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_update_1(%s41, %s42, %s82, %ws_bn_256_var_s24, %c256) {kcert.stage = "s24_archived_bn_stats_2"} : (memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_1(%s79, %s82, %s83, %s22, %s23, %s84, %c6422528) {kcert.stage = "s25_archived_bn_apply"} : (memref<6422528xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<6422528xf32>, index) -> ()
    func.call @pool_1(%s84, %s85, %c2048) {kcert.stage = "s27_archived_pool"} : (memref<6422528xf32>, memref<1605632xf32>, index) -> ()
    func.call @pool_2(%s85, %s87, %c8) {kcert.stage = "s28_archived_pool"} : (memref<1605632xf32>, memref<2048xf32>, index) -> ()
    func.call @l3_addmm(%s87, %s24, %s88, %s25, %c8, %c10, %c256) {kcert.stage = "s29_archived_gemm_folds"} : (memref<2048xf32>, memref<2560xf32>, memref<80xf32>, memref<10xf32>, index, index, index) -> ()
    return
  }

  func.func @conv_pad(%input: memref<1204224xf32>, %output: memref<1225824xf32>, %count: index) {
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
      %xl = memref.load %input[%address] : memref<1204224xf32>
      %x = arith.select %inside, %xl, %f00000000 : f32
      memref.store %x, %output[%i] : memref<1225824xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d(%input: memref<1225824xf32>, %weight: memref<1728xf32>, %output: memref<25690112xf32>, %rows: index) {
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
          %x = memref.load %input[%address] : memref<1225824xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<1728xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<25690112xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue(%output: memref<25690112xf32>, %bias: memref<64xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c50176 = arith.constant 50176 : index
    %c64 = arith.constant 64 : index
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<25690112xf32>
      %plane = arith.divui %i, %c50176 : index
      %channel = arith.remui %plane, %c64 : index
      %bv = memref.load %bias[%channel] : memref<64xf32>
      %biased = arith.addf %v, %bv : f32
      memref.store %biased, %output[%i] : memref<25690112xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @tensor_op(%buf0: memref<1xi64>, %buf1: memref<1xi64>, %buf2: memref<1xi64>, %buf3: memref<1xi64>, %buf4: memref<1xi64>, %buf5: memref<1xi64>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %scalar0 = arith.constant 1 : i64
    %scalar1 = arith.constant 1 : i64
    %scalar2 = arith.constant 1 : i64
    %scalar3 = arith.constant 1 : i64
    %scalar4 = arith.constant 1 : i64
    %scalar5 = arith.constant 1 : i64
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
      %x3 = memref.load %buf3[%i] : memref<1xi64>
      %r3 = arith.addi %x3, %scalar3 : i64
      memref.store %r3, %buf3[%i] : memref<1xi64>
      %x4 = memref.load %buf4[%i] : memref<1xi64>
      %r4 = arith.addi %x4, %scalar4 : i64
      memref.store %r4, %buf4[%i] : memref<1xi64>
      %x5 = memref.load %buf5[%i] : memref<1xi64>
      %r5 = arith.addi %x5, %scalar5 : i64
      memref.store %r5, %buf5[%i] : memref<1xi64>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_partials_shifted(%x: memref<25690112xf32>, %partial: memref<65536xf32>, %partial2: memref<65536xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 50176 : index
    %chw = arith.constant 3211264 : index
    %chunk = arith.constant 392 : index
    %chunks = arith.constant 1024 : index
    %per_plane = arith.constant 128 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<25690112xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<25690112xf32>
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

  func.func @bn_reduce_shifted(%x: memref<25690112xf32>, %partial: memref<65536xf32>, %partial2: memref<65536xf32>, %save_mean: memref<64xf32>, %save_invstd: memref<64xf32>, %variance: memref<64xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 1024 : index
    %hw = arith.constant 50176 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x48C40000 : f32
    %fdegrees = arith.constant 0x48C3FFE0 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %row_base = arith.muli %channel, %chunks : index
      scf.for %slot = %zero to %one step %one {
        %plane = arith.muli %channel, %hw : index
        %shift = memref.load %x[%plane] : memref<25690112xf32>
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
    %fcount = arith.constant 0x48C40000 : f32
    %fdegrees = arith.constant 0x48C3FFE0 : f32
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

  func.func @bn_apply(%x: memref<25690112xf32>, %save_mean: memref<64xf32>, %save_invstd: memref<64xf32>, %weight: memref<64xf32>, %bias: memref<64xf32>, %y: memref<25690112xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 50176 : index
    %channels = arith.constant 64 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<25690112xf32>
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
      memref.store %tail0, %y[%i] : memref<25690112xf32>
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

  func.func @conv_transpose2d_winograd(%input: memref<25690112xf32>, %weight: memref<18432xf32, strided<[1], offset: ?>>, %output: memref<12845056xf32, strided<[1], offset: ?>>, %rows: index) {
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
          %l00 = memref.load %input[%a00] : memref<25690112xf32>
          %d00 = arith.select %in00, %l00, %zero_float : f32
          %a01 = arith.addi %xb, %off01 : index
          %l01 = memref.load %input[%a01] : memref<25690112xf32>
          %d01 = arith.select %in01, %l01, %zero_float : f32
          %a02 = arith.addi %xb, %off02 : index
          %l02 = memref.load %input[%a02] : memref<25690112xf32>
          %d02 = arith.select %in02, %l02, %zero_float : f32
          %a03 = arith.addi %xb, %off03 : index
          %l03 = memref.load %input[%a03] : memref<25690112xf32>
          %d03 = arith.select %in03, %l03, %zero_float : f32
          %a10 = arith.addi %xb, %off10 : index
          %l10 = memref.load %input[%a10] : memref<25690112xf32>
          %d10 = arith.select %in10, %l10, %zero_float : f32
          %a11 = arith.addi %xb, %off11 : index
          %l11 = memref.load %input[%a11] : memref<25690112xf32>
          %d11 = arith.select %in11, %l11, %zero_float : f32
          %a12 = arith.addi %xb, %off12 : index
          %l12 = memref.load %input[%a12] : memref<25690112xf32>
          %d12 = arith.select %in12, %l12, %zero_float : f32
          %a13 = arith.addi %xb, %off13 : index
          %l13 = memref.load %input[%a13] : memref<25690112xf32>
          %d13 = arith.select %in13, %l13, %zero_float : f32
          %a20 = arith.addi %xb, %off20 : index
          %l20 = memref.load %input[%a20] : memref<25690112xf32>
          %d20 = arith.select %in20, %l20, %zero_float : f32
          %a21 = arith.addi %xb, %off21 : index
          %l21 = memref.load %input[%a21] : memref<25690112xf32>
          %d21 = arith.select %in21, %l21, %zero_float : f32
          %a22 = arith.addi %xb, %off22 : index
          %l22 = memref.load %input[%a22] : memref<25690112xf32>
          %d22 = arith.select %in22, %l22, %zero_float : f32
          %a23 = arith.addi %xb, %off23 : index
          %l23 = memref.load %input[%a23] : memref<25690112xf32>
          %d23 = arith.select %in23, %l23, %zero_float : f32
          %a30 = arith.addi %xb, %off30 : index
          %l30 = memref.load %input[%a30] : memref<25690112xf32>
          %d30 = arith.select %in30, %l30, %zero_float : f32
          %a31 = arith.addi %xb, %off31 : index
          %l31 = memref.load %input[%a31] : memref<25690112xf32>
          %d31 = arith.select %in31, %l31, %zero_float : f32
          %a32 = arith.addi %xb, %off32 : index
          %l32 = memref.load %input[%a32] : memref<25690112xf32>
          %d32 = arith.select %in32, %l32, %zero_float : f32
          %a33 = arith.addi %xb, %off33 : index
          %l33 = memref.load %input[%a33] : memref<25690112xf32>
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
        memref.store %y, %output[%out_index] : memref<12845056xf32, strided<[1], offset: ?>>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_winograd_gather(%y: memref<25690112xf32>, %out: memref<25690112xf32>, %bias: memref<64xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c224 = arith.constant 224 : index
    %c64 = arith.constant 64 : index
    %c32 = arith.constant 32 : index
    %c256 = arith.constant 256 : index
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
      %q0 = arith.muli %s, %c256 : index
      %q1 = arith.muli %b, %c32 : index
      %q2 = arith.addi %q0, %q1 : index
      %row = arith.addi %q2, %o : index
      %p0 = arith.muli %row, %c50176 : index
      %p1 = arith.muli %oh, %c224 : index
      %p2 = arith.addi %p0, %p1 : index
      %src = arith.addi %p2, %ow : index
      %v = memref.load %y[%src] : memref<25690112xf32>
      %bv = memref.load %bias[%channel] : memref<64xf32>
      %biased = arith.addf %v, %bv : f32
      memref.store %biased, %out[%i] : memref<25690112xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @pool(%input: memref<25690112xf32>, %output: memref<6422528xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %height = arith.constant 224 : index
    %width = arith.constant 224 : index
    %plane = arith.constant 50176 : index
    %outputs = arith.constant 12544 : index
    %inner = arith.constant 12544 : index
    %outer_pitch = arith.constant 50176 : index
    %output_width = arith.constant 112 : index
    %window_width = arith.constant 2 : index
    %window_count = arith.constant 4 : index
    %stride_h = arith.constant 2 : index
    %stride_w = arith.constant 2 : index
    %dilation_h = arith.constant 1 : index
    %dilation_w = arith.constant 1 : index
    %neg_inf = arith.constant 0xFF800000 : f32
    scf.for %outer = %zero to %count step %one {
      %base = arith.muli %outer, %outer_pitch : index
      %out_base = arith.muli %outer, %inner : index
      scf.for %position = %zero to %inner step %one {
        %result = scf.for %lane = %zero to %window_count step %one iter_args(%acc = %neg_inf) -> (f32) {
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
          %loaded = memref.load %input[%address] : memref<25690112xf32>
          %acc_ordered = arith.cmpf ole, %acc, %acc : f32
          %keep_acc = arith.cmpf ole, %loaded, %acc : f32
          %picked = arith.select %keep_acc, %acc, %loaded : f32
          %retain_nan = arith.select %acc_ordered, %picked, %acc : f32
          %v_ordered = arith.cmpf ole, %loaded, %loaded : f32
          %next = arith.select %v_ordered, %retain_nan, %loaded : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %result, %output[%out_index] : memref<6422528xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_wgg_weight(%w: memref<73728xf32>, %u_00: memref<8192xf32>, %u_01: memref<8192xf32>, %u_02: memref<8192xf32>, %u_03: memref<8192xf32>, %u_10: memref<8192xf32>, %u_11: memref<8192xf32>, %u_12: memref<8192xf32>, %u_13: memref<8192xf32>, %u_20: memref<8192xf32>, %u_21: memref<8192xf32>, %u_22: memref<8192xf32>, %u_23: memref<8192xf32>, %u_30: memref<8192xf32>, %u_31: memref<8192xf32>, %u_32: memref<8192xf32>, %u_33: memref<8192xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c9 = arith.constant 9 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c3 = arith.constant 3 : index
    %c4 = arith.constant 4 : index
    %c5 = arith.constant 5 : index
    %c6 = arith.constant 6 : index
    %c7 = arith.constant 7 : index
    %c8 = arith.constant 8 : index
    %f3f000000 = arith.constant 0x3F000000 : f32
    scf.for %i = %zero to %count step %one {
      %wb = arith.muli %i, %c9 : index
      %g00 = memref.load %w[%wb] : memref<73728xf32>
      %ga01 = arith.addi %wb, %c1 : index
      %g01 = memref.load %w[%ga01] : memref<73728xf32>
      %ga02 = arith.addi %wb, %c2 : index
      %g02 = memref.load %w[%ga02] : memref<73728xf32>
      %ga10 = arith.addi %wb, %c3 : index
      %g10 = memref.load %w[%ga10] : memref<73728xf32>
      %ga11 = arith.addi %wb, %c4 : index
      %g11 = memref.load %w[%ga11] : memref<73728xf32>
      %ga12 = arith.addi %wb, %c5 : index
      %g12 = memref.load %w[%ga12] : memref<73728xf32>
      %ga20 = arith.addi %wb, %c6 : index
      %g20 = memref.load %w[%ga20] : memref<73728xf32>
      %ga21 = arith.addi %wb, %c7 : index
      %g21 = memref.load %w[%ga21] : memref<73728xf32>
      %ga22 = arith.addi %wb, %c8 : index
      %g22 = memref.load %w[%ga22] : memref<73728xf32>
      %te0 = arith.addf %g00, %g20 : f32
      %tf10 = arith.addf %te0, %g10 : f32
      %t10 = arith.mulf %tf10, %f3f000000 : f32
      %tf20 = arith.subf %te0, %g10 : f32
      %t20 = arith.mulf %tf20, %f3f000000 : f32
      %te1 = arith.addf %g01, %g21 : f32
      %tf11 = arith.addf %te1, %g11 : f32
      %t11 = arith.mulf %tf11, %f3f000000 : f32
      %tf21 = arith.subf %te1, %g11 : f32
      %t21 = arith.mulf %tf21, %f3f000000 : f32
      %te2 = arith.addf %g02, %g22 : f32
      %tf12 = arith.addf %te2, %g12 : f32
      %t12 = arith.mulf %tf12, %f3f000000 : f32
      %tf22 = arith.subf %te2, %g12 : f32
      %t22 = arith.mulf %tf22, %f3f000000 : f32
      %ue0 = arith.addf %g00, %g02 : f32
      %uf01 = arith.addf %ue0, %g01 : f32
      %u01 = arith.mulf %uf01, %f3f000000 : f32
      %uf02 = arith.subf %ue0, %g01 : f32
      %u02 = arith.mulf %uf02, %f3f000000 : f32
      %ue1 = arith.addf %t10, %t12 : f32
      %uf11 = arith.addf %ue1, %t11 : f32
      %u11 = arith.mulf %uf11, %f3f000000 : f32
      %uf12 = arith.subf %ue1, %t11 : f32
      %u12 = arith.mulf %uf12, %f3f000000 : f32
      %ue2 = arith.addf %t20, %t22 : f32
      %uf21 = arith.addf %ue2, %t21 : f32
      %u21 = arith.mulf %uf21, %f3f000000 : f32
      %uf22 = arith.subf %ue2, %t21 : f32
      %u22 = arith.mulf %uf22, %f3f000000 : f32
      %ue3 = arith.addf %g20, %g22 : f32
      %uf31 = arith.addf %ue3, %g21 : f32
      %u31 = arith.mulf %uf31, %f3f000000 : f32
      %uf32 = arith.subf %ue3, %g21 : f32
      %u32 = arith.mulf %uf32, %f3f000000 : f32
      memref.store %g00, %u_00[%i] : memref<8192xf32>
      memref.store %u01, %u_01[%i] : memref<8192xf32>
      memref.store %u02, %u_02[%i] : memref<8192xf32>
      memref.store %g02, %u_03[%i] : memref<8192xf32>
      memref.store %t10, %u_10[%i] : memref<8192xf32>
      memref.store %u11, %u_11[%i] : memref<8192xf32>
      memref.store %u12, %u_12[%i] : memref<8192xf32>
      memref.store %t12, %u_13[%i] : memref<8192xf32>
      memref.store %t20, %u_20[%i] : memref<8192xf32>
      memref.store %u21, %u_21[%i] : memref<8192xf32>
      memref.store %u22, %u_22[%i] : memref<8192xf32>
      memref.store %t22, %u_23[%i] : memref<8192xf32>
      memref.store %g20, %u_30[%i] : memref<8192xf32>
      memref.store %u31, %u_31[%i] : memref<8192xf32>
      memref.store %u32, %u_32[%i] : memref<8192xf32>
      memref.store %g22, %u_33[%i] : memref<8192xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_input(%x: memref<6422528xf32>, %v_00: memref<1605632xf32>, %v_01: memref<1605632xf32>, %v_02: memref<1605632xf32>, %v_03: memref<1605632xf32>, %v_10: memref<1605632xf32>, %v_11: memref<1605632xf32>, %v_12: memref<1605632xf32>, %v_13: memref<1605632xf32>, %v_20: memref<1605632xf32>, %v_21: memref<1605632xf32>, %v_22: memref<1605632xf32>, %v_23: memref<1605632xf32>, %v_30: memref<1605632xf32>, %v_31: memref<1605632xf32>, %v_32: memref<1605632xf32>, %v_33: memref<1605632xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c25088 = arith.constant 25088 : index
    %c56 = arith.constant 56 : index
    %c64 = arith.constant 64 : index
    %c12544 = arith.constant 12544 : index
    %c2 = arith.constant 2 : index
    %c1 = arith.constant 1 : index
    %c113 = arith.constant 113 : index
    %c111 = arith.constant 111 : index
    %c112 = arith.constant 112 : index
    %c3 = arith.constant 3 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %t = arith.remui %i, %c25088 : index
      %ic = arith.divui %i, %c25088 : index
      %tw = arith.remui %t, %c56 : index
      %r1 = arith.divui %t, %c56 : index
      %th = arith.remui %r1, %c56 : index
      %b = arith.divui %r1, %c56 : index
      %bc0 = arith.muli %b, %c64 : index
      %bc = arith.addi %bc0, %ic : index
      %base = arith.muli %bc, %c12544 : index
      %h0 = arith.muli %th, %c2 : index
      %w0 = arith.muli %tw, %c2 : index
      %ph0 = arith.addi %h0, %zero : index
      %loh0 = arith.cmpi uge, %ph0, %c1 : index
      %hih0 = arith.cmpi ult, %ph0, %c113 : index
      %inh0 = arith.andi %loh0, %hih0 : i1
      %sh0 = arith.addi %ph0, %c111 : index
      %ch0 = arith.remui %sh0, %c112 : index
      %oh0 = arith.muli %ch0, %c112 : index
      %ph1 = arith.addi %h0, %c1 : index
      %loh1 = arith.cmpi uge, %ph1, %c1 : index
      %hih1 = arith.cmpi ult, %ph1, %c113 : index
      %inh1 = arith.andi %loh1, %hih1 : i1
      %sh1 = arith.addi %ph1, %c111 : index
      %ch1 = arith.remui %sh1, %c112 : index
      %oh1 = arith.muli %ch1, %c112 : index
      %ph2 = arith.addi %h0, %c2 : index
      %loh2 = arith.cmpi uge, %ph2, %c1 : index
      %hih2 = arith.cmpi ult, %ph2, %c113 : index
      %inh2 = arith.andi %loh2, %hih2 : i1
      %sh2 = arith.addi %ph2, %c111 : index
      %ch2 = arith.remui %sh2, %c112 : index
      %oh2 = arith.muli %ch2, %c112 : index
      %ph3 = arith.addi %h0, %c3 : index
      %loh3 = arith.cmpi uge, %ph3, %c1 : index
      %hih3 = arith.cmpi ult, %ph3, %c113 : index
      %inh3 = arith.andi %loh3, %hih3 : i1
      %sh3 = arith.addi %ph3, %c111 : index
      %ch3 = arith.remui %sh3, %c112 : index
      %oh3 = arith.muli %ch3, %c112 : index
      %pw0 = arith.addi %w0, %zero : index
      %low0 = arith.cmpi uge, %pw0, %c1 : index
      %hiw0 = arith.cmpi ult, %pw0, %c113 : index
      %inw0 = arith.andi %low0, %hiw0 : i1
      %sw0 = arith.addi %pw0, %c111 : index
      %cw0 = arith.remui %sw0, %c112 : index
      %pw1 = arith.addi %w0, %c1 : index
      %low1 = arith.cmpi uge, %pw1, %c1 : index
      %hiw1 = arith.cmpi ult, %pw1, %c113 : index
      %inw1 = arith.andi %low1, %hiw1 : i1
      %sw1 = arith.addi %pw1, %c111 : index
      %cw1 = arith.remui %sw1, %c112 : index
      %pw2 = arith.addi %w0, %c2 : index
      %low2 = arith.cmpi uge, %pw2, %c1 : index
      %hiw2 = arith.cmpi ult, %pw2, %c113 : index
      %inw2 = arith.andi %low2, %hiw2 : i1
      %sw2 = arith.addi %pw2, %c111 : index
      %cw2 = arith.remui %sw2, %c112 : index
      %pw3 = arith.addi %w0, %c3 : index
      %low3 = arith.cmpi uge, %pw3, %c1 : index
      %hiw3 = arith.cmpi ult, %pw3, %c113 : index
      %inw3 = arith.andi %low3, %hiw3 : i1
      %sw3 = arith.addi %pw3, %c111 : index
      %cw3 = arith.remui %sw3, %c112 : index
      %in00 = arith.andi %inh0, %inw0 : i1
      %off00 = arith.addi %oh0, %cw0 : index
      %a00 = arith.addi %base, %off00 : index
      %l00 = memref.load %x[%a00] : memref<6422528xf32>
      %d00 = arith.select %in00, %l00, %f00000000 : f32
      %in01 = arith.andi %inh0, %inw1 : i1
      %off01 = arith.addi %oh0, %cw1 : index
      %a01 = arith.addi %base, %off01 : index
      %l01 = memref.load %x[%a01] : memref<6422528xf32>
      %d01 = arith.select %in01, %l01, %f00000000 : f32
      %in02 = arith.andi %inh0, %inw2 : i1
      %off02 = arith.addi %oh0, %cw2 : index
      %a02 = arith.addi %base, %off02 : index
      %l02 = memref.load %x[%a02] : memref<6422528xf32>
      %d02 = arith.select %in02, %l02, %f00000000 : f32
      %in03 = arith.andi %inh0, %inw3 : i1
      %off03 = arith.addi %oh0, %cw3 : index
      %a03 = arith.addi %base, %off03 : index
      %l03 = memref.load %x[%a03] : memref<6422528xf32>
      %d03 = arith.select %in03, %l03, %f00000000 : f32
      %in10 = arith.andi %inh1, %inw0 : i1
      %off10 = arith.addi %oh1, %cw0 : index
      %a10 = arith.addi %base, %off10 : index
      %l10 = memref.load %x[%a10] : memref<6422528xf32>
      %d10 = arith.select %in10, %l10, %f00000000 : f32
      %in11 = arith.andi %inh1, %inw1 : i1
      %off11 = arith.addi %oh1, %cw1 : index
      %a11 = arith.addi %base, %off11 : index
      %l11 = memref.load %x[%a11] : memref<6422528xf32>
      %d11 = arith.select %in11, %l11, %f00000000 : f32
      %in12 = arith.andi %inh1, %inw2 : i1
      %off12 = arith.addi %oh1, %cw2 : index
      %a12 = arith.addi %base, %off12 : index
      %l12 = memref.load %x[%a12] : memref<6422528xf32>
      %d12 = arith.select %in12, %l12, %f00000000 : f32
      %in13 = arith.andi %inh1, %inw3 : i1
      %off13 = arith.addi %oh1, %cw3 : index
      %a13 = arith.addi %base, %off13 : index
      %l13 = memref.load %x[%a13] : memref<6422528xf32>
      %d13 = arith.select %in13, %l13, %f00000000 : f32
      %in20 = arith.andi %inh2, %inw0 : i1
      %off20 = arith.addi %oh2, %cw0 : index
      %a20 = arith.addi %base, %off20 : index
      %l20 = memref.load %x[%a20] : memref<6422528xf32>
      %d20 = arith.select %in20, %l20, %f00000000 : f32
      %in21 = arith.andi %inh2, %inw1 : i1
      %off21 = arith.addi %oh2, %cw1 : index
      %a21 = arith.addi %base, %off21 : index
      %l21 = memref.load %x[%a21] : memref<6422528xf32>
      %d21 = arith.select %in21, %l21, %f00000000 : f32
      %in22 = arith.andi %inh2, %inw2 : i1
      %off22 = arith.addi %oh2, %cw2 : index
      %a22 = arith.addi %base, %off22 : index
      %l22 = memref.load %x[%a22] : memref<6422528xf32>
      %d22 = arith.select %in22, %l22, %f00000000 : f32
      %in23 = arith.andi %inh2, %inw3 : i1
      %off23 = arith.addi %oh2, %cw3 : index
      %a23 = arith.addi %base, %off23 : index
      %l23 = memref.load %x[%a23] : memref<6422528xf32>
      %d23 = arith.select %in23, %l23, %f00000000 : f32
      %in30 = arith.andi %inh3, %inw0 : i1
      %off30 = arith.addi %oh3, %cw0 : index
      %a30 = arith.addi %base, %off30 : index
      %l30 = memref.load %x[%a30] : memref<6422528xf32>
      %d30 = arith.select %in30, %l30, %f00000000 : f32
      %in31 = arith.andi %inh3, %inw1 : i1
      %off31 = arith.addi %oh3, %cw1 : index
      %a31 = arith.addi %base, %off31 : index
      %l31 = memref.load %x[%a31] : memref<6422528xf32>
      %d31 = arith.select %in31, %l31, %f00000000 : f32
      %in32 = arith.andi %inh3, %inw2 : i1
      %off32 = arith.addi %oh3, %cw2 : index
      %a32 = arith.addi %base, %off32 : index
      %l32 = memref.load %x[%a32] : memref<6422528xf32>
      %d32 = arith.select %in32, %l32, %f00000000 : f32
      %in33 = arith.andi %inh3, %inw3 : i1
      %off33 = arith.addi %oh3, %cw3 : index
      %a33 = arith.addi %base, %off33 : index
      %l33 = memref.load %x[%a33] : memref<6422528xf32>
      %d33 = arith.select %in33, %l33, %f00000000 : f32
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
      memref.store %v00, %v_00[%i] : memref<1605632xf32>
      memref.store %v01, %v_01[%i] : memref<1605632xf32>
      memref.store %v02, %v_02[%i] : memref<1605632xf32>
      memref.store %v03, %v_03[%i] : memref<1605632xf32>
      memref.store %v10, %v_10[%i] : memref<1605632xf32>
      memref.store %v11, %v_11[%i] : memref<1605632xf32>
      memref.store %v12, %v_12[%i] : memref<1605632xf32>
      memref.store %v13, %v_13[%i] : memref<1605632xf32>
      memref.store %v20, %v_20[%i] : memref<1605632xf32>
      memref.store %v21, %v_21[%i] : memref<1605632xf32>
      memref.store %v22, %v_22[%i] : memref<1605632xf32>
      memref.store %v23, %v_23[%i] : memref<1605632xf32>
      memref.store %v30, %v_30[%i] : memref<1605632xf32>
      memref.store %v31, %v_31[%i] : memref<1605632xf32>
      memref.store %v32, %v_32[%i] : memref<1605632xf32>
      memref.store %v33, %v_33[%i] : memref<1605632xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_gemm_plane(%a: memref<8192xf32>, %b: memref<1605632xf32>, %c: memref<3211264xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 64 : index
    %n = arith.constant 25088 : index
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %inner, %n : index
          %b_index = arith.addi %b_base, %column : index
          %av = memref.load %a[%a_index] : memref<8192xf32>
          %bv = memref.load %b[%b_index] : memref<1605632xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<3211264xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_wgg_output(%m_00: memref<3211264xf32>, %m_01: memref<3211264xf32>, %m_02: memref<3211264xf32>, %m_03: memref<3211264xf32>, %m_10: memref<3211264xf32>, %m_11: memref<3211264xf32>, %m_12: memref<3211264xf32>, %m_13: memref<3211264xf32>, %m_20: memref<3211264xf32>, %m_21: memref<3211264xf32>, %m_22: memref<3211264xf32>, %m_23: memref<3211264xf32>, %m_30: memref<3211264xf32>, %m_31: memref<3211264xf32>, %m_32: memref<3211264xf32>, %m_33: memref<3211264xf32>, %out: memref<12845056xf32>, %bias: memref<128xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c112 = arith.constant 112 : index
    %c128 = arith.constant 128 : index
    %c2 = arith.constant 2 : index
    %c56 = arith.constant 56 : index
    %c25088 = arith.constant 25088 : index
    scf.for %i = %zero to %count step %one {
      %ow = arith.remui %i, %c112 : index
      %r1 = arith.divui %i, %c112 : index
      %oh = arith.remui %r1, %c112 : index
      %r2 = arith.divui %r1, %c112 : index
      %ch = arith.remui %r2, %c128 : index
      %b = arith.divui %r2, %c128 : index
      %th = arith.divui %oh, %c2 : index
      %tw = arith.divui %ow, %c2 : index
      %t0 = arith.muli %b, %c56 : index
      %t1 = arith.addi %t0, %th : index
      %t2 = arith.muli %t1, %c56 : index
      %t = arith.addi %t2, %tw : index
      %mo = arith.muli %ch, %c25088 : index
      %mb = arith.addi %mo, %t : index
      %m00 = memref.load %m_00[%mb] : memref<3211264xf32>
      %m01 = memref.load %m_01[%mb] : memref<3211264xf32>
      %m02 = memref.load %m_02[%mb] : memref<3211264xf32>
      %m03 = memref.load %m_03[%mb] : memref<3211264xf32>
      %m10 = memref.load %m_10[%mb] : memref<3211264xf32>
      %m11 = memref.load %m_11[%mb] : memref<3211264xf32>
      %m12 = memref.load %m_12[%mb] : memref<3211264xf32>
      %m13 = memref.load %m_13[%mb] : memref<3211264xf32>
      %m20 = memref.load %m_20[%mb] : memref<3211264xf32>
      %m21 = memref.load %m_21[%mb] : memref<3211264xf32>
      %m22 = memref.load %m_22[%mb] : memref<3211264xf32>
      %m23 = memref.load %m_23[%mb] : memref<3211264xf32>
      %m30 = memref.load %m_30[%mb] : memref<3211264xf32>
      %m31 = memref.load %m_31[%mb] : memref<3211264xf32>
      %m32 = memref.load %m_32[%mb] : memref<3211264xf32>
      %m33 = memref.load %m_33[%mb] : memref<3211264xf32>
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
      %pr = arith.remui %oh, %c2 : index
      %qr = arith.remui %ow, %c2 : index
      %p0 = arith.cmpi eq, %pr, %zero : index
      %q0 = arith.cmpi eq, %qr, %zero : index
      %yr0 = arith.select %q0, %y00, %y01 : f32
      %yr1 = arith.select %q0, %y10, %y11 : f32
      %y = arith.select %p0, %yr0, %yr1 : f32
      %bv = memref.load %bias[%ch] : memref<128xf32>
      %biased = arith.addf %y, %bv : f32
      memref.store %biased, %out[%i] : memref<12845056xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_partials_shifted_0(%x: memref<12845056xf32>, %partial: memref<32768xf32>, %partial2: memref<32768xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 12544 : index
    %chw = arith.constant 1605632 : index
    %chunk = arith.constant 392 : index
    %chunks = arith.constant 256 : index
    %per_plane = arith.constant 32 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %chunk_n = arith.divui %s, %per_plane : index
        %chunk_j = arith.remui %s, %per_plane : index
        %chunk_nb = arith.muli %chunk_n, %chw : index
        %chunk_pb = arith.addi %chunk_nb, %plane : index
        %chunk_r = arith.muli %chunk_j, %chunk : index
        %chunk_address = arith.addi %chunk_pb, %chunk_r : index
        %center = memref.load %x[%plane] : memref<12845056xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_a = arith.addi %chunk_address, %k : index
          %p_v = memref.load %x[%p_a] : memref<12845056xf32>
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

  func.func @bn_reduce_shifted_0(%x: memref<12845056xf32>, %partial: memref<32768xf32>, %partial2: memref<32768xf32>, %save_mean: memref<128xf32>, %save_invstd: memref<128xf32>, %variance: memref<128xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 256 : index
    %hw = arith.constant 12544 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x47C40000 : f32
    %fdegrees = arith.constant 0x47C3FF80 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %row_base = arith.muli %channel, %chunks : index
      scf.for %slot = %zero to %one step %one {
        %plane = arith.muli %channel, %hw : index
        %shift = memref.load %x[%plane] : memref<12845056xf32>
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

  func.func @bn_update_0(%running_mean: memref<128xf32>, %running_var: memref<128xf32>, %save_mean: memref<128xf32>, %variance: memref<128xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x47C40000 : f32
    %fdegrees = arith.constant 0x47C3FF80 : f32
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

  func.func @bn_apply_0(%x: memref<12845056xf32>, %save_mean: memref<128xf32>, %save_invstd: memref<128xf32>, %weight: memref<128xf32>, %bias: memref<128xf32>, %y: memref<12845056xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 12544 : index
    %channels = arith.constant 128 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<12845056xf32>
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
      memref.store %tail0, %y[%i] : memref<12845056xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_weight_0(%w: memref<147456xf32>, %u_00: memref<16384xf32>, %u_01: memref<16384xf32>, %u_02: memref<16384xf32>, %u_03: memref<16384xf32>, %u_10: memref<16384xf32>, %u_11: memref<16384xf32>, %u_12: memref<16384xf32>, %u_13: memref<16384xf32>, %u_20: memref<16384xf32>, %u_21: memref<16384xf32>, %u_22: memref<16384xf32>, %u_23: memref<16384xf32>, %u_30: memref<16384xf32>, %u_31: memref<16384xf32>, %u_32: memref<16384xf32>, %u_33: memref<16384xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c9 = arith.constant 9 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c3 = arith.constant 3 : index
    %c4 = arith.constant 4 : index
    %c5 = arith.constant 5 : index
    %c6 = arith.constant 6 : index
    %c7 = arith.constant 7 : index
    %c8 = arith.constant 8 : index
    %f3f000000 = arith.constant 0x3F000000 : f32
    scf.for %i = %zero to %count step %one {
      %wb = arith.muli %i, %c9 : index
      %g00 = memref.load %w[%wb] : memref<147456xf32>
      %ga01 = arith.addi %wb, %c1 : index
      %g01 = memref.load %w[%ga01] : memref<147456xf32>
      %ga02 = arith.addi %wb, %c2 : index
      %g02 = memref.load %w[%ga02] : memref<147456xf32>
      %ga10 = arith.addi %wb, %c3 : index
      %g10 = memref.load %w[%ga10] : memref<147456xf32>
      %ga11 = arith.addi %wb, %c4 : index
      %g11 = memref.load %w[%ga11] : memref<147456xf32>
      %ga12 = arith.addi %wb, %c5 : index
      %g12 = memref.load %w[%ga12] : memref<147456xf32>
      %ga20 = arith.addi %wb, %c6 : index
      %g20 = memref.load %w[%ga20] : memref<147456xf32>
      %ga21 = arith.addi %wb, %c7 : index
      %g21 = memref.load %w[%ga21] : memref<147456xf32>
      %ga22 = arith.addi %wb, %c8 : index
      %g22 = memref.load %w[%ga22] : memref<147456xf32>
      %te0 = arith.addf %g00, %g20 : f32
      %tf10 = arith.addf %te0, %g10 : f32
      %t10 = arith.mulf %tf10, %f3f000000 : f32
      %tf20 = arith.subf %te0, %g10 : f32
      %t20 = arith.mulf %tf20, %f3f000000 : f32
      %te1 = arith.addf %g01, %g21 : f32
      %tf11 = arith.addf %te1, %g11 : f32
      %t11 = arith.mulf %tf11, %f3f000000 : f32
      %tf21 = arith.subf %te1, %g11 : f32
      %t21 = arith.mulf %tf21, %f3f000000 : f32
      %te2 = arith.addf %g02, %g22 : f32
      %tf12 = arith.addf %te2, %g12 : f32
      %t12 = arith.mulf %tf12, %f3f000000 : f32
      %tf22 = arith.subf %te2, %g12 : f32
      %t22 = arith.mulf %tf22, %f3f000000 : f32
      %ue0 = arith.addf %g00, %g02 : f32
      %uf01 = arith.addf %ue0, %g01 : f32
      %u01 = arith.mulf %uf01, %f3f000000 : f32
      %uf02 = arith.subf %ue0, %g01 : f32
      %u02 = arith.mulf %uf02, %f3f000000 : f32
      %ue1 = arith.addf %t10, %t12 : f32
      %uf11 = arith.addf %ue1, %t11 : f32
      %u11 = arith.mulf %uf11, %f3f000000 : f32
      %uf12 = arith.subf %ue1, %t11 : f32
      %u12 = arith.mulf %uf12, %f3f000000 : f32
      %ue2 = arith.addf %t20, %t22 : f32
      %uf21 = arith.addf %ue2, %t21 : f32
      %u21 = arith.mulf %uf21, %f3f000000 : f32
      %uf22 = arith.subf %ue2, %t21 : f32
      %u22 = arith.mulf %uf22, %f3f000000 : f32
      %ue3 = arith.addf %g20, %g22 : f32
      %uf31 = arith.addf %ue3, %g21 : f32
      %u31 = arith.mulf %uf31, %f3f000000 : f32
      %uf32 = arith.subf %ue3, %g21 : f32
      %u32 = arith.mulf %uf32, %f3f000000 : f32
      memref.store %g00, %u_00[%i] : memref<16384xf32>
      memref.store %u01, %u_01[%i] : memref<16384xf32>
      memref.store %u02, %u_02[%i] : memref<16384xf32>
      memref.store %g02, %u_03[%i] : memref<16384xf32>
      memref.store %t10, %u_10[%i] : memref<16384xf32>
      memref.store %u11, %u_11[%i] : memref<16384xf32>
      memref.store %u12, %u_12[%i] : memref<16384xf32>
      memref.store %t12, %u_13[%i] : memref<16384xf32>
      memref.store %t20, %u_20[%i] : memref<16384xf32>
      memref.store %u21, %u_21[%i] : memref<16384xf32>
      memref.store %u22, %u_22[%i] : memref<16384xf32>
      memref.store %t22, %u_23[%i] : memref<16384xf32>
      memref.store %g20, %u_30[%i] : memref<16384xf32>
      memref.store %u31, %u_31[%i] : memref<16384xf32>
      memref.store %u32, %u_32[%i] : memref<16384xf32>
      memref.store %g22, %u_33[%i] : memref<16384xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_input_0(%x: memref<12845056xf32>, %v_00: memref<3211264xf32>, %v_01: memref<3211264xf32>, %v_02: memref<3211264xf32>, %v_03: memref<3211264xf32>, %v_10: memref<3211264xf32>, %v_11: memref<3211264xf32>, %v_12: memref<3211264xf32>, %v_13: memref<3211264xf32>, %v_20: memref<3211264xf32>, %v_21: memref<3211264xf32>, %v_22: memref<3211264xf32>, %v_23: memref<3211264xf32>, %v_30: memref<3211264xf32>, %v_31: memref<3211264xf32>, %v_32: memref<3211264xf32>, %v_33: memref<3211264xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c25088 = arith.constant 25088 : index
    %c56 = arith.constant 56 : index
    %c128 = arith.constant 128 : index
    %c12544 = arith.constant 12544 : index
    %c2 = arith.constant 2 : index
    %c1 = arith.constant 1 : index
    %c113 = arith.constant 113 : index
    %c111 = arith.constant 111 : index
    %c112 = arith.constant 112 : index
    %c3 = arith.constant 3 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %t = arith.remui %i, %c25088 : index
      %ic = arith.divui %i, %c25088 : index
      %tw = arith.remui %t, %c56 : index
      %r1 = arith.divui %t, %c56 : index
      %th = arith.remui %r1, %c56 : index
      %b = arith.divui %r1, %c56 : index
      %bc0 = arith.muli %b, %c128 : index
      %bc = arith.addi %bc0, %ic : index
      %base = arith.muli %bc, %c12544 : index
      %h0 = arith.muli %th, %c2 : index
      %w0 = arith.muli %tw, %c2 : index
      %ph0 = arith.addi %h0, %zero : index
      %loh0 = arith.cmpi uge, %ph0, %c1 : index
      %hih0 = arith.cmpi ult, %ph0, %c113 : index
      %inh0 = arith.andi %loh0, %hih0 : i1
      %sh0 = arith.addi %ph0, %c111 : index
      %ch0 = arith.remui %sh0, %c112 : index
      %oh0 = arith.muli %ch0, %c112 : index
      %ph1 = arith.addi %h0, %c1 : index
      %loh1 = arith.cmpi uge, %ph1, %c1 : index
      %hih1 = arith.cmpi ult, %ph1, %c113 : index
      %inh1 = arith.andi %loh1, %hih1 : i1
      %sh1 = arith.addi %ph1, %c111 : index
      %ch1 = arith.remui %sh1, %c112 : index
      %oh1 = arith.muli %ch1, %c112 : index
      %ph2 = arith.addi %h0, %c2 : index
      %loh2 = arith.cmpi uge, %ph2, %c1 : index
      %hih2 = arith.cmpi ult, %ph2, %c113 : index
      %inh2 = arith.andi %loh2, %hih2 : i1
      %sh2 = arith.addi %ph2, %c111 : index
      %ch2 = arith.remui %sh2, %c112 : index
      %oh2 = arith.muli %ch2, %c112 : index
      %ph3 = arith.addi %h0, %c3 : index
      %loh3 = arith.cmpi uge, %ph3, %c1 : index
      %hih3 = arith.cmpi ult, %ph3, %c113 : index
      %inh3 = arith.andi %loh3, %hih3 : i1
      %sh3 = arith.addi %ph3, %c111 : index
      %ch3 = arith.remui %sh3, %c112 : index
      %oh3 = arith.muli %ch3, %c112 : index
      %pw0 = arith.addi %w0, %zero : index
      %low0 = arith.cmpi uge, %pw0, %c1 : index
      %hiw0 = arith.cmpi ult, %pw0, %c113 : index
      %inw0 = arith.andi %low0, %hiw0 : i1
      %sw0 = arith.addi %pw0, %c111 : index
      %cw0 = arith.remui %sw0, %c112 : index
      %pw1 = arith.addi %w0, %c1 : index
      %low1 = arith.cmpi uge, %pw1, %c1 : index
      %hiw1 = arith.cmpi ult, %pw1, %c113 : index
      %inw1 = arith.andi %low1, %hiw1 : i1
      %sw1 = arith.addi %pw1, %c111 : index
      %cw1 = arith.remui %sw1, %c112 : index
      %pw2 = arith.addi %w0, %c2 : index
      %low2 = arith.cmpi uge, %pw2, %c1 : index
      %hiw2 = arith.cmpi ult, %pw2, %c113 : index
      %inw2 = arith.andi %low2, %hiw2 : i1
      %sw2 = arith.addi %pw2, %c111 : index
      %cw2 = arith.remui %sw2, %c112 : index
      %pw3 = arith.addi %w0, %c3 : index
      %low3 = arith.cmpi uge, %pw3, %c1 : index
      %hiw3 = arith.cmpi ult, %pw3, %c113 : index
      %inw3 = arith.andi %low3, %hiw3 : i1
      %sw3 = arith.addi %pw3, %c111 : index
      %cw3 = arith.remui %sw3, %c112 : index
      %in00 = arith.andi %inh0, %inw0 : i1
      %off00 = arith.addi %oh0, %cw0 : index
      %a00 = arith.addi %base, %off00 : index
      %l00 = memref.load %x[%a00] : memref<12845056xf32>
      %d00 = arith.select %in00, %l00, %f00000000 : f32
      %in01 = arith.andi %inh0, %inw1 : i1
      %off01 = arith.addi %oh0, %cw1 : index
      %a01 = arith.addi %base, %off01 : index
      %l01 = memref.load %x[%a01] : memref<12845056xf32>
      %d01 = arith.select %in01, %l01, %f00000000 : f32
      %in02 = arith.andi %inh0, %inw2 : i1
      %off02 = arith.addi %oh0, %cw2 : index
      %a02 = arith.addi %base, %off02 : index
      %l02 = memref.load %x[%a02] : memref<12845056xf32>
      %d02 = arith.select %in02, %l02, %f00000000 : f32
      %in03 = arith.andi %inh0, %inw3 : i1
      %off03 = arith.addi %oh0, %cw3 : index
      %a03 = arith.addi %base, %off03 : index
      %l03 = memref.load %x[%a03] : memref<12845056xf32>
      %d03 = arith.select %in03, %l03, %f00000000 : f32
      %in10 = arith.andi %inh1, %inw0 : i1
      %off10 = arith.addi %oh1, %cw0 : index
      %a10 = arith.addi %base, %off10 : index
      %l10 = memref.load %x[%a10] : memref<12845056xf32>
      %d10 = arith.select %in10, %l10, %f00000000 : f32
      %in11 = arith.andi %inh1, %inw1 : i1
      %off11 = arith.addi %oh1, %cw1 : index
      %a11 = arith.addi %base, %off11 : index
      %l11 = memref.load %x[%a11] : memref<12845056xf32>
      %d11 = arith.select %in11, %l11, %f00000000 : f32
      %in12 = arith.andi %inh1, %inw2 : i1
      %off12 = arith.addi %oh1, %cw2 : index
      %a12 = arith.addi %base, %off12 : index
      %l12 = memref.load %x[%a12] : memref<12845056xf32>
      %d12 = arith.select %in12, %l12, %f00000000 : f32
      %in13 = arith.andi %inh1, %inw3 : i1
      %off13 = arith.addi %oh1, %cw3 : index
      %a13 = arith.addi %base, %off13 : index
      %l13 = memref.load %x[%a13] : memref<12845056xf32>
      %d13 = arith.select %in13, %l13, %f00000000 : f32
      %in20 = arith.andi %inh2, %inw0 : i1
      %off20 = arith.addi %oh2, %cw0 : index
      %a20 = arith.addi %base, %off20 : index
      %l20 = memref.load %x[%a20] : memref<12845056xf32>
      %d20 = arith.select %in20, %l20, %f00000000 : f32
      %in21 = arith.andi %inh2, %inw1 : i1
      %off21 = arith.addi %oh2, %cw1 : index
      %a21 = arith.addi %base, %off21 : index
      %l21 = memref.load %x[%a21] : memref<12845056xf32>
      %d21 = arith.select %in21, %l21, %f00000000 : f32
      %in22 = arith.andi %inh2, %inw2 : i1
      %off22 = arith.addi %oh2, %cw2 : index
      %a22 = arith.addi %base, %off22 : index
      %l22 = memref.load %x[%a22] : memref<12845056xf32>
      %d22 = arith.select %in22, %l22, %f00000000 : f32
      %in23 = arith.andi %inh2, %inw3 : i1
      %off23 = arith.addi %oh2, %cw3 : index
      %a23 = arith.addi %base, %off23 : index
      %l23 = memref.load %x[%a23] : memref<12845056xf32>
      %d23 = arith.select %in23, %l23, %f00000000 : f32
      %in30 = arith.andi %inh3, %inw0 : i1
      %off30 = arith.addi %oh3, %cw0 : index
      %a30 = arith.addi %base, %off30 : index
      %l30 = memref.load %x[%a30] : memref<12845056xf32>
      %d30 = arith.select %in30, %l30, %f00000000 : f32
      %in31 = arith.andi %inh3, %inw1 : i1
      %off31 = arith.addi %oh3, %cw1 : index
      %a31 = arith.addi %base, %off31 : index
      %l31 = memref.load %x[%a31] : memref<12845056xf32>
      %d31 = arith.select %in31, %l31, %f00000000 : f32
      %in32 = arith.andi %inh3, %inw2 : i1
      %off32 = arith.addi %oh3, %cw2 : index
      %a32 = arith.addi %base, %off32 : index
      %l32 = memref.load %x[%a32] : memref<12845056xf32>
      %d32 = arith.select %in32, %l32, %f00000000 : f32
      %in33 = arith.andi %inh3, %inw3 : i1
      %off33 = arith.addi %oh3, %cw3 : index
      %a33 = arith.addi %base, %off33 : index
      %l33 = memref.load %x[%a33] : memref<12845056xf32>
      %d33 = arith.select %in33, %l33, %f00000000 : f32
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
      memref.store %v00, %v_00[%i] : memref<3211264xf32>
      memref.store %v01, %v_01[%i] : memref<3211264xf32>
      memref.store %v02, %v_02[%i] : memref<3211264xf32>
      memref.store %v03, %v_03[%i] : memref<3211264xf32>
      memref.store %v10, %v_10[%i] : memref<3211264xf32>
      memref.store %v11, %v_11[%i] : memref<3211264xf32>
      memref.store %v12, %v_12[%i] : memref<3211264xf32>
      memref.store %v13, %v_13[%i] : memref<3211264xf32>
      memref.store %v20, %v_20[%i] : memref<3211264xf32>
      memref.store %v21, %v_21[%i] : memref<3211264xf32>
      memref.store %v22, %v_22[%i] : memref<3211264xf32>
      memref.store %v23, %v_23[%i] : memref<3211264xf32>
      memref.store %v30, %v_30[%i] : memref<3211264xf32>
      memref.store %v31, %v_31[%i] : memref<3211264xf32>
      memref.store %v32, %v_32[%i] : memref<3211264xf32>
      memref.store %v33, %v_33[%i] : memref<3211264xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_gemm_plane_0(%a: memref<16384xf32>, %b: memref<3211264xf32>, %c: memref<3211264xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 128 : index
    %n = arith.constant 25088 : index
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %inner, %n : index
          %b_index = arith.addi %b_base, %column : index
          %av = memref.load %a[%a_index] : memref<16384xf32>
          %bv = memref.load %b[%b_index] : memref<3211264xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<3211264xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @pool_0(%input: memref<12845056xf32>, %output: memref<3211264xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %height = arith.constant 112 : index
    %width = arith.constant 112 : index
    %plane = arith.constant 12544 : index
    %outputs = arith.constant 3136 : index
    %inner = arith.constant 3136 : index
    %outer_pitch = arith.constant 12544 : index
    %output_width = arith.constant 56 : index
    %window_width = arith.constant 2 : index
    %window_count = arith.constant 4 : index
    %stride_h = arith.constant 2 : index
    %stride_w = arith.constant 2 : index
    %dilation_h = arith.constant 1 : index
    %dilation_w = arith.constant 1 : index
    %neg_inf = arith.constant 0xFF800000 : f32
    scf.for %outer = %zero to %count step %one {
      %base = arith.muli %outer, %outer_pitch : index
      %out_base = arith.muli %outer, %inner : index
      scf.for %position = %zero to %inner step %one {
        %result = scf.for %lane = %zero to %window_count step %one iter_args(%acc = %neg_inf) -> (f32) {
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
          %loaded = memref.load %input[%address] : memref<12845056xf32>
          %acc_ordered = arith.cmpf ole, %acc, %acc : f32
          %keep_acc = arith.cmpf ole, %loaded, %acc : f32
          %picked = arith.select %keep_acc, %acc, %loaded : f32
          %retain_nan = arith.select %acc_ordered, %picked, %acc : f32
          %v_ordered = arith.cmpf ole, %loaded, %loaded : f32
          %next = arith.select %v_ordered, %retain_nan, %loaded : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %result, %output[%out_index] : memref<3211264xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_wgg_weight_1(%w: memref<294912xf32>, %u: memref<524288xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c3 = arith.constant 3 : index
    %c32768 = arith.constant 32768 : index
    %c4 = arith.constant 4 : index
    %c9 = arith.constant 9 : index
    %c5 = arith.constant 5 : index
    %c6 = arith.constant 6 : index
    %c7 = arith.constant 7 : index
    %c8 = arith.constant 8 : index
    %f3f000000 = arith.constant 0x3F000000 : f32
    scf.for %i = %zero to %count step %one {
      %xi = arith.divui %i, %c32768 : index
      %elem = arith.remui %i, %c32768 : index
      %a = arith.divui %xi, %c4 : index
      %b_xi = arith.remui %xi, %c4 : index
      %wb = arith.muli %elem, %c9 : index
      %eq0_a = arith.cmpi eq, %a, %c0 : index
      %eq2_a = arith.cmpi eq, %a, %c2 : index
      %eq3_a = arith.cmpi eq, %a, %c3 : index
      %eq0_b = arith.cmpi eq, %b_xi, %c0 : index
      %eq2_b = arith.cmpi eq, %b_xi, %c2 : index
      %eq3_b = arith.cmpi eq, %b_xi, %c3 : index
      %g00 = memref.load %w[%wb] : memref<294912xf32>
      %ga01 = arith.addi %wb, %c1 : index
      %g01 = memref.load %w[%ga01] : memref<294912xf32>
      %ga02 = arith.addi %wb, %c2 : index
      %g02 = memref.load %w[%ga02] : memref<294912xf32>
      %ga10 = arith.addi %wb, %c3 : index
      %g10 = memref.load %w[%ga10] : memref<294912xf32>
      %ga11 = arith.addi %wb, %c4 : index
      %g11 = memref.load %w[%ga11] : memref<294912xf32>
      %ga12 = arith.addi %wb, %c5 : index
      %g12 = memref.load %w[%ga12] : memref<294912xf32>
      %ga20 = arith.addi %wb, %c6 : index
      %g20 = memref.load %w[%ga20] : memref<294912xf32>
      %ga21 = arith.addi %wb, %c7 : index
      %g21 = memref.load %w[%ga21] : memref<294912xf32>
      %ga22 = arith.addi %wb, %c8 : index
      %g22 = memref.load %w[%ga22] : memref<294912xf32>
      %te0 = arith.addf %g00, %g20 : f32
      %t1f0 = arith.addf %te0, %g10 : f32
      %t2f0 = arith.subf %te0, %g10 : f32
      %tmidf0 = arith.select %eq2_a, %t2f0, %t1f0 : f32
      %tmid0 = arith.mulf %tmidf0, %f3f000000 : f32
      %ta00 = arith.select %eq0_a, %g00, %tmid0 : f32
      %ta0 = arith.select %eq3_a, %g20, %ta00 : f32
      %te1 = arith.addf %g01, %g21 : f32
      %t1f1 = arith.addf %te1, %g11 : f32
      %t2f1 = arith.subf %te1, %g11 : f32
      %tmidf1 = arith.select %eq2_a, %t2f1, %t1f1 : f32
      %tmid1 = arith.mulf %tmidf1, %f3f000000 : f32
      %ta01 = arith.select %eq0_a, %g01, %tmid1 : f32
      %ta1 = arith.select %eq3_a, %g21, %ta01 : f32
      %te2 = arith.addf %g02, %g22 : f32
      %t1f2 = arith.addf %te2, %g12 : f32
      %t2f2 = arith.subf %te2, %g12 : f32
      %tmidf2 = arith.select %eq2_a, %t2f2, %t1f2 : f32
      %tmid2 = arith.mulf %tmidf2, %f3f000000 : f32
      %ta02 = arith.select %eq0_a, %g02, %tmid2 : f32
      %ta2 = arith.select %eq3_a, %g22, %ta02 : f32
      %ue = arith.addf %ta0, %ta2 : f32
      %u1f = arith.addf %ue, %ta1 : f32
      %u2f = arith.subf %ue, %ta1 : f32
      %umidf = arith.select %eq2_b, %u2f, %u1f : f32
      %umid = arith.mulf %umidf, %f3f000000 : f32
      %u0 = arith.select %eq0_b, %ta0, %umid : f32
      %u_res = arith.select %eq3_b, %ta2, %u0 : f32
      memref.store %u_res, %u[%i] : memref<524288xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_input_1(%x: memref<3211264xf32>, %v: memref<12845056xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c802816 = arith.constant 802816 : index
    %c4 = arith.constant 4 : index
    %c6272 = arith.constant 6272 : index
    %c28 = arith.constant 28 : index
    %c128 = arith.constant 128 : index
    %c3136 = arith.constant 3136 : index
    %c2 = arith.constant 2 : index
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c3 = arith.constant 3 : index
    %c57 = arith.constant 57 : index
    %c55 = arith.constant 55 : index
    %c56 = arith.constant 56 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %xi = arith.divui %i, %c802816 : index
      %elem = arith.remui %i, %c802816 : index
      %a = arith.divui %xi, %c4 : index
      %b_xi = arith.remui %xi, %c4 : index
      %t = arith.remui %elem, %c6272 : index
      %ic = arith.divui %elem, %c6272 : index
      %tw = arith.remui %t, %c28 : index
      %r1 = arith.divui %t, %c28 : index
      %th = arith.remui %r1, %c28 : index
      %b = arith.divui %r1, %c28 : index
      %bc0 = arith.muli %b, %c128 : index
      %bc = arith.addi %bc0, %ic : index
      %base = arith.muli %bc, %c3136 : index
      %h0 = arith.muli %th, %c2 : index
      %w0 = arith.muli %tw, %c2 : index
      %eq0_h = arith.cmpi eq, %a, %c0 : index
      %eq1_h = arith.cmpi eq, %a, %c1 : index
      %eq2_h = arith.cmpi eq, %a, %c2 : index
      %eq3_h = arith.cmpi eq, %a, %c3 : index
      %i1a_h = arith.select %eq0_h, %c0, %c1 : index
      %i1_h = arith.select %eq2_h, %c2, %i1a_h : index
      %i2a_h = arith.select %eq2_h, %c1, %c2 : index
      %i2_h = arith.select %eq3_h, %c3, %i2a_h : index
      %ph1 = arith.addi %h0, %i1_h : index
      %loh1 = arith.cmpi uge, %ph1, %c1 : index
      %hih1 = arith.cmpi ult, %ph1, %c57 : index
      %inh1 = arith.andi %loh1, %hih1 : i1
      %sh1 = arith.addi %ph1, %c55 : index
      %ch1 = arith.remui %sh1, %c56 : index
      %oh1 = arith.muli %ch1, %c56 : index
      %ph2 = arith.addi %h0, %i2_h : index
      %loh2 = arith.cmpi uge, %ph2, %c1 : index
      %hih2 = arith.cmpi ult, %ph2, %c57 : index
      %inh2 = arith.andi %loh2, %hih2 : i1
      %sh2 = arith.addi %ph2, %c55 : index
      %ch2 = arith.remui %sh2, %c56 : index
      %oh2 = arith.muli %ch2, %c56 : index
      %eq0_w = arith.cmpi eq, %b_xi, %c0 : index
      %eq1_w = arith.cmpi eq, %b_xi, %c1 : index
      %eq2_w = arith.cmpi eq, %b_xi, %c2 : index
      %eq3_w = arith.cmpi eq, %b_xi, %c3 : index
      %i1a_w = arith.select %eq0_w, %c0, %c1 : index
      %i1_w = arith.select %eq2_w, %c2, %i1a_w : index
      %i2a_w = arith.select %eq2_w, %c1, %c2 : index
      %i2_w = arith.select %eq3_w, %c3, %i2a_w : index
      %pw1 = arith.addi %w0, %i1_w : index
      %low1 = arith.cmpi uge, %pw1, %c1 : index
      %hiw1 = arith.cmpi ult, %pw1, %c57 : index
      %inw1 = arith.andi %low1, %hiw1 : i1
      %sw1 = arith.addi %pw1, %c55 : index
      %cw1 = arith.remui %sw1, %c56 : index
      %pw2 = arith.addi %w0, %i2_w : index
      %low2 = arith.cmpi uge, %pw2, %c1 : index
      %hiw2 = arith.cmpi ult, %pw2, %c57 : index
      %inw2 = arith.andi %low2, %hiw2 : i1
      %sw2 = arith.addi %pw2, %c55 : index
      %cw2 = arith.remui %sw2, %c56 : index
      %in_11 = arith.andi %inh1, %inw1 : i1
      %off_11 = arith.addi %oh1, %cw1 : index
      %addr_11 = arith.addi %base, %off_11 : index
      %ld_11 = memref.load %x[%addr_11] : memref<3211264xf32>
      %d_11 = arith.select %in_11, %ld_11, %f00000000 : f32
      %in_12 = arith.andi %inh1, %inw2 : i1
      %off_12 = arith.addi %oh1, %cw2 : index
      %addr_12 = arith.addi %base, %off_12 : index
      %ld_12 = memref.load %x[%addr_12] : memref<3211264xf32>
      %d_12 = arith.select %in_12, %ld_12, %f00000000 : f32
      %in_21 = arith.andi %inh2, %inw1 : i1
      %off_21 = arith.addi %oh2, %cw1 : index
      %addr_21 = arith.addi %base, %off_21 : index
      %ld_21 = memref.load %x[%addr_21] : memref<3211264xf32>
      %d_21 = arith.select %in_21, %ld_21, %f00000000 : f32
      %in_22 = arith.andi %inh2, %inw2 : i1
      %off_22 = arith.addi %oh2, %cw2 : index
      %addr_22 = arith.addi %base, %off_22 : index
      %ld_22 = memref.load %x[%addr_22] : memref<3211264xf32>
      %d_22 = arith.select %in_22, %ld_22, %f00000000 : f32
      %s1_add = arith.addf %d_11, %d_21 : f32
      %s1_sub = arith.subf %d_11, %d_21 : f32
      %s1 = arith.select %eq1_h, %s1_add, %s1_sub : f32
      %s2_add = arith.addf %d_12, %d_22 : f32
      %s2_sub = arith.subf %d_12, %d_22 : f32
      %s2 = arith.select %eq1_h, %s2_add, %s2_sub : f32
      %v_add = arith.addf %s1, %s2 : f32
      %v_sub = arith.subf %s1, %s2 : f32
      %v_res = arith.select %eq1_w, %v_add, %v_sub : f32
      memref.store %v_res, %v[%i] : memref<12845056xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_gemm(%a: memref<524288xf32>, %b: memref<12845056xf32>, %c: memref<25690112xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 128 : index
    %n = arith.constant 6272 : index
    %rb = arith.constant 256 : index
    %sb = arith.constant 802816 : index
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %active_m step %one {
      %bq = arith.divui %row, %rb : index
      %bbat = arith.muli %bq, %sb : index
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %inner, %n : index
          %b_in = arith.addi %b_base, %column : index
          %b_index = arith.addi %bbat, %b_in : index
          %av = memref.load %a[%a_index] : memref<524288xf32>
          %bv = memref.load %b[%b_index] : memref<12845056xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<25690112xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_wgg_output_0(%mws: memref<25690112xf32>, %out: memref<6422528xf32>, %bias: memref<256xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c56 = arith.constant 56 : index
    %c256 = arith.constant 256 : index
    %c2 = arith.constant 2 : index
    %c28 = arith.constant 28 : index
    %c6272 = arith.constant 6272 : index
    %c1605632 = arith.constant 1605632 : index
    %c3211264 = arith.constant 3211264 : index
    %c4816896 = arith.constant 4816896 : index
    %c6422528 = arith.constant 6422528 : index
    %c8028160 = arith.constant 8028160 : index
    %c9633792 = arith.constant 9633792 : index
    %c11239424 = arith.constant 11239424 : index
    %c12845056 = arith.constant 12845056 : index
    %c14450688 = arith.constant 14450688 : index
    %c16056320 = arith.constant 16056320 : index
    %c17661952 = arith.constant 17661952 : index
    %c19267584 = arith.constant 19267584 : index
    %c20873216 = arith.constant 20873216 : index
    %c22478848 = arith.constant 22478848 : index
    %c24084480 = arith.constant 24084480 : index
    scf.for %i = %zero to %count step %one {
      %ow = arith.remui %i, %c56 : index
      %r1 = arith.divui %i, %c56 : index
      %oh = arith.remui %r1, %c56 : index
      %r2 = arith.divui %r1, %c56 : index
      %ch = arith.remui %r2, %c256 : index
      %b = arith.divui %r2, %c256 : index
      %th = arith.divui %oh, %c2 : index
      %tw = arith.divui %ow, %c2 : index
      %t0 = arith.muli %b, %c28 : index
      %t1 = arith.addi %t0, %th : index
      %t2 = arith.muli %t1, %c28 : index
      %t = arith.addi %t2, %tw : index
      %mo = arith.muli %ch, %c6272 : index
      %mb = arith.addi %mo, %t : index
      %m00 = memref.load %mws[%mb] : memref<25690112xf32>
      %ma01 = arith.addi %mb, %c1605632 : index
      %m01 = memref.load %mws[%ma01] : memref<25690112xf32>
      %ma02 = arith.addi %mb, %c3211264 : index
      %m02 = memref.load %mws[%ma02] : memref<25690112xf32>
      %ma03 = arith.addi %mb, %c4816896 : index
      %m03 = memref.load %mws[%ma03] : memref<25690112xf32>
      %ma10 = arith.addi %mb, %c6422528 : index
      %m10 = memref.load %mws[%ma10] : memref<25690112xf32>
      %ma11 = arith.addi %mb, %c8028160 : index
      %m11 = memref.load %mws[%ma11] : memref<25690112xf32>
      %ma12 = arith.addi %mb, %c9633792 : index
      %m12 = memref.load %mws[%ma12] : memref<25690112xf32>
      %ma13 = arith.addi %mb, %c11239424 : index
      %m13 = memref.load %mws[%ma13] : memref<25690112xf32>
      %ma20 = arith.addi %mb, %c12845056 : index
      %m20 = memref.load %mws[%ma20] : memref<25690112xf32>
      %ma21 = arith.addi %mb, %c14450688 : index
      %m21 = memref.load %mws[%ma21] : memref<25690112xf32>
      %ma22 = arith.addi %mb, %c16056320 : index
      %m22 = memref.load %mws[%ma22] : memref<25690112xf32>
      %ma23 = arith.addi %mb, %c17661952 : index
      %m23 = memref.load %mws[%ma23] : memref<25690112xf32>
      %ma30 = arith.addi %mb, %c19267584 : index
      %m30 = memref.load %mws[%ma30] : memref<25690112xf32>
      %ma31 = arith.addi %mb, %c20873216 : index
      %m31 = memref.load %mws[%ma31] : memref<25690112xf32>
      %ma32 = arith.addi %mb, %c22478848 : index
      %m32 = memref.load %mws[%ma32] : memref<25690112xf32>
      %ma33 = arith.addi %mb, %c24084480 : index
      %m33 = memref.load %mws[%ma33] : memref<25690112xf32>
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
      %pr = arith.remui %oh, %c2 : index
      %qr = arith.remui %ow, %c2 : index
      %p0 = arith.cmpi eq, %pr, %zero : index
      %q0 = arith.cmpi eq, %qr, %zero : index
      %yr0 = arith.select %q0, %y00, %y01 : f32
      %yr1 = arith.select %q0, %y10, %y11 : f32
      %y = arith.select %p0, %yr0, %yr1 : f32
      %bv = memref.load %bias[%ch] : memref<256xf32>
      %biased = arith.addf %y, %bv : f32
      memref.store %biased, %out[%i] : memref<6422528xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_partials_shifted_1(%x: memref<6422528xf32>, %partial: memref<65536xf32>, %partial2: memref<65536xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %chw = arith.constant 802816 : index
    %chunk = arith.constant 98 : index
    %chunks = arith.constant 256 : index
    %per_plane = arith.constant 32 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<6422528xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<6422528xf32>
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

  func.func @bn_reduce_shifted_1(%x: memref<6422528xf32>, %partial: memref<65536xf32>, %partial2: memref<65536xf32>, %save_mean: memref<256xf32>, %save_invstd: memref<256xf32>, %variance: memref<256xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 256 : index
    %hw = arith.constant 3136 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x46C40000 : f32
    %fdegrees = arith.constant 0x46C3FE00 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %row_base = arith.muli %channel, %chunks : index
      scf.for %slot = %zero to %one step %one {
        %plane = arith.muli %channel, %hw : index
        %shift = memref.load %x[%plane] : memref<6422528xf32>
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
        memref.store %mean, %save_mean[%slot_index] : memref<256xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<256xf32>
        memref.store %var, %variance[%slot_index] : memref<256xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_update_1(%running_mean: memref<256xf32>, %running_var: memref<256xf32>, %save_mean: memref<256xf32>, %variance: memref<256xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x46C40000 : f32
    %fdegrees = arith.constant 0x46C3FE00 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %i = %zero to %count step %one {
      %var = memref.load %variance[%i] : memref<256xf32>
      %mean = memref.load %save_mean[%i] : memref<256xf32>
      %total_var = arith.mulf %var, %fcount : f32
      %unbiased = arith.divf %total_var, %fdegrees : f32
      %old_mean = memref.load %running_mean[%i] : memref<256xf32>
      %kept_mean = arith.mulf %old_mean, %fkeep : f32
      %moved_mean = arith.mulf %mean, %fmomentum : f32
      %new_mean = arith.addf %kept_mean, %moved_mean : f32
      memref.store %new_mean, %running_mean[%i] : memref<256xf32>
      %old_var = memref.load %running_var[%i] : memref<256xf32>
      %kept_var = arith.mulf %old_var, %fkeep : f32
      %moved_var = arith.mulf %unbiased, %fmomentum : f32
      %new_var = arith.addf %kept_var, %moved_var : f32
      memref.store %new_var, %running_var[%i] : memref<256xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_apply_1(%x: memref<6422528xf32>, %save_mean: memref<256xf32>, %save_invstd: memref<256xf32>, %weight: memref<256xf32>, %bias: memref<256xf32>, %y: memref<6422528xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %channels = arith.constant 256 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<6422528xf32>
      %mean = memref.load %save_mean[%channel] : memref<256xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<256xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<256xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<256xf32>
      %affine = arith.addf %scaled, %b : f32
      %t0_r_p = arith.cmpf ole, %affine, %k0_f0 : f32
      %tail0 = arith.select %t0_r_p, %k0_f0, %affine : f32
      memref.store %tail0, %y[%i] : memref<6422528xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_weight_2(%w: memref<589824xf32>, %u: memref<1048576xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c3 = arith.constant 3 : index
    %c65536 = arith.constant 65536 : index
    %c4 = arith.constant 4 : index
    %c9 = arith.constant 9 : index
    %c5 = arith.constant 5 : index
    %c6 = arith.constant 6 : index
    %c7 = arith.constant 7 : index
    %c8 = arith.constant 8 : index
    %f3f000000 = arith.constant 0x3F000000 : f32
    scf.for %i = %zero to %count step %one {
      %xi = arith.divui %i, %c65536 : index
      %elem = arith.remui %i, %c65536 : index
      %a = arith.divui %xi, %c4 : index
      %b_xi = arith.remui %xi, %c4 : index
      %wb = arith.muli %elem, %c9 : index
      %eq0_a = arith.cmpi eq, %a, %c0 : index
      %eq2_a = arith.cmpi eq, %a, %c2 : index
      %eq3_a = arith.cmpi eq, %a, %c3 : index
      %eq0_b = arith.cmpi eq, %b_xi, %c0 : index
      %eq2_b = arith.cmpi eq, %b_xi, %c2 : index
      %eq3_b = arith.cmpi eq, %b_xi, %c3 : index
      %g00 = memref.load %w[%wb] : memref<589824xf32>
      %ga01 = arith.addi %wb, %c1 : index
      %g01 = memref.load %w[%ga01] : memref<589824xf32>
      %ga02 = arith.addi %wb, %c2 : index
      %g02 = memref.load %w[%ga02] : memref<589824xf32>
      %ga10 = arith.addi %wb, %c3 : index
      %g10 = memref.load %w[%ga10] : memref<589824xf32>
      %ga11 = arith.addi %wb, %c4 : index
      %g11 = memref.load %w[%ga11] : memref<589824xf32>
      %ga12 = arith.addi %wb, %c5 : index
      %g12 = memref.load %w[%ga12] : memref<589824xf32>
      %ga20 = arith.addi %wb, %c6 : index
      %g20 = memref.load %w[%ga20] : memref<589824xf32>
      %ga21 = arith.addi %wb, %c7 : index
      %g21 = memref.load %w[%ga21] : memref<589824xf32>
      %ga22 = arith.addi %wb, %c8 : index
      %g22 = memref.load %w[%ga22] : memref<589824xf32>
      %te0 = arith.addf %g00, %g20 : f32
      %t1f0 = arith.addf %te0, %g10 : f32
      %t2f0 = arith.subf %te0, %g10 : f32
      %tmidf0 = arith.select %eq2_a, %t2f0, %t1f0 : f32
      %tmid0 = arith.mulf %tmidf0, %f3f000000 : f32
      %ta00 = arith.select %eq0_a, %g00, %tmid0 : f32
      %ta0 = arith.select %eq3_a, %g20, %ta00 : f32
      %te1 = arith.addf %g01, %g21 : f32
      %t1f1 = arith.addf %te1, %g11 : f32
      %t2f1 = arith.subf %te1, %g11 : f32
      %tmidf1 = arith.select %eq2_a, %t2f1, %t1f1 : f32
      %tmid1 = arith.mulf %tmidf1, %f3f000000 : f32
      %ta01 = arith.select %eq0_a, %g01, %tmid1 : f32
      %ta1 = arith.select %eq3_a, %g21, %ta01 : f32
      %te2 = arith.addf %g02, %g22 : f32
      %t1f2 = arith.addf %te2, %g12 : f32
      %t2f2 = arith.subf %te2, %g12 : f32
      %tmidf2 = arith.select %eq2_a, %t2f2, %t1f2 : f32
      %tmid2 = arith.mulf %tmidf2, %f3f000000 : f32
      %ta02 = arith.select %eq0_a, %g02, %tmid2 : f32
      %ta2 = arith.select %eq3_a, %g22, %ta02 : f32
      %ue = arith.addf %ta0, %ta2 : f32
      %u1f = arith.addf %ue, %ta1 : f32
      %u2f = arith.subf %ue, %ta1 : f32
      %umidf = arith.select %eq2_b, %u2f, %u1f : f32
      %umid = arith.mulf %umidf, %f3f000000 : f32
      %u0 = arith.select %eq0_b, %ta0, %umid : f32
      %u_res = arith.select %eq3_b, %ta2, %u0 : f32
      memref.store %u_res, %u[%i] : memref<1048576xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_input_2(%x: memref<6422528xf32>, %v: memref<25690112xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1605632 = arith.constant 1605632 : index
    %c4 = arith.constant 4 : index
    %c6272 = arith.constant 6272 : index
    %c28 = arith.constant 28 : index
    %c256 = arith.constant 256 : index
    %c3136 = arith.constant 3136 : index
    %c2 = arith.constant 2 : index
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c3 = arith.constant 3 : index
    %c57 = arith.constant 57 : index
    %c55 = arith.constant 55 : index
    %c56 = arith.constant 56 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %xi = arith.divui %i, %c1605632 : index
      %elem = arith.remui %i, %c1605632 : index
      %a = arith.divui %xi, %c4 : index
      %b_xi = arith.remui %xi, %c4 : index
      %t = arith.remui %elem, %c6272 : index
      %ic = arith.divui %elem, %c6272 : index
      %tw = arith.remui %t, %c28 : index
      %r1 = arith.divui %t, %c28 : index
      %th = arith.remui %r1, %c28 : index
      %b = arith.divui %r1, %c28 : index
      %bc0 = arith.muli %b, %c256 : index
      %bc = arith.addi %bc0, %ic : index
      %base = arith.muli %bc, %c3136 : index
      %h0 = arith.muli %th, %c2 : index
      %w0 = arith.muli %tw, %c2 : index
      %eq0_h = arith.cmpi eq, %a, %c0 : index
      %eq1_h = arith.cmpi eq, %a, %c1 : index
      %eq2_h = arith.cmpi eq, %a, %c2 : index
      %eq3_h = arith.cmpi eq, %a, %c3 : index
      %i1a_h = arith.select %eq0_h, %c0, %c1 : index
      %i1_h = arith.select %eq2_h, %c2, %i1a_h : index
      %i2a_h = arith.select %eq2_h, %c1, %c2 : index
      %i2_h = arith.select %eq3_h, %c3, %i2a_h : index
      %ph1 = arith.addi %h0, %i1_h : index
      %loh1 = arith.cmpi uge, %ph1, %c1 : index
      %hih1 = arith.cmpi ult, %ph1, %c57 : index
      %inh1 = arith.andi %loh1, %hih1 : i1
      %sh1 = arith.addi %ph1, %c55 : index
      %ch1 = arith.remui %sh1, %c56 : index
      %oh1 = arith.muli %ch1, %c56 : index
      %ph2 = arith.addi %h0, %i2_h : index
      %loh2 = arith.cmpi uge, %ph2, %c1 : index
      %hih2 = arith.cmpi ult, %ph2, %c57 : index
      %inh2 = arith.andi %loh2, %hih2 : i1
      %sh2 = arith.addi %ph2, %c55 : index
      %ch2 = arith.remui %sh2, %c56 : index
      %oh2 = arith.muli %ch2, %c56 : index
      %eq0_w = arith.cmpi eq, %b_xi, %c0 : index
      %eq1_w = arith.cmpi eq, %b_xi, %c1 : index
      %eq2_w = arith.cmpi eq, %b_xi, %c2 : index
      %eq3_w = arith.cmpi eq, %b_xi, %c3 : index
      %i1a_w = arith.select %eq0_w, %c0, %c1 : index
      %i1_w = arith.select %eq2_w, %c2, %i1a_w : index
      %i2a_w = arith.select %eq2_w, %c1, %c2 : index
      %i2_w = arith.select %eq3_w, %c3, %i2a_w : index
      %pw1 = arith.addi %w0, %i1_w : index
      %low1 = arith.cmpi uge, %pw1, %c1 : index
      %hiw1 = arith.cmpi ult, %pw1, %c57 : index
      %inw1 = arith.andi %low1, %hiw1 : i1
      %sw1 = arith.addi %pw1, %c55 : index
      %cw1 = arith.remui %sw1, %c56 : index
      %pw2 = arith.addi %w0, %i2_w : index
      %low2 = arith.cmpi uge, %pw2, %c1 : index
      %hiw2 = arith.cmpi ult, %pw2, %c57 : index
      %inw2 = arith.andi %low2, %hiw2 : i1
      %sw2 = arith.addi %pw2, %c55 : index
      %cw2 = arith.remui %sw2, %c56 : index
      %in_11 = arith.andi %inh1, %inw1 : i1
      %off_11 = arith.addi %oh1, %cw1 : index
      %addr_11 = arith.addi %base, %off_11 : index
      %ld_11 = memref.load %x[%addr_11] : memref<6422528xf32>
      %d_11 = arith.select %in_11, %ld_11, %f00000000 : f32
      %in_12 = arith.andi %inh1, %inw2 : i1
      %off_12 = arith.addi %oh1, %cw2 : index
      %addr_12 = arith.addi %base, %off_12 : index
      %ld_12 = memref.load %x[%addr_12] : memref<6422528xf32>
      %d_12 = arith.select %in_12, %ld_12, %f00000000 : f32
      %in_21 = arith.andi %inh2, %inw1 : i1
      %off_21 = arith.addi %oh2, %cw1 : index
      %addr_21 = arith.addi %base, %off_21 : index
      %ld_21 = memref.load %x[%addr_21] : memref<6422528xf32>
      %d_21 = arith.select %in_21, %ld_21, %f00000000 : f32
      %in_22 = arith.andi %inh2, %inw2 : i1
      %off_22 = arith.addi %oh2, %cw2 : index
      %addr_22 = arith.addi %base, %off_22 : index
      %ld_22 = memref.load %x[%addr_22] : memref<6422528xf32>
      %d_22 = arith.select %in_22, %ld_22, %f00000000 : f32
      %s1_add = arith.addf %d_11, %d_21 : f32
      %s1_sub = arith.subf %d_11, %d_21 : f32
      %s1 = arith.select %eq1_h, %s1_add, %s1_sub : f32
      %s2_add = arith.addf %d_12, %d_22 : f32
      %s2_sub = arith.subf %d_12, %d_22 : f32
      %s2 = arith.select %eq1_h, %s2_add, %s2_sub : f32
      %v_add = arith.addf %s1, %s2 : f32
      %v_sub = arith.subf %s1, %s2 : f32
      %v_res = arith.select %eq1_w, %v_add, %v_sub : f32
      memref.store %v_res, %v[%i] : memref<25690112xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_gemm_0(%a: memref<1048576xf32>, %b: memref<25690112xf32>, %c: memref<25690112xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 256 : index
    %n = arith.constant 6272 : index
    %rb = arith.constant 256 : index
    %sb = arith.constant 1605632 : index
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %active_m step %one {
      %bq = arith.divui %row, %rb : index
      %bbat = arith.muli %bq, %sb : index
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %inner, %n : index
          %b_in = arith.addi %b_base, %column : index
          %b_index = arith.addi %bbat, %b_in : index
          %av = memref.load %a[%a_index] : memref<1048576xf32>
          %bv = memref.load %b[%b_index] : memref<25690112xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<25690112xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @pool_1(%input: memref<6422528xf32>, %output: memref<1605632xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %height = arith.constant 56 : index
    %width = arith.constant 56 : index
    %plane = arith.constant 3136 : index
    %outputs = arith.constant 784 : index
    %inner = arith.constant 784 : index
    %outer_pitch = arith.constant 3136 : index
    %output_width = arith.constant 28 : index
    %window_width = arith.constant 2 : index
    %window_count = arith.constant 4 : index
    %stride_h = arith.constant 2 : index
    %stride_w = arith.constant 2 : index
    %dilation_h = arith.constant 1 : index
    %dilation_w = arith.constant 1 : index
    %neg_inf = arith.constant 0xFF800000 : f32
    scf.for %outer = %zero to %count step %one {
      %base = arith.muli %outer, %outer_pitch : index
      %out_base = arith.muli %outer, %inner : index
      scf.for %position = %zero to %inner step %one {
        %result = scf.for %lane = %zero to %window_count step %one iter_args(%acc = %neg_inf) -> (f32) {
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
          %loaded = memref.load %input[%address] : memref<6422528xf32>
          %acc_ordered = arith.cmpf ole, %acc, %acc : f32
          %keep_acc = arith.cmpf ole, %loaded, %acc : f32
          %picked = arith.select %keep_acc, %acc, %loaded : f32
          %retain_nan = arith.select %acc_ordered, %picked, %acc : f32
          %v_ordered = arith.cmpf ole, %loaded, %loaded : f32
          %next = arith.select %v_ordered, %retain_nan, %loaded : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %result, %output[%out_index] : memref<1605632xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @pool_2(%input: memref<1605632xf32>, %output: memref<2048xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %height = arith.constant 28 : index
    %width = arith.constant 28 : index
    %plane = arith.constant 784 : index
    %outputs = arith.constant 1 : index
    %inner = arith.constant 256 : index
    %outer_pitch = arith.constant 200704 : index
    %lane_major = arith.constant 28 : index
    %zero_float = arith.constant 0x00000000 : f32
    %divisor = arith.constant 0x44440000 : f32
    scf.for %outer = %zero to %count step %one {
      %base = arith.muli %outer, %outer_pitch : index
      %out_base = arith.muli %outer, %inner : index
      scf.for %position = %zero to %inner step %one {
        %sum = scf.for %lane = %zero to %plane step %one iter_args(%acc = %zero_float) -> (f32) {
          %channel_base = arith.muli %position, %plane : index
          %plane_base = arith.addi %base, %channel_base : index
          %row = arith.divui %lane, %lane_major : index
          %column = arith.remui %lane, %lane_major : index
          %row_base = arith.muli %row, %width : index
          %local = arith.addi %row_base, %column : index
          %address = arith.addi %plane_base, %local : index
          %loaded = memref.load %input[%address] : memref<1605632xf32>
          %next = arith.addf %acc, %loaded : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %result = arith.divf %sum, %divisor : f32
        %out_index = arith.addi %out_base, %position : index
        memref.store %result, %output[%out_index] : memref<2048xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @l3_addmm(%a: memref<2048xf32>, %b: memref<2560xf32>, %c: memref<80xf32>, %bias: memref<10xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 256 : index
    %n = arith.constant 10 : index
    %pb = arith.constant 256 : index
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<2048xf32>
          %bv = memref.load %b[%b_index] : memref<2560xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %e_b = memref.load %bias[%column] : memref<10xf32>
        %e_v = arith.addf %dot, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_v, %c[%c_index] : memref<80xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
