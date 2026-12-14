module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s52: memref<50331648xf32>, %s0: memref<14112xf32>, %s1: memref<96xf32>, %s2: memref<1536xf32>, %s3: memref<16xf32>, %s4: memref<1024xf32>, %s5: memref<64xf32>, %s6: memref<9216xf32>, %s7: memref<64xf32>, %s8: memref<2048xf32>, %s9: memref<16xf32>, %s10: memref<1024xf32>, %s11: memref<64xf32>, %s12: memref<9216xf32>, %s13: memref<64xf32>, %s14: memref<4096xf32>, %s15: memref<32xf32>, %s16: memref<4096xf32>, %s17: memref<128xf32>, %s18: memref<36864xf32>, %s19: memref<128xf32>, %s20: memref<8192xf32>, %s21: memref<32xf32>, %s22: memref<4096xf32>, %s23: memref<128xf32>, %s24: memref<36864xf32>, %s25: memref<128xf32>, %s26: memref<12288xf32>, %s27: memref<48xf32>, %s28: memref<9216xf32>, %s29: memref<192xf32>, %s30: memref<82944xf32>, %s31: memref<192xf32>, %s32: memref<18432xf32>, %s33: memref<48xf32>, %s34: memref<9216xf32>, %s35: memref<192xf32>, %s36: memref<82944xf32>, %s37: memref<192xf32>, %s38: memref<24576xf32>, %s39: memref<64xf32>, %s40: memref<16384xf32>, %s41: memref<256xf32>, %s42: memref<147456xf32>, %s43: memref<256xf32>, %s44: memref<32768xf32>, %s45: memref<64xf32>, %s46: memref<16384xf32>, %s47: memref<256xf32>, %s48: memref<147456xf32>, %s49: memref<256xf32>, %s50: memref<512000xf32>, %s51: memref<1000xf32>, %s93: memref<64000xf32>) {
    %c50331648 = arith.constant 50331648 : index
    %c18432 = arith.constant 18432 : index
    %c6144 = arith.constant 6144 : index
    %c393271296 = arith.constant 393271296 : index
    %c98304 = arith.constant 98304 : index
    %c1024 = arith.constant 1024 : index
    %c15876 = arith.constant 15876 : index
    %c96 = arith.constant 96 : index
    %c16257024 = arith.constant 16257024 : index
    %c4096 = arith.constant 4096 : index
    %c65028096 = arith.constant 65028096 : index
    %c9216 = arith.constant 9216 : index
    %c16515072 = arith.constant 16515072 : index
    %c0 = arith.constant 0 : index
    %c2048 = arith.constant 2048 : index
    %c4608 = arith.constant 4608 : index
    %c33030144 = arith.constant 33030144 : index
    %c130056192 = arith.constant 130056192 : index
    %c131072 = arith.constant 131072 : index
    %c128 = arith.constant 128 : index
    %c262144 = arith.constant 262144 : index
    %c32514048 = arith.constant 32514048 : index
    %c8192 = arith.constant 8192 : index
    %c32 = arith.constant 32 : index
    %c36864 = arith.constant 36864 : index
    %c66060288 = arith.constant 66060288 : index
    %c27648 = arith.constant 27648 : index
    %c99090432 = arith.constant 99090432 : index
    %c260112384 = arith.constant 260112384 : index
    %c16384 = arith.constant 16384 : index
    %c524288 = arith.constant 524288 : index
    %c3969 = arith.constant 3969 : index
    %c256 = arith.constant 256 : index
    %c8128512 = arith.constant 8128512 : index
    %c8388608 = arith.constant 8388608 : index
    %c16777216 = arith.constant 16777216 : index
    %c25165824 = arith.constant 25165824 : index
    %c786432 = arith.constant 786432 : index
    %c3072 = arith.constant 3072 : index
    %c12192768 = arith.constant 12192768 : index
    %c589824 = arith.constant 589824 : index
    %c12288 = arith.constant 12288 : index
    %c48 = arith.constant 48 : index
    %c48771072 = arith.constant 48771072 : index
    %c82944 = arith.constant 82944 : index
    %c12582912 = arith.constant 12582912 : index
    %c13824 = arith.constant 13824 : index
    %c41472 = arith.constant 41472 : index
    %c55296 = arith.constant 55296 : index
    %c33554432 = arith.constant 33554432 : index
    %c69120 = arith.constant 69120 : index
    %c41943040 = arith.constant 41943040 : index
    %c97542144 = arith.constant 97542144 : index
    %c1179648 = arith.constant 1179648 : index
    %c384 = arith.constant 384 : index
    %c1572864 = arith.constant 1572864 : index
    %c4194304 = arith.constant 4194304 : index
    %c65536 = arith.constant 65536 : index
    %c64 = arith.constant 64 : index
    %c32768 = arith.constant 32768 : index
    %c2097152 = arith.constant 2097152 : index
    %c961 = arith.constant 961 : index
    %c512 = arith.constant 512 : index
    %c3936256 = arith.constant 3936256 : index
    %c15745024 = arith.constant 15745024 : index
    %c1048576 = arith.constant 1048576 : index
    %c31490048 = arith.constant 31490048 : index
    %c31522816 = arith.constant 31522816 : index
    %c61568 = arith.constant 61568 : index
    %c1000 = arith.constant 1000 : index
    %c61504000 = arith.constant 61504000 : index
    %ws_conv_s2d_x_50331648_s0 = memref.alloc() : memref<50331648xf32>
    %ws_conv_s2d_w_18432_s0 = memref.alloc() : memref<18432xf32>
    %s53 = memref.alloc() : memref<393271296xf32>
    %s54 = memref.alloc() : memref<97542144xf32>
    %ws_conv_wrep_98304_s3 = memref.alloc() : memref<98304xf32>
    %s56 = memref.alloc() : memref<16257024xf32>
    %s57 = memref.alloc() : memref<65028096xf32>
    %ws_conv_wgw_9216_s7 = memref.alloc() : memref<9216xf32>
    %ws_conv_wgx_16515072_s7 = memref.alloc() : memref<16515072xf32>
    %ws_conv_wgy_66060288_s7 = memref.alloc() : memref<66060288xf32>
    %s58 = memref.alloc() : memref<65028096xf32>
    %s59 = memref.alloc() : memref<130056192xf32>
    %ws_conv_wrep_131072_s10 = memref.alloc() : memref<131072xf32>
    %s60 = memref.alloc() : memref<16257024xf32>
    %s61 = memref.alloc() : memref<65028096xf32>
    %ws_conv_wgw_9216_s14 = memref.alloc() : memref<9216xf32>
    %ws_conv_wgx_16515072_s14 = memref.alloc() : memref<16515072xf32>
    %ws_conv_wgy_66060288_s14 = memref.alloc() : memref<66060288xf32>
    %s62 = memref.alloc() : memref<65028096xf32>
    %s63 = memref.alloc() : memref<130056192xf32>
    %ws_conv_wrep_262144_s17 = memref.alloc() : memref<262144xf32>
    %s64 = memref.alloc() : memref<32514048xf32>
    %ws_conv_wrep_262144_s19 = memref.alloc() : memref<262144xf32>
    %s65 = memref.alloc() : memref<130056192xf32>
    %ws_conv_wgw_36864_s21 = memref.alloc() : memref<36864xf32>
    %ws_conv_wgx_33030144_s21 = memref.alloc() : memref<33030144xf32>
    %ws_conv_wgy_132120576_s21 = memref.alloc() : memref<132120576xf32>
    %s66 = memref.alloc() : memref<130056192xf32>
    %s67 = memref.alloc() : memref<260112384xf32>
    %s68 = memref.alloc() : memref<65028096xf32>
    %ws_conv_wrep_524288_s25 = memref.alloc() : memref<524288xf32>
    %s70 = memref.alloc() : memref<8128512xf32>
    %ws_conv_wrep_262144_s27 = memref.alloc() : memref<262144xf32>
    %s71 = memref.alloc() : memref<32514048xf32>
    %ws_conv_wgw_36864_s29 = memref.alloc() : memref<36864xf32>
    %ws_conv_wgx_8388608_s29 = memref.alloc() : memref<8388608xf32>
    %ws_conv_wgy_33554432_s29 = memref.alloc() : memref<33554432xf32>
    %s72 = memref.alloc() : memref<32514048xf32>
    %s73 = memref.alloc() : memref<65028096xf32>
    %ws_conv_wrep_786432_s32 = memref.alloc() : memref<786432xf32>
    %s74 = memref.alloc() : memref<12192768xf32>
    %ws_conv_wrep_589824_s34 = memref.alloc() : memref<589824xf32>
    %s75 = memref.alloc() : memref<48771072xf32>
    %ws_conv_wgw_82944_s36 = memref.alloc() : memref<82944xf32>
    %ws_conv_wgx_12582912_s36 = memref.alloc() : memref<12582912xf32>
    %ws_conv_wgy_50331648_s36 = memref.alloc() : memref<50331648xf32>
    %s76 = memref.alloc() : memref<48771072xf32>
    %s77 = memref.alloc() : memref<97542144xf32>
    %ws_conv_wrep_1179648_s39 = memref.alloc() : memref<1179648xf32>
    %s78 = memref.alloc() : memref<12192768xf32>
    %ws_conv_wrep_589824_s41 = memref.alloc() : memref<589824xf32>
    %s79 = memref.alloc() : memref<48771072xf32>
    %ws_conv_wgw_82944_s43 = memref.alloc() : memref<82944xf32>
    %ws_conv_wgx_12582912_s43 = memref.alloc() : memref<12582912xf32>
    %ws_conv_wgy_50331648_s43 = memref.alloc() : memref<50331648xf32>
    %s80 = memref.alloc() : memref<48771072xf32>
    %s81 = memref.alloc() : memref<97542144xf32>
    %ws_conv_wrep_1572864_s46 = memref.alloc() : memref<1572864xf32>
    %s82 = memref.alloc() : memref<16257024xf32>
    %s83 = memref.alloc() : memref<65028096xf32>
    %ws_conv_wgg_u_0_16384_s50 = memref.alloc() : memref<16384xf32>
    %ws_conv_wgg_u_1_16384_s50 = memref.alloc() : memref<16384xf32>
    %ws_conv_wgg_u_2_16384_s50 = memref.alloc() : memref<16384xf32>
    %ws_conv_wgg_u_3_16384_s50 = memref.alloc() : memref<16384xf32>
    %ws_conv_wgg_u_4_16384_s50 = memref.alloc() : memref<16384xf32>
    %ws_conv_wgg_u_5_16384_s50 = memref.alloc() : memref<16384xf32>
    %ws_conv_wgg_u_6_16384_s50 = memref.alloc() : memref<16384xf32>
    %ws_conv_wgg_u_7_16384_s50 = memref.alloc() : memref<16384xf32>
    %ws_conv_wgg_u_8_16384_s50 = memref.alloc() : memref<16384xf32>
    %ws_conv_wgg_u_9_16384_s50 = memref.alloc() : memref<16384xf32>
    %ws_conv_wgg_u_10_16384_s50 = memref.alloc() : memref<16384xf32>
    %ws_conv_wgg_u_11_16384_s50 = memref.alloc() : memref<16384xf32>
    %ws_conv_wgg_u_12_16384_s50 = memref.alloc() : memref<16384xf32>
    %ws_conv_wgg_u_13_16384_s50 = memref.alloc() : memref<16384xf32>
    %ws_conv_wgg_u_14_16384_s50 = memref.alloc() : memref<16384xf32>
    %ws_conv_wgg_u_15_16384_s50 = memref.alloc() : memref<16384xf32>
    %ws_conv_wgg_v_0_4194304_s50 = memref.alloc() : memref<4194304xf32>
    %ws_conv_wgg_v_1_4194304_s50 = memref.alloc() : memref<4194304xf32>
    %ws_conv_wgg_v_2_4194304_s50 = memref.alloc() : memref<4194304xf32>
    %ws_conv_wgg_v_3_4194304_s50 = memref.alloc() : memref<4194304xf32>
    %ws_conv_wgg_v_4_4194304_s50 = memref.alloc() : memref<4194304xf32>
    %ws_conv_wgg_v_5_4194304_s50 = memref.alloc() : memref<4194304xf32>
    %ws_conv_wgg_v_6_4194304_s50 = memref.alloc() : memref<4194304xf32>
    %ws_conv_wgg_v_7_4194304_s50 = memref.alloc() : memref<4194304xf32>
    %ws_conv_wgg_v_8_4194304_s50 = memref.alloc() : memref<4194304xf32>
    %ws_conv_wgg_v_9_4194304_s50 = memref.alloc() : memref<4194304xf32>
    %ws_conv_wgg_v_10_4194304_s50 = memref.alloc() : memref<4194304xf32>
    %ws_conv_wgg_v_11_4194304_s50 = memref.alloc() : memref<4194304xf32>
    %ws_conv_wgg_v_12_4194304_s50 = memref.alloc() : memref<4194304xf32>
    %ws_conv_wgg_v_13_4194304_s50 = memref.alloc() : memref<4194304xf32>
    %ws_conv_wgg_v_14_4194304_s50 = memref.alloc() : memref<4194304xf32>
    %ws_conv_wgg_v_15_4194304_s50 = memref.alloc() : memref<4194304xf32>
    %ws_conv_wgg_m_0_16777216_s50 = memref.alloc() : memref<16777216xf32>
    %ws_conv_wgg_m_1_16777216_s50 = memref.alloc() : memref<16777216xf32>
    %ws_conv_wgg_m_2_16777216_s50 = memref.alloc() : memref<16777216xf32>
    %ws_conv_wgg_m_3_16777216_s50 = memref.alloc() : memref<16777216xf32>
    %ws_conv_wgg_m_4_16777216_s50 = memref.alloc() : memref<16777216xf32>
    %ws_conv_wgg_m_5_16777216_s50 = memref.alloc() : memref<16777216xf32>
    %ws_conv_wgg_m_6_16777216_s50 = memref.alloc() : memref<16777216xf32>
    %ws_conv_wgg_m_7_16777216_s50 = memref.alloc() : memref<16777216xf32>
    %ws_conv_wgg_m_8_16777216_s50 = memref.alloc() : memref<16777216xf32>
    %ws_conv_wgg_m_9_16777216_s50 = memref.alloc() : memref<16777216xf32>
    %ws_conv_wgg_m_10_16777216_s50 = memref.alloc() : memref<16777216xf32>
    %ws_conv_wgg_m_11_16777216_s50 = memref.alloc() : memref<16777216xf32>
    %ws_conv_wgg_m_12_16777216_s50 = memref.alloc() : memref<16777216xf32>
    %ws_conv_wgg_m_13_16777216_s50 = memref.alloc() : memref<16777216xf32>
    %ws_conv_wgg_m_14_16777216_s50 = memref.alloc() : memref<16777216xf32>
    %ws_conv_wgg_m_15_16777216_s50 = memref.alloc() : memref<16777216xf32>
    %s84 = memref.alloc() : memref<65028096xf32>
    %s85 = memref.alloc() : memref<130056192xf32>
    %s86 = memref.alloc() : memref<31490048xf32>
    %ws_conv_wrep_2097152_s54 = memref.alloc() : memref<2097152xf32>
    %s88 = memref.alloc() : memref<3936256xf32>
    %s89 = memref.alloc() : memref<15745024xf32>
    %ws_conv_wgg_u_0_16384_s58 = memref.alloc() : memref<16384xf32>
    %ws_conv_wgg_u_1_16384_s58 = memref.alloc() : memref<16384xf32>
    %ws_conv_wgg_u_2_16384_s58 = memref.alloc() : memref<16384xf32>
    %ws_conv_wgg_u_3_16384_s58 = memref.alloc() : memref<16384xf32>
    %ws_conv_wgg_u_4_16384_s58 = memref.alloc() : memref<16384xf32>
    %ws_conv_wgg_u_5_16384_s58 = memref.alloc() : memref<16384xf32>
    %ws_conv_wgg_u_6_16384_s58 = memref.alloc() : memref<16384xf32>
    %ws_conv_wgg_u_7_16384_s58 = memref.alloc() : memref<16384xf32>
    %ws_conv_wgg_u_8_16384_s58 = memref.alloc() : memref<16384xf32>
    %ws_conv_wgg_u_9_16384_s58 = memref.alloc() : memref<16384xf32>
    %ws_conv_wgg_u_10_16384_s58 = memref.alloc() : memref<16384xf32>
    %ws_conv_wgg_u_11_16384_s58 = memref.alloc() : memref<16384xf32>
    %ws_conv_wgg_u_12_16384_s58 = memref.alloc() : memref<16384xf32>
    %ws_conv_wgg_u_13_16384_s58 = memref.alloc() : memref<16384xf32>
    %ws_conv_wgg_u_14_16384_s58 = memref.alloc() : memref<16384xf32>
    %ws_conv_wgg_u_15_16384_s58 = memref.alloc() : memref<16384xf32>
    %ws_conv_wgg_v_0_1048576_s58 = memref.alloc() : memref<1048576xf32>
    %ws_conv_wgg_v_1_1048576_s58 = memref.alloc() : memref<1048576xf32>
    %ws_conv_wgg_v_2_1048576_s58 = memref.alloc() : memref<1048576xf32>
    %ws_conv_wgg_v_3_1048576_s58 = memref.alloc() : memref<1048576xf32>
    %ws_conv_wgg_v_4_1048576_s58 = memref.alloc() : memref<1048576xf32>
    %ws_conv_wgg_v_5_1048576_s58 = memref.alloc() : memref<1048576xf32>
    %ws_conv_wgg_v_6_1048576_s58 = memref.alloc() : memref<1048576xf32>
    %ws_conv_wgg_v_7_1048576_s58 = memref.alloc() : memref<1048576xf32>
    %ws_conv_wgg_v_8_1048576_s58 = memref.alloc() : memref<1048576xf32>
    %ws_conv_wgg_v_9_1048576_s58 = memref.alloc() : memref<1048576xf32>
    %ws_conv_wgg_v_10_1048576_s58 = memref.alloc() : memref<1048576xf32>
    %ws_conv_wgg_v_11_1048576_s58 = memref.alloc() : memref<1048576xf32>
    %ws_conv_wgg_v_12_1048576_s58 = memref.alloc() : memref<1048576xf32>
    %ws_conv_wgg_v_13_1048576_s58 = memref.alloc() : memref<1048576xf32>
    %ws_conv_wgg_v_14_1048576_s58 = memref.alloc() : memref<1048576xf32>
    %ws_conv_wgg_v_15_1048576_s58 = memref.alloc() : memref<1048576xf32>
    %ws_conv_wgg_m_0_4194304_s58 = memref.alloc() : memref<4194304xf32>
    %ws_conv_wgg_m_1_4194304_s58 = memref.alloc() : memref<4194304xf32>
    %ws_conv_wgg_m_2_4194304_s58 = memref.alloc() : memref<4194304xf32>
    %ws_conv_wgg_m_3_4194304_s58 = memref.alloc() : memref<4194304xf32>
    %ws_conv_wgg_m_4_4194304_s58 = memref.alloc() : memref<4194304xf32>
    %ws_conv_wgg_m_5_4194304_s58 = memref.alloc() : memref<4194304xf32>
    %ws_conv_wgg_m_6_4194304_s58 = memref.alloc() : memref<4194304xf32>
    %ws_conv_wgg_m_7_4194304_s58 = memref.alloc() : memref<4194304xf32>
    %ws_conv_wgg_m_8_4194304_s58 = memref.alloc() : memref<4194304xf32>
    %ws_conv_wgg_m_9_4194304_s58 = memref.alloc() : memref<4194304xf32>
    %ws_conv_wgg_m_10_4194304_s58 = memref.alloc() : memref<4194304xf32>
    %ws_conv_wgg_m_11_4194304_s58 = memref.alloc() : memref<4194304xf32>
    %ws_conv_wgg_m_12_4194304_s58 = memref.alloc() : memref<4194304xf32>
    %ws_conv_wgg_m_13_4194304_s58 = memref.alloc() : memref<4194304xf32>
    %ws_conv_wgg_m_14_4194304_s58 = memref.alloc() : memref<4194304xf32>
    %ws_conv_wgg_m_15_4194304_s58 = memref.alloc() : memref<4194304xf32>
    %s90 = memref.alloc() : memref<15745024xf32>
    %s91 = memref.alloc() : memref<31490048xf32>
    %ws_conv_col_31522816_s61 = memref.alloc() : memref<31522816xf32>
    %ws_conv_part_61568000_s61 = memref.alloc() : memref<61568000xf32>
    %s92 = memref.alloc() : memref<61504000xf32>
    %sv_ws_conv_wgw_9216_s7_0 = memref.subview %ws_conv_wgw_9216_s7[%c0][4608][1] : memref<9216xf32> to memref<4608xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgy_66060288_s7_0 = memref.subview %ws_conv_wgy_66060288_s7[%c0][33030144][1] : memref<66060288xf32> to memref<33030144xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgw_9216_s7_4608 = memref.subview %ws_conv_wgw_9216_s7[%c4608][4608][1] : memref<9216xf32> to memref<4608xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgy_66060288_s7_33030144 = memref.subview %ws_conv_wgy_66060288_s7[%c33030144][33030144][1] : memref<66060288xf32> to memref<33030144xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgw_9216_s14_0 = memref.subview %ws_conv_wgw_9216_s14[%c0][4608][1] : memref<9216xf32> to memref<4608xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgy_66060288_s14_0 = memref.subview %ws_conv_wgy_66060288_s14[%c0][33030144][1] : memref<66060288xf32> to memref<33030144xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgw_9216_s14_4608 = memref.subview %ws_conv_wgw_9216_s14[%c4608][4608][1] : memref<9216xf32> to memref<4608xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgy_66060288_s14_33030144 = memref.subview %ws_conv_wgy_66060288_s14[%c33030144][33030144][1] : memref<66060288xf32> to memref<33030144xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgw_36864_s21_0 = memref.subview %ws_conv_wgw_36864_s21[%c0][9216][1] : memref<36864xf32> to memref<9216xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgy_132120576_s21_0 = memref.subview %ws_conv_wgy_132120576_s21[%c0][33030144][1] : memref<132120576xf32> to memref<33030144xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgw_36864_s21_9216 = memref.subview %ws_conv_wgw_36864_s21[%c9216][9216][1] : memref<36864xf32> to memref<9216xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgy_132120576_s21_33030144 = memref.subview %ws_conv_wgy_132120576_s21[%c33030144][33030144][1] : memref<132120576xf32> to memref<33030144xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgw_36864_s21_18432 = memref.subview %ws_conv_wgw_36864_s21[%c18432][9216][1] : memref<36864xf32> to memref<9216xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgy_132120576_s21_66060288 = memref.subview %ws_conv_wgy_132120576_s21[%c66060288][33030144][1] : memref<132120576xf32> to memref<33030144xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgw_36864_s21_27648 = memref.subview %ws_conv_wgw_36864_s21[%c27648][9216][1] : memref<36864xf32> to memref<9216xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgy_132120576_s21_99090432 = memref.subview %ws_conv_wgy_132120576_s21[%c99090432][33030144][1] : memref<132120576xf32> to memref<33030144xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgw_36864_s29_0 = memref.subview %ws_conv_wgw_36864_s29[%c0][9216][1] : memref<36864xf32> to memref<9216xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgy_33554432_s29_0 = memref.subview %ws_conv_wgy_33554432_s29[%c0][8388608][1] : memref<33554432xf32> to memref<8388608xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgw_36864_s29_9216 = memref.subview %ws_conv_wgw_36864_s29[%c9216][9216][1] : memref<36864xf32> to memref<9216xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgy_33554432_s29_8388608 = memref.subview %ws_conv_wgy_33554432_s29[%c8388608][8388608][1] : memref<33554432xf32> to memref<8388608xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgw_36864_s29_18432 = memref.subview %ws_conv_wgw_36864_s29[%c18432][9216][1] : memref<36864xf32> to memref<9216xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgy_33554432_s29_16777216 = memref.subview %ws_conv_wgy_33554432_s29[%c16777216][8388608][1] : memref<33554432xf32> to memref<8388608xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgw_36864_s29_27648 = memref.subview %ws_conv_wgw_36864_s29[%c27648][9216][1] : memref<36864xf32> to memref<9216xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgy_33554432_s29_25165824 = memref.subview %ws_conv_wgy_33554432_s29[%c25165824][8388608][1] : memref<33554432xf32> to memref<8388608xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgw_82944_s36_0 = memref.subview %ws_conv_wgw_82944_s36[%c0][13824][1] : memref<82944xf32> to memref<13824xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgy_50331648_s36_0 = memref.subview %ws_conv_wgy_50331648_s36[%c0][8388608][1] : memref<50331648xf32> to memref<8388608xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgw_82944_s36_13824 = memref.subview %ws_conv_wgw_82944_s36[%c13824][13824][1] : memref<82944xf32> to memref<13824xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgy_50331648_s36_8388608 = memref.subview %ws_conv_wgy_50331648_s36[%c8388608][8388608][1] : memref<50331648xf32> to memref<8388608xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgw_82944_s36_27648 = memref.subview %ws_conv_wgw_82944_s36[%c27648][13824][1] : memref<82944xf32> to memref<13824xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgy_50331648_s36_16777216 = memref.subview %ws_conv_wgy_50331648_s36[%c16777216][8388608][1] : memref<50331648xf32> to memref<8388608xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgw_82944_s36_41472 = memref.subview %ws_conv_wgw_82944_s36[%c41472][13824][1] : memref<82944xf32> to memref<13824xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgy_50331648_s36_25165824 = memref.subview %ws_conv_wgy_50331648_s36[%c25165824][8388608][1] : memref<50331648xf32> to memref<8388608xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgw_82944_s36_55296 = memref.subview %ws_conv_wgw_82944_s36[%c55296][13824][1] : memref<82944xf32> to memref<13824xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgy_50331648_s36_33554432 = memref.subview %ws_conv_wgy_50331648_s36[%c33554432][8388608][1] : memref<50331648xf32> to memref<8388608xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgw_82944_s36_69120 = memref.subview %ws_conv_wgw_82944_s36[%c69120][13824][1] : memref<82944xf32> to memref<13824xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgy_50331648_s36_41943040 = memref.subview %ws_conv_wgy_50331648_s36[%c41943040][8388608][1] : memref<50331648xf32> to memref<8388608xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgw_82944_s43_0 = memref.subview %ws_conv_wgw_82944_s43[%c0][13824][1] : memref<82944xf32> to memref<13824xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgy_50331648_s43_0 = memref.subview %ws_conv_wgy_50331648_s43[%c0][8388608][1] : memref<50331648xf32> to memref<8388608xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgw_82944_s43_13824 = memref.subview %ws_conv_wgw_82944_s43[%c13824][13824][1] : memref<82944xf32> to memref<13824xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgy_50331648_s43_8388608 = memref.subview %ws_conv_wgy_50331648_s43[%c8388608][8388608][1] : memref<50331648xf32> to memref<8388608xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgw_82944_s43_27648 = memref.subview %ws_conv_wgw_82944_s43[%c27648][13824][1] : memref<82944xf32> to memref<13824xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgy_50331648_s43_16777216 = memref.subview %ws_conv_wgy_50331648_s43[%c16777216][8388608][1] : memref<50331648xf32> to memref<8388608xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgw_82944_s43_41472 = memref.subview %ws_conv_wgw_82944_s43[%c41472][13824][1] : memref<82944xf32> to memref<13824xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgy_50331648_s43_25165824 = memref.subview %ws_conv_wgy_50331648_s43[%c25165824][8388608][1] : memref<50331648xf32> to memref<8388608xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgw_82944_s43_55296 = memref.subview %ws_conv_wgw_82944_s43[%c55296][13824][1] : memref<82944xf32> to memref<13824xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgy_50331648_s43_33554432 = memref.subview %ws_conv_wgy_50331648_s43[%c33554432][8388608][1] : memref<50331648xf32> to memref<8388608xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgw_82944_s43_69120 = memref.subview %ws_conv_wgw_82944_s43[%c69120][13824][1] : memref<82944xf32> to memref<13824xf32, strided<[1], offset: ?>>
    %sv_ws_conv_wgy_50331648_s43_41943040 = memref.subview %ws_conv_wgy_50331648_s43[%c41943040][8388608][1] : memref<50331648xf32> to memref<8388608xf32, strided<[1], offset: ?>>
    func.call @conv_s2d_input(%s52, %ws_conv_s2d_x_50331648_s0, %c50331648) {kcert.stage = "s0_archived_conv_s2d_0"} : (memref<50331648xf32>, memref<50331648xf32>, index) -> ()
    func.call @conv_s2d_weight(%s0, %ws_conv_s2d_w_18432_s0, %c18432) {kcert.stage = "s0_archived_conv_s2d_1"} : (memref<14112xf32>, memref<18432xf32>, index) -> ()
    func.call @conv2d(%ws_conv_s2d_x_50331648_s0, %ws_conv_s2d_w_18432_s0, %s53, %c6144) {kcert.stage = "s0_archived_conv_s2d_2"} : (memref<50331648xf32>, memref<18432xf32>, memref<393271296xf32>, index) -> ()
    func.call @conv_epilogue(%s53, %s1, %c393271296) {kcert.stage = "s0_archived_conv_s2d_3"} : (memref<393271296xf32>, memref<96xf32>, index) -> ()
    func.call @pool(%s53, %s54, %c6144) {kcert.stage = "s2_archived_pool"} : (memref<393271296xf32>, memref<97542144xf32>, index) -> ()
    func.call @conv_weight_replicate(%s2, %ws_conv_wrep_98304_s3, %c98304) {kcert.stage = "s3_archived_conv_grouped_gemm_0"} : (memref<1536xf32>, memref<98304xf32>, index) -> ()
    func.call @conv_grouped_gemm(%ws_conv_wrep_98304_s3, %s54, %s56, %c1024, %c15876, %c96) {kcert.stage = "s3_archived_conv_grouped_gemm_1"} : (memref<98304xf32>, memref<97542144xf32>, memref<16257024xf32>, index, index, index) -> ()
    func.call @conv_epilogue_0(%s56, %s3, %c16257024) {kcert.stage = "s3_archived_conv_grouped_gemm_2"} : (memref<16257024xf32>, memref<16xf32>, index) -> ()
    func.call @conv2d_0(%s56, %s4, %s57, %c4096) {kcert.stage = "s5_archived_conv_direct_0"} : (memref<16257024xf32>, memref<1024xf32>, memref<65028096xf32>, index) -> ()
    func.call @conv_epilogue_1(%s57, %s5, %c65028096) {kcert.stage = "s5_archived_conv_direct_1"} : (memref<65028096xf32>, memref<64xf32>, index) -> ()
    func.call @conv_winograd_weight(%s6, %ws_conv_wgw_9216_s7, %c9216) {kcert.stage = "s7_archived_conv_winograd_0"} : (memref<9216xf32>, memref<9216xf32>, index) -> ()
    func.call @conv_winograd_pad(%s56, %ws_conv_wgx_16515072_s7, %c16515072) {kcert.stage = "s7_archived_conv_winograd_1"} : (memref<16257024xf32>, memref<16515072xf32>, index) -> ()
    func.call @conv_transpose2d_winograd(%ws_conv_wgx_16515072_s7, %sv_ws_conv_wgw_9216_s7_0, %sv_ws_conv_wgy_66060288_s7_0, %c2048) {kcert.stage = "s7_archived_conv_winograd_2"} : (memref<16515072xf32>, memref<4608xf32, strided<[1], offset: ?>>, memref<33030144xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @conv_transpose2d_winograd(%ws_conv_wgx_16515072_s7, %sv_ws_conv_wgw_9216_s7_4608, %sv_ws_conv_wgy_66060288_s7_33030144, %c2048) {kcert.stage = "s7_archived_conv_winograd_3"} : (memref<16515072xf32>, memref<4608xf32, strided<[1], offset: ?>>, memref<33030144xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @conv_winograd_gather(%ws_conv_wgy_66060288_s7, %s58, %s7, %c65028096) {kcert.stage = "s7_archived_conv_winograd_4"} : (memref<66060288xf32>, memref<65028096xf32>, memref<64xf32>, index) -> ()
    func.call @cat(%s57, %s58, %s59, %c130056192) {kcert.stage = "s9_archived_cat"} : (memref<65028096xf32>, memref<65028096xf32>, memref<130056192xf32>, index) -> ()
    func.call @conv_weight_replicate_0(%s8, %ws_conv_wrep_131072_s10, %c131072) {kcert.stage = "s10_archived_conv_grouped_gemm_0"} : (memref<2048xf32>, memref<131072xf32>, index) -> ()
    func.call @conv_grouped_gemm_0(%ws_conv_wrep_131072_s10, %s59, %s60, %c1024, %c15876, %c128) {kcert.stage = "s10_archived_conv_grouped_gemm_1"} : (memref<131072xf32>, memref<130056192xf32>, memref<16257024xf32>, index, index, index) -> ()
    func.call @conv_epilogue_0(%s60, %s9, %c16257024) {kcert.stage = "s10_archived_conv_grouped_gemm_2"} : (memref<16257024xf32>, memref<16xf32>, index) -> ()
    func.call @conv2d_0(%s60, %s10, %s61, %c4096) {kcert.stage = "s12_archived_conv_direct_0"} : (memref<16257024xf32>, memref<1024xf32>, memref<65028096xf32>, index) -> ()
    func.call @conv_epilogue_1(%s61, %s11, %c65028096) {kcert.stage = "s12_archived_conv_direct_1"} : (memref<65028096xf32>, memref<64xf32>, index) -> ()
    func.call @conv_winograd_weight(%s12, %ws_conv_wgw_9216_s14, %c9216) {kcert.stage = "s14_archived_conv_winograd_0"} : (memref<9216xf32>, memref<9216xf32>, index) -> ()
    func.call @conv_winograd_pad(%s60, %ws_conv_wgx_16515072_s14, %c16515072) {kcert.stage = "s14_archived_conv_winograd_1"} : (memref<16257024xf32>, memref<16515072xf32>, index) -> ()
    func.call @conv_transpose2d_winograd(%ws_conv_wgx_16515072_s14, %sv_ws_conv_wgw_9216_s14_0, %sv_ws_conv_wgy_66060288_s14_0, %c2048) {kcert.stage = "s14_archived_conv_winograd_2"} : (memref<16515072xf32>, memref<4608xf32, strided<[1], offset: ?>>, memref<33030144xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @conv_transpose2d_winograd(%ws_conv_wgx_16515072_s14, %sv_ws_conv_wgw_9216_s14_4608, %sv_ws_conv_wgy_66060288_s14_33030144, %c2048) {kcert.stage = "s14_archived_conv_winograd_3"} : (memref<16515072xf32>, memref<4608xf32, strided<[1], offset: ?>>, memref<33030144xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @conv_winograd_gather(%ws_conv_wgy_66060288_s14, %s62, %s13, %c65028096) {kcert.stage = "s14_archived_conv_winograd_4"} : (memref<66060288xf32>, memref<65028096xf32>, memref<64xf32>, index) -> ()
    func.call @cat(%s61, %s62, %s63, %c130056192) {kcert.stage = "s16_archived_cat"} : (memref<65028096xf32>, memref<65028096xf32>, memref<130056192xf32>, index) -> ()
    func.call @conv_weight_replicate_1(%s14, %ws_conv_wrep_262144_s17, %c262144) {kcert.stage = "s17_archived_conv_grouped_gemm_0"} : (memref<4096xf32>, memref<262144xf32>, index) -> ()
    func.call @conv_grouped_gemm_1(%ws_conv_wrep_262144_s17, %s63, %s64, %c2048, %c15876, %c128) {kcert.stage = "s17_archived_conv_grouped_gemm_1"} : (memref<262144xf32>, memref<130056192xf32>, memref<32514048xf32>, index, index, index) -> ()
    func.call @conv_epilogue_2(%s64, %s15, %c32514048) {kcert.stage = "s17_archived_conv_grouped_gemm_2"} : (memref<32514048xf32>, memref<32xf32>, index) -> ()
    func.call @conv_weight_replicate_1(%s16, %ws_conv_wrep_262144_s19, %c262144) {kcert.stage = "s19_archived_conv_grouped_gemm_0"} : (memref<4096xf32>, memref<262144xf32>, index) -> ()
    func.call @conv_grouped_gemm_2(%ws_conv_wrep_262144_s19, %s64, %s65, %c8192, %c15876, %c32) {kcert.stage = "s19_archived_conv_grouped_gemm_1"} : (memref<262144xf32>, memref<32514048xf32>, memref<130056192xf32>, index, index, index) -> ()
    func.call @conv_epilogue_3(%s65, %s17, %c130056192) {kcert.stage = "s19_archived_conv_grouped_gemm_2"} : (memref<130056192xf32>, memref<128xf32>, index) -> ()
    func.call @conv_winograd_weight_0(%s18, %ws_conv_wgw_36864_s21, %c36864) {kcert.stage = "s21_archived_conv_winograd_0"} : (memref<36864xf32>, memref<36864xf32>, index) -> ()
    func.call @conv_winograd_pad_0(%s64, %ws_conv_wgx_33030144_s21, %c33030144) {kcert.stage = "s21_archived_conv_winograd_1"} : (memref<32514048xf32>, memref<33030144xf32>, index) -> ()
    func.call @conv_transpose2d_winograd_0(%ws_conv_wgx_33030144_s21, %sv_ws_conv_wgw_36864_s21_0, %sv_ws_conv_wgy_132120576_s21_0, %c2048) {kcert.stage = "s21_archived_conv_winograd_2"} : (memref<33030144xf32>, memref<9216xf32, strided<[1], offset: ?>>, memref<33030144xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @conv_transpose2d_winograd_0(%ws_conv_wgx_33030144_s21, %sv_ws_conv_wgw_36864_s21_9216, %sv_ws_conv_wgy_132120576_s21_33030144, %c2048) {kcert.stage = "s21_archived_conv_winograd_3"} : (memref<33030144xf32>, memref<9216xf32, strided<[1], offset: ?>>, memref<33030144xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @conv_transpose2d_winograd_0(%ws_conv_wgx_33030144_s21, %sv_ws_conv_wgw_36864_s21_18432, %sv_ws_conv_wgy_132120576_s21_66060288, %c2048) {kcert.stage = "s21_archived_conv_winograd_4"} : (memref<33030144xf32>, memref<9216xf32, strided<[1], offset: ?>>, memref<33030144xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @conv_transpose2d_winograd_0(%ws_conv_wgx_33030144_s21, %sv_ws_conv_wgw_36864_s21_27648, %sv_ws_conv_wgy_132120576_s21_99090432, %c2048) {kcert.stage = "s21_archived_conv_winograd_5"} : (memref<33030144xf32>, memref<9216xf32, strided<[1], offset: ?>>, memref<33030144xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @conv_winograd_gather_0(%ws_conv_wgy_132120576_s21, %s66, %s19, %c130056192) {kcert.stage = "s21_archived_conv_winograd_6"} : (memref<132120576xf32>, memref<130056192xf32>, memref<128xf32>, index) -> ()
    func.call @cat_0(%s65, %s66, %s67, %c260112384) {kcert.stage = "s23_archived_cat"} : (memref<130056192xf32>, memref<130056192xf32>, memref<260112384xf32>, index) -> ()
    func.call @pool_0(%s67, %s68, %c16384) {kcert.stage = "s24_archived_pool"} : (memref<260112384xf32>, memref<65028096xf32>, index) -> ()
    func.call @conv_weight_replicate_2(%s20, %ws_conv_wrep_524288_s25, %c524288) {kcert.stage = "s25_archived_conv_grouped_gemm_0"} : (memref<8192xf32>, memref<524288xf32>, index) -> ()
    func.call @conv_grouped_gemm_3(%ws_conv_wrep_524288_s25, %s68, %s70, %c2048, %c3969, %c256) {kcert.stage = "s25_archived_conv_grouped_gemm_1"} : (memref<524288xf32>, memref<65028096xf32>, memref<8128512xf32>, index, index, index) -> ()
    func.call @conv_epilogue_4(%s70, %s21, %c8128512) {kcert.stage = "s25_archived_conv_grouped_gemm_2"} : (memref<8128512xf32>, memref<32xf32>, index) -> ()
    func.call @conv_weight_replicate_1(%s22, %ws_conv_wrep_262144_s27, %c262144) {kcert.stage = "s27_archived_conv_grouped_gemm_0"} : (memref<4096xf32>, memref<262144xf32>, index) -> ()
    func.call @conv_grouped_gemm_4(%ws_conv_wrep_262144_s27, %s70, %s71, %c8192, %c3969, %c32) {kcert.stage = "s27_archived_conv_grouped_gemm_1"} : (memref<262144xf32>, memref<8128512xf32>, memref<32514048xf32>, index, index, index) -> ()
    func.call @conv_epilogue_5(%s71, %s23, %c32514048) {kcert.stage = "s27_archived_conv_grouped_gemm_2"} : (memref<32514048xf32>, memref<128xf32>, index) -> ()
    func.call @conv_winograd_weight_0(%s24, %ws_conv_wgw_36864_s29, %c36864) {kcert.stage = "s29_archived_conv_winograd_0"} : (memref<36864xf32>, memref<36864xf32>, index) -> ()
    func.call @conv_winograd_pad_1(%s70, %ws_conv_wgx_8388608_s29, %c8388608) {kcert.stage = "s29_archived_conv_winograd_1"} : (memref<8128512xf32>, memref<8388608xf32>, index) -> ()
    func.call @conv_transpose2d_winograd_1(%ws_conv_wgx_8388608_s29, %sv_ws_conv_wgw_36864_s29_0, %sv_ws_conv_wgy_33554432_s29_0, %c2048) {kcert.stage = "s29_archived_conv_winograd_2"} : (memref<8388608xf32>, memref<9216xf32, strided<[1], offset: ?>>, memref<8388608xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @conv_transpose2d_winograd_1(%ws_conv_wgx_8388608_s29, %sv_ws_conv_wgw_36864_s29_9216, %sv_ws_conv_wgy_33554432_s29_8388608, %c2048) {kcert.stage = "s29_archived_conv_winograd_3"} : (memref<8388608xf32>, memref<9216xf32, strided<[1], offset: ?>>, memref<8388608xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @conv_transpose2d_winograd_1(%ws_conv_wgx_8388608_s29, %sv_ws_conv_wgw_36864_s29_18432, %sv_ws_conv_wgy_33554432_s29_16777216, %c2048) {kcert.stage = "s29_archived_conv_winograd_4"} : (memref<8388608xf32>, memref<9216xf32, strided<[1], offset: ?>>, memref<8388608xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @conv_transpose2d_winograd_1(%ws_conv_wgx_8388608_s29, %sv_ws_conv_wgw_36864_s29_27648, %sv_ws_conv_wgy_33554432_s29_25165824, %c2048) {kcert.stage = "s29_archived_conv_winograd_5"} : (memref<8388608xf32>, memref<9216xf32, strided<[1], offset: ?>>, memref<8388608xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @conv_winograd_gather_1(%ws_conv_wgy_33554432_s29, %s72, %s25, %c32514048) {kcert.stage = "s29_archived_conv_winograd_6"} : (memref<33554432xf32>, memref<32514048xf32>, memref<128xf32>, index) -> ()
    func.call @cat_1(%s71, %s72, %s73, %c65028096) {kcert.stage = "s31_archived_cat"} : (memref<32514048xf32>, memref<32514048xf32>, memref<65028096xf32>, index) -> ()
    func.call @conv_weight_replicate_3(%s26, %ws_conv_wrep_786432_s32, %c786432) {kcert.stage = "s32_archived_conv_grouped_gemm_0"} : (memref<12288xf32>, memref<786432xf32>, index) -> ()
    func.call @conv_grouped_gemm_5(%ws_conv_wrep_786432_s32, %s73, %s74, %c3072, %c3969, %c256) {kcert.stage = "s32_archived_conv_grouped_gemm_1"} : (memref<786432xf32>, memref<65028096xf32>, memref<12192768xf32>, index, index, index) -> ()
    func.call @conv_epilogue_6(%s74, %s27, %c12192768) {kcert.stage = "s32_archived_conv_grouped_gemm_2"} : (memref<12192768xf32>, memref<48xf32>, index) -> ()
    func.call @conv_weight_replicate_4(%s28, %ws_conv_wrep_589824_s34, %c589824) {kcert.stage = "s34_archived_conv_grouped_gemm_0"} : (memref<9216xf32>, memref<589824xf32>, index) -> ()
    func.call @conv_grouped_gemm_6(%ws_conv_wrep_589824_s34, %s74, %s75, %c12288, %c3969, %c48) {kcert.stage = "s34_archived_conv_grouped_gemm_1"} : (memref<589824xf32>, memref<12192768xf32>, memref<48771072xf32>, index, index, index) -> ()
    func.call @conv_epilogue_7(%s75, %s29, %c48771072) {kcert.stage = "s34_archived_conv_grouped_gemm_2"} : (memref<48771072xf32>, memref<192xf32>, index) -> ()
    func.call @conv_winograd_weight_1(%s30, %ws_conv_wgw_82944_s36, %c82944) {kcert.stage = "s36_archived_conv_winograd_0"} : (memref<82944xf32>, memref<82944xf32>, index) -> ()
    func.call @conv_winograd_pad_2(%s74, %ws_conv_wgx_12582912_s36, %c12582912) {kcert.stage = "s36_archived_conv_winograd_1"} : (memref<12192768xf32>, memref<12582912xf32>, index) -> ()
    func.call @conv_transpose2d_winograd_2(%ws_conv_wgx_12582912_s36, %sv_ws_conv_wgw_82944_s36_0, %sv_ws_conv_wgy_50331648_s36_0, %c2048) {kcert.stage = "s36_archived_conv_winograd_2"} : (memref<12582912xf32>, memref<13824xf32, strided<[1], offset: ?>>, memref<8388608xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @conv_transpose2d_winograd_2(%ws_conv_wgx_12582912_s36, %sv_ws_conv_wgw_82944_s36_13824, %sv_ws_conv_wgy_50331648_s36_8388608, %c2048) {kcert.stage = "s36_archived_conv_winograd_3"} : (memref<12582912xf32>, memref<13824xf32, strided<[1], offset: ?>>, memref<8388608xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @conv_transpose2d_winograd_2(%ws_conv_wgx_12582912_s36, %sv_ws_conv_wgw_82944_s36_27648, %sv_ws_conv_wgy_50331648_s36_16777216, %c2048) {kcert.stage = "s36_archived_conv_winograd_4"} : (memref<12582912xf32>, memref<13824xf32, strided<[1], offset: ?>>, memref<8388608xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @conv_transpose2d_winograd_2(%ws_conv_wgx_12582912_s36, %sv_ws_conv_wgw_82944_s36_41472, %sv_ws_conv_wgy_50331648_s36_25165824, %c2048) {kcert.stage = "s36_archived_conv_winograd_5"} : (memref<12582912xf32>, memref<13824xf32, strided<[1], offset: ?>>, memref<8388608xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @conv_transpose2d_winograd_2(%ws_conv_wgx_12582912_s36, %sv_ws_conv_wgw_82944_s36_55296, %sv_ws_conv_wgy_50331648_s36_33554432, %c2048) {kcert.stage = "s36_archived_conv_winograd_6"} : (memref<12582912xf32>, memref<13824xf32, strided<[1], offset: ?>>, memref<8388608xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @conv_transpose2d_winograd_2(%ws_conv_wgx_12582912_s36, %sv_ws_conv_wgw_82944_s36_69120, %sv_ws_conv_wgy_50331648_s36_41943040, %c2048) {kcert.stage = "s36_archived_conv_winograd_7"} : (memref<12582912xf32>, memref<13824xf32, strided<[1], offset: ?>>, memref<8388608xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @conv_winograd_gather_2(%ws_conv_wgy_50331648_s36, %s76, %s31, %c48771072) {kcert.stage = "s36_archived_conv_winograd_8"} : (memref<50331648xf32>, memref<48771072xf32>, memref<192xf32>, index) -> ()
    func.call @cat_2(%s75, %s76, %s77, %c97542144) {kcert.stage = "s38_archived_cat"} : (memref<48771072xf32>, memref<48771072xf32>, memref<97542144xf32>, index) -> ()
    func.call @conv_weight_replicate_5(%s32, %ws_conv_wrep_1179648_s39, %c1179648) {kcert.stage = "s39_archived_conv_grouped_gemm_0"} : (memref<18432xf32>, memref<1179648xf32>, index) -> ()
    func.call @conv_grouped_gemm_7(%ws_conv_wrep_1179648_s39, %s77, %s78, %c3072, %c3969, %c384) {kcert.stage = "s39_archived_conv_grouped_gemm_1"} : (memref<1179648xf32>, memref<97542144xf32>, memref<12192768xf32>, index, index, index) -> ()
    func.call @conv_epilogue_6(%s78, %s33, %c12192768) {kcert.stage = "s39_archived_conv_grouped_gemm_2"} : (memref<12192768xf32>, memref<48xf32>, index) -> ()
    func.call @conv_weight_replicate_4(%s34, %ws_conv_wrep_589824_s41, %c589824) {kcert.stage = "s41_archived_conv_grouped_gemm_0"} : (memref<9216xf32>, memref<589824xf32>, index) -> ()
    func.call @conv_grouped_gemm_6(%ws_conv_wrep_589824_s41, %s78, %s79, %c12288, %c3969, %c48) {kcert.stage = "s41_archived_conv_grouped_gemm_1"} : (memref<589824xf32>, memref<12192768xf32>, memref<48771072xf32>, index, index, index) -> ()
    func.call @conv_epilogue_7(%s79, %s35, %c48771072) {kcert.stage = "s41_archived_conv_grouped_gemm_2"} : (memref<48771072xf32>, memref<192xf32>, index) -> ()
    func.call @conv_winograd_weight_1(%s36, %ws_conv_wgw_82944_s43, %c82944) {kcert.stage = "s43_archived_conv_winograd_0"} : (memref<82944xf32>, memref<82944xf32>, index) -> ()
    func.call @conv_winograd_pad_2(%s78, %ws_conv_wgx_12582912_s43, %c12582912) {kcert.stage = "s43_archived_conv_winograd_1"} : (memref<12192768xf32>, memref<12582912xf32>, index) -> ()
    func.call @conv_transpose2d_winograd_2(%ws_conv_wgx_12582912_s43, %sv_ws_conv_wgw_82944_s43_0, %sv_ws_conv_wgy_50331648_s43_0, %c2048) {kcert.stage = "s43_archived_conv_winograd_2"} : (memref<12582912xf32>, memref<13824xf32, strided<[1], offset: ?>>, memref<8388608xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @conv_transpose2d_winograd_2(%ws_conv_wgx_12582912_s43, %sv_ws_conv_wgw_82944_s43_13824, %sv_ws_conv_wgy_50331648_s43_8388608, %c2048) {kcert.stage = "s43_archived_conv_winograd_3"} : (memref<12582912xf32>, memref<13824xf32, strided<[1], offset: ?>>, memref<8388608xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @conv_transpose2d_winograd_2(%ws_conv_wgx_12582912_s43, %sv_ws_conv_wgw_82944_s43_27648, %sv_ws_conv_wgy_50331648_s43_16777216, %c2048) {kcert.stage = "s43_archived_conv_winograd_4"} : (memref<12582912xf32>, memref<13824xf32, strided<[1], offset: ?>>, memref<8388608xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @conv_transpose2d_winograd_2(%ws_conv_wgx_12582912_s43, %sv_ws_conv_wgw_82944_s43_41472, %sv_ws_conv_wgy_50331648_s43_25165824, %c2048) {kcert.stage = "s43_archived_conv_winograd_5"} : (memref<12582912xf32>, memref<13824xf32, strided<[1], offset: ?>>, memref<8388608xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @conv_transpose2d_winograd_2(%ws_conv_wgx_12582912_s43, %sv_ws_conv_wgw_82944_s43_55296, %sv_ws_conv_wgy_50331648_s43_33554432, %c2048) {kcert.stage = "s43_archived_conv_winograd_6"} : (memref<12582912xf32>, memref<13824xf32, strided<[1], offset: ?>>, memref<8388608xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @conv_transpose2d_winograd_2(%ws_conv_wgx_12582912_s43, %sv_ws_conv_wgw_82944_s43_69120, %sv_ws_conv_wgy_50331648_s43_41943040, %c2048) {kcert.stage = "s43_archived_conv_winograd_7"} : (memref<12582912xf32>, memref<13824xf32, strided<[1], offset: ?>>, memref<8388608xf32, strided<[1], offset: ?>>, index) -> ()
    func.call @conv_winograd_gather_2(%ws_conv_wgy_50331648_s43, %s80, %s37, %c48771072) {kcert.stage = "s43_archived_conv_winograd_8"} : (memref<50331648xf32>, memref<48771072xf32>, memref<192xf32>, index) -> ()
    func.call @cat_2(%s79, %s80, %s81, %c97542144) {kcert.stage = "s45_archived_cat"} : (memref<48771072xf32>, memref<48771072xf32>, memref<97542144xf32>, index) -> ()
    func.call @conv_weight_replicate_6(%s38, %ws_conv_wrep_1572864_s46, %c1572864) {kcert.stage = "s46_archived_conv_grouped_gemm_0"} : (memref<24576xf32>, memref<1572864xf32>, index) -> ()
    func.call @conv_grouped_gemm_8(%ws_conv_wrep_1572864_s46, %s81, %s82, %c4096, %c3969, %c384) {kcert.stage = "s46_archived_conv_grouped_gemm_1"} : (memref<1572864xf32>, memref<97542144xf32>, memref<16257024xf32>, index, index, index) -> ()
    func.call @conv_epilogue_8(%s82, %s39, %c16257024) {kcert.stage = "s46_archived_conv_grouped_gemm_2"} : (memref<16257024xf32>, memref<64xf32>, index) -> ()
    func.call @conv2d_1(%s82, %s40, %s83, %c16384) {kcert.stage = "s48_archived_conv_direct_0"} : (memref<16257024xf32>, memref<16384xf32>, memref<65028096xf32>, index) -> ()
    func.call @conv_epilogue_9(%s83, %s41, %c65028096) {kcert.stage = "s48_archived_conv_direct_1"} : (memref<65028096xf32>, memref<256xf32>, index) -> ()
    func.call @conv_wgg_weight(%s42, %ws_conv_wgg_u_0_16384_s50, %ws_conv_wgg_u_1_16384_s50, %ws_conv_wgg_u_2_16384_s50, %ws_conv_wgg_u_3_16384_s50, %ws_conv_wgg_u_4_16384_s50, %ws_conv_wgg_u_5_16384_s50, %ws_conv_wgg_u_6_16384_s50, %ws_conv_wgg_u_7_16384_s50, %ws_conv_wgg_u_8_16384_s50, %ws_conv_wgg_u_9_16384_s50, %ws_conv_wgg_u_10_16384_s50, %ws_conv_wgg_u_11_16384_s50, %ws_conv_wgg_u_12_16384_s50, %ws_conv_wgg_u_13_16384_s50, %ws_conv_wgg_u_14_16384_s50, %ws_conv_wgg_u_15_16384_s50, %c16384) {kcert.stage = "s50_archived_conv_winograd_gemm_0"} : (memref<147456xf32>, memref<16384xf32>, memref<16384xf32>, memref<16384xf32>, memref<16384xf32>, memref<16384xf32>, memref<16384xf32>, memref<16384xf32>, memref<16384xf32>, memref<16384xf32>, memref<16384xf32>, memref<16384xf32>, memref<16384xf32>, memref<16384xf32>, memref<16384xf32>, memref<16384xf32>, memref<16384xf32>, index) -> ()
    func.call @conv_wgg_input(%s82, %ws_conv_wgg_v_0_4194304_s50, %ws_conv_wgg_v_1_4194304_s50, %ws_conv_wgg_v_2_4194304_s50, %ws_conv_wgg_v_3_4194304_s50, %ws_conv_wgg_v_4_4194304_s50, %ws_conv_wgg_v_5_4194304_s50, %ws_conv_wgg_v_6_4194304_s50, %ws_conv_wgg_v_7_4194304_s50, %ws_conv_wgg_v_8_4194304_s50, %ws_conv_wgg_v_9_4194304_s50, %ws_conv_wgg_v_10_4194304_s50, %ws_conv_wgg_v_11_4194304_s50, %ws_conv_wgg_v_12_4194304_s50, %ws_conv_wgg_v_13_4194304_s50, %ws_conv_wgg_v_14_4194304_s50, %ws_conv_wgg_v_15_4194304_s50, %c4194304) {kcert.stage = "s50_archived_conv_winograd_gemm_1"} : (memref<16257024xf32>, memref<4194304xf32>, memref<4194304xf32>, memref<4194304xf32>, memref<4194304xf32>, memref<4194304xf32>, memref<4194304xf32>, memref<4194304xf32>, memref<4194304xf32>, memref<4194304xf32>, memref<4194304xf32>, memref<4194304xf32>, memref<4194304xf32>, memref<4194304xf32>, memref<4194304xf32>, memref<4194304xf32>, memref<4194304xf32>, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_0_16384_s50, %ws_conv_wgg_v_0_4194304_s50, %ws_conv_wgg_m_0_16777216_s50, %c256, %c65536, %c64) {kcert.stage = "s50_archived_conv_winograd_gemm_2"} : (memref<16384xf32>, memref<4194304xf32>, memref<16777216xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_1_16384_s50, %ws_conv_wgg_v_1_4194304_s50, %ws_conv_wgg_m_1_16777216_s50, %c256, %c65536, %c64) {kcert.stage = "s50_archived_conv_winograd_gemm_3"} : (memref<16384xf32>, memref<4194304xf32>, memref<16777216xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_2_16384_s50, %ws_conv_wgg_v_2_4194304_s50, %ws_conv_wgg_m_2_16777216_s50, %c256, %c65536, %c64) {kcert.stage = "s50_archived_conv_winograd_gemm_4"} : (memref<16384xf32>, memref<4194304xf32>, memref<16777216xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_3_16384_s50, %ws_conv_wgg_v_3_4194304_s50, %ws_conv_wgg_m_3_16777216_s50, %c256, %c65536, %c64) {kcert.stage = "s50_archived_conv_winograd_gemm_5"} : (memref<16384xf32>, memref<4194304xf32>, memref<16777216xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_4_16384_s50, %ws_conv_wgg_v_4_4194304_s50, %ws_conv_wgg_m_4_16777216_s50, %c256, %c65536, %c64) {kcert.stage = "s50_archived_conv_winograd_gemm_6"} : (memref<16384xf32>, memref<4194304xf32>, memref<16777216xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_5_16384_s50, %ws_conv_wgg_v_5_4194304_s50, %ws_conv_wgg_m_5_16777216_s50, %c256, %c65536, %c64) {kcert.stage = "s50_archived_conv_winograd_gemm_7"} : (memref<16384xf32>, memref<4194304xf32>, memref<16777216xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_6_16384_s50, %ws_conv_wgg_v_6_4194304_s50, %ws_conv_wgg_m_6_16777216_s50, %c256, %c65536, %c64) {kcert.stage = "s50_archived_conv_winograd_gemm_8"} : (memref<16384xf32>, memref<4194304xf32>, memref<16777216xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_7_16384_s50, %ws_conv_wgg_v_7_4194304_s50, %ws_conv_wgg_m_7_16777216_s50, %c256, %c65536, %c64) {kcert.stage = "s50_archived_conv_winograd_gemm_9"} : (memref<16384xf32>, memref<4194304xf32>, memref<16777216xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_8_16384_s50, %ws_conv_wgg_v_8_4194304_s50, %ws_conv_wgg_m_8_16777216_s50, %c256, %c65536, %c64) {kcert.stage = "s50_archived_conv_winograd_gemm_10"} : (memref<16384xf32>, memref<4194304xf32>, memref<16777216xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_9_16384_s50, %ws_conv_wgg_v_9_4194304_s50, %ws_conv_wgg_m_9_16777216_s50, %c256, %c65536, %c64) {kcert.stage = "s50_archived_conv_winograd_gemm_11"} : (memref<16384xf32>, memref<4194304xf32>, memref<16777216xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_10_16384_s50, %ws_conv_wgg_v_10_4194304_s50, %ws_conv_wgg_m_10_16777216_s50, %c256, %c65536, %c64) {kcert.stage = "s50_archived_conv_winograd_gemm_12"} : (memref<16384xf32>, memref<4194304xf32>, memref<16777216xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_11_16384_s50, %ws_conv_wgg_v_11_4194304_s50, %ws_conv_wgg_m_11_16777216_s50, %c256, %c65536, %c64) {kcert.stage = "s50_archived_conv_winograd_gemm_13"} : (memref<16384xf32>, memref<4194304xf32>, memref<16777216xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_12_16384_s50, %ws_conv_wgg_v_12_4194304_s50, %ws_conv_wgg_m_12_16777216_s50, %c256, %c65536, %c64) {kcert.stage = "s50_archived_conv_winograd_gemm_14"} : (memref<16384xf32>, memref<4194304xf32>, memref<16777216xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_13_16384_s50, %ws_conv_wgg_v_13_4194304_s50, %ws_conv_wgg_m_13_16777216_s50, %c256, %c65536, %c64) {kcert.stage = "s50_archived_conv_winograd_gemm_15"} : (memref<16384xf32>, memref<4194304xf32>, memref<16777216xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_14_16384_s50, %ws_conv_wgg_v_14_4194304_s50, %ws_conv_wgg_m_14_16777216_s50, %c256, %c65536, %c64) {kcert.stage = "s50_archived_conv_winograd_gemm_16"} : (memref<16384xf32>, memref<4194304xf32>, memref<16777216xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane(%ws_conv_wgg_u_15_16384_s50, %ws_conv_wgg_v_15_4194304_s50, %ws_conv_wgg_m_15_16777216_s50, %c256, %c65536, %c64) {kcert.stage = "s50_archived_conv_winograd_gemm_17"} : (memref<16384xf32>, memref<4194304xf32>, memref<16777216xf32>, index, index, index) -> ()
    func.call @conv_wgg_output(%ws_conv_wgg_m_0_16777216_s50, %ws_conv_wgg_m_1_16777216_s50, %ws_conv_wgg_m_2_16777216_s50, %ws_conv_wgg_m_3_16777216_s50, %ws_conv_wgg_m_4_16777216_s50, %ws_conv_wgg_m_5_16777216_s50, %ws_conv_wgg_m_6_16777216_s50, %ws_conv_wgg_m_7_16777216_s50, %ws_conv_wgg_m_8_16777216_s50, %ws_conv_wgg_m_9_16777216_s50, %ws_conv_wgg_m_10_16777216_s50, %ws_conv_wgg_m_11_16777216_s50, %ws_conv_wgg_m_12_16777216_s50, %ws_conv_wgg_m_13_16777216_s50, %ws_conv_wgg_m_14_16777216_s50, %ws_conv_wgg_m_15_16777216_s50, %s84, %s43, %c65028096) {kcert.stage = "s50_archived_conv_winograd_gemm_18"} : (memref<16777216xf32>, memref<16777216xf32>, memref<16777216xf32>, memref<16777216xf32>, memref<16777216xf32>, memref<16777216xf32>, memref<16777216xf32>, memref<16777216xf32>, memref<16777216xf32>, memref<16777216xf32>, memref<16777216xf32>, memref<16777216xf32>, memref<16777216xf32>, memref<16777216xf32>, memref<16777216xf32>, memref<16777216xf32>, memref<65028096xf32>, memref<256xf32>, index) -> ()
    func.call @cat_3(%s83, %s84, %s85, %c130056192) {kcert.stage = "s52_archived_cat"} : (memref<65028096xf32>, memref<65028096xf32>, memref<130056192xf32>, index) -> ()
    func.call @pool_1(%s85, %s86, %c32768) {kcert.stage = "s53_archived_pool"} : (memref<130056192xf32>, memref<31490048xf32>, index) -> ()
    func.call @conv_weight_replicate_7(%s44, %ws_conv_wrep_2097152_s54, %c2097152) {kcert.stage = "s54_archived_conv_grouped_gemm_0"} : (memref<32768xf32>, memref<2097152xf32>, index) -> ()
    func.call @conv_grouped_gemm_9(%ws_conv_wrep_2097152_s54, %s86, %s88, %c4096, %c961, %c512) {kcert.stage = "s54_archived_conv_grouped_gemm_1"} : (memref<2097152xf32>, memref<31490048xf32>, memref<3936256xf32>, index, index, index) -> ()
    func.call @conv_epilogue_10(%s88, %s45, %c3936256) {kcert.stage = "s54_archived_conv_grouped_gemm_2"} : (memref<3936256xf32>, memref<64xf32>, index) -> ()
    func.call @conv2d_2(%s88, %s46, %s89, %c16384) {kcert.stage = "s56_archived_conv_direct_0"} : (memref<3936256xf32>, memref<16384xf32>, memref<15745024xf32>, index) -> ()
    func.call @conv_epilogue_11(%s89, %s47, %c15745024) {kcert.stage = "s56_archived_conv_direct_1"} : (memref<15745024xf32>, memref<256xf32>, index) -> ()
    func.call @conv_wgg_weight(%s48, %ws_conv_wgg_u_0_16384_s58, %ws_conv_wgg_u_1_16384_s58, %ws_conv_wgg_u_2_16384_s58, %ws_conv_wgg_u_3_16384_s58, %ws_conv_wgg_u_4_16384_s58, %ws_conv_wgg_u_5_16384_s58, %ws_conv_wgg_u_6_16384_s58, %ws_conv_wgg_u_7_16384_s58, %ws_conv_wgg_u_8_16384_s58, %ws_conv_wgg_u_9_16384_s58, %ws_conv_wgg_u_10_16384_s58, %ws_conv_wgg_u_11_16384_s58, %ws_conv_wgg_u_12_16384_s58, %ws_conv_wgg_u_13_16384_s58, %ws_conv_wgg_u_14_16384_s58, %ws_conv_wgg_u_15_16384_s58, %c16384) {kcert.stage = "s58_archived_conv_winograd_gemm_0"} : (memref<147456xf32>, memref<16384xf32>, memref<16384xf32>, memref<16384xf32>, memref<16384xf32>, memref<16384xf32>, memref<16384xf32>, memref<16384xf32>, memref<16384xf32>, memref<16384xf32>, memref<16384xf32>, memref<16384xf32>, memref<16384xf32>, memref<16384xf32>, memref<16384xf32>, memref<16384xf32>, memref<16384xf32>, index) -> ()
    func.call @conv_wgg_input_0(%s88, %ws_conv_wgg_v_0_1048576_s58, %ws_conv_wgg_v_1_1048576_s58, %ws_conv_wgg_v_2_1048576_s58, %ws_conv_wgg_v_3_1048576_s58, %ws_conv_wgg_v_4_1048576_s58, %ws_conv_wgg_v_5_1048576_s58, %ws_conv_wgg_v_6_1048576_s58, %ws_conv_wgg_v_7_1048576_s58, %ws_conv_wgg_v_8_1048576_s58, %ws_conv_wgg_v_9_1048576_s58, %ws_conv_wgg_v_10_1048576_s58, %ws_conv_wgg_v_11_1048576_s58, %ws_conv_wgg_v_12_1048576_s58, %ws_conv_wgg_v_13_1048576_s58, %ws_conv_wgg_v_14_1048576_s58, %ws_conv_wgg_v_15_1048576_s58, %c1048576) {kcert.stage = "s58_archived_conv_winograd_gemm_1"} : (memref<3936256xf32>, memref<1048576xf32>, memref<1048576xf32>, memref<1048576xf32>, memref<1048576xf32>, memref<1048576xf32>, memref<1048576xf32>, memref<1048576xf32>, memref<1048576xf32>, memref<1048576xf32>, memref<1048576xf32>, memref<1048576xf32>, memref<1048576xf32>, memref<1048576xf32>, memref<1048576xf32>, memref<1048576xf32>, memref<1048576xf32>, index) -> ()
    func.call @conv_wgg_gemm_plane_0(%ws_conv_wgg_u_0_16384_s58, %ws_conv_wgg_v_0_1048576_s58, %ws_conv_wgg_m_0_4194304_s58, %c256, %c16384, %c64) {kcert.stage = "s58_archived_conv_winograd_gemm_2"} : (memref<16384xf32>, memref<1048576xf32>, memref<4194304xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_0(%ws_conv_wgg_u_1_16384_s58, %ws_conv_wgg_v_1_1048576_s58, %ws_conv_wgg_m_1_4194304_s58, %c256, %c16384, %c64) {kcert.stage = "s58_archived_conv_winograd_gemm_3"} : (memref<16384xf32>, memref<1048576xf32>, memref<4194304xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_0(%ws_conv_wgg_u_2_16384_s58, %ws_conv_wgg_v_2_1048576_s58, %ws_conv_wgg_m_2_4194304_s58, %c256, %c16384, %c64) {kcert.stage = "s58_archived_conv_winograd_gemm_4"} : (memref<16384xf32>, memref<1048576xf32>, memref<4194304xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_0(%ws_conv_wgg_u_3_16384_s58, %ws_conv_wgg_v_3_1048576_s58, %ws_conv_wgg_m_3_4194304_s58, %c256, %c16384, %c64) {kcert.stage = "s58_archived_conv_winograd_gemm_5"} : (memref<16384xf32>, memref<1048576xf32>, memref<4194304xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_0(%ws_conv_wgg_u_4_16384_s58, %ws_conv_wgg_v_4_1048576_s58, %ws_conv_wgg_m_4_4194304_s58, %c256, %c16384, %c64) {kcert.stage = "s58_archived_conv_winograd_gemm_6"} : (memref<16384xf32>, memref<1048576xf32>, memref<4194304xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_0(%ws_conv_wgg_u_5_16384_s58, %ws_conv_wgg_v_5_1048576_s58, %ws_conv_wgg_m_5_4194304_s58, %c256, %c16384, %c64) {kcert.stage = "s58_archived_conv_winograd_gemm_7"} : (memref<16384xf32>, memref<1048576xf32>, memref<4194304xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_0(%ws_conv_wgg_u_6_16384_s58, %ws_conv_wgg_v_6_1048576_s58, %ws_conv_wgg_m_6_4194304_s58, %c256, %c16384, %c64) {kcert.stage = "s58_archived_conv_winograd_gemm_8"} : (memref<16384xf32>, memref<1048576xf32>, memref<4194304xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_0(%ws_conv_wgg_u_7_16384_s58, %ws_conv_wgg_v_7_1048576_s58, %ws_conv_wgg_m_7_4194304_s58, %c256, %c16384, %c64) {kcert.stage = "s58_archived_conv_winograd_gemm_9"} : (memref<16384xf32>, memref<1048576xf32>, memref<4194304xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_0(%ws_conv_wgg_u_8_16384_s58, %ws_conv_wgg_v_8_1048576_s58, %ws_conv_wgg_m_8_4194304_s58, %c256, %c16384, %c64) {kcert.stage = "s58_archived_conv_winograd_gemm_10"} : (memref<16384xf32>, memref<1048576xf32>, memref<4194304xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_0(%ws_conv_wgg_u_9_16384_s58, %ws_conv_wgg_v_9_1048576_s58, %ws_conv_wgg_m_9_4194304_s58, %c256, %c16384, %c64) {kcert.stage = "s58_archived_conv_winograd_gemm_11"} : (memref<16384xf32>, memref<1048576xf32>, memref<4194304xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_0(%ws_conv_wgg_u_10_16384_s58, %ws_conv_wgg_v_10_1048576_s58, %ws_conv_wgg_m_10_4194304_s58, %c256, %c16384, %c64) {kcert.stage = "s58_archived_conv_winograd_gemm_12"} : (memref<16384xf32>, memref<1048576xf32>, memref<4194304xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_0(%ws_conv_wgg_u_11_16384_s58, %ws_conv_wgg_v_11_1048576_s58, %ws_conv_wgg_m_11_4194304_s58, %c256, %c16384, %c64) {kcert.stage = "s58_archived_conv_winograd_gemm_13"} : (memref<16384xf32>, memref<1048576xf32>, memref<4194304xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_0(%ws_conv_wgg_u_12_16384_s58, %ws_conv_wgg_v_12_1048576_s58, %ws_conv_wgg_m_12_4194304_s58, %c256, %c16384, %c64) {kcert.stage = "s58_archived_conv_winograd_gemm_14"} : (memref<16384xf32>, memref<1048576xf32>, memref<4194304xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_0(%ws_conv_wgg_u_13_16384_s58, %ws_conv_wgg_v_13_1048576_s58, %ws_conv_wgg_m_13_4194304_s58, %c256, %c16384, %c64) {kcert.stage = "s58_archived_conv_winograd_gemm_15"} : (memref<16384xf32>, memref<1048576xf32>, memref<4194304xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_0(%ws_conv_wgg_u_14_16384_s58, %ws_conv_wgg_v_14_1048576_s58, %ws_conv_wgg_m_14_4194304_s58, %c256, %c16384, %c64) {kcert.stage = "s58_archived_conv_winograd_gemm_16"} : (memref<16384xf32>, memref<1048576xf32>, memref<4194304xf32>, index, index, index) -> ()
    func.call @conv_wgg_gemm_plane_0(%ws_conv_wgg_u_15_16384_s58, %ws_conv_wgg_v_15_1048576_s58, %ws_conv_wgg_m_15_4194304_s58, %c256, %c16384, %c64) {kcert.stage = "s58_archived_conv_winograd_gemm_17"} : (memref<16384xf32>, memref<1048576xf32>, memref<4194304xf32>, index, index, index) -> ()
    func.call @conv_wgg_output_0(%ws_conv_wgg_m_0_4194304_s58, %ws_conv_wgg_m_1_4194304_s58, %ws_conv_wgg_m_2_4194304_s58, %ws_conv_wgg_m_3_4194304_s58, %ws_conv_wgg_m_4_4194304_s58, %ws_conv_wgg_m_5_4194304_s58, %ws_conv_wgg_m_6_4194304_s58, %ws_conv_wgg_m_7_4194304_s58, %ws_conv_wgg_m_8_4194304_s58, %ws_conv_wgg_m_9_4194304_s58, %ws_conv_wgg_m_10_4194304_s58, %ws_conv_wgg_m_11_4194304_s58, %ws_conv_wgg_m_12_4194304_s58, %ws_conv_wgg_m_13_4194304_s58, %ws_conv_wgg_m_14_4194304_s58, %ws_conv_wgg_m_15_4194304_s58, %s90, %s49, %c15745024) {kcert.stage = "s58_archived_conv_winograd_gemm_18"} : (memref<4194304xf32>, memref<4194304xf32>, memref<4194304xf32>, memref<4194304xf32>, memref<4194304xf32>, memref<4194304xf32>, memref<4194304xf32>, memref<4194304xf32>, memref<4194304xf32>, memref<4194304xf32>, memref<4194304xf32>, memref<4194304xf32>, memref<4194304xf32>, memref<4194304xf32>, memref<4194304xf32>, memref<4194304xf32>, memref<15745024xf32>, memref<256xf32>, index) -> ()
    func.call @cat_4(%s89, %s90, %s91, %c31490048) {kcert.stage = "s60_archived_cat"} : (memref<15745024xf32>, memref<15745024xf32>, memref<31490048xf32>, index) -> ()
    func.call @conv_im2col(%s91, %ws_conv_col_31522816_s61, %c31522816) {kcert.stage = "s61_archived_conv_gemm_0"} : (memref<31490048xf32>, memref<31522816xf32>, index) -> ()
    func.call @split_partials(%ws_conv_col_31522816_s61, %s50, %ws_conv_part_61568000_s61, %c61568, %c1000, %c512) {kcert.stage = "s61_archived_conv_gemm_1"} : (memref<31522816xf32>, memref<512000xf32>, memref<61568000xf32>, index, index, index) -> ()
    func.call @conv_reduce(%ws_conv_part_61568000_s61, %s92, %s51, %c61504000) {kcert.stage = "s61_archived_conv_gemm_2"} : (memref<61568000xf32>, memref<61504000xf32>, memref<1000xf32>, index) -> ()
    func.call @pool_2(%s92, %s93, %c64) {kcert.stage = "s63_archived_pool"} : (memref<61504000xf32>, memref<64000xf32>, index) -> ()
    return
  }

  func.func @conv_s2d_input(%x: memref<50331648xf32>, %y: memref<50331648xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c256 = arith.constant 256 : index
    %c2 = arith.constant 2 : index
    %c0 = arith.constant 0 : index
    %c512 = arith.constant 512 : index
    %c262144 = arith.constant 262144 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %j = arith.remui %i, %c256 : index
      %r1 = arith.divui %i, %c256 : index
      %ii = arith.remui %r1, %c256 : index
      %r2 = arith.divui %r1, %c256 : index
      %pw = arith.remui %r2, %c2 : index
      %r3 = arith.divui %r2, %c2 : index
      %ph = arith.remui %r3, %c2 : index
      %bc = arith.divui %r3, %c2 : index
      %hs = arith.muli %ii, %c2 : index
      %hh = arith.addi %hs, %ph : index
      %ws = arith.muli %j, %c2 : index
      %ww = arith.addi %ws, %pw : index
      %loh = arith.cmpi uge, %hh, %c0 : index
      %hih = arith.cmpi ult, %hh, %c512 : index
      %inh = arith.andi %loh, %hih : i1
      %sh = arith.addi %hh, %c512 : index
      %ch = arith.remui %sh, %c512 : index
      %low = arith.cmpi uge, %ww, %c0 : index
      %hiw = arith.cmpi ult, %ww, %c512 : index
      %inw = arith.andi %low, %hiw : i1
      %sw = arith.addi %ww, %c512 : index
      %cw = arith.remui %sw, %c512 : index
      %inside = arith.andi %inh, %inw : i1
      %chan = arith.muli %bc, %c262144 : index
      %rowo = arith.muli %ch, %c512 : index
      %a1 = arith.addi %chan, %rowo : index
      %address = arith.addi %a1, %cw : index
      %xl = memref.load %x[%address] : memref<50331648xf32>
      %xv = arith.select %inside, %xl, %f00000000 : f32
      memref.store %xv, %y[%i] : memref<50331648xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_s2d_weight(%w: memref<14112xf32>, %out: memref<18432xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c2 = arith.constant 2 : index
    %c7 = arith.constant 7 : index
    %c49 = arith.constant 49 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %kj = arith.remui %i, %c4 : index
      %r1 = arith.divui %i, %c4 : index
      %ki = arith.remui %r1, %c4 : index
      %r2 = arith.divui %r1, %c4 : index
      %pw = arith.remui %r2, %c2 : index
      %r3 = arith.divui %r2, %c2 : index
      %ph = arith.remui %r3, %c2 : index
      %occ = arith.divui %r3, %c2 : index
      %ks = arith.muli %ki, %c2 : index
      %kh = arith.addi %ks, %ph : index
      %ls = arith.muli %kj, %c2 : index
      %kw = arith.addi %ls, %pw : index
      %inh = arith.cmpi ult, %kh, %c7 : index
      %inw = arith.cmpi ult, %kw, %c7 : index
      %inside = arith.andi %inh, %inw : i1
      %ch = arith.remui %kh, %c7 : index
      %cw = arith.remui %kw, %c7 : index
      %a0 = arith.muli %occ, %c49 : index
      %a1 = arith.muli %ch, %c7 : index
      %a2 = arith.addi %a0, %a1 : index
      %address = arith.addi %a2, %cw : index
      %wl = memref.load %w[%address] : memref<14112xf32>
      %wv = arith.select %inside, %wl, %f00000000 : f32
      memref.store %wv, %out[%i] : memref<18432xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d(%input: memref<50331648xf32>, %weight: memref<18432xf32>, %output: memref<393271296xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 96 : index
    %plane = arith.constant 65536 : index
    %batch_stride = arith.constant 786432 : index
    %out_length = arith.constant 64009 : index
    %terms = arith.constant 192 : index
    %taps = arith.constant 16 : index
    %kernel_w = arith.constant 4 : index
    %out_w = arith.constant 253 : index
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
          %x = memref.load %input[%address] : memref<50331648xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<18432xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<393271296xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue(%output: memref<393271296xf32>, %bias: memref<96xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c64009 = arith.constant 64009 : index
    %c96 = arith.constant 96 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<393271296xf32>
      %plane = arith.divui %i, %c64009 : index
      %channel = arith.remui %plane, %c96 : index
      %bv = memref.load %bias[%channel] : memref<96xf32>
      %biased = arith.addf %v, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %output[%i] : memref<393271296xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @pool(%input: memref<393271296xf32>, %output: memref<97542144xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %height = arith.constant 253 : index
    %width = arith.constant 253 : index
    %plane = arith.constant 64009 : index
    %outputs = arith.constant 15876 : index
    %inner = arith.constant 15876 : index
    %outer_pitch = arith.constant 64009 : index
    %output_width = arith.constant 126 : index
    %window_width = arith.constant 3 : index
    %window_count = arith.constant 9 : index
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
          %loaded = memref.load %input[%address] : memref<393271296xf32>
          %acc_ordered = arith.cmpf ole, %acc, %acc : f32
          %keep_acc = arith.cmpf ole, %loaded, %acc : f32
          %picked = arith.select %keep_acc, %acc, %loaded : f32
          %retain_nan = arith.select %acc_ordered, %picked, %acc : f32
          %v_ordered = arith.cmpf ole, %loaded, %loaded : f32
          %next = arith.select %v_ordered, %retain_nan, %loaded : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %result, %output[%out_index] : memref<97542144xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_weight_replicate(%input: memref<1536xf32>, %output: memref<98304xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1536 = arith.constant 1536 : index
    scf.for %i = %zero to %count step %one {
      %src = arith.remui %i, %c1536 : index
      %v = memref.load %input[%src] : memref<1536xf32>
      memref.store %v, %output[%i] : memref<98304xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_grouped_gemm(%a: memref<98304xf32>, %b: memref<97542144xf32>, %c: memref<16257024xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 96 : index
    %n = arith.constant 15876 : index
    %rb = arith.constant 16 : index
    %sb = arith.constant 1524096 : index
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
          %av = memref.load %a[%a_index] : memref<98304xf32>
          %bv = memref.load %b[%b_index] : memref<97542144xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<16257024xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue_0(%output: memref<16257024xf32>, %bias: memref<16xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c15876 = arith.constant 15876 : index
    %c16 = arith.constant 16 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<16257024xf32>
      %plane = arith.divui %i, %c15876 : index
      %channel = arith.remui %plane, %c16 : index
      %bv = memref.load %bias[%channel] : memref<16xf32>
      %biased = arith.addf %v, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %output[%i] : memref<16257024xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_0(%input: memref<16257024xf32>, %weight: memref<1024xf32>, %output: memref<65028096xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 15876 : index
    %batch_stride = arith.constant 254016 : index
    %out_length = arith.constant 15876 : index
    %terms = arith.constant 16 : index
    %taps = arith.constant 1 : index
    %kernel_w = arith.constant 1 : index
    %out_w = arith.constant 126 : index
    %stride_h = arith.constant 126 : index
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
          %x = memref.load %input[%address] : memref<16257024xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<1024xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<65028096xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue_1(%output: memref<65028096xf32>, %bias: memref<64xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c15876 = arith.constant 15876 : index
    %c64 = arith.constant 64 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<65028096xf32>
      %plane = arith.divui %i, %c15876 : index
      %channel = arith.remui %plane, %c64 : index
      %bv = memref.load %bias[%channel] : memref<64xf32>
      %biased = arith.addf %v, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %output[%i] : memref<65028096xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_winograd_weight(%input: memref<9216xf32>, %output: memref<9216xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c32 = arith.constant 32 : index
    %c9 = arith.constant 9 : index
    %c16 = arith.constant 16 : index
    %c8 = arith.constant 8 : index
    scf.for %i = %zero to %count step %one {
      %t = arith.remui %i, %c9 : index
      %r1 = arith.divui %i, %c9 : index
      %o = arith.remui %r1, %c32 : index
      %r2 = arith.divui %r1, %c32 : index
      %icl = arith.remui %r2, %c16 : index
      %s = arith.divui %r2, %c16 : index
      %oc0 = arith.muli %s, %c32 : index
      %oc = arith.addi %oc0, %o : index
      %a0 = arith.muli %oc, %c16 : index
      %a1 = arith.addi %a0, %icl : index
      %a2 = arith.muli %a1, %c9 : index
      %t1 = arith.addi %t, %one : index
      %t8 = arith.muli %t1, %c8 : index
      %ft = arith.remui %t8, %c9 : index
      %src = arith.addi %a2, %ft : index
      %v = memref.load %input[%src] : memref<9216xf32>
      memref.store %v, %output[%i] : memref<9216xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_winograd_pad(%input: memref<16257024xf32>, %output: memref<16515072xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c128 = arith.constant 128 : index
    %c126 = arith.constant 126 : index
    %c15876 = arith.constant 15876 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %w = arith.remui %i, %c128 : index
      %r = arith.divui %i, %c128 : index
      %h = arith.remui %r, %c126 : index
      %bc = arith.divui %r, %c126 : index
      %in_w = arith.cmpi ult, %w, %c126 : index
      %c_w = arith.remui %w, %c126 : index
      %chan = arith.muli %bc, %c15876 : index
      %rowo = arith.muli %h, %c126 : index
      %a1 = arith.addi %chan, %rowo : index
      %address = arith.addi %a1, %c_w : index
      %xl = memref.load %input[%address] : memref<16257024xf32>
      %x = arith.select %in_w, %xl, %f00000000 : f32
      memref.store %x, %output[%i] : memref<16515072xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_transpose2d_winograd(%input: memref<16515072xf32>, %weight: memref<4608xf32, strided<[1], offset: ?>>, %output: memref<33030144xf32, strided<[1], offset: ?>>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %two = arith.constant 2 : index
    %three = arith.constant 3 : index
    %out_channels = arith.constant 32 : index
    %in_channels = arith.constant 16 : index
    %plane = arith.constant 16128 : index
    %width = arith.constant 128 : index
    %batch_stride = arith.constant 258048 : index
    %out_length = arith.constant 16128 : index
    %out_w = arith.constant 128 : index
    %taps = arith.constant 9 : index
    %weight_stride = arith.constant 288 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 126 : index
    %extent_h = arith.constant 126 : index
    %shift_h = arith.constant 125 : index
    %pad_w = arith.constant 1 : index
    %limit_w = arith.constant 128 : index
    %extent_w = arith.constant 128 : index
    %shift_w = arith.constant 127 : index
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
          %l00 = memref.load %input[%a00] : memref<16515072xf32>
          %d00 = arith.select %in00, %l00, %zero_float : f32
          %a01 = arith.addi %xb, %off01 : index
          %l01 = memref.load %input[%a01] : memref<16515072xf32>
          %d01 = arith.select %in01, %l01, %zero_float : f32
          %a02 = arith.addi %xb, %off02 : index
          %l02 = memref.load %input[%a02] : memref<16515072xf32>
          %d02 = arith.select %in02, %l02, %zero_float : f32
          %a03 = arith.addi %xb, %off03 : index
          %l03 = memref.load %input[%a03] : memref<16515072xf32>
          %d03 = arith.select %in03, %l03, %zero_float : f32
          %a10 = arith.addi %xb, %off10 : index
          %l10 = memref.load %input[%a10] : memref<16515072xf32>
          %d10 = arith.select %in10, %l10, %zero_float : f32
          %a11 = arith.addi %xb, %off11 : index
          %l11 = memref.load %input[%a11] : memref<16515072xf32>
          %d11 = arith.select %in11, %l11, %zero_float : f32
          %a12 = arith.addi %xb, %off12 : index
          %l12 = memref.load %input[%a12] : memref<16515072xf32>
          %d12 = arith.select %in12, %l12, %zero_float : f32
          %a13 = arith.addi %xb, %off13 : index
          %l13 = memref.load %input[%a13] : memref<16515072xf32>
          %d13 = arith.select %in13, %l13, %zero_float : f32
          %a20 = arith.addi %xb, %off20 : index
          %l20 = memref.load %input[%a20] : memref<16515072xf32>
          %d20 = arith.select %in20, %l20, %zero_float : f32
          %a21 = arith.addi %xb, %off21 : index
          %l21 = memref.load %input[%a21] : memref<16515072xf32>
          %d21 = arith.select %in21, %l21, %zero_float : f32
          %a22 = arith.addi %xb, %off22 : index
          %l22 = memref.load %input[%a22] : memref<16515072xf32>
          %d22 = arith.select %in22, %l22, %zero_float : f32
          %a23 = arith.addi %xb, %off23 : index
          %l23 = memref.load %input[%a23] : memref<16515072xf32>
          %d23 = arith.select %in23, %l23, %zero_float : f32
          %a30 = arith.addi %xb, %off30 : index
          %l30 = memref.load %input[%a30] : memref<16515072xf32>
          %d30 = arith.select %in30, %l30, %zero_float : f32
          %a31 = arith.addi %xb, %off31 : index
          %l31 = memref.load %input[%a31] : memref<16515072xf32>
          %d31 = arith.select %in31, %l31, %zero_float : f32
          %a32 = arith.addi %xb, %off32 : index
          %l32 = memref.load %input[%a32] : memref<16515072xf32>
          %d32 = arith.select %in32, %l32, %zero_float : f32
          %a33 = arith.addi %xb, %off33 : index
          %l33 = memref.load %input[%a33] : memref<16515072xf32>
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
          %g00 = memref.load %weight[%ga00] : memref<4608xf32, strided<[1], offset: ?>>
          %ga01 = arith.addi %wb, %tap7 : index
          %g01 = memref.load %weight[%ga01] : memref<4608xf32, strided<[1], offset: ?>>
          %ga02 = arith.addi %wb, %tap6 : index
          %g02 = memref.load %weight[%ga02] : memref<4608xf32, strided<[1], offset: ?>>
          %ga10 = arith.addi %wb, %tap5 : index
          %g10 = memref.load %weight[%ga10] : memref<4608xf32, strided<[1], offset: ?>>
          %ga11 = arith.addi %wb, %tap4 : index
          %g11 = memref.load %weight[%ga11] : memref<4608xf32, strided<[1], offset: ?>>
          %ga12 = arith.addi %wb, %three : index
          %g12 = memref.load %weight[%ga12] : memref<4608xf32, strided<[1], offset: ?>>
          %ga20 = arith.addi %wb, %two : index
          %g20 = memref.load %weight[%ga20] : memref<4608xf32, strided<[1], offset: ?>>
          %ga21 = arith.addi %wb, %one : index
          %g21 = memref.load %weight[%ga21] : memref<4608xf32, strided<[1], offset: ?>>
          %ga22 = arith.addi %wb, %zero : index
          %g22 = memref.load %weight[%ga22] : memref<4608xf32, strided<[1], offset: ?>>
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
        memref.store %y, %output[%out_index] : memref<33030144xf32, strided<[1], offset: ?>>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_winograd_gather(%y: memref<66060288xf32>, %out: memref<65028096xf32>, %bias: memref<64xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c126 = arith.constant 126 : index
    %c64 = arith.constant 64 : index
    %c32 = arith.constant 32 : index
    %c2048 = arith.constant 2048 : index
    %c16128 = arith.constant 16128 : index
    %c128 = arith.constant 128 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %ow = arith.remui %i, %c126 : index
      %r1 = arith.divui %i, %c126 : index
      %oh = arith.remui %r1, %c126 : index
      %r2 = arith.divui %r1, %c126 : index
      %channel = arith.remui %r2, %c64 : index
      %b = arith.divui %r2, %c64 : index
      %s = arith.divui %channel, %c32 : index
      %o = arith.remui %channel, %c32 : index
      %q0 = arith.muli %s, %c2048 : index
      %q1 = arith.muli %b, %c32 : index
      %q2 = arith.addi %q0, %q1 : index
      %row = arith.addi %q2, %o : index
      %p0 = arith.muli %row, %c16128 : index
      %p1 = arith.muli %oh, %c128 : index
      %p2 = arith.addi %p0, %p1 : index
      %src = arith.addi %p2, %ow : index
      %v = memref.load %y[%src] : memref<66060288xf32>
      %bv = memref.load %bias[%channel] : memref<64xf32>
      %biased = arith.addf %v, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %out[%i] : memref<65028096xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @cat(%in_0: memref<65028096xf32>, %in_1: memref<65028096xf32>, %output: memref<130056192xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c2032128 = arith.constant 2032128 : index
    %c15876 = arith.constant 15876 : index
    %c128 = arith.constant 128 : index
    %c64 = arith.constant 64 : index
    %c1016064 = arith.constant 1016064 : index
    scf.for %i = %zero to %count step %one {
      %q = arith.divui %i, %c2032128 : index
      %cr = arith.divui %i, %c15876 : index
      %c = arith.remui %cr, %c128 : index
      %r = arith.remui %i, %c15876 : index
      %sh0 = arith.addi %c, %zero : index
      %lc0 = arith.remui %sh0, %c64 : index
      %cb0 = arith.muli %lc0, %c15876 : index
      %qb0 = arith.muli %q, %c1016064 : index
      %ab0 = arith.addi %qb0, %cb0 : index
      %ad0 = arith.addi %ab0, %r : index
      %x0 = memref.load %in_0[%ad0] : memref<65028096xf32>
      %sh1 = arith.addi %c, %zero : index
      %lc1 = arith.remui %sh1, %c64 : index
      %cb1 = arith.muli %lc1, %c15876 : index
      %qb1 = arith.muli %q, %c1016064 : index
      %ab1 = arith.addi %qb1, %cb1 : index
      %ad1 = arith.addi %ab1, %r : index
      %x1 = memref.load %in_1[%ad1] : memref<65028096xf32>
      %lt0 = arith.cmpi ult, %c, %c64 : index
      %v0 = arith.select %lt0, %x0, %x1 : f32
      memref.store %v0, %output[%i] : memref<130056192xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_weight_replicate_0(%input: memref<2048xf32>, %output: memref<131072xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c2048 = arith.constant 2048 : index
    scf.for %i = %zero to %count step %one {
      %src = arith.remui %i, %c2048 : index
      %v = memref.load %input[%src] : memref<2048xf32>
      memref.store %v, %output[%i] : memref<131072xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_grouped_gemm_0(%a: memref<131072xf32>, %b: memref<130056192xf32>, %c: memref<16257024xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 128 : index
    %n = arith.constant 15876 : index
    %rb = arith.constant 16 : index
    %sb = arith.constant 2032128 : index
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
          %av = memref.load %a[%a_index] : memref<131072xf32>
          %bv = memref.load %b[%b_index] : memref<130056192xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<16257024xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_weight_replicate_1(%input: memref<4096xf32>, %output: memref<262144xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4096 = arith.constant 4096 : index
    scf.for %i = %zero to %count step %one {
      %src = arith.remui %i, %c4096 : index
      %v = memref.load %input[%src] : memref<4096xf32>
      memref.store %v, %output[%i] : memref<262144xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_grouped_gemm_1(%a: memref<262144xf32>, %b: memref<130056192xf32>, %c: memref<32514048xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 128 : index
    %n = arith.constant 15876 : index
    %rb = arith.constant 32 : index
    %sb = arith.constant 2032128 : index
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
          %av = memref.load %a[%a_index] : memref<262144xf32>
          %bv = memref.load %b[%b_index] : memref<130056192xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<32514048xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue_2(%output: memref<32514048xf32>, %bias: memref<32xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c15876 = arith.constant 15876 : index
    %c32 = arith.constant 32 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<32514048xf32>
      %plane = arith.divui %i, %c15876 : index
      %channel = arith.remui %plane, %c32 : index
      %bv = memref.load %bias[%channel] : memref<32xf32>
      %biased = arith.addf %v, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %output[%i] : memref<32514048xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_grouped_gemm_2(%a: memref<262144xf32>, %b: memref<32514048xf32>, %c: memref<130056192xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 32 : index
    %n = arith.constant 15876 : index
    %rb = arith.constant 128 : index
    %sb = arith.constant 508032 : index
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
          %av = memref.load %a[%a_index] : memref<262144xf32>
          %bv = memref.load %b[%b_index] : memref<32514048xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<130056192xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue_3(%output: memref<130056192xf32>, %bias: memref<128xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c15876 = arith.constant 15876 : index
    %c128 = arith.constant 128 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<130056192xf32>
      %plane = arith.divui %i, %c15876 : index
      %channel = arith.remui %plane, %c128 : index
      %bv = memref.load %bias[%channel] : memref<128xf32>
      %biased = arith.addf %v, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %output[%i] : memref<130056192xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_winograd_weight_0(%input: memref<36864xf32>, %output: memref<36864xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c32 = arith.constant 32 : index
    %c9 = arith.constant 9 : index
    %c8 = arith.constant 8 : index
    scf.for %i = %zero to %count step %one {
      %t = arith.remui %i, %c9 : index
      %r1 = arith.divui %i, %c9 : index
      %o = arith.remui %r1, %c32 : index
      %r2 = arith.divui %r1, %c32 : index
      %icl = arith.remui %r2, %c32 : index
      %s = arith.divui %r2, %c32 : index
      %oc0 = arith.muli %s, %c32 : index
      %oc = arith.addi %oc0, %o : index
      %a0 = arith.muli %oc, %c32 : index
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

  func.func @conv_winograd_pad_0(%input: memref<32514048xf32>, %output: memref<33030144xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c128 = arith.constant 128 : index
    %c126 = arith.constant 126 : index
    %c15876 = arith.constant 15876 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %w = arith.remui %i, %c128 : index
      %r = arith.divui %i, %c128 : index
      %h = arith.remui %r, %c126 : index
      %bc = arith.divui %r, %c126 : index
      %in_w = arith.cmpi ult, %w, %c126 : index
      %c_w = arith.remui %w, %c126 : index
      %chan = arith.muli %bc, %c15876 : index
      %rowo = arith.muli %h, %c126 : index
      %a1 = arith.addi %chan, %rowo : index
      %address = arith.addi %a1, %c_w : index
      %xl = memref.load %input[%address] : memref<32514048xf32>
      %x = arith.select %in_w, %xl, %f00000000 : f32
      memref.store %x, %output[%i] : memref<33030144xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_transpose2d_winograd_0(%input: memref<33030144xf32>, %weight: memref<9216xf32, strided<[1], offset: ?>>, %output: memref<33030144xf32, strided<[1], offset: ?>>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %two = arith.constant 2 : index
    %three = arith.constant 3 : index
    %out_channels = arith.constant 32 : index
    %in_channels = arith.constant 32 : index
    %plane = arith.constant 16128 : index
    %width = arith.constant 128 : index
    %batch_stride = arith.constant 516096 : index
    %out_length = arith.constant 16128 : index
    %out_w = arith.constant 128 : index
    %taps = arith.constant 9 : index
    %weight_stride = arith.constant 288 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 126 : index
    %extent_h = arith.constant 126 : index
    %shift_h = arith.constant 125 : index
    %pad_w = arith.constant 1 : index
    %limit_w = arith.constant 128 : index
    %extent_w = arith.constant 128 : index
    %shift_w = arith.constant 127 : index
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
          %l00 = memref.load %input[%a00] : memref<33030144xf32>
          %d00 = arith.select %in00, %l00, %zero_float : f32
          %a01 = arith.addi %xb, %off01 : index
          %l01 = memref.load %input[%a01] : memref<33030144xf32>
          %d01 = arith.select %in01, %l01, %zero_float : f32
          %a02 = arith.addi %xb, %off02 : index
          %l02 = memref.load %input[%a02] : memref<33030144xf32>
          %d02 = arith.select %in02, %l02, %zero_float : f32
          %a03 = arith.addi %xb, %off03 : index
          %l03 = memref.load %input[%a03] : memref<33030144xf32>
          %d03 = arith.select %in03, %l03, %zero_float : f32
          %a10 = arith.addi %xb, %off10 : index
          %l10 = memref.load %input[%a10] : memref<33030144xf32>
          %d10 = arith.select %in10, %l10, %zero_float : f32
          %a11 = arith.addi %xb, %off11 : index
          %l11 = memref.load %input[%a11] : memref<33030144xf32>
          %d11 = arith.select %in11, %l11, %zero_float : f32
          %a12 = arith.addi %xb, %off12 : index
          %l12 = memref.load %input[%a12] : memref<33030144xf32>
          %d12 = arith.select %in12, %l12, %zero_float : f32
          %a13 = arith.addi %xb, %off13 : index
          %l13 = memref.load %input[%a13] : memref<33030144xf32>
          %d13 = arith.select %in13, %l13, %zero_float : f32
          %a20 = arith.addi %xb, %off20 : index
          %l20 = memref.load %input[%a20] : memref<33030144xf32>
          %d20 = arith.select %in20, %l20, %zero_float : f32
          %a21 = arith.addi %xb, %off21 : index
          %l21 = memref.load %input[%a21] : memref<33030144xf32>
          %d21 = arith.select %in21, %l21, %zero_float : f32
          %a22 = arith.addi %xb, %off22 : index
          %l22 = memref.load %input[%a22] : memref<33030144xf32>
          %d22 = arith.select %in22, %l22, %zero_float : f32
          %a23 = arith.addi %xb, %off23 : index
          %l23 = memref.load %input[%a23] : memref<33030144xf32>
          %d23 = arith.select %in23, %l23, %zero_float : f32
          %a30 = arith.addi %xb, %off30 : index
          %l30 = memref.load %input[%a30] : memref<33030144xf32>
          %d30 = arith.select %in30, %l30, %zero_float : f32
          %a31 = arith.addi %xb, %off31 : index
          %l31 = memref.load %input[%a31] : memref<33030144xf32>
          %d31 = arith.select %in31, %l31, %zero_float : f32
          %a32 = arith.addi %xb, %off32 : index
          %l32 = memref.load %input[%a32] : memref<33030144xf32>
          %d32 = arith.select %in32, %l32, %zero_float : f32
          %a33 = arith.addi %xb, %off33 : index
          %l33 = memref.load %input[%a33] : memref<33030144xf32>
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
          %g00 = memref.load %weight[%ga00] : memref<9216xf32, strided<[1], offset: ?>>
          %ga01 = arith.addi %wb, %tap7 : index
          %g01 = memref.load %weight[%ga01] : memref<9216xf32, strided<[1], offset: ?>>
          %ga02 = arith.addi %wb, %tap6 : index
          %g02 = memref.load %weight[%ga02] : memref<9216xf32, strided<[1], offset: ?>>
          %ga10 = arith.addi %wb, %tap5 : index
          %g10 = memref.load %weight[%ga10] : memref<9216xf32, strided<[1], offset: ?>>
          %ga11 = arith.addi %wb, %tap4 : index
          %g11 = memref.load %weight[%ga11] : memref<9216xf32, strided<[1], offset: ?>>
          %ga12 = arith.addi %wb, %three : index
          %g12 = memref.load %weight[%ga12] : memref<9216xf32, strided<[1], offset: ?>>
          %ga20 = arith.addi %wb, %two : index
          %g20 = memref.load %weight[%ga20] : memref<9216xf32, strided<[1], offset: ?>>
          %ga21 = arith.addi %wb, %one : index
          %g21 = memref.load %weight[%ga21] : memref<9216xf32, strided<[1], offset: ?>>
          %ga22 = arith.addi %wb, %zero : index
          %g22 = memref.load %weight[%ga22] : memref<9216xf32, strided<[1], offset: ?>>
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
        memref.store %y, %output[%out_index] : memref<33030144xf32, strided<[1], offset: ?>>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_winograd_gather_0(%y: memref<132120576xf32>, %out: memref<130056192xf32>, %bias: memref<128xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c126 = arith.constant 126 : index
    %c128 = arith.constant 128 : index
    %c32 = arith.constant 32 : index
    %c2048 = arith.constant 2048 : index
    %c16128 = arith.constant 16128 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %ow = arith.remui %i, %c126 : index
      %r1 = arith.divui %i, %c126 : index
      %oh = arith.remui %r1, %c126 : index
      %r2 = arith.divui %r1, %c126 : index
      %channel = arith.remui %r2, %c128 : index
      %b = arith.divui %r2, %c128 : index
      %s = arith.divui %channel, %c32 : index
      %o = arith.remui %channel, %c32 : index
      %q0 = arith.muli %s, %c2048 : index
      %q1 = arith.muli %b, %c32 : index
      %q2 = arith.addi %q0, %q1 : index
      %row = arith.addi %q2, %o : index
      %p0 = arith.muli %row, %c16128 : index
      %p1 = arith.muli %oh, %c128 : index
      %p2 = arith.addi %p0, %p1 : index
      %src = arith.addi %p2, %ow : index
      %v = memref.load %y[%src] : memref<132120576xf32>
      %bv = memref.load %bias[%channel] : memref<128xf32>
      %biased = arith.addf %v, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %out[%i] : memref<130056192xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @cat_0(%in_0: memref<130056192xf32>, %in_1: memref<130056192xf32>, %output: memref<260112384xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c4064256 = arith.constant 4064256 : index
    %c15876 = arith.constant 15876 : index
    %c256 = arith.constant 256 : index
    %c128 = arith.constant 128 : index
    %c2032128 = arith.constant 2032128 : index
    scf.for %i = %zero to %count step %one {
      %q = arith.divui %i, %c4064256 : index
      %cr = arith.divui %i, %c15876 : index
      %c = arith.remui %cr, %c256 : index
      %r = arith.remui %i, %c15876 : index
      %sh0 = arith.addi %c, %zero : index
      %lc0 = arith.remui %sh0, %c128 : index
      %cb0 = arith.muli %lc0, %c15876 : index
      %qb0 = arith.muli %q, %c2032128 : index
      %ab0 = arith.addi %qb0, %cb0 : index
      %ad0 = arith.addi %ab0, %r : index
      %x0 = memref.load %in_0[%ad0] : memref<130056192xf32>
      %sh1 = arith.addi %c, %zero : index
      %lc1 = arith.remui %sh1, %c128 : index
      %cb1 = arith.muli %lc1, %c15876 : index
      %qb1 = arith.muli %q, %c2032128 : index
      %ab1 = arith.addi %qb1, %cb1 : index
      %ad1 = arith.addi %ab1, %r : index
      %x1 = memref.load %in_1[%ad1] : memref<130056192xf32>
      %lt0 = arith.cmpi ult, %c, %c128 : index
      %v0 = arith.select %lt0, %x0, %x1 : f32
      memref.store %v0, %output[%i] : memref<260112384xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @pool_0(%input: memref<260112384xf32>, %output: memref<65028096xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %height = arith.constant 126 : index
    %width = arith.constant 126 : index
    %plane = arith.constant 15876 : index
    %outputs = arith.constant 3969 : index
    %inner = arith.constant 3969 : index
    %outer_pitch = arith.constant 15876 : index
    %output_width = arith.constant 63 : index
    %window_width = arith.constant 3 : index
    %window_count = arith.constant 9 : index
    %stride_h = arith.constant 2 : index
    %stride_w = arith.constant 2 : index
    %dilation_h = arith.constant 1 : index
    %dilation_w = arith.constant 1 : index
    %bias_h = arith.constant 126 : index
    %bias_w = arith.constant 126 : index
    %twice_height = arith.constant 252 : index
    %twice_width = arith.constant 252 : index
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
          %biased_h = arith.addi %y, %bias_h : index
          %biased_w = arith.addi %x, %bias_w : index
          %safe_h = arith.remui %biased_h, %height : index
          %safe_w = arith.remui %biased_w, %width : index
          %safe_row = arith.muli %safe_h, %width : index
          %local = arith.addi %safe_row, %safe_w : index
          %address = arith.addi %base, %local : index
          %top_pad = arith.cmpi ult, %biased_h, %height : index
          %bottom_pad = arith.cmpi uge, %biased_h, %twice_height : index
          %left_pad = arith.cmpi ult, %biased_w, %width : index
          %right_pad = arith.cmpi uge, %biased_w, %twice_width : index
          %invalid_h = arith.ori %top_pad, %bottom_pad : i1
          %invalid_w = arith.ori %left_pad, %right_pad : i1
          %invalid = arith.ori %invalid_h, %invalid_w : i1
          %loaded = memref.load %input[%address] : memref<260112384xf32>
          %v = arith.select %invalid, %neg_inf, %loaded : f32
          %acc_ordered = arith.cmpf ole, %acc, %acc : f32
          %keep_acc = arith.cmpf ole, %v, %acc : f32
          %picked = arith.select %keep_acc, %acc, %v : f32
          %retain_nan = arith.select %acc_ordered, %picked, %acc : f32
          %v_ordered = arith.cmpf ole, %v, %v : f32
          %next = arith.select %v_ordered, %retain_nan, %v : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %result, %output[%out_index] : memref<65028096xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_weight_replicate_2(%input: memref<8192xf32>, %output: memref<524288xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c8192 = arith.constant 8192 : index
    scf.for %i = %zero to %count step %one {
      %src = arith.remui %i, %c8192 : index
      %v = memref.load %input[%src] : memref<8192xf32>
      memref.store %v, %output[%i] : memref<524288xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_grouped_gemm_3(%a: memref<524288xf32>, %b: memref<65028096xf32>, %c: memref<8128512xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 256 : index
    %n = arith.constant 3969 : index
    %rb = arith.constant 32 : index
    %sb = arith.constant 1016064 : index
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
          %bv = memref.load %b[%b_index] : memref<65028096xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<8128512xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue_4(%output: memref<8128512xf32>, %bias: memref<32xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c3969 = arith.constant 3969 : index
    %c32 = arith.constant 32 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<8128512xf32>
      %plane = arith.divui %i, %c3969 : index
      %channel = arith.remui %plane, %c32 : index
      %bv = memref.load %bias[%channel] : memref<32xf32>
      %biased = arith.addf %v, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %output[%i] : memref<8128512xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_grouped_gemm_4(%a: memref<262144xf32>, %b: memref<8128512xf32>, %c: memref<32514048xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 32 : index
    %n = arith.constant 3969 : index
    %rb = arith.constant 128 : index
    %sb = arith.constant 127008 : index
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
          %av = memref.load %a[%a_index] : memref<262144xf32>
          %bv = memref.load %b[%b_index] : memref<8128512xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<32514048xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue_5(%output: memref<32514048xf32>, %bias: memref<128xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c3969 = arith.constant 3969 : index
    %c128 = arith.constant 128 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<32514048xf32>
      %plane = arith.divui %i, %c3969 : index
      %channel = arith.remui %plane, %c128 : index
      %bv = memref.load %bias[%channel] : memref<128xf32>
      %biased = arith.addf %v, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %output[%i] : memref<32514048xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_winograd_pad_1(%input: memref<8128512xf32>, %output: memref<8388608xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c63 = arith.constant 63 : index
    %c3969 = arith.constant 3969 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %w = arith.remui %i, %c64 : index
      %r = arith.divui %i, %c64 : index
      %h = arith.remui %r, %c64 : index
      %bc = arith.divui %r, %c64 : index
      %in_h = arith.cmpi ult, %h, %c63 : index
      %c_h = arith.remui %h, %c63 : index
      %in_w = arith.cmpi ult, %w, %c63 : index
      %c_w = arith.remui %w, %c63 : index
      %inside = arith.andi %in_h, %in_w : i1
      %chan = arith.muli %bc, %c3969 : index
      %rowo = arith.muli %c_h, %c63 : index
      %a1 = arith.addi %chan, %rowo : index
      %address = arith.addi %a1, %c_w : index
      %xl = memref.load %input[%address] : memref<8128512xf32>
      %x = arith.select %inside, %xl, %f00000000 : f32
      memref.store %x, %output[%i] : memref<8388608xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_transpose2d_winograd_1(%input: memref<8388608xf32>, %weight: memref<9216xf32, strided<[1], offset: ?>>, %output: memref<8388608xf32, strided<[1], offset: ?>>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %two = arith.constant 2 : index
    %three = arith.constant 3 : index
    %out_channels = arith.constant 32 : index
    %in_channels = arith.constant 32 : index
    %plane = arith.constant 4096 : index
    %width = arith.constant 64 : index
    %batch_stride = arith.constant 131072 : index
    %out_length = arith.constant 4096 : index
    %out_w = arith.constant 64 : index
    %taps = arith.constant 9 : index
    %weight_stride = arith.constant 288 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 64 : index
    %extent_h = arith.constant 64 : index
    %shift_h = arith.constant 63 : index
    %pad_w = arith.constant 1 : index
    %limit_w = arith.constant 64 : index
    %extent_w = arith.constant 64 : index
    %shift_w = arith.constant 63 : index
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
          %l00 = memref.load %input[%a00] : memref<8388608xf32>
          %d00 = arith.select %in00, %l00, %zero_float : f32
          %a01 = arith.addi %xb, %off01 : index
          %l01 = memref.load %input[%a01] : memref<8388608xf32>
          %d01 = arith.select %in01, %l01, %zero_float : f32
          %a02 = arith.addi %xb, %off02 : index
          %l02 = memref.load %input[%a02] : memref<8388608xf32>
          %d02 = arith.select %in02, %l02, %zero_float : f32
          %a03 = arith.addi %xb, %off03 : index
          %l03 = memref.load %input[%a03] : memref<8388608xf32>
          %d03 = arith.select %in03, %l03, %zero_float : f32
          %a10 = arith.addi %xb, %off10 : index
          %l10 = memref.load %input[%a10] : memref<8388608xf32>
          %d10 = arith.select %in10, %l10, %zero_float : f32
          %a11 = arith.addi %xb, %off11 : index
          %l11 = memref.load %input[%a11] : memref<8388608xf32>
          %d11 = arith.select %in11, %l11, %zero_float : f32
          %a12 = arith.addi %xb, %off12 : index
          %l12 = memref.load %input[%a12] : memref<8388608xf32>
          %d12 = arith.select %in12, %l12, %zero_float : f32
          %a13 = arith.addi %xb, %off13 : index
          %l13 = memref.load %input[%a13] : memref<8388608xf32>
          %d13 = arith.select %in13, %l13, %zero_float : f32
          %a20 = arith.addi %xb, %off20 : index
          %l20 = memref.load %input[%a20] : memref<8388608xf32>
          %d20 = arith.select %in20, %l20, %zero_float : f32
          %a21 = arith.addi %xb, %off21 : index
          %l21 = memref.load %input[%a21] : memref<8388608xf32>
          %d21 = arith.select %in21, %l21, %zero_float : f32
          %a22 = arith.addi %xb, %off22 : index
          %l22 = memref.load %input[%a22] : memref<8388608xf32>
          %d22 = arith.select %in22, %l22, %zero_float : f32
          %a23 = arith.addi %xb, %off23 : index
          %l23 = memref.load %input[%a23] : memref<8388608xf32>
          %d23 = arith.select %in23, %l23, %zero_float : f32
          %a30 = arith.addi %xb, %off30 : index
          %l30 = memref.load %input[%a30] : memref<8388608xf32>
          %d30 = arith.select %in30, %l30, %zero_float : f32
          %a31 = arith.addi %xb, %off31 : index
          %l31 = memref.load %input[%a31] : memref<8388608xf32>
          %d31 = arith.select %in31, %l31, %zero_float : f32
          %a32 = arith.addi %xb, %off32 : index
          %l32 = memref.load %input[%a32] : memref<8388608xf32>
          %d32 = arith.select %in32, %l32, %zero_float : f32
          %a33 = arith.addi %xb, %off33 : index
          %l33 = memref.load %input[%a33] : memref<8388608xf32>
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
          %g00 = memref.load %weight[%ga00] : memref<9216xf32, strided<[1], offset: ?>>
          %ga01 = arith.addi %wb, %tap7 : index
          %g01 = memref.load %weight[%ga01] : memref<9216xf32, strided<[1], offset: ?>>
          %ga02 = arith.addi %wb, %tap6 : index
          %g02 = memref.load %weight[%ga02] : memref<9216xf32, strided<[1], offset: ?>>
          %ga10 = arith.addi %wb, %tap5 : index
          %g10 = memref.load %weight[%ga10] : memref<9216xf32, strided<[1], offset: ?>>
          %ga11 = arith.addi %wb, %tap4 : index
          %g11 = memref.load %weight[%ga11] : memref<9216xf32, strided<[1], offset: ?>>
          %ga12 = arith.addi %wb, %three : index
          %g12 = memref.load %weight[%ga12] : memref<9216xf32, strided<[1], offset: ?>>
          %ga20 = arith.addi %wb, %two : index
          %g20 = memref.load %weight[%ga20] : memref<9216xf32, strided<[1], offset: ?>>
          %ga21 = arith.addi %wb, %one : index
          %g21 = memref.load %weight[%ga21] : memref<9216xf32, strided<[1], offset: ?>>
          %ga22 = arith.addi %wb, %zero : index
          %g22 = memref.load %weight[%ga22] : memref<9216xf32, strided<[1], offset: ?>>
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
        memref.store %y, %output[%out_index] : memref<8388608xf32, strided<[1], offset: ?>>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_winograd_gather_1(%y: memref<33554432xf32>, %out: memref<32514048xf32>, %bias: memref<128xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c63 = arith.constant 63 : index
    %c128 = arith.constant 128 : index
    %c32 = arith.constant 32 : index
    %c2048 = arith.constant 2048 : index
    %c4096 = arith.constant 4096 : index
    %c64 = arith.constant 64 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %ow = arith.remui %i, %c63 : index
      %r1 = arith.divui %i, %c63 : index
      %oh = arith.remui %r1, %c63 : index
      %r2 = arith.divui %r1, %c63 : index
      %channel = arith.remui %r2, %c128 : index
      %b = arith.divui %r2, %c128 : index
      %s = arith.divui %channel, %c32 : index
      %o = arith.remui %channel, %c32 : index
      %q0 = arith.muli %s, %c2048 : index
      %q1 = arith.muli %b, %c32 : index
      %q2 = arith.addi %q0, %q1 : index
      %row = arith.addi %q2, %o : index
      %p0 = arith.muli %row, %c4096 : index
      %p1 = arith.muli %oh, %c64 : index
      %p2 = arith.addi %p0, %p1 : index
      %src = arith.addi %p2, %ow : index
      %v = memref.load %y[%src] : memref<33554432xf32>
      %bv = memref.load %bias[%channel] : memref<128xf32>
      %biased = arith.addf %v, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %out[%i] : memref<32514048xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @cat_1(%in_0: memref<32514048xf32>, %in_1: memref<32514048xf32>, %output: memref<65028096xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1016064 = arith.constant 1016064 : index
    %c3969 = arith.constant 3969 : index
    %c256 = arith.constant 256 : index
    %c128 = arith.constant 128 : index
    %c508032 = arith.constant 508032 : index
    scf.for %i = %zero to %count step %one {
      %q = arith.divui %i, %c1016064 : index
      %cr = arith.divui %i, %c3969 : index
      %c = arith.remui %cr, %c256 : index
      %r = arith.remui %i, %c3969 : index
      %sh0 = arith.addi %c, %zero : index
      %lc0 = arith.remui %sh0, %c128 : index
      %cb0 = arith.muli %lc0, %c3969 : index
      %qb0 = arith.muli %q, %c508032 : index
      %ab0 = arith.addi %qb0, %cb0 : index
      %ad0 = arith.addi %ab0, %r : index
      %x0 = memref.load %in_0[%ad0] : memref<32514048xf32>
      %sh1 = arith.addi %c, %zero : index
      %lc1 = arith.remui %sh1, %c128 : index
      %cb1 = arith.muli %lc1, %c3969 : index
      %qb1 = arith.muli %q, %c508032 : index
      %ab1 = arith.addi %qb1, %cb1 : index
      %ad1 = arith.addi %ab1, %r : index
      %x1 = memref.load %in_1[%ad1] : memref<32514048xf32>
      %lt0 = arith.cmpi ult, %c, %c128 : index
      %v0 = arith.select %lt0, %x0, %x1 : f32
      memref.store %v0, %output[%i] : memref<65028096xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_weight_replicate_3(%input: memref<12288xf32>, %output: memref<786432xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c12288 = arith.constant 12288 : index
    scf.for %i = %zero to %count step %one {
      %src = arith.remui %i, %c12288 : index
      %v = memref.load %input[%src] : memref<12288xf32>
      memref.store %v, %output[%i] : memref<786432xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_grouped_gemm_5(%a: memref<786432xf32>, %b: memref<65028096xf32>, %c: memref<12192768xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 256 : index
    %n = arith.constant 3969 : index
    %rb = arith.constant 48 : index
    %sb = arith.constant 1016064 : index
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
          %av = memref.load %a[%a_index] : memref<786432xf32>
          %bv = memref.load %b[%b_index] : memref<65028096xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<12192768xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue_6(%output: memref<12192768xf32>, %bias: memref<48xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c3969 = arith.constant 3969 : index
    %c48 = arith.constant 48 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<12192768xf32>
      %plane = arith.divui %i, %c3969 : index
      %channel = arith.remui %plane, %c48 : index
      %bv = memref.load %bias[%channel] : memref<48xf32>
      %biased = arith.addf %v, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %output[%i] : memref<12192768xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_weight_replicate_4(%input: memref<9216xf32>, %output: memref<589824xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c9216 = arith.constant 9216 : index
    scf.for %i = %zero to %count step %one {
      %src = arith.remui %i, %c9216 : index
      %v = memref.load %input[%src] : memref<9216xf32>
      memref.store %v, %output[%i] : memref<589824xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_grouped_gemm_6(%a: memref<589824xf32>, %b: memref<12192768xf32>, %c: memref<48771072xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 48 : index
    %n = arith.constant 3969 : index
    %rb = arith.constant 192 : index
    %sb = arith.constant 190512 : index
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
          %av = memref.load %a[%a_index] : memref<589824xf32>
          %bv = memref.load %b[%b_index] : memref<12192768xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<48771072xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue_7(%output: memref<48771072xf32>, %bias: memref<192xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c3969 = arith.constant 3969 : index
    %c192 = arith.constant 192 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<48771072xf32>
      %plane = arith.divui %i, %c3969 : index
      %channel = arith.remui %plane, %c192 : index
      %bv = memref.load %bias[%channel] : memref<192xf32>
      %biased = arith.addf %v, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %output[%i] : memref<48771072xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_winograd_weight_1(%input: memref<82944xf32>, %output: memref<82944xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c32 = arith.constant 32 : index
    %c9 = arith.constant 9 : index
    %c48 = arith.constant 48 : index
    %c8 = arith.constant 8 : index
    scf.for %i = %zero to %count step %one {
      %t = arith.remui %i, %c9 : index
      %r1 = arith.divui %i, %c9 : index
      %o = arith.remui %r1, %c32 : index
      %r2 = arith.divui %r1, %c32 : index
      %icl = arith.remui %r2, %c48 : index
      %s = arith.divui %r2, %c48 : index
      %oc0 = arith.muli %s, %c32 : index
      %oc = arith.addi %oc0, %o : index
      %a0 = arith.muli %oc, %c48 : index
      %a1 = arith.addi %a0, %icl : index
      %a2 = arith.muli %a1, %c9 : index
      %t1 = arith.addi %t, %one : index
      %t8 = arith.muli %t1, %c8 : index
      %ft = arith.remui %t8, %c9 : index
      %src = arith.addi %a2, %ft : index
      %v = memref.load %input[%src] : memref<82944xf32>
      memref.store %v, %output[%i] : memref<82944xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_winograd_pad_2(%input: memref<12192768xf32>, %output: memref<12582912xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c63 = arith.constant 63 : index
    %c3969 = arith.constant 3969 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %w = arith.remui %i, %c64 : index
      %r = arith.divui %i, %c64 : index
      %h = arith.remui %r, %c64 : index
      %bc = arith.divui %r, %c64 : index
      %in_h = arith.cmpi ult, %h, %c63 : index
      %c_h = arith.remui %h, %c63 : index
      %in_w = arith.cmpi ult, %w, %c63 : index
      %c_w = arith.remui %w, %c63 : index
      %inside = arith.andi %in_h, %in_w : i1
      %chan = arith.muli %bc, %c3969 : index
      %rowo = arith.muli %c_h, %c63 : index
      %a1 = arith.addi %chan, %rowo : index
      %address = arith.addi %a1, %c_w : index
      %xl = memref.load %input[%address] : memref<12192768xf32>
      %x = arith.select %inside, %xl, %f00000000 : f32
      memref.store %x, %output[%i] : memref<12582912xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_transpose2d_winograd_2(%input: memref<12582912xf32>, %weight: memref<13824xf32, strided<[1], offset: ?>>, %output: memref<8388608xf32, strided<[1], offset: ?>>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %two = arith.constant 2 : index
    %three = arith.constant 3 : index
    %out_channels = arith.constant 32 : index
    %in_channels = arith.constant 48 : index
    %plane = arith.constant 4096 : index
    %width = arith.constant 64 : index
    %batch_stride = arith.constant 196608 : index
    %out_length = arith.constant 4096 : index
    %out_w = arith.constant 64 : index
    %taps = arith.constant 9 : index
    %weight_stride = arith.constant 288 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 64 : index
    %extent_h = arith.constant 64 : index
    %shift_h = arith.constant 63 : index
    %pad_w = arith.constant 1 : index
    %limit_w = arith.constant 64 : index
    %extent_w = arith.constant 64 : index
    %shift_w = arith.constant 63 : index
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
          %l00 = memref.load %input[%a00] : memref<12582912xf32>
          %d00 = arith.select %in00, %l00, %zero_float : f32
          %a01 = arith.addi %xb, %off01 : index
          %l01 = memref.load %input[%a01] : memref<12582912xf32>
          %d01 = arith.select %in01, %l01, %zero_float : f32
          %a02 = arith.addi %xb, %off02 : index
          %l02 = memref.load %input[%a02] : memref<12582912xf32>
          %d02 = arith.select %in02, %l02, %zero_float : f32
          %a03 = arith.addi %xb, %off03 : index
          %l03 = memref.load %input[%a03] : memref<12582912xf32>
          %d03 = arith.select %in03, %l03, %zero_float : f32
          %a10 = arith.addi %xb, %off10 : index
          %l10 = memref.load %input[%a10] : memref<12582912xf32>
          %d10 = arith.select %in10, %l10, %zero_float : f32
          %a11 = arith.addi %xb, %off11 : index
          %l11 = memref.load %input[%a11] : memref<12582912xf32>
          %d11 = arith.select %in11, %l11, %zero_float : f32
          %a12 = arith.addi %xb, %off12 : index
          %l12 = memref.load %input[%a12] : memref<12582912xf32>
          %d12 = arith.select %in12, %l12, %zero_float : f32
          %a13 = arith.addi %xb, %off13 : index
          %l13 = memref.load %input[%a13] : memref<12582912xf32>
          %d13 = arith.select %in13, %l13, %zero_float : f32
          %a20 = arith.addi %xb, %off20 : index
          %l20 = memref.load %input[%a20] : memref<12582912xf32>
          %d20 = arith.select %in20, %l20, %zero_float : f32
          %a21 = arith.addi %xb, %off21 : index
          %l21 = memref.load %input[%a21] : memref<12582912xf32>
          %d21 = arith.select %in21, %l21, %zero_float : f32
          %a22 = arith.addi %xb, %off22 : index
          %l22 = memref.load %input[%a22] : memref<12582912xf32>
          %d22 = arith.select %in22, %l22, %zero_float : f32
          %a23 = arith.addi %xb, %off23 : index
          %l23 = memref.load %input[%a23] : memref<12582912xf32>
          %d23 = arith.select %in23, %l23, %zero_float : f32
          %a30 = arith.addi %xb, %off30 : index
          %l30 = memref.load %input[%a30] : memref<12582912xf32>
          %d30 = arith.select %in30, %l30, %zero_float : f32
          %a31 = arith.addi %xb, %off31 : index
          %l31 = memref.load %input[%a31] : memref<12582912xf32>
          %d31 = arith.select %in31, %l31, %zero_float : f32
          %a32 = arith.addi %xb, %off32 : index
          %l32 = memref.load %input[%a32] : memref<12582912xf32>
          %d32 = arith.select %in32, %l32, %zero_float : f32
          %a33 = arith.addi %xb, %off33 : index
          %l33 = memref.load %input[%a33] : memref<12582912xf32>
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
          %g00 = memref.load %weight[%ga00] : memref<13824xf32, strided<[1], offset: ?>>
          %ga01 = arith.addi %wb, %tap7 : index
          %g01 = memref.load %weight[%ga01] : memref<13824xf32, strided<[1], offset: ?>>
          %ga02 = arith.addi %wb, %tap6 : index
          %g02 = memref.load %weight[%ga02] : memref<13824xf32, strided<[1], offset: ?>>
          %ga10 = arith.addi %wb, %tap5 : index
          %g10 = memref.load %weight[%ga10] : memref<13824xf32, strided<[1], offset: ?>>
          %ga11 = arith.addi %wb, %tap4 : index
          %g11 = memref.load %weight[%ga11] : memref<13824xf32, strided<[1], offset: ?>>
          %ga12 = arith.addi %wb, %three : index
          %g12 = memref.load %weight[%ga12] : memref<13824xf32, strided<[1], offset: ?>>
          %ga20 = arith.addi %wb, %two : index
          %g20 = memref.load %weight[%ga20] : memref<13824xf32, strided<[1], offset: ?>>
          %ga21 = arith.addi %wb, %one : index
          %g21 = memref.load %weight[%ga21] : memref<13824xf32, strided<[1], offset: ?>>
          %ga22 = arith.addi %wb, %zero : index
          %g22 = memref.load %weight[%ga22] : memref<13824xf32, strided<[1], offset: ?>>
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
        memref.store %y, %output[%out_index] : memref<8388608xf32, strided<[1], offset: ?>>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_winograd_gather_2(%y: memref<50331648xf32>, %out: memref<48771072xf32>, %bias: memref<192xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c63 = arith.constant 63 : index
    %c192 = arith.constant 192 : index
    %c32 = arith.constant 32 : index
    %c2048 = arith.constant 2048 : index
    %c4096 = arith.constant 4096 : index
    %c64 = arith.constant 64 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %ow = arith.remui %i, %c63 : index
      %r1 = arith.divui %i, %c63 : index
      %oh = arith.remui %r1, %c63 : index
      %r2 = arith.divui %r1, %c63 : index
      %channel = arith.remui %r2, %c192 : index
      %b = arith.divui %r2, %c192 : index
      %s = arith.divui %channel, %c32 : index
      %o = arith.remui %channel, %c32 : index
      %q0 = arith.muli %s, %c2048 : index
      %q1 = arith.muli %b, %c32 : index
      %q2 = arith.addi %q0, %q1 : index
      %row = arith.addi %q2, %o : index
      %p0 = arith.muli %row, %c4096 : index
      %p1 = arith.muli %oh, %c64 : index
      %p2 = arith.addi %p0, %p1 : index
      %src = arith.addi %p2, %ow : index
      %v = memref.load %y[%src] : memref<50331648xf32>
      %bv = memref.load %bias[%channel] : memref<192xf32>
      %biased = arith.addf %v, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %out[%i] : memref<48771072xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @cat_2(%in_0: memref<48771072xf32>, %in_1: memref<48771072xf32>, %output: memref<97542144xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1524096 = arith.constant 1524096 : index
    %c3969 = arith.constant 3969 : index
    %c384 = arith.constant 384 : index
    %c192 = arith.constant 192 : index
    %c762048 = arith.constant 762048 : index
    scf.for %i = %zero to %count step %one {
      %q = arith.divui %i, %c1524096 : index
      %cr = arith.divui %i, %c3969 : index
      %c = arith.remui %cr, %c384 : index
      %r = arith.remui %i, %c3969 : index
      %sh0 = arith.addi %c, %zero : index
      %lc0 = arith.remui %sh0, %c192 : index
      %cb0 = arith.muli %lc0, %c3969 : index
      %qb0 = arith.muli %q, %c762048 : index
      %ab0 = arith.addi %qb0, %cb0 : index
      %ad0 = arith.addi %ab0, %r : index
      %x0 = memref.load %in_0[%ad0] : memref<48771072xf32>
      %sh1 = arith.addi %c, %zero : index
      %lc1 = arith.remui %sh1, %c192 : index
      %cb1 = arith.muli %lc1, %c3969 : index
      %qb1 = arith.muli %q, %c762048 : index
      %ab1 = arith.addi %qb1, %cb1 : index
      %ad1 = arith.addi %ab1, %r : index
      %x1 = memref.load %in_1[%ad1] : memref<48771072xf32>
      %lt0 = arith.cmpi ult, %c, %c192 : index
      %v0 = arith.select %lt0, %x0, %x1 : f32
      memref.store %v0, %output[%i] : memref<97542144xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_weight_replicate_5(%input: memref<18432xf32>, %output: memref<1179648xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c18432 = arith.constant 18432 : index
    scf.for %i = %zero to %count step %one {
      %src = arith.remui %i, %c18432 : index
      %v = memref.load %input[%src] : memref<18432xf32>
      memref.store %v, %output[%i] : memref<1179648xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_grouped_gemm_7(%a: memref<1179648xf32>, %b: memref<97542144xf32>, %c: memref<12192768xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 384 : index
    %n = arith.constant 3969 : index
    %rb = arith.constant 48 : index
    %sb = arith.constant 1524096 : index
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
          %av = memref.load %a[%a_index] : memref<1179648xf32>
          %bv = memref.load %b[%b_index] : memref<97542144xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<12192768xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_weight_replicate_6(%input: memref<24576xf32>, %output: memref<1572864xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c24576 = arith.constant 24576 : index
    scf.for %i = %zero to %count step %one {
      %src = arith.remui %i, %c24576 : index
      %v = memref.load %input[%src] : memref<24576xf32>
      memref.store %v, %output[%i] : memref<1572864xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_grouped_gemm_8(%a: memref<1572864xf32>, %b: memref<97542144xf32>, %c: memref<16257024xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 384 : index
    %n = arith.constant 3969 : index
    %rb = arith.constant 64 : index
    %sb = arith.constant 1524096 : index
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
          %av = memref.load %a[%a_index] : memref<1572864xf32>
          %bv = memref.load %b[%b_index] : memref<97542144xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<16257024xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue_8(%output: memref<16257024xf32>, %bias: memref<64xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c3969 = arith.constant 3969 : index
    %c64 = arith.constant 64 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<16257024xf32>
      %plane = arith.divui %i, %c3969 : index
      %channel = arith.remui %plane, %c64 : index
      %bv = memref.load %bias[%channel] : memref<64xf32>
      %biased = arith.addf %v, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %output[%i] : memref<16257024xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_1(%input: memref<16257024xf32>, %weight: memref<16384xf32>, %output: memref<65028096xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 256 : index
    %plane = arith.constant 3969 : index
    %batch_stride = arith.constant 254016 : index
    %out_length = arith.constant 3969 : index
    %terms = arith.constant 64 : index
    %taps = arith.constant 1 : index
    %kernel_w = arith.constant 1 : index
    %out_w = arith.constant 63 : index
    %stride_h = arith.constant 63 : index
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
          %x = memref.load %input[%address] : memref<16257024xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<16384xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<65028096xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue_9(%output: memref<65028096xf32>, %bias: memref<256xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c3969 = arith.constant 3969 : index
    %c256 = arith.constant 256 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<65028096xf32>
      %plane = arith.divui %i, %c3969 : index
      %channel = arith.remui %plane, %c256 : index
      %bv = memref.load %bias[%channel] : memref<256xf32>
      %biased = arith.addf %v, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %output[%i] : memref<65028096xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_weight(%w: memref<147456xf32>, %u_00: memref<16384xf32>, %u_01: memref<16384xf32>, %u_02: memref<16384xf32>, %u_03: memref<16384xf32>, %u_10: memref<16384xf32>, %u_11: memref<16384xf32>, %u_12: memref<16384xf32>, %u_13: memref<16384xf32>, %u_20: memref<16384xf32>, %u_21: memref<16384xf32>, %u_22: memref<16384xf32>, %u_23: memref<16384xf32>, %u_30: memref<16384xf32>, %u_31: memref<16384xf32>, %u_32: memref<16384xf32>, %u_33: memref<16384xf32>, %count: index) {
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

  func.func @conv_wgg_input(%x: memref<16257024xf32>, %v_00: memref<4194304xf32>, %v_01: memref<4194304xf32>, %v_02: memref<4194304xf32>, %v_03: memref<4194304xf32>, %v_10: memref<4194304xf32>, %v_11: memref<4194304xf32>, %v_12: memref<4194304xf32>, %v_13: memref<4194304xf32>, %v_20: memref<4194304xf32>, %v_21: memref<4194304xf32>, %v_22: memref<4194304xf32>, %v_23: memref<4194304xf32>, %v_30: memref<4194304xf32>, %v_31: memref<4194304xf32>, %v_32: memref<4194304xf32>, %v_33: memref<4194304xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c65536 = arith.constant 65536 : index
    %c32 = arith.constant 32 : index
    %c64 = arith.constant 64 : index
    %c3969 = arith.constant 3969 : index
    %c2 = arith.constant 2 : index
    %c1 = arith.constant 1 : index
    %c62 = arith.constant 62 : index
    %c63 = arith.constant 63 : index
    %c3 = arith.constant 3 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %t = arith.remui %i, %c65536 : index
      %ic = arith.divui %i, %c65536 : index
      %tw = arith.remui %t, %c32 : index
      %r1 = arith.divui %t, %c32 : index
      %th = arith.remui %r1, %c32 : index
      %b = arith.divui %r1, %c32 : index
      %bc0 = arith.muli %b, %c64 : index
      %bc = arith.addi %bc0, %ic : index
      %base = arith.muli %bc, %c3969 : index
      %h0 = arith.muli %th, %c2 : index
      %w0 = arith.muli %tw, %c2 : index
      %ph0 = arith.addi %h0, %zero : index
      %loh0 = arith.cmpi uge, %ph0, %c1 : index
      %hih0 = arith.cmpi ult, %ph0, %c64 : index
      %inh0 = arith.andi %loh0, %hih0 : i1
      %sh0 = arith.addi %ph0, %c62 : index
      %ch0 = arith.remui %sh0, %c63 : index
      %oh0 = arith.muli %ch0, %c63 : index
      %ph1 = arith.addi %h0, %c1 : index
      %loh1 = arith.cmpi uge, %ph1, %c1 : index
      %hih1 = arith.cmpi ult, %ph1, %c64 : index
      %inh1 = arith.andi %loh1, %hih1 : i1
      %sh1 = arith.addi %ph1, %c62 : index
      %ch1 = arith.remui %sh1, %c63 : index
      %oh1 = arith.muli %ch1, %c63 : index
      %ph2 = arith.addi %h0, %c2 : index
      %loh2 = arith.cmpi uge, %ph2, %c1 : index
      %hih2 = arith.cmpi ult, %ph2, %c64 : index
      %inh2 = arith.andi %loh2, %hih2 : i1
      %sh2 = arith.addi %ph2, %c62 : index
      %ch2 = arith.remui %sh2, %c63 : index
      %oh2 = arith.muli %ch2, %c63 : index
      %ph3 = arith.addi %h0, %c3 : index
      %loh3 = arith.cmpi uge, %ph3, %c1 : index
      %hih3 = arith.cmpi ult, %ph3, %c64 : index
      %inh3 = arith.andi %loh3, %hih3 : i1
      %sh3 = arith.addi %ph3, %c62 : index
      %ch3 = arith.remui %sh3, %c63 : index
      %oh3 = arith.muli %ch3, %c63 : index
      %pw0 = arith.addi %w0, %zero : index
      %low0 = arith.cmpi uge, %pw0, %c1 : index
      %hiw0 = arith.cmpi ult, %pw0, %c64 : index
      %inw0 = arith.andi %low0, %hiw0 : i1
      %sw0 = arith.addi %pw0, %c62 : index
      %cw0 = arith.remui %sw0, %c63 : index
      %pw1 = arith.addi %w0, %c1 : index
      %low1 = arith.cmpi uge, %pw1, %c1 : index
      %hiw1 = arith.cmpi ult, %pw1, %c64 : index
      %inw1 = arith.andi %low1, %hiw1 : i1
      %sw1 = arith.addi %pw1, %c62 : index
      %cw1 = arith.remui %sw1, %c63 : index
      %pw2 = arith.addi %w0, %c2 : index
      %low2 = arith.cmpi uge, %pw2, %c1 : index
      %hiw2 = arith.cmpi ult, %pw2, %c64 : index
      %inw2 = arith.andi %low2, %hiw2 : i1
      %sw2 = arith.addi %pw2, %c62 : index
      %cw2 = arith.remui %sw2, %c63 : index
      %pw3 = arith.addi %w0, %c3 : index
      %low3 = arith.cmpi uge, %pw3, %c1 : index
      %hiw3 = arith.cmpi ult, %pw3, %c64 : index
      %inw3 = arith.andi %low3, %hiw3 : i1
      %sw3 = arith.addi %pw3, %c62 : index
      %cw3 = arith.remui %sw3, %c63 : index
      %in00 = arith.andi %inh0, %inw0 : i1
      %off00 = arith.addi %oh0, %cw0 : index
      %a00 = arith.addi %base, %off00 : index
      %l00 = memref.load %x[%a00] : memref<16257024xf32>
      %d00 = arith.select %in00, %l00, %f00000000 : f32
      %in01 = arith.andi %inh0, %inw1 : i1
      %off01 = arith.addi %oh0, %cw1 : index
      %a01 = arith.addi %base, %off01 : index
      %l01 = memref.load %x[%a01] : memref<16257024xf32>
      %d01 = arith.select %in01, %l01, %f00000000 : f32
      %in02 = arith.andi %inh0, %inw2 : i1
      %off02 = arith.addi %oh0, %cw2 : index
      %a02 = arith.addi %base, %off02 : index
      %l02 = memref.load %x[%a02] : memref<16257024xf32>
      %d02 = arith.select %in02, %l02, %f00000000 : f32
      %in03 = arith.andi %inh0, %inw3 : i1
      %off03 = arith.addi %oh0, %cw3 : index
      %a03 = arith.addi %base, %off03 : index
      %l03 = memref.load %x[%a03] : memref<16257024xf32>
      %d03 = arith.select %in03, %l03, %f00000000 : f32
      %in10 = arith.andi %inh1, %inw0 : i1
      %off10 = arith.addi %oh1, %cw0 : index
      %a10 = arith.addi %base, %off10 : index
      %l10 = memref.load %x[%a10] : memref<16257024xf32>
      %d10 = arith.select %in10, %l10, %f00000000 : f32
      %in11 = arith.andi %inh1, %inw1 : i1
      %off11 = arith.addi %oh1, %cw1 : index
      %a11 = arith.addi %base, %off11 : index
      %l11 = memref.load %x[%a11] : memref<16257024xf32>
      %d11 = arith.select %in11, %l11, %f00000000 : f32
      %in12 = arith.andi %inh1, %inw2 : i1
      %off12 = arith.addi %oh1, %cw2 : index
      %a12 = arith.addi %base, %off12 : index
      %l12 = memref.load %x[%a12] : memref<16257024xf32>
      %d12 = arith.select %in12, %l12, %f00000000 : f32
      %in13 = arith.andi %inh1, %inw3 : i1
      %off13 = arith.addi %oh1, %cw3 : index
      %a13 = arith.addi %base, %off13 : index
      %l13 = memref.load %x[%a13] : memref<16257024xf32>
      %d13 = arith.select %in13, %l13, %f00000000 : f32
      %in20 = arith.andi %inh2, %inw0 : i1
      %off20 = arith.addi %oh2, %cw0 : index
      %a20 = arith.addi %base, %off20 : index
      %l20 = memref.load %x[%a20] : memref<16257024xf32>
      %d20 = arith.select %in20, %l20, %f00000000 : f32
      %in21 = arith.andi %inh2, %inw1 : i1
      %off21 = arith.addi %oh2, %cw1 : index
      %a21 = arith.addi %base, %off21 : index
      %l21 = memref.load %x[%a21] : memref<16257024xf32>
      %d21 = arith.select %in21, %l21, %f00000000 : f32
      %in22 = arith.andi %inh2, %inw2 : i1
      %off22 = arith.addi %oh2, %cw2 : index
      %a22 = arith.addi %base, %off22 : index
      %l22 = memref.load %x[%a22] : memref<16257024xf32>
      %d22 = arith.select %in22, %l22, %f00000000 : f32
      %in23 = arith.andi %inh2, %inw3 : i1
      %off23 = arith.addi %oh2, %cw3 : index
      %a23 = arith.addi %base, %off23 : index
      %l23 = memref.load %x[%a23] : memref<16257024xf32>
      %d23 = arith.select %in23, %l23, %f00000000 : f32
      %in30 = arith.andi %inh3, %inw0 : i1
      %off30 = arith.addi %oh3, %cw0 : index
      %a30 = arith.addi %base, %off30 : index
      %l30 = memref.load %x[%a30] : memref<16257024xf32>
      %d30 = arith.select %in30, %l30, %f00000000 : f32
      %in31 = arith.andi %inh3, %inw1 : i1
      %off31 = arith.addi %oh3, %cw1 : index
      %a31 = arith.addi %base, %off31 : index
      %l31 = memref.load %x[%a31] : memref<16257024xf32>
      %d31 = arith.select %in31, %l31, %f00000000 : f32
      %in32 = arith.andi %inh3, %inw2 : i1
      %off32 = arith.addi %oh3, %cw2 : index
      %a32 = arith.addi %base, %off32 : index
      %l32 = memref.load %x[%a32] : memref<16257024xf32>
      %d32 = arith.select %in32, %l32, %f00000000 : f32
      %in33 = arith.andi %inh3, %inw3 : i1
      %off33 = arith.addi %oh3, %cw3 : index
      %a33 = arith.addi %base, %off33 : index
      %l33 = memref.load %x[%a33] : memref<16257024xf32>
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
      memref.store %v00, %v_00[%i] : memref<4194304xf32>
      memref.store %v01, %v_01[%i] : memref<4194304xf32>
      memref.store %v02, %v_02[%i] : memref<4194304xf32>
      memref.store %v03, %v_03[%i] : memref<4194304xf32>
      memref.store %v10, %v_10[%i] : memref<4194304xf32>
      memref.store %v11, %v_11[%i] : memref<4194304xf32>
      memref.store %v12, %v_12[%i] : memref<4194304xf32>
      memref.store %v13, %v_13[%i] : memref<4194304xf32>
      memref.store %v20, %v_20[%i] : memref<4194304xf32>
      memref.store %v21, %v_21[%i] : memref<4194304xf32>
      memref.store %v22, %v_22[%i] : memref<4194304xf32>
      memref.store %v23, %v_23[%i] : memref<4194304xf32>
      memref.store %v30, %v_30[%i] : memref<4194304xf32>
      memref.store %v31, %v_31[%i] : memref<4194304xf32>
      memref.store %v32, %v_32[%i] : memref<4194304xf32>
      memref.store %v33, %v_33[%i] : memref<4194304xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_gemm_plane(%a: memref<16384xf32>, %b: memref<4194304xf32>, %c: memref<16777216xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 64 : index
    %n = arith.constant 65536 : index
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
          %bv = memref.load %b[%b_index] : memref<4194304xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<16777216xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_wgg_output(%m_00: memref<16777216xf32>, %m_01: memref<16777216xf32>, %m_02: memref<16777216xf32>, %m_03: memref<16777216xf32>, %m_10: memref<16777216xf32>, %m_11: memref<16777216xf32>, %m_12: memref<16777216xf32>, %m_13: memref<16777216xf32>, %m_20: memref<16777216xf32>, %m_21: memref<16777216xf32>, %m_22: memref<16777216xf32>, %m_23: memref<16777216xf32>, %m_30: memref<16777216xf32>, %m_31: memref<16777216xf32>, %m_32: memref<16777216xf32>, %m_33: memref<16777216xf32>, %out: memref<65028096xf32>, %bias: memref<256xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c63 = arith.constant 63 : index
    %c256 = arith.constant 256 : index
    %c2 = arith.constant 2 : index
    %c32 = arith.constant 32 : index
    %c65536 = arith.constant 65536 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %ow = arith.remui %i, %c63 : index
      %r1 = arith.divui %i, %c63 : index
      %oh = arith.remui %r1, %c63 : index
      %r2 = arith.divui %r1, %c63 : index
      %ch = arith.remui %r2, %c256 : index
      %b = arith.divui %r2, %c256 : index
      %th = arith.divui %oh, %c2 : index
      %tw = arith.divui %ow, %c2 : index
      %t0 = arith.muli %b, %c32 : index
      %t1 = arith.addi %t0, %th : index
      %t2 = arith.muli %t1, %c32 : index
      %t = arith.addi %t2, %tw : index
      %mo = arith.muli %ch, %c65536 : index
      %mb = arith.addi %mo, %t : index
      %m00 = memref.load %m_00[%mb] : memref<16777216xf32>
      %m01 = memref.load %m_01[%mb] : memref<16777216xf32>
      %m02 = memref.load %m_02[%mb] : memref<16777216xf32>
      %m03 = memref.load %m_03[%mb] : memref<16777216xf32>
      %m10 = memref.load %m_10[%mb] : memref<16777216xf32>
      %m11 = memref.load %m_11[%mb] : memref<16777216xf32>
      %m12 = memref.load %m_12[%mb] : memref<16777216xf32>
      %m13 = memref.load %m_13[%mb] : memref<16777216xf32>
      %m20 = memref.load %m_20[%mb] : memref<16777216xf32>
      %m21 = memref.load %m_21[%mb] : memref<16777216xf32>
      %m22 = memref.load %m_22[%mb] : memref<16777216xf32>
      %m23 = memref.load %m_23[%mb] : memref<16777216xf32>
      %m30 = memref.load %m_30[%mb] : memref<16777216xf32>
      %m31 = memref.load %m_31[%mb] : memref<16777216xf32>
      %m32 = memref.load %m_32[%mb] : memref<16777216xf32>
      %m33 = memref.load %m_33[%mb] : memref<16777216xf32>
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
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %out[%i] : memref<65028096xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @cat_3(%in_0: memref<65028096xf32>, %in_1: memref<65028096xf32>, %output: memref<130056192xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c2032128 = arith.constant 2032128 : index
    %c3969 = arith.constant 3969 : index
    %c512 = arith.constant 512 : index
    %c256 = arith.constant 256 : index
    %c1016064 = arith.constant 1016064 : index
    scf.for %i = %zero to %count step %one {
      %q = arith.divui %i, %c2032128 : index
      %cr = arith.divui %i, %c3969 : index
      %c = arith.remui %cr, %c512 : index
      %r = arith.remui %i, %c3969 : index
      %sh0 = arith.addi %c, %zero : index
      %lc0 = arith.remui %sh0, %c256 : index
      %cb0 = arith.muli %lc0, %c3969 : index
      %qb0 = arith.muli %q, %c1016064 : index
      %ab0 = arith.addi %qb0, %cb0 : index
      %ad0 = arith.addi %ab0, %r : index
      %x0 = memref.load %in_0[%ad0] : memref<65028096xf32>
      %sh1 = arith.addi %c, %zero : index
      %lc1 = arith.remui %sh1, %c256 : index
      %cb1 = arith.muli %lc1, %c3969 : index
      %qb1 = arith.muli %q, %c1016064 : index
      %ab1 = arith.addi %qb1, %cb1 : index
      %ad1 = arith.addi %ab1, %r : index
      %x1 = memref.load %in_1[%ad1] : memref<65028096xf32>
      %lt0 = arith.cmpi ult, %c, %c256 : index
      %v0 = arith.select %lt0, %x0, %x1 : f32
      memref.store %v0, %output[%i] : memref<130056192xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @pool_1(%input: memref<130056192xf32>, %output: memref<31490048xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %height = arith.constant 63 : index
    %width = arith.constant 63 : index
    %plane = arith.constant 3969 : index
    %outputs = arith.constant 961 : index
    %inner = arith.constant 961 : index
    %outer_pitch = arith.constant 3969 : index
    %output_width = arith.constant 31 : index
    %window_width = arith.constant 3 : index
    %window_count = arith.constant 9 : index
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
          %loaded = memref.load %input[%address] : memref<130056192xf32>
          %acc_ordered = arith.cmpf ole, %acc, %acc : f32
          %keep_acc = arith.cmpf ole, %loaded, %acc : f32
          %picked = arith.select %keep_acc, %acc, %loaded : f32
          %retain_nan = arith.select %acc_ordered, %picked, %acc : f32
          %v_ordered = arith.cmpf ole, %loaded, %loaded : f32
          %next = arith.select %v_ordered, %retain_nan, %loaded : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %result, %output[%out_index] : memref<31490048xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_weight_replicate_7(%input: memref<32768xf32>, %output: memref<2097152xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c32768 = arith.constant 32768 : index
    scf.for %i = %zero to %count step %one {
      %src = arith.remui %i, %c32768 : index
      %v = memref.load %input[%src] : memref<32768xf32>
      memref.store %v, %output[%i] : memref<2097152xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_grouped_gemm_9(%a: memref<2097152xf32>, %b: memref<31490048xf32>, %c: memref<3936256xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 512 : index
    %n = arith.constant 961 : index
    %rb = arith.constant 64 : index
    %sb = arith.constant 492032 : index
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
          %av = memref.load %a[%a_index] : memref<2097152xf32>
          %bv = memref.load %b[%b_index] : memref<31490048xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<3936256xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue_10(%output: memref<3936256xf32>, %bias: memref<64xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c961 = arith.constant 961 : index
    %c64 = arith.constant 64 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<3936256xf32>
      %plane = arith.divui %i, %c961 : index
      %channel = arith.remui %plane, %c64 : index
      %bv = memref.load %bias[%channel] : memref<64xf32>
      %biased = arith.addf %v, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %output[%i] : memref<3936256xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_2(%input: memref<3936256xf32>, %weight: memref<16384xf32>, %output: memref<15745024xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 256 : index
    %plane = arith.constant 961 : index
    %batch_stride = arith.constant 61504 : index
    %out_length = arith.constant 961 : index
    %terms = arith.constant 64 : index
    %taps = arith.constant 1 : index
    %kernel_w = arith.constant 1 : index
    %out_w = arith.constant 31 : index
    %stride_h = arith.constant 31 : index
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
          %x = memref.load %input[%address] : memref<3936256xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<16384xf32>
          %next = math.fma %w, %x, %acc : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %position : index
        memref.store %sum, %output[%out_index] : memref<15745024xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_epilogue_11(%output: memref<15745024xf32>, %bias: memref<256xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c961 = arith.constant 961 : index
    %c256 = arith.constant 256 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %v = memref.load %output[%i] : memref<15745024xf32>
      %plane = arith.divui %i, %c961 : index
      %channel = arith.remui %plane, %c256 : index
      %bv = memref.load %bias[%channel] : memref<256xf32>
      %biased = arith.addf %v, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %output[%i] : memref<15745024xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_input_0(%x: memref<3936256xf32>, %v_00: memref<1048576xf32>, %v_01: memref<1048576xf32>, %v_02: memref<1048576xf32>, %v_03: memref<1048576xf32>, %v_10: memref<1048576xf32>, %v_11: memref<1048576xf32>, %v_12: memref<1048576xf32>, %v_13: memref<1048576xf32>, %v_20: memref<1048576xf32>, %v_21: memref<1048576xf32>, %v_22: memref<1048576xf32>, %v_23: memref<1048576xf32>, %v_30: memref<1048576xf32>, %v_31: memref<1048576xf32>, %v_32: memref<1048576xf32>, %v_33: memref<1048576xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c16384 = arith.constant 16384 : index
    %c16 = arith.constant 16 : index
    %c64 = arith.constant 64 : index
    %c961 = arith.constant 961 : index
    %c2 = arith.constant 2 : index
    %c1 = arith.constant 1 : index
    %c32 = arith.constant 32 : index
    %c30 = arith.constant 30 : index
    %c31 = arith.constant 31 : index
    %c3 = arith.constant 3 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %t = arith.remui %i, %c16384 : index
      %ic = arith.divui %i, %c16384 : index
      %tw = arith.remui %t, %c16 : index
      %r1 = arith.divui %t, %c16 : index
      %th = arith.remui %r1, %c16 : index
      %b = arith.divui %r1, %c16 : index
      %bc0 = arith.muli %b, %c64 : index
      %bc = arith.addi %bc0, %ic : index
      %base = arith.muli %bc, %c961 : index
      %h0 = arith.muli %th, %c2 : index
      %w0 = arith.muli %tw, %c2 : index
      %ph0 = arith.addi %h0, %zero : index
      %loh0 = arith.cmpi uge, %ph0, %c1 : index
      %hih0 = arith.cmpi ult, %ph0, %c32 : index
      %inh0 = arith.andi %loh0, %hih0 : i1
      %sh0 = arith.addi %ph0, %c30 : index
      %ch0 = arith.remui %sh0, %c31 : index
      %oh0 = arith.muli %ch0, %c31 : index
      %ph1 = arith.addi %h0, %c1 : index
      %loh1 = arith.cmpi uge, %ph1, %c1 : index
      %hih1 = arith.cmpi ult, %ph1, %c32 : index
      %inh1 = arith.andi %loh1, %hih1 : i1
      %sh1 = arith.addi %ph1, %c30 : index
      %ch1 = arith.remui %sh1, %c31 : index
      %oh1 = arith.muli %ch1, %c31 : index
      %ph2 = arith.addi %h0, %c2 : index
      %loh2 = arith.cmpi uge, %ph2, %c1 : index
      %hih2 = arith.cmpi ult, %ph2, %c32 : index
      %inh2 = arith.andi %loh2, %hih2 : i1
      %sh2 = arith.addi %ph2, %c30 : index
      %ch2 = arith.remui %sh2, %c31 : index
      %oh2 = arith.muli %ch2, %c31 : index
      %ph3 = arith.addi %h0, %c3 : index
      %loh3 = arith.cmpi uge, %ph3, %c1 : index
      %hih3 = arith.cmpi ult, %ph3, %c32 : index
      %inh3 = arith.andi %loh3, %hih3 : i1
      %sh3 = arith.addi %ph3, %c30 : index
      %ch3 = arith.remui %sh3, %c31 : index
      %oh3 = arith.muli %ch3, %c31 : index
      %pw0 = arith.addi %w0, %zero : index
      %low0 = arith.cmpi uge, %pw0, %c1 : index
      %hiw0 = arith.cmpi ult, %pw0, %c32 : index
      %inw0 = arith.andi %low0, %hiw0 : i1
      %sw0 = arith.addi %pw0, %c30 : index
      %cw0 = arith.remui %sw0, %c31 : index
      %pw1 = arith.addi %w0, %c1 : index
      %low1 = arith.cmpi uge, %pw1, %c1 : index
      %hiw1 = arith.cmpi ult, %pw1, %c32 : index
      %inw1 = arith.andi %low1, %hiw1 : i1
      %sw1 = arith.addi %pw1, %c30 : index
      %cw1 = arith.remui %sw1, %c31 : index
      %pw2 = arith.addi %w0, %c2 : index
      %low2 = arith.cmpi uge, %pw2, %c1 : index
      %hiw2 = arith.cmpi ult, %pw2, %c32 : index
      %inw2 = arith.andi %low2, %hiw2 : i1
      %sw2 = arith.addi %pw2, %c30 : index
      %cw2 = arith.remui %sw2, %c31 : index
      %pw3 = arith.addi %w0, %c3 : index
      %low3 = arith.cmpi uge, %pw3, %c1 : index
      %hiw3 = arith.cmpi ult, %pw3, %c32 : index
      %inw3 = arith.andi %low3, %hiw3 : i1
      %sw3 = arith.addi %pw3, %c30 : index
      %cw3 = arith.remui %sw3, %c31 : index
      %in00 = arith.andi %inh0, %inw0 : i1
      %off00 = arith.addi %oh0, %cw0 : index
      %a00 = arith.addi %base, %off00 : index
      %l00 = memref.load %x[%a00] : memref<3936256xf32>
      %d00 = arith.select %in00, %l00, %f00000000 : f32
      %in01 = arith.andi %inh0, %inw1 : i1
      %off01 = arith.addi %oh0, %cw1 : index
      %a01 = arith.addi %base, %off01 : index
      %l01 = memref.load %x[%a01] : memref<3936256xf32>
      %d01 = arith.select %in01, %l01, %f00000000 : f32
      %in02 = arith.andi %inh0, %inw2 : i1
      %off02 = arith.addi %oh0, %cw2 : index
      %a02 = arith.addi %base, %off02 : index
      %l02 = memref.load %x[%a02] : memref<3936256xf32>
      %d02 = arith.select %in02, %l02, %f00000000 : f32
      %in03 = arith.andi %inh0, %inw3 : i1
      %off03 = arith.addi %oh0, %cw3 : index
      %a03 = arith.addi %base, %off03 : index
      %l03 = memref.load %x[%a03] : memref<3936256xf32>
      %d03 = arith.select %in03, %l03, %f00000000 : f32
      %in10 = arith.andi %inh1, %inw0 : i1
      %off10 = arith.addi %oh1, %cw0 : index
      %a10 = arith.addi %base, %off10 : index
      %l10 = memref.load %x[%a10] : memref<3936256xf32>
      %d10 = arith.select %in10, %l10, %f00000000 : f32
      %in11 = arith.andi %inh1, %inw1 : i1
      %off11 = arith.addi %oh1, %cw1 : index
      %a11 = arith.addi %base, %off11 : index
      %l11 = memref.load %x[%a11] : memref<3936256xf32>
      %d11 = arith.select %in11, %l11, %f00000000 : f32
      %in12 = arith.andi %inh1, %inw2 : i1
      %off12 = arith.addi %oh1, %cw2 : index
      %a12 = arith.addi %base, %off12 : index
      %l12 = memref.load %x[%a12] : memref<3936256xf32>
      %d12 = arith.select %in12, %l12, %f00000000 : f32
      %in13 = arith.andi %inh1, %inw3 : i1
      %off13 = arith.addi %oh1, %cw3 : index
      %a13 = arith.addi %base, %off13 : index
      %l13 = memref.load %x[%a13] : memref<3936256xf32>
      %d13 = arith.select %in13, %l13, %f00000000 : f32
      %in20 = arith.andi %inh2, %inw0 : i1
      %off20 = arith.addi %oh2, %cw0 : index
      %a20 = arith.addi %base, %off20 : index
      %l20 = memref.load %x[%a20] : memref<3936256xf32>
      %d20 = arith.select %in20, %l20, %f00000000 : f32
      %in21 = arith.andi %inh2, %inw1 : i1
      %off21 = arith.addi %oh2, %cw1 : index
      %a21 = arith.addi %base, %off21 : index
      %l21 = memref.load %x[%a21] : memref<3936256xf32>
      %d21 = arith.select %in21, %l21, %f00000000 : f32
      %in22 = arith.andi %inh2, %inw2 : i1
      %off22 = arith.addi %oh2, %cw2 : index
      %a22 = arith.addi %base, %off22 : index
      %l22 = memref.load %x[%a22] : memref<3936256xf32>
      %d22 = arith.select %in22, %l22, %f00000000 : f32
      %in23 = arith.andi %inh2, %inw3 : i1
      %off23 = arith.addi %oh2, %cw3 : index
      %a23 = arith.addi %base, %off23 : index
      %l23 = memref.load %x[%a23] : memref<3936256xf32>
      %d23 = arith.select %in23, %l23, %f00000000 : f32
      %in30 = arith.andi %inh3, %inw0 : i1
      %off30 = arith.addi %oh3, %cw0 : index
      %a30 = arith.addi %base, %off30 : index
      %l30 = memref.load %x[%a30] : memref<3936256xf32>
      %d30 = arith.select %in30, %l30, %f00000000 : f32
      %in31 = arith.andi %inh3, %inw1 : i1
      %off31 = arith.addi %oh3, %cw1 : index
      %a31 = arith.addi %base, %off31 : index
      %l31 = memref.load %x[%a31] : memref<3936256xf32>
      %d31 = arith.select %in31, %l31, %f00000000 : f32
      %in32 = arith.andi %inh3, %inw2 : i1
      %off32 = arith.addi %oh3, %cw2 : index
      %a32 = arith.addi %base, %off32 : index
      %l32 = memref.load %x[%a32] : memref<3936256xf32>
      %d32 = arith.select %in32, %l32, %f00000000 : f32
      %in33 = arith.andi %inh3, %inw3 : i1
      %off33 = arith.addi %oh3, %cw3 : index
      %a33 = arith.addi %base, %off33 : index
      %l33 = memref.load %x[%a33] : memref<3936256xf32>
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
      memref.store %v00, %v_00[%i] : memref<1048576xf32>
      memref.store %v01, %v_01[%i] : memref<1048576xf32>
      memref.store %v02, %v_02[%i] : memref<1048576xf32>
      memref.store %v03, %v_03[%i] : memref<1048576xf32>
      memref.store %v10, %v_10[%i] : memref<1048576xf32>
      memref.store %v11, %v_11[%i] : memref<1048576xf32>
      memref.store %v12, %v_12[%i] : memref<1048576xf32>
      memref.store %v13, %v_13[%i] : memref<1048576xf32>
      memref.store %v20, %v_20[%i] : memref<1048576xf32>
      memref.store %v21, %v_21[%i] : memref<1048576xf32>
      memref.store %v22, %v_22[%i] : memref<1048576xf32>
      memref.store %v23, %v_23[%i] : memref<1048576xf32>
      memref.store %v30, %v_30[%i] : memref<1048576xf32>
      memref.store %v31, %v_31[%i] : memref<1048576xf32>
      memref.store %v32, %v_32[%i] : memref<1048576xf32>
      memref.store %v33, %v_33[%i] : memref<1048576xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_gemm_plane_0(%a: memref<16384xf32>, %b: memref<1048576xf32>, %c: memref<4194304xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 64 : index
    %n = arith.constant 16384 : index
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
          %bv = memref.load %b[%b_index] : memref<1048576xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<4194304xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_wgg_output_0(%m_00: memref<4194304xf32>, %m_01: memref<4194304xf32>, %m_02: memref<4194304xf32>, %m_03: memref<4194304xf32>, %m_10: memref<4194304xf32>, %m_11: memref<4194304xf32>, %m_12: memref<4194304xf32>, %m_13: memref<4194304xf32>, %m_20: memref<4194304xf32>, %m_21: memref<4194304xf32>, %m_22: memref<4194304xf32>, %m_23: memref<4194304xf32>, %m_30: memref<4194304xf32>, %m_31: memref<4194304xf32>, %m_32: memref<4194304xf32>, %m_33: memref<4194304xf32>, %out: memref<15745024xf32>, %bias: memref<256xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c31 = arith.constant 31 : index
    %c256 = arith.constant 256 : index
    %c2 = arith.constant 2 : index
    %c16 = arith.constant 16 : index
    %c16384 = arith.constant 16384 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %ow = arith.remui %i, %c31 : index
      %r1 = arith.divui %i, %c31 : index
      %oh = arith.remui %r1, %c31 : index
      %r2 = arith.divui %r1, %c31 : index
      %ch = arith.remui %r2, %c256 : index
      %b = arith.divui %r2, %c256 : index
      %th = arith.divui %oh, %c2 : index
      %tw = arith.divui %ow, %c2 : index
      %t0 = arith.muli %b, %c16 : index
      %t1 = arith.addi %t0, %th : index
      %t2 = arith.muli %t1, %c16 : index
      %t = arith.addi %t2, %tw : index
      %mo = arith.muli %ch, %c16384 : index
      %mb = arith.addi %mo, %t : index
      %m00 = memref.load %m_00[%mb] : memref<4194304xf32>
      %m01 = memref.load %m_01[%mb] : memref<4194304xf32>
      %m02 = memref.load %m_02[%mb] : memref<4194304xf32>
      %m03 = memref.load %m_03[%mb] : memref<4194304xf32>
      %m10 = memref.load %m_10[%mb] : memref<4194304xf32>
      %m11 = memref.load %m_11[%mb] : memref<4194304xf32>
      %m12 = memref.load %m_12[%mb] : memref<4194304xf32>
      %m13 = memref.load %m_13[%mb] : memref<4194304xf32>
      %m20 = memref.load %m_20[%mb] : memref<4194304xf32>
      %m21 = memref.load %m_21[%mb] : memref<4194304xf32>
      %m22 = memref.load %m_22[%mb] : memref<4194304xf32>
      %m23 = memref.load %m_23[%mb] : memref<4194304xf32>
      %m30 = memref.load %m_30[%mb] : memref<4194304xf32>
      %m31 = memref.load %m_31[%mb] : memref<4194304xf32>
      %m32 = memref.load %m_32[%mb] : memref<4194304xf32>
      %m33 = memref.load %m_33[%mb] : memref<4194304xf32>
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
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %out[%i] : memref<15745024xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @cat_4(%in_0: memref<15745024xf32>, %in_1: memref<15745024xf32>, %output: memref<31490048xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c492032 = arith.constant 492032 : index
    %c961 = arith.constant 961 : index
    %c512 = arith.constant 512 : index
    %c256 = arith.constant 256 : index
    %c246016 = arith.constant 246016 : index
    scf.for %i = %zero to %count step %one {
      %q = arith.divui %i, %c492032 : index
      %cr = arith.divui %i, %c961 : index
      %c = arith.remui %cr, %c512 : index
      %r = arith.remui %i, %c961 : index
      %sh0 = arith.addi %c, %zero : index
      %lc0 = arith.remui %sh0, %c256 : index
      %cb0 = arith.muli %lc0, %c961 : index
      %qb0 = arith.muli %q, %c246016 : index
      %ab0 = arith.addi %qb0, %cb0 : index
      %ad0 = arith.addi %ab0, %r : index
      %x0 = memref.load %in_0[%ad0] : memref<15745024xf32>
      %sh1 = arith.addi %c, %zero : index
      %lc1 = arith.remui %sh1, %c256 : index
      %cb1 = arith.muli %lc1, %c961 : index
      %qb1 = arith.muli %q, %c246016 : index
      %ab1 = arith.addi %qb1, %cb1 : index
      %ad1 = arith.addi %ab1, %r : index
      %x1 = memref.load %in_1[%ad1] : memref<15745024xf32>
      %lt0 = arith.cmpi ult, %c, %c256 : index
      %v0 = arith.select %lt0, %x0, %x1 : f32
      memref.store %v0, %output[%i] : memref<31490048xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_im2col(%input: memref<31490048xf32>, %output: memref<31522816xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c961 = arith.constant 961 : index
    %c64 = arith.constant 64 : index
    %c512 = arith.constant 512 : index
    %c31 = arith.constant 31 : index
    %c1 = arith.constant 1 : index
    %c492032 = arith.constant 492032 : index
    scf.for %i = %zero to %count step %one {
      %k = arith.remui %i, %c512 : index
      %bp = arith.divui %i, %c512 : index
      %bq = arith.divui %bp, %c961 : index
      %b = arith.remui %bq, %c64 : index
      %p = arith.remui %bp, %c961 : index
      %oh = arith.divui %p, %c31 : index
      %ow = arith.remui %p, %c31 : index
      %icl = arith.divui %k, %c1 : index
      %tap = arith.remui %k, %c1 : index
      %kh = arith.divui %tap, %c1 : index
      %kw = arith.remui %tap, %c1 : index
      %pc_h = arith.addi %oh, %kh : index
      %pc_w = arith.addi %ow, %kw : index
      %bb = arith.muli %b, %c492032 : index
      %chan = arith.muli %icl, %c961 : index
      %rowo = arith.muli %pc_h, %c31 : index
      %a0 = arith.addi %bb, %chan : index
      %a1 = arith.addi %a0, %rowo : index
      %address = arith.addi %a1, %pc_w : index
      %xl = memref.load %input[%address] : memref<31490048xf32>
      memref.store %xl, %output[%i] : memref<31522816xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials(%a: memref<31522816xf32>, %b: memref<512000xf32>, %c: memref<61568000xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 512 : index
    %n = arith.constant 1000 : index
    %pb = arith.constant 512 : index
    %rb = arith.constant 61568 : index
    %sb = arith.constant 512 : index
    %sa = arith.constant 512 : index
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %active_m step %one {
      %bq = arith.divui %row, %rb : index
      %bbat = arith.muli %bq, %sb : index
      %ar = arith.remui %row, %rb : index
      %abat = arith.muli %bq, %sa : index
      %arp = arith.muli %ar, %k : index
      %a_base = arith.addi %abat, %arp : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_in = arith.addi %b_base, %inner : index
          %b_index = arith.addi %bbat, %b_in : index
          %av = memref.load %a[%a_index] : memref<31522816xf32>
          %bv = memref.load %b[%b_index] : memref<512000xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<61568000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_reduce(%w: memref<61568000xf32>, %out: memref<61504000xf32>, %bias: memref<1000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c961 = arith.constant 961 : index
    %c1000 = arith.constant 1000 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %p = arith.remui %i, %c961 : index
      %r = arith.divui %i, %c961 : index
      %channel = arith.remui %r, %c1000 : index
      %b = arith.divui %r, %c1000 : index
      %bp0 = arith.muli %b, %c961 : index
      %bp = arith.addi %bp0, %p : index
      %s0 = arith.muli %bp, %c1000 : index
      %src = arith.addi %s0, %channel : index
      %v = memref.load %w[%src] : memref<61568000xf32>
      %bv = memref.load %bias[%channel] : memref<1000xf32>
      %biased = arith.addf %v, %bv : f32
      %ep0 = arith.cmpf ole, %biased, %f00000000 : f32
      %er0 = arith.select %ep0, %f00000000, %biased : f32
      memref.store %er0, %out[%i] : memref<61504000xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @pool_2(%input: memref<61504000xf32>, %output: memref<64000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %height = arith.constant 31 : index
    %width = arith.constant 31 : index
    %plane = arith.constant 961 : index
    %outputs = arith.constant 1 : index
    %inner = arith.constant 1000 : index
    %outer_pitch = arith.constant 961000 : index
    %lane_major = arith.constant 31 : index
    %zero_float = arith.constant 0x00000000 : f32
    %divisor = arith.constant 0x44704000 : f32
    scf.for %outer = %zero to %count step %one {
      %base = arith.muli %outer, %outer_pitch : index
      %out_base = arith.muli %outer, %inner : index
      scf.for %position = %zero to %inner step %one {
        %sum = scf.for %lane = %zero to %plane step %one iter_args(%acc = %zero_float) -> (f32) {
          %channel_base = arith.muli %position, %plane : index
          %plane_base = arith.addi %base, %channel_base : index
          %column = arith.divui %lane, %lane_major : index
          %row = arith.remui %lane, %lane_major : index
          %row_base = arith.muli %row, %width : index
          %local = arith.addi %row_base, %column : index
          %address = arith.addi %plane_base, %local : index
          %loaded = memref.load %input[%address] : memref<61504000xf32>
          %next = arith.addf %acc, %loaded : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %result = arith.divf %sum, %divisor : f32
        %out_index = arith.addi %out_base, %position : index
        memref.store %result, %output[%out_index] : memref<64000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }
}
