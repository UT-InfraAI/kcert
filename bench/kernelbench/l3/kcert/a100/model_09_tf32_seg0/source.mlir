module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s122: memref<301056xf32>, %s0: memref<9408xf32>, %s64: memref<1xi64>, %s67: memref<1xi64>, %s70: memref<1xi64>, %s73: memref<1xi64>, %s76: memref<1xi64>, %s79: memref<1xi64>, %s82: memref<1xi64>, %s85: memref<1xi64>, %s88: memref<1xi64>, %s91: memref<1xi64>, %s94: memref<1xi64>, %s97: memref<1xi64>, %s100: memref<1xi64>, %s103: memref<1xi64>, %s106: memref<1xi64>, %s109: memref<1xi64>, %s112: memref<1xi64>, %s115: memref<1xi64>, %s118: memref<1xi64>, %s121: memref<1xi64>, %s62: memref<64xf32>, %s63: memref<64xf32>, %s1: memref<64xf32>, %s2: memref<64xf32>, %s128: memref<401408xf32>, %s3: memref<36864xf32>, %s65: memref<64xf32>, %s66: memref<64xf32>, %s4: memref<64xf32>, %s5: memref<64xf32>, %s132: memref<401408xf32>, %s6: memref<36864xf32>, %s68: memref<64xf32>, %s69: memref<64xf32>, %s7: memref<64xf32>, %s8: memref<64xf32>, %s137: memref<401408xf32>, %s9: memref<36864xf32>, %s71: memref<64xf32>, %s72: memref<64xf32>, %s10: memref<64xf32>, %s11: memref<64xf32>, %s142: memref<401408xf32>, %s12: memref<36864xf32>, %s74: memref<64xf32>, %s75: memref<64xf32>, %s13: memref<64xf32>, %s14: memref<64xf32>, %ws_conv_nhwc_col_958464_s24: memref<958464xf32>, %s15: memref<73728xf32>, %ws_conv_nhwc_krsc_73728_s24: memref<73728xf32>, %s77: memref<128xf32>, %s78: memref<128xf32>, %s16: memref<128xf32>, %s17: memref<128xf32>, %ws_conv_nhwc_col_1916928_s28: memref<1916928xf32>, %s18: memref<147456xf32>, %ws_conv_nhwc_krsc_147456_s28: memref<147456xf32>, %s80: memref<128xf32>, %s81: memref<128xf32>, %s19: memref<128xf32>, %s20: memref<128xf32>, %ws_conv_nhwc_col_100352_s31: memref<100352xf32>, %s21: memref<8192xf32>, %s83: memref<128xf32>, %s84: memref<128xf32>, %s22: memref<128xf32>, %s23: memref<128xf32>, %ws_conv_nhwc_col_1916928_s36: memref<1916928xf32>, %s24: memref<147456xf32>, %ws_conv_nhwc_krsc_147456_s36: memref<147456xf32>, %s86: memref<128xf32>, %s87: memref<128xf32>, %s25: memref<128xf32>, %s26: memref<128xf32>, %ws_conv_nhwc_col_1916928_s40: memref<1916928xf32>, %s27: memref<147456xf32>, %ws_conv_nhwc_krsc_147456_s40: memref<147456xf32>, %s89: memref<128xf32>, %s90: memref<128xf32>, %s28: memref<128xf32>, %s29: memref<128xf32>, %ws_conv_nhwc_col_589824_s45: memref<589824xf32>, %s30: memref<294912xf32>, %ws_conv_nhwc_krsc_294912_s45: memref<294912xf32>, %s92: memref<256xf32>, %s93: memref<256xf32>, %s31: memref<256xf32>, %s32: memref<256xf32>, %ws_conv_nhwc_col_1179648_s49: memref<1179648xf32>, %s33: memref<589824xf32>, %ws_conv_nhwc_krsc_589824_s49: memref<589824xf32>, %s95: memref<256xf32>, %s96: memref<256xf32>, %s34: memref<256xf32>, %s35: memref<256xf32>, %ws_conv_nhwc_col_65536_s52: memref<65536xf32>, %s36: memref<32768xf32>, %s98: memref<256xf32>, %s99: memref<256xf32>, %s37: memref<256xf32>, %s38: memref<256xf32>, %ws_conv_nhwc_col_1179648_s57: memref<1179648xf32>, %s39: memref<589824xf32>, %ws_conv_nhwc_krsc_589824_s57: memref<589824xf32>, %s101: memref<256xf32>, %s102: memref<256xf32>, %s40: memref<256xf32>, %s41: memref<256xf32>, %ws_conv_nhwc_col_1179648_s61: memref<1179648xf32>, %s42: memref<589824xf32>, %ws_conv_nhwc_krsc_589824_s61: memref<589824xf32>, %s104: memref<256xf32>, %s105: memref<256xf32>, %s43: memref<256xf32>, %s44: memref<256xf32>, %s45: memref<1179648xf32>, %s107: memref<512xf32>, %s108: memref<512xf32>, %s46: memref<512xf32>, %s47: memref<512xf32>, %s48: memref<2359296xf32>, %s110: memref<512xf32>, %s111: memref<512xf32>, %s49: memref<512xf32>, %s50: memref<512xf32>, %s51: memref<131072xf32>, %s113: memref<512xf32>, %s114: memref<512xf32>, %s52: memref<512xf32>, %s53: memref<512xf32>, %s54: memref<2359296xf32>, %s116: memref<512xf32>, %s117: memref<512xf32>, %s55: memref<512xf32>, %s56: memref<512xf32>, %s57: memref<2359296xf32>, %s119: memref<512xf32>, %s120: memref<512xf32>, %s58: memref<512xf32>, %s59: memref<512xf32>, %s60: memref<512000xf32>, %s61: memref<1000xf32>, %s226: memref<2000xf32>) {
    %c128 = arith.constant 128 : index
    %c1 = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c1605632 = arith.constant 1605632 : index
    %c401408 = arith.constant 401408 : index
    %c6272 = arith.constant 6272 : index
    %c430592 = arith.constant 430592 : index
    %c4992 = arith.constant 4992 : index
    %c73728 = arith.constant 73728 : index
    %c9984 = arith.constant 9984 : index
    %c96 = arith.constant 96 : index
    %c200704 = arith.constant 200704 : index
    %c230400 = arith.constant 230400 : index
    %c147456 = arith.constant 147456 : index
    %c13312 = arith.constant 13312 : index
    %c144 = arith.constant 144 : index
    %c1568 = arith.constant 1568 : index
    %c1536 = arith.constant 1536 : index
    %c294912 = arith.constant 294912 : index
    %c4096 = arith.constant 4096 : index
    %c256 = arith.constant 256 : index
    %c100352 = arith.constant 100352 : index
    %c131072 = arith.constant 131072 : index
    %c589824 = arith.constant 589824 : index
    %c288 = arith.constant 288 : index
    %c512 = arith.constant 512 : index
    %c1024 = arith.constant 1024 : index
    %c50176 = arith.constant 50176 : index
    %c576 = arith.constant 576 : index
    %c32768 = arith.constant 32768 : index
    %c2 = arith.constant 2 : index
    %c8 = arith.constant 8 : index
    %c1000 = arith.constant 1000 : index
    %c2000 = arith.constant 2000 : index
    %s123 = memref.alloc() : memref<1605632xf32>
    %ws_bn_16384_a_s2 = memref.alloc() : memref<16384xf32>
    %ws_bn_16384_b_s2 = memref.alloc() : memref<16384xf32>
    %s126 = memref.alloc() : memref<64xf32>
    %s127 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s2 = memref.alloc() : memref<64xf32>
    %s125 = memref.alloc() : memref<1605632xf32>
    %s130 = memref.alloc() : memref<401408xf32>
    %ws_bn_8192_a_s7 = memref.alloc() : memref<8192xf32>
    %ws_bn_8192_b_s7 = memref.alloc() : memref<8192xf32>
    %s133 = memref.alloc() : memref<64xf32>
    %s134 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s7 = memref.alloc() : memref<64xf32>
    %s135 = memref.alloc() : memref<401408xf32>
    %ws_bn_8192_a_s11 = memref.alloc() : memref<8192xf32>
    %ws_bn_8192_b_s11 = memref.alloc() : memref<8192xf32>
    %s138 = memref.alloc() : memref<64xf32>
    %s139 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s11 = memref.alloc() : memref<64xf32>
    %s140 = memref.alloc() : memref<401408xf32>
    %ws_bn_8192_a_s16 = memref.alloc() : memref<8192xf32>
    %ws_bn_8192_b_s16 = memref.alloc() : memref<8192xf32>
    %s143 = memref.alloc() : memref<64xf32>
    %s144 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s16 = memref.alloc() : memref<64xf32>
    %s145 = memref.alloc() : memref<401408xf32>
    %ws_bn_8192_a_s20 = memref.alloc() : memref<8192xf32>
    %ws_bn_8192_b_s20 = memref.alloc() : memref<8192xf32>
    %s148 = memref.alloc() : memref<64xf32>
    %s149 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s20 = memref.alloc() : memref<64xf32>
    %s147 = memref.alloc() : memref<401408xf32>
    %ws_nhwc_s147_v1 = memref.alloc() : memref<401408xf32>
    %ws_conv_nhwc_pad_430592_s24 = memref.alloc() : memref<430592xf32>
    %ws_conv_nhwc_part_1277952_s24 = memref.alloc() : memref<1277952xf32>
    %s150 = memref.alloc() : memref<200704xf32>
    %s153 = memref.alloc() : memref<128xf32>
    %s154 = memref.alloc() : memref<128xf32>
    %ws_bn_128_var_s25 = memref.alloc() : memref<128xf32>
    %s152 = memref.alloc() : memref<200704xf32>
    %ws_conv_nhwc_pad_230400_s28 = memref.alloc() : memref<230400xf32>
    %ws_conv_nhwc_part_1703936_s28 = memref.alloc() : memref<1703936xf32>
    %s155 = memref.alloc() : memref<200704xf32>
    %s158 = memref.alloc() : memref<128xf32>
    %s159 = memref.alloc() : memref<128xf32>
    %ws_bn_128_var_s29 = memref.alloc() : memref<128xf32>
    %s157 = memref.alloc() : memref<200704xf32>
    %s160 = memref.alloc() : memref<200704xf32>
    %s163 = memref.alloc() : memref<128xf32>
    %s164 = memref.alloc() : memref<128xf32>
    %ws_bn_128_var_s32 = memref.alloc() : memref<128xf32>
    %ws_conv_nhwc_pad_230400_s36 = memref.alloc() : memref<230400xf32>
    %ws_conv_nhwc_part_1703936_s36 = memref.alloc() : memref<1703936xf32>
    %s165 = memref.alloc() : memref<200704xf32>
    %s168 = memref.alloc() : memref<128xf32>
    %s169 = memref.alloc() : memref<128xf32>
    %ws_bn_128_var_s37 = memref.alloc() : memref<128xf32>
    %s167 = memref.alloc() : memref<200704xf32>
    %ws_conv_nhwc_pad_230400_s40 = memref.alloc() : memref<230400xf32>
    %ws_conv_nhwc_part_1703936_s40 = memref.alloc() : memref<1703936xf32>
    %s170 = memref.alloc() : memref<200704xf32>
    %s173 = memref.alloc() : memref<128xf32>
    %s174 = memref.alloc() : memref<128xf32>
    %ws_bn_128_var_s41 = memref.alloc() : memref<128xf32>
    %s172 = memref.alloc() : memref<200704xf32>
    %ws_conv_nhwc_pad_230400_s45 = memref.alloc() : memref<230400xf32>
    %ws_conv_nhwc_part_1048576_s45 = memref.alloc() : memref<1048576xf32>
    %s175 = memref.alloc() : memref<100352xf32>
    %s178 = memref.alloc() : memref<256xf32>
    %s179 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s46 = memref.alloc() : memref<256xf32>
    %s177 = memref.alloc() : memref<100352xf32>
    %ws_conv_nhwc_pad_131072_s49 = memref.alloc() : memref<131072xf32>
    %ws_conv_nhwc_part_1048576_s49 = memref.alloc() : memref<1048576xf32>
    %s180 = memref.alloc() : memref<100352xf32>
    %s183 = memref.alloc() : memref<256xf32>
    %s184 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s50 = memref.alloc() : memref<256xf32>
    %s182 = memref.alloc() : memref<100352xf32>
    %ws_conv_nhwc_part_262144_s52 = memref.alloc() : memref<262144xf32>
    %s185 = memref.alloc() : memref<100352xf32>
    %s188 = memref.alloc() : memref<256xf32>
    %s189 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s53 = memref.alloc() : memref<256xf32>
    %ws_conv_nhwc_pad_131072_s57 = memref.alloc() : memref<131072xf32>
    %ws_conv_nhwc_part_1048576_s57 = memref.alloc() : memref<1048576xf32>
    %s190 = memref.alloc() : memref<100352xf32>
    %s193 = memref.alloc() : memref<256xf32>
    %s194 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s58 = memref.alloc() : memref<256xf32>
    %s192 = memref.alloc() : memref<100352xf32>
    %ws_conv_nhwc_pad_131072_s61 = memref.alloc() : memref<131072xf32>
    %ws_conv_nhwc_part_1048576_s61 = memref.alloc() : memref<1048576xf32>
    %s195 = memref.alloc() : memref<100352xf32>
    %s198 = memref.alloc() : memref<256xf32>
    %s199 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s62 = memref.alloc() : memref<256xf32>
    %s197 = memref.alloc() : memref<100352xf32>
    %ws_nchw_s197_v2 = memref.alloc() : memref<100352xf32>
    %ws_conv_col_294912_s66 = memref.alloc() : memref<294912xf32>
    %ws_conv_part_524288_s66 = memref.alloc() : memref<524288xf32>
    %s200 = memref.alloc() : memref<50176xf32>
    %ws_bn_3584_a_s67 = memref.alloc() : memref<3584xf32>
    %ws_bn_3584_b_s67 = memref.alloc() : memref<3584xf32>
    %s203 = memref.alloc() : memref<512xf32>
    %s204 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s67 = memref.alloc() : memref<512xf32>
    %s202 = memref.alloc() : memref<50176xf32>
    %ws_conv_col_589824_s70 = memref.alloc() : memref<589824xf32>
    %ws_conv_part_524288_s70 = memref.alloc() : memref<524288xf32>
    %s205 = memref.alloc() : memref<50176xf32>
    %ws_bn_3584_a_s71 = memref.alloc() : memref<3584xf32>
    %ws_bn_3584_b_s71 = memref.alloc() : memref<3584xf32>
    %s208 = memref.alloc() : memref<512xf32>
    %s209 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s71 = memref.alloc() : memref<512xf32>
    %s207 = memref.alloc() : memref<50176xf32>
    %ws_conv_col_32768_s73 = memref.alloc() : memref<32768xf32>
    %ws_conv_part_262144_s73 = memref.alloc() : memref<262144xf32>
    %s210 = memref.alloc() : memref<50176xf32>
    %ws_bn_3584_a_s74 = memref.alloc() : memref<3584xf32>
    %ws_bn_3584_b_s74 = memref.alloc() : memref<3584xf32>
    %s213 = memref.alloc() : memref<512xf32>
    %s214 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s74 = memref.alloc() : memref<512xf32>
    %ws_conv_col_589824_s78 = memref.alloc() : memref<589824xf32>
    %ws_conv_part_524288_s78 = memref.alloc() : memref<524288xf32>
    %s215 = memref.alloc() : memref<50176xf32>
    %ws_bn_3584_a_s79 = memref.alloc() : memref<3584xf32>
    %ws_bn_3584_b_s79 = memref.alloc() : memref<3584xf32>
    %s218 = memref.alloc() : memref<512xf32>
    %s219 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s79 = memref.alloc() : memref<512xf32>
    %s217 = memref.alloc() : memref<50176xf32>
    %ws_conv_col_589824_s82 = memref.alloc() : memref<589824xf32>
    %ws_conv_part_524288_s82 = memref.alloc() : memref<524288xf32>
    %s220 = memref.alloc() : memref<50176xf32>
    %ws_bn_3584_a_s83 = memref.alloc() : memref<3584xf32>
    %ws_bn_3584_b_s83 = memref.alloc() : memref<3584xf32>
    %s223 = memref.alloc() : memref<512xf32>
    %s224 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s83 = memref.alloc() : memref<512xf32>
    %s222 = memref.alloc() : memref<50176xf32>
    %s225 = memref.alloc() : memref<1024xf32>
    %ws_gemm_pad_a_4096_s88 = memref.alloc() : memref<4096xf32>
    %ws_gemm_pad_c_8000_s88 = memref.alloc() : memref<8000xf32>
    func.call @conv2d(%s122, %s0, %s123, %c128) {kcert.stage = "s0_nchw_conv"} : (memref<301056xf32>, memref<9408xf32>, memref<1605632xf32>, index) -> ()
    func.call @tensor_op(%s64, %s67, %s70, %s73, %s76, %s79, %s82, %s85, %s88, %s91, %s94, %s97, %s100, %s103, %s106, %s109, %s112, %s115, %s118, %s121, %c1) {kcert.stage = "s1_archived_elementwise"} : (memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted(%s123, %ws_bn_16384_a_s2, %ws_bn_16384_b_s2, %c64) {kcert.stage = "s2_archived_bn_stats_0"} : (memref<1605632xf32>, memref<16384xf32>, memref<16384xf32>, index) -> ()
    func.call @bn_reduce_shifted(%s123, %ws_bn_16384_a_s2, %ws_bn_16384_b_s2, %s126, %s127, %ws_bn_64_var_s2, %c64) {kcert.stage = "s2_archived_bn_stats_1"} : (memref<1605632xf32>, memref<16384xf32>, memref<16384xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_update(%s62, %s63, %s126, %ws_bn_64_var_s2, %c64) {kcert.stage = "s2_archived_bn_stats_2"} : (memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply(%s123, %s126, %s127, %s1, %s2, %s125, %c1605632) {kcert.stage = "s3_archived_bn_apply"} : (memref<1605632xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<1605632xf32>, index) -> ()
    func.call @pool(%s125, %s128, %c128) {kcert.stage = "s5_archived_pool"} : (memref<1605632xf32>, memref<401408xf32>, index) -> ()
    func.call @conv2d_0(%s128, %s3, %s130, %c128) {kcert.stage = "s6_archived_conv_tf32"} : (memref<401408xf32>, memref<36864xf32>, memref<401408xf32>, index) -> ()
    func.call @bn_partials_shifted_0(%s130, %ws_bn_8192_a_s7, %ws_bn_8192_b_s7, %c64) {kcert.stage = "s7_archived_bn_stats_0"} : (memref<401408xf32>, memref<8192xf32>, memref<8192xf32>, index) -> ()
    func.call @bn_reduce_shifted_0(%s130, %ws_bn_8192_a_s7, %ws_bn_8192_b_s7, %s133, %s134, %ws_bn_64_var_s7, %c64) {kcert.stage = "s7_archived_bn_stats_1"} : (memref<401408xf32>, memref<8192xf32>, memref<8192xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_update_0(%s65, %s66, %s133, %ws_bn_64_var_s7, %c64) {kcert.stage = "s7_archived_bn_stats_2"} : (memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply_0(%s130, %s133, %s134, %s4, %s5, %s132, %c401408) {kcert.stage = "s8_archived_bn_apply"} : (memref<401408xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<401408xf32>, index) -> ()
    func.call @conv2d_0(%s132, %s6, %s135, %c128) {kcert.stage = "s10_archived_conv_tf32"} : (memref<401408xf32>, memref<36864xf32>, memref<401408xf32>, index) -> ()
    func.call @bn_partials_shifted_1(%s135, %ws_bn_8192_a_s11, %ws_bn_8192_b_s11, %c64) {kcert.stage = "s11_archived_bn_stats_0"} : (memref<401408xf32>, memref<8192xf32>, memref<8192xf32>, index) -> ()
    func.call @bn_reduce_shifted_0(%s135, %ws_bn_8192_a_s11, %ws_bn_8192_b_s11, %s138, %s139, %ws_bn_64_var_s11, %c64) {kcert.stage = "s11_archived_bn_stats_1"} : (memref<401408xf32>, memref<8192xf32>, memref<8192xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_update_0(%s68, %s69, %s138, %ws_bn_64_var_s11, %c64) {kcert.stage = "s11_archived_bn_stats_2"} : (memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply_1(%s135, %s138, %s139, %s7, %s8, %s128, %s137, %c401408) {kcert.stage = "s12_archived_bn_apply"} : (memref<401408xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<401408xf32>, memref<401408xf32>, index) -> ()
    func.call @conv2d_0(%s137, %s9, %s140, %c128) {kcert.stage = "s15_archived_conv_tf32"} : (memref<401408xf32>, memref<36864xf32>, memref<401408xf32>, index) -> ()
    func.call @bn_partials_shifted_1(%s140, %ws_bn_8192_a_s16, %ws_bn_8192_b_s16, %c64) {kcert.stage = "s16_archived_bn_stats_0"} : (memref<401408xf32>, memref<8192xf32>, memref<8192xf32>, index) -> ()
    func.call @bn_reduce_shifted_0(%s140, %ws_bn_8192_a_s16, %ws_bn_8192_b_s16, %s143, %s144, %ws_bn_64_var_s16, %c64) {kcert.stage = "s16_archived_bn_stats_1"} : (memref<401408xf32>, memref<8192xf32>, memref<8192xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_update_0(%s71, %s72, %s143, %ws_bn_64_var_s16, %c64) {kcert.stage = "s16_archived_bn_stats_2"} : (memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply_0(%s140, %s143, %s144, %s10, %s11, %s142, %c401408) {kcert.stage = "s17_archived_bn_apply"} : (memref<401408xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<401408xf32>, index) -> ()
    func.call @conv2d_0(%s142, %s12, %s145, %c128) {kcert.stage = "s19_archived_conv_tf32"} : (memref<401408xf32>, memref<36864xf32>, memref<401408xf32>, index) -> ()
    func.call @bn_partials_shifted_1(%s145, %ws_bn_8192_a_s20, %ws_bn_8192_b_s20, %c64) {kcert.stage = "s20_archived_bn_stats_0"} : (memref<401408xf32>, memref<8192xf32>, memref<8192xf32>, index) -> ()
    func.call @bn_reduce_shifted_0(%s145, %ws_bn_8192_a_s20, %ws_bn_8192_b_s20, %s148, %s149, %ws_bn_64_var_s20, %c64) {kcert.stage = "s20_archived_bn_stats_1"} : (memref<401408xf32>, memref<8192xf32>, memref<8192xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_update_0(%s74, %s75, %s148, %ws_bn_64_var_s20, %c64) {kcert.stage = "s20_archived_bn_stats_2"} : (memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply_1(%s145, %s148, %s149, %s13, %s14, %s137, %s147, %c401408) {kcert.stage = "s21_archived_bn_apply"} : (memref<401408xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<401408xf32>, memref<401408xf32>, index) -> ()
    func.call @to_nhwc(%s147, %ws_nhwc_s147_v1, %c6272) {kcert.stage = "s24_nhwc_conv_0"} : (memref<401408xf32>, memref<401408xf32>, index) -> ()
    func.call @conv_nhwc_pad(%ws_nhwc_s147_v1, %ws_conv_nhwc_pad_430592_s24, %c430592) {kcert.stage = "s24_nhwc_conv_1"} : (memref<401408xf32>, memref<430592xf32>, index) -> ()
    func.call @conv_nhwc_im2col(%ws_conv_nhwc_pad_430592_s24, %ws_conv_nhwc_col_958464_s24, %c4992) {kcert.stage = "s24_nhwc_conv_2"} : (memref<430592xf32>, memref<958464xf32>, index) -> ()
    func.call @conv_krsc(%s15, %ws_conv_nhwc_krsc_73728_s24, %c73728) {kcert.stage = "s24_nhwc_conv_3"} : (memref<73728xf32>, memref<73728xf32>, index) -> ()
    func.call @split_partials(%ws_conv_nhwc_col_958464_s24, %ws_conv_nhwc_krsc_73728_s24, %ws_conv_nhwc_part_1277952_s24, %c9984, %c128, %c96) {kcert.stage = "s24_nhwc_conv_4"} : (memref<958464xf32>, memref<73728xf32>, memref<1277952xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce(%ws_conv_nhwc_part_1277952_s24, %s150, %c200704) {kcert.stage = "s24_nhwc_conv_5"} : (memref<1277952xf32>, memref<200704xf32>, index) -> ()
    func.call @bn_stats(%s150, %s153, %s154, %ws_bn_128_var_s25, %s77, %s78, %c128) {kcert.stage = "s25_nhwc_bn_stats_cta"} : (memref<200704xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_apply_2(%s150, %s153, %s154, %s16, %s17, %s152, %c200704) {kcert.stage = "s26_nhwc_bn_apply"} : (memref<200704xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<200704xf32>, index) -> ()
    func.call @conv_nhwc_pad_0(%s152, %ws_conv_nhwc_pad_230400_s28, %c230400) {kcert.stage = "s28_nhwc_conv_0"} : (memref<200704xf32>, memref<230400xf32>, index) -> ()
    func.call @conv_nhwc_im2col_0(%ws_conv_nhwc_pad_230400_s28, %ws_conv_nhwc_col_1916928_s28, %c4992) {kcert.stage = "s28_nhwc_conv_1"} : (memref<230400xf32>, memref<1916928xf32>, index) -> ()
    func.call @conv_krsc_0(%s18, %ws_conv_nhwc_krsc_147456_s28, %c147456) {kcert.stage = "s28_nhwc_conv_2"} : (memref<147456xf32>, memref<147456xf32>, index) -> ()
    func.call @split_partials_0(%ws_conv_nhwc_col_1916928_s28, %ws_conv_nhwc_krsc_147456_s28, %ws_conv_nhwc_part_1703936_s28, %c13312, %c128, %c144) {kcert.stage = "s28_nhwc_conv_3"} : (memref<1916928xf32>, memref<147456xf32>, memref<1703936xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_0(%ws_conv_nhwc_part_1703936_s28, %s155, %c200704) {kcert.stage = "s28_nhwc_conv_4"} : (memref<1703936xf32>, memref<200704xf32>, index) -> ()
    func.call @bn_stats(%s155, %s158, %s159, %ws_bn_128_var_s29, %s80, %s81, %c128) {kcert.stage = "s29_nhwc_bn_stats_cta"} : (memref<200704xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_apply_3(%s155, %s158, %s159, %s19, %s20, %s157, %c200704) {kcert.stage = "s30_nhwc_bn_apply"} : (memref<200704xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<200704xf32>, index) -> ()
    func.call @conv_nhwc_im2col_1(%ws_nhwc_s147_v1, %ws_conv_nhwc_col_100352_s31, %c1568) {kcert.stage = "s31_nhwc_conv_0"} : (memref<401408xf32>, memref<100352xf32>, index) -> ()
    func.call @conv_nhwc_gemm(%ws_conv_nhwc_col_100352_s31, %s21, %s160, %c1568, %c128, %c64) {kcert.stage = "s31_nhwc_conv_1"} : (memref<100352xf32>, memref<8192xf32>, memref<200704xf32>, index, index, index) -> ()
    func.call @bn_stats(%s160, %s163, %s164, %ws_bn_128_var_s32, %s83, %s84, %c128) {kcert.stage = "s32_nhwc_bn_stats_cta"} : (memref<200704xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_apply_4(%s160, %s163, %s164, %s22, %s23, %s157, %c200704) {kcert.stage = "s33_nhwc_bn_apply"} : (memref<200704xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<200704xf32>, index) -> ()
    func.call @conv_nhwc_pad_0(%s157, %ws_conv_nhwc_pad_230400_s36, %c230400) {kcert.stage = "s36_nhwc_conv_0"} : (memref<200704xf32>, memref<230400xf32>, index) -> ()
    func.call @conv_nhwc_im2col_0(%ws_conv_nhwc_pad_230400_s36, %ws_conv_nhwc_col_1916928_s36, %c4992) {kcert.stage = "s36_nhwc_conv_1"} : (memref<230400xf32>, memref<1916928xf32>, index) -> ()
    func.call @conv_krsc_0(%s24, %ws_conv_nhwc_krsc_147456_s36, %c147456) {kcert.stage = "s36_nhwc_conv_2"} : (memref<147456xf32>, memref<147456xf32>, index) -> ()
    func.call @split_partials_0(%ws_conv_nhwc_col_1916928_s36, %ws_conv_nhwc_krsc_147456_s36, %ws_conv_nhwc_part_1703936_s36, %c13312, %c128, %c144) {kcert.stage = "s36_nhwc_conv_3"} : (memref<1916928xf32>, memref<147456xf32>, memref<1703936xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_0(%ws_conv_nhwc_part_1703936_s36, %s165, %c200704) {kcert.stage = "s36_nhwc_conv_4"} : (memref<1703936xf32>, memref<200704xf32>, index) -> ()
    func.call @bn_stats(%s165, %s168, %s169, %ws_bn_128_var_s37, %s86, %s87, %c128) {kcert.stage = "s37_nhwc_bn_stats_cta"} : (memref<200704xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_apply_2(%s165, %s168, %s169, %s25, %s26, %s167, %c200704) {kcert.stage = "s38_nhwc_bn_apply"} : (memref<200704xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<200704xf32>, index) -> ()
    func.call @conv_nhwc_pad_0(%s167, %ws_conv_nhwc_pad_230400_s40, %c230400) {kcert.stage = "s40_nhwc_conv_0"} : (memref<200704xf32>, memref<230400xf32>, index) -> ()
    func.call @conv_nhwc_im2col_0(%ws_conv_nhwc_pad_230400_s40, %ws_conv_nhwc_col_1916928_s40, %c4992) {kcert.stage = "s40_nhwc_conv_1"} : (memref<230400xf32>, memref<1916928xf32>, index) -> ()
    func.call @conv_krsc_0(%s27, %ws_conv_nhwc_krsc_147456_s40, %c147456) {kcert.stage = "s40_nhwc_conv_2"} : (memref<147456xf32>, memref<147456xf32>, index) -> ()
    func.call @split_partials_0(%ws_conv_nhwc_col_1916928_s40, %ws_conv_nhwc_krsc_147456_s40, %ws_conv_nhwc_part_1703936_s40, %c13312, %c128, %c144) {kcert.stage = "s40_nhwc_conv_3"} : (memref<1916928xf32>, memref<147456xf32>, memref<1703936xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_0(%ws_conv_nhwc_part_1703936_s40, %s170, %c200704) {kcert.stage = "s40_nhwc_conv_4"} : (memref<1703936xf32>, memref<200704xf32>, index) -> ()
    func.call @bn_stats(%s170, %s173, %s174, %ws_bn_128_var_s41, %s89, %s90, %c128) {kcert.stage = "s41_nhwc_bn_stats_cta"} : (memref<200704xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_apply_5(%s170, %s173, %s174, %s28, %s29, %s157, %s172, %c200704) {kcert.stage = "s42_nhwc_bn_apply"} : (memref<200704xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<200704xf32>, memref<200704xf32>, index) -> ()
    func.call @conv_nhwc_pad_0(%s172, %ws_conv_nhwc_pad_230400_s45, %c230400) {kcert.stage = "s45_nhwc_conv_0"} : (memref<200704xf32>, memref<230400xf32>, index) -> ()
    func.call @conv_nhwc_im2col_2(%ws_conv_nhwc_pad_230400_s45, %ws_conv_nhwc_col_589824_s45, %c1536) {kcert.stage = "s45_nhwc_conv_1"} : (memref<230400xf32>, memref<589824xf32>, index) -> ()
    func.call @conv_krsc_1(%s30, %ws_conv_nhwc_krsc_294912_s45, %c294912) {kcert.stage = "s45_nhwc_conv_2"} : (memref<294912xf32>, memref<294912xf32>, index) -> ()
    func.call @split_partials_1(%ws_conv_nhwc_col_589824_s45, %ws_conv_nhwc_krsc_294912_s45, %ws_conv_nhwc_part_1048576_s45, %c4096, %c256, %c144) {kcert.stage = "s45_nhwc_conv_3"} : (memref<589824xf32>, memref<294912xf32>, memref<1048576xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_1(%ws_conv_nhwc_part_1048576_s45, %s175, %c100352) {kcert.stage = "s45_nhwc_conv_4"} : (memref<1048576xf32>, memref<100352xf32>, index) -> ()
    func.call @bn_stats_0(%s175, %s178, %s179, %ws_bn_256_var_s46, %s92, %s93, %c256) {kcert.stage = "s46_nhwc_bn_stats_cta"} : (memref<100352xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_6(%s175, %s178, %s179, %s31, %s32, %s177, %c100352) {kcert.stage = "s47_nhwc_bn_apply"} : (memref<100352xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<100352xf32>, index) -> ()
    func.call @conv_nhwc_pad_1(%s177, %ws_conv_nhwc_pad_131072_s49, %c131072) {kcert.stage = "s49_nhwc_conv_0"} : (memref<100352xf32>, memref<131072xf32>, index) -> ()
    func.call @conv_nhwc_im2col_3(%ws_conv_nhwc_pad_131072_s49, %ws_conv_nhwc_col_1179648_s49, %c1536) {kcert.stage = "s49_nhwc_conv_1"} : (memref<131072xf32>, memref<1179648xf32>, index) -> ()
    func.call @conv_krsc_2(%s33, %ws_conv_nhwc_krsc_589824_s49, %c589824) {kcert.stage = "s49_nhwc_conv_2"} : (memref<589824xf32>, memref<589824xf32>, index) -> ()
    func.call @split_partials_2(%ws_conv_nhwc_col_1179648_s49, %ws_conv_nhwc_krsc_589824_s49, %ws_conv_nhwc_part_1048576_s49, %c4096, %c256, %c288) {kcert.stage = "s49_nhwc_conv_3"} : (memref<1179648xf32>, memref<589824xf32>, memref<1048576xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_1(%ws_conv_nhwc_part_1048576_s49, %s180, %c100352) {kcert.stage = "s49_nhwc_conv_4"} : (memref<1048576xf32>, memref<100352xf32>, index) -> ()
    func.call @bn_stats_0(%s180, %s183, %s184, %ws_bn_256_var_s50, %s95, %s96, %c256) {kcert.stage = "s50_nhwc_bn_stats_cta"} : (memref<100352xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_7(%s180, %s183, %s184, %s34, %s35, %s182, %c100352) {kcert.stage = "s51_nhwc_bn_apply"} : (memref<100352xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<100352xf32>, index) -> ()
    func.call @conv_nhwc_im2col_4(%s172, %ws_conv_nhwc_col_65536_s52, %c512) {kcert.stage = "s52_nhwc_conv_0"} : (memref<200704xf32>, memref<65536xf32>, index) -> ()
    func.call @split_partials_3(%ws_conv_nhwc_col_65536_s52, %s36, %ws_conv_nhwc_part_262144_s52, %c1024, %c256, %c64) {kcert.stage = "s52_nhwc_conv_1"} : (memref<65536xf32>, memref<32768xf32>, memref<262144xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_2(%ws_conv_nhwc_part_262144_s52, %s185, %c100352) {kcert.stage = "s52_nhwc_conv_2"} : (memref<262144xf32>, memref<100352xf32>, index) -> ()
    func.call @bn_stats_0(%s185, %s188, %s189, %ws_bn_256_var_s53, %s98, %s99, %c256) {kcert.stage = "s53_nhwc_bn_stats_cta"} : (memref<100352xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_8(%s185, %s188, %s189, %s37, %s38, %s182, %c100352) {kcert.stage = "s54_nhwc_bn_apply"} : (memref<100352xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<100352xf32>, index) -> ()
    func.call @conv_nhwc_pad_1(%s182, %ws_conv_nhwc_pad_131072_s57, %c131072) {kcert.stage = "s57_nhwc_conv_0"} : (memref<100352xf32>, memref<131072xf32>, index) -> ()
    func.call @conv_nhwc_im2col_3(%ws_conv_nhwc_pad_131072_s57, %ws_conv_nhwc_col_1179648_s57, %c1536) {kcert.stage = "s57_nhwc_conv_1"} : (memref<131072xf32>, memref<1179648xf32>, index) -> ()
    func.call @conv_krsc_2(%s39, %ws_conv_nhwc_krsc_589824_s57, %c589824) {kcert.stage = "s57_nhwc_conv_2"} : (memref<589824xf32>, memref<589824xf32>, index) -> ()
    func.call @split_partials_2(%ws_conv_nhwc_col_1179648_s57, %ws_conv_nhwc_krsc_589824_s57, %ws_conv_nhwc_part_1048576_s57, %c4096, %c256, %c288) {kcert.stage = "s57_nhwc_conv_3"} : (memref<1179648xf32>, memref<589824xf32>, memref<1048576xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_1(%ws_conv_nhwc_part_1048576_s57, %s190, %c100352) {kcert.stage = "s57_nhwc_conv_4"} : (memref<1048576xf32>, memref<100352xf32>, index) -> ()
    func.call @bn_stats_0(%s190, %s193, %s194, %ws_bn_256_var_s58, %s101, %s102, %c256) {kcert.stage = "s58_nhwc_bn_stats_cta"} : (memref<100352xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_6(%s190, %s193, %s194, %s40, %s41, %s192, %c100352) {kcert.stage = "s59_nhwc_bn_apply"} : (memref<100352xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<100352xf32>, index) -> ()
    func.call @conv_nhwc_pad_1(%s192, %ws_conv_nhwc_pad_131072_s61, %c131072) {kcert.stage = "s61_nhwc_conv_0"} : (memref<100352xf32>, memref<131072xf32>, index) -> ()
    func.call @conv_nhwc_im2col_3(%ws_conv_nhwc_pad_131072_s61, %ws_conv_nhwc_col_1179648_s61, %c1536) {kcert.stage = "s61_nhwc_conv_1"} : (memref<131072xf32>, memref<1179648xf32>, index) -> ()
    func.call @conv_krsc_2(%s42, %ws_conv_nhwc_krsc_589824_s61, %c589824) {kcert.stage = "s61_nhwc_conv_2"} : (memref<589824xf32>, memref<589824xf32>, index) -> ()
    func.call @split_partials_2(%ws_conv_nhwc_col_1179648_s61, %ws_conv_nhwc_krsc_589824_s61, %ws_conv_nhwc_part_1048576_s61, %c4096, %c256, %c288) {kcert.stage = "s61_nhwc_conv_3"} : (memref<1179648xf32>, memref<589824xf32>, memref<1048576xf32>, index, index, index) -> ()
    func.call @conv_nhwc_reduce_1(%ws_conv_nhwc_part_1048576_s61, %s195, %c100352) {kcert.stage = "s61_nhwc_conv_4"} : (memref<1048576xf32>, memref<100352xf32>, index) -> ()
    func.call @bn_stats_0(%s195, %s198, %s199, %ws_bn_256_var_s62, %s104, %s105, %c256) {kcert.stage = "s62_nhwc_bn_stats_cta"} : (memref<100352xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_9(%s195, %s198, %s199, %s43, %s44, %s182, %s197, %c100352) {kcert.stage = "s63_nhwc_bn_apply"} : (memref<100352xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<100352xf32>, memref<100352xf32>, index) -> ()
    func.call @nhwc_to_nchw(%s197, %ws_nchw_s197_v2, %c100352) {kcert.stage = "s66_archived_conv_gemm_0"} : (memref<100352xf32>, memref<100352xf32>, index) -> ()
    func.call @conv_im2col(%ws_nchw_s197_v2, %ws_conv_col_294912_s66, %c294912) {kcert.stage = "s66_archived_conv_gemm_1"} : (memref<100352xf32>, memref<294912xf32>, index) -> ()
    func.call @split_partials_4(%ws_conv_col_294912_s66, %s45, %ws_conv_part_524288_s66, %c1024, %c512, %c288) {kcert.stage = "s66_archived_conv_gemm_2"} : (memref<294912xf32>, memref<1179648xf32>, memref<524288xf32>, index, index, index) -> ()
    func.call @conv_reduce(%ws_conv_part_524288_s66, %s200, %c1024) {kcert.stage = "s66_archived_conv_gemm_3"} : (memref<524288xf32>, memref<50176xf32>, index) -> ()
    func.call @bn_partials_shifted_2(%s200, %ws_bn_3584_a_s67, %ws_bn_3584_b_s67, %c512) {kcert.stage = "s67_archived_bn_stats_0"} : (memref<50176xf32>, memref<3584xf32>, memref<3584xf32>, index) -> ()
    func.call @bn_reduce_shifted_1(%s200, %ws_bn_3584_a_s67, %ws_bn_3584_b_s67, %s203, %s204, %ws_bn_512_var_s67, %s107, %s108, %c512) {kcert.stage = "s67_archived_bn_stats_1"} : (memref<50176xf32>, memref<3584xf32>, memref<3584xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_10(%s200, %s203, %s204, %s46, %s47, %s202, %c50176) {kcert.stage = "s68_archived_bn_apply"} : (memref<50176xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<50176xf32>, index) -> ()
    func.call @conv_im2col_0(%s202, %ws_conv_col_589824_s70, %c589824) {kcert.stage = "s70_archived_conv_gemm_0"} : (memref<50176xf32>, memref<589824xf32>, index) -> ()
    func.call @split_partials_5(%ws_conv_col_589824_s70, %s48, %ws_conv_part_524288_s70, %c1024, %c512, %c576) {kcert.stage = "s70_archived_conv_gemm_1"} : (memref<589824xf32>, memref<2359296xf32>, memref<524288xf32>, index, index, index) -> ()
    func.call @conv_reduce(%ws_conv_part_524288_s70, %s205, %c1024) {kcert.stage = "s70_archived_conv_gemm_2"} : (memref<524288xf32>, memref<50176xf32>, index) -> ()
    func.call @bn_partials_shifted_2(%s205, %ws_bn_3584_a_s71, %ws_bn_3584_b_s71, %c512) {kcert.stage = "s71_archived_bn_stats_0"} : (memref<50176xf32>, memref<3584xf32>, memref<3584xf32>, index) -> ()
    func.call @bn_reduce_shifted_1(%s205, %ws_bn_3584_a_s71, %ws_bn_3584_b_s71, %s208, %s209, %ws_bn_512_var_s71, %s110, %s111, %c512) {kcert.stage = "s71_archived_bn_stats_1"} : (memref<50176xf32>, memref<3584xf32>, memref<3584xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_11(%s205, %s208, %s209, %s49, %s50, %s207, %c50176) {kcert.stage = "s72_archived_bn_apply"} : (memref<50176xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<50176xf32>, index) -> ()
    func.call @conv_im2col_1(%ws_nchw_s197_v2, %ws_conv_col_32768_s73, %c32768) {kcert.stage = "s73_archived_conv_gemm_0"} : (memref<100352xf32>, memref<32768xf32>, index) -> ()
    func.call @split_partials_6(%ws_conv_col_32768_s73, %s51, %ws_conv_part_262144_s73, %c512, %c512, %c64) {kcert.stage = "s73_archived_conv_gemm_1"} : (memref<32768xf32>, memref<131072xf32>, memref<262144xf32>, index, index, index) -> ()
    func.call @conv_reduce_0(%ws_conv_part_262144_s73, %s210, %c1024) {kcert.stage = "s73_archived_conv_gemm_2"} : (memref<262144xf32>, memref<50176xf32>, index) -> ()
    func.call @bn_partials_shifted_2(%s210, %ws_bn_3584_a_s74, %ws_bn_3584_b_s74, %c512) {kcert.stage = "s74_archived_bn_stats_0"} : (memref<50176xf32>, memref<3584xf32>, memref<3584xf32>, index) -> ()
    func.call @bn_reduce_shifted_1(%s210, %ws_bn_3584_a_s74, %ws_bn_3584_b_s74, %s213, %s214, %ws_bn_512_var_s74, %s113, %s114, %c512) {kcert.stage = "s74_archived_bn_stats_1"} : (memref<50176xf32>, memref<3584xf32>, memref<3584xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_12(%s210, %s213, %s214, %s52, %s53, %s207, %c50176) {kcert.stage = "s75_archived_bn_apply"} : (memref<50176xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<50176xf32>, index) -> ()
    func.call @conv_im2col_0(%s207, %ws_conv_col_589824_s78, %c589824) {kcert.stage = "s78_archived_conv_gemm_0"} : (memref<50176xf32>, memref<589824xf32>, index) -> ()
    func.call @split_partials_5(%ws_conv_col_589824_s78, %s54, %ws_conv_part_524288_s78, %c1024, %c512, %c576) {kcert.stage = "s78_archived_conv_gemm_1"} : (memref<589824xf32>, memref<2359296xf32>, memref<524288xf32>, index, index, index) -> ()
    func.call @conv_reduce(%ws_conv_part_524288_s78, %s215, %c1024) {kcert.stage = "s78_archived_conv_gemm_2"} : (memref<524288xf32>, memref<50176xf32>, index) -> ()
    func.call @bn_partials_shifted_2(%s215, %ws_bn_3584_a_s79, %ws_bn_3584_b_s79, %c512) {kcert.stage = "s79_archived_bn_stats_0"} : (memref<50176xf32>, memref<3584xf32>, memref<3584xf32>, index) -> ()
    func.call @bn_reduce_shifted_1(%s215, %ws_bn_3584_a_s79, %ws_bn_3584_b_s79, %s218, %s219, %ws_bn_512_var_s79, %s116, %s117, %c512) {kcert.stage = "s79_archived_bn_stats_1"} : (memref<50176xf32>, memref<3584xf32>, memref<3584xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_10(%s215, %s218, %s219, %s55, %s56, %s217, %c50176) {kcert.stage = "s80_archived_bn_apply"} : (memref<50176xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<50176xf32>, index) -> ()
    func.call @conv_im2col_0(%s217, %ws_conv_col_589824_s82, %c589824) {kcert.stage = "s82_archived_conv_gemm_0"} : (memref<50176xf32>, memref<589824xf32>, index) -> ()
    func.call @split_partials_5(%ws_conv_col_589824_s82, %s57, %ws_conv_part_524288_s82, %c1024, %c512, %c576) {kcert.stage = "s82_archived_conv_gemm_1"} : (memref<589824xf32>, memref<2359296xf32>, memref<524288xf32>, index, index, index) -> ()
    func.call @conv_reduce(%ws_conv_part_524288_s82, %s220, %c1024) {kcert.stage = "s82_archived_conv_gemm_2"} : (memref<524288xf32>, memref<50176xf32>, index) -> ()
    func.call @bn_partials_shifted_2(%s220, %ws_bn_3584_a_s83, %ws_bn_3584_b_s83, %c512) {kcert.stage = "s83_archived_bn_stats_0"} : (memref<50176xf32>, memref<3584xf32>, memref<3584xf32>, index) -> ()
    func.call @bn_reduce_shifted_1(%s220, %ws_bn_3584_a_s83, %ws_bn_3584_b_s83, %s223, %s224, %ws_bn_512_var_s83, %s119, %s120, %c512) {kcert.stage = "s83_archived_bn_stats_1"} : (memref<50176xf32>, memref<3584xf32>, memref<3584xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_13(%s220, %s223, %s224, %s58, %s59, %s207, %s222, %c50176) {kcert.stage = "s84_archived_bn_apply"} : (memref<50176xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<50176xf32>, memref<50176xf32>, index) -> ()
    func.call @pool_0(%s222, %s225, %c2) {kcert.stage = "s87_archived_pool"} : (memref<50176xf32>, memref<1024xf32>, index) -> ()
    func.call @tensor_op_0(%s225, %ws_gemm_pad_a_4096_s88, %c4096) {kcert.stage = "s88_addmm_0"} : (memref<1024xf32>, memref<4096xf32>, index) -> ()
    func.call @l3_addmm(%ws_gemm_pad_a_4096_s88, %s60, %ws_gemm_pad_c_8000_s88, %s61, %c8, %c1000, %c512) {kcert.stage = "s88_addmm_1"} : (memref<4096xf32>, memref<512000xf32>, memref<8000xf32>, memref<1000xf32>, index, index, index) -> ()
    func.call @tensor_op_1(%ws_gemm_pad_c_8000_s88, %s226, %c2000) {kcert.stage = "s88_addmm_2"} : (memref<8000xf32>, memref<2000xf32>, index) -> ()
    return
  }

  func.func @conv2d(%input: memref<301056xf32>, %weight: memref<9408xf32>, %output: memref<1605632xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 50176 : index
    %batch_stride = arith.constant 150528 : index
    %out_length = arith.constant 12544 : index
    %terms = arith.constant 147 : index
    %taps = arith.constant 49 : index
    %kernel_w = arith.constant 7 : index
    %out_w = arith.constant 112 : index
    %stride_h = arith.constant 224 : index
    %step_h = arith.constant 2 : index
    %step_w = arith.constant 2 : index
    %pad_h = arith.constant 3 : index
    %limit_h = arith.constant 226 : index
    %extent_h = arith.constant 224 : index
    %shift_h = arith.constant 221 : index
    %pad_w = arith.constant 3 : index
    %limit_w = arith.constant 226 : index
    %extent_w = arith.constant 224 : index
    %shift_w = arith.constant 221 : index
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
          %scaled_h = arith.muli %oh, %step_h : index
          %padded_h = arith.addi %scaled_h, %kh : index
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
          %x = memref.load %input[%address] : memref<301056xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<9408xf32>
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
        memref.store %sum, %output[%out_index] : memref<1605632xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op(%buf0: memref<1xi64>, %buf1: memref<1xi64>, %buf2: memref<1xi64>, %buf3: memref<1xi64>, %buf4: memref<1xi64>, %buf5: memref<1xi64>, %buf6: memref<1xi64>, %buf7: memref<1xi64>, %buf8: memref<1xi64>, %buf9: memref<1xi64>, %buf10: memref<1xi64>, %buf11: memref<1xi64>, %buf12: memref<1xi64>, %buf13: memref<1xi64>, %buf14: memref<1xi64>, %buf15: memref<1xi64>, %buf16: memref<1xi64>, %buf17: memref<1xi64>, %buf18: memref<1xi64>, %buf19: memref<1xi64>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %scalar0 = arith.constant 1 : i64
    %scalar1 = arith.constant 1 : i64
    %scalar2 = arith.constant 1 : i64
    %scalar3 = arith.constant 1 : i64
    %scalar4 = arith.constant 1 : i64
    %scalar5 = arith.constant 1 : i64
    %scalar6 = arith.constant 1 : i64
    %scalar7 = arith.constant 1 : i64
    %scalar8 = arith.constant 1 : i64
    %scalar9 = arith.constant 1 : i64
    %scalar10 = arith.constant 1 : i64
    %scalar11 = arith.constant 1 : i64
    %scalar12 = arith.constant 1 : i64
    %scalar13 = arith.constant 1 : i64
    %scalar14 = arith.constant 1 : i64
    %scalar15 = arith.constant 1 : i64
    %scalar16 = arith.constant 1 : i64
    %scalar17 = arith.constant 1 : i64
    %scalar18 = arith.constant 1 : i64
    %scalar19 = arith.constant 1 : i64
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
      %x6 = memref.load %buf6[%i] : memref<1xi64>
      %r6 = arith.addi %x6, %scalar6 : i64
      memref.store %r6, %buf6[%i] : memref<1xi64>
      %x7 = memref.load %buf7[%i] : memref<1xi64>
      %r7 = arith.addi %x7, %scalar7 : i64
      memref.store %r7, %buf7[%i] : memref<1xi64>
      %x8 = memref.load %buf8[%i] : memref<1xi64>
      %r8 = arith.addi %x8, %scalar8 : i64
      memref.store %r8, %buf8[%i] : memref<1xi64>
      %x9 = memref.load %buf9[%i] : memref<1xi64>
      %r9 = arith.addi %x9, %scalar9 : i64
      memref.store %r9, %buf9[%i] : memref<1xi64>
      %x10 = memref.load %buf10[%i] : memref<1xi64>
      %r10 = arith.addi %x10, %scalar10 : i64
      memref.store %r10, %buf10[%i] : memref<1xi64>
      %x11 = memref.load %buf11[%i] : memref<1xi64>
      %r11 = arith.addi %x11, %scalar11 : i64
      memref.store %r11, %buf11[%i] : memref<1xi64>
      %x12 = memref.load %buf12[%i] : memref<1xi64>
      %r12 = arith.addi %x12, %scalar12 : i64
      memref.store %r12, %buf12[%i] : memref<1xi64>
      %x13 = memref.load %buf13[%i] : memref<1xi64>
      %r13 = arith.addi %x13, %scalar13 : i64
      memref.store %r13, %buf13[%i] : memref<1xi64>
      %x14 = memref.load %buf14[%i] : memref<1xi64>
      %r14 = arith.addi %x14, %scalar14 : i64
      memref.store %r14, %buf14[%i] : memref<1xi64>
      %x15 = memref.load %buf15[%i] : memref<1xi64>
      %r15 = arith.addi %x15, %scalar15 : i64
      memref.store %r15, %buf15[%i] : memref<1xi64>
      %x16 = memref.load %buf16[%i] : memref<1xi64>
      %r16 = arith.addi %x16, %scalar16 : i64
      memref.store %r16, %buf16[%i] : memref<1xi64>
      %x17 = memref.load %buf17[%i] : memref<1xi64>
      %r17 = arith.addi %x17, %scalar17 : i64
      memref.store %r17, %buf17[%i] : memref<1xi64>
      %x18 = memref.load %buf18[%i] : memref<1xi64>
      %r18 = arith.addi %x18, %scalar18 : i64
      memref.store %r18, %buf18[%i] : memref<1xi64>
      %x19 = memref.load %buf19[%i] : memref<1xi64>
      %r19 = arith.addi %x19, %scalar19 : i64
      memref.store %r19, %buf19[%i] : memref<1xi64>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_partials_shifted(%x: memref<1605632xf32>, %partial: memref<16384xf32>, %partial2: memref<16384xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 12544 : index
    %chw = arith.constant 802816 : index
    %chunk = arith.constant 98 : index
    %chunks = arith.constant 256 : index
    %per_plane = arith.constant 128 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<1605632xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<1605632xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<16384xf32>
        memref.store %t2, %partial2[%out_index] : memref<16384xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted(%x: memref<1605632xf32>, %partial: memref<16384xf32>, %partial2: memref<16384xf32>, %save_mean: memref<64xf32>, %save_invstd: memref<64xf32>, %variance: memref<64xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 256 : index
    %hw = arith.constant 12544 : index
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
        %shift = memref.load %x[%plane] : memref<1605632xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<16384xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<16384xf32>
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
    %fcount = arith.constant 0x46C40000 : f32
    %fdegrees = arith.constant 0x46C3FE00 : f32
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

  func.func @bn_apply(%x: memref<1605632xf32>, %save_mean: memref<64xf32>, %save_invstd: memref<64xf32>, %weight: memref<64xf32>, %bias: memref<64xf32>, %y: memref<1605632xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 12544 : index
    %channels = arith.constant 64 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<1605632xf32>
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
      memref.store %tail0, %y[%i] : memref<1605632xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @pool(%input: memref<1605632xf32>, %output: memref<401408xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %height = arith.constant 112 : index
    %width = arith.constant 112 : index
    %plane = arith.constant 12544 : index
    %outputs = arith.constant 3136 : index
    %inner = arith.constant 3136 : index
    %outer_pitch = arith.constant 12544 : index
    %output_width = arith.constant 56 : index
    %window_width = arith.constant 3 : index
    %window_count = arith.constant 9 : index
    %stride_h = arith.constant 2 : index
    %stride_w = arith.constant 2 : index
    %dilation_h = arith.constant 1 : index
    %dilation_w = arith.constant 1 : index
    %bias_h = arith.constant 111 : index
    %bias_w = arith.constant 111 : index
    %twice_height = arith.constant 224 : index
    %twice_width = arith.constant 224 : index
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
          %loaded = memref.load %input[%address] : memref<1605632xf32>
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
        memref.store %result, %output[%out_index] : memref<401408xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv2d_0(%input: memref<401408xf32>, %weight: memref<36864xf32>, %output: memref<401408xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 3136 : index
    %batch_stride = arith.constant 200704 : index
    %out_length = arith.constant 3136 : index
    %terms = arith.constant 576 : index
    %taps = arith.constant 9 : index
    %kernel_w = arith.constant 3 : index
    %out_w = arith.constant 56 : index
    %stride_h = arith.constant 56 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 56 : index
    %extent_h = arith.constant 56 : index
    %shift_h = arith.constant 55 : index
    %pad_w = arith.constant 1 : index
    %limit_w = arith.constant 56 : index
    %extent_w = arith.constant 56 : index
    %shift_w = arith.constant 55 : index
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
          %x = memref.load %input[%address] : memref<401408xf32>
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
        memref.store %sum, %output[%out_index] : memref<401408xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_0(%x: memref<401408xf32>, %partial: memref<8192xf32>, %partial2: memref<8192xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %chw = arith.constant 200704 : index
    %chunk = arith.constant 49 : index
    %chunks = arith.constant 128 : index
    %per_plane = arith.constant 64 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<401408xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<401408xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<8192xf32>
        memref.store %t2, %partial2[%out_index] : memref<8192xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_0(%x: memref<401408xf32>, %partial: memref<8192xf32>, %partial2: memref<8192xf32>, %save_mean: memref<64xf32>, %save_invstd: memref<64xf32>, %variance: memref<64xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 128 : index
    %hw = arith.constant 3136 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x45C40000 : f32
    %fdegrees = arith.constant 0x45C3F800 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %row_base = arith.muli %channel, %chunks : index
      scf.for %slot = %zero to %one step %one {
        %plane = arith.muli %channel, %hw : index
        %shift = memref.load %x[%plane] : memref<401408xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<8192xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<8192xf32>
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
    %fcount = arith.constant 0x45C40000 : f32
    %fdegrees = arith.constant 0x45C3F800 : f32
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

  func.func @bn_apply_0(%x: memref<401408xf32>, %save_mean: memref<64xf32>, %save_invstd: memref<64xf32>, %weight: memref<64xf32>, %bias: memref<64xf32>, %y: memref<401408xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %channels = arith.constant 64 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<401408xf32>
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
      memref.store %tail0, %y[%i] : memref<401408xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_partials_shifted_1(%x: memref<401408xf32>, %partial: memref<8192xf32>, %partial2: memref<8192xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %chw = arith.constant 200704 : index
    %chunk = arith.constant 49 : index
    %chunks = arith.constant 128 : index
    %per_plane = arith.constant 64 : index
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
        %center = memref.load %x[%plane] : memref<401408xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_a = arith.addi %chunk_address, %k : index
          %p_v = memref.load %x[%p_a] : memref<401408xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<8192xf32>
        memref.store %t2, %partial2[%out_index] : memref<8192xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_1(%x: memref<401408xf32>, %save_mean: memref<64xf32>, %save_invstd: memref<64xf32>, %weight: memref<64xf32>, %bias: memref<64xf32>, %operand0: memref<401408xf32>, %y: memref<401408xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %channels = arith.constant 64 : index
    %k1_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<401408xf32>
      %mean = memref.load %save_mean[%channel] : memref<64xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<64xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<64xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<64xf32>
      %affine = arith.addf %scaled, %b : f32
      %other0 = memref.load %operand0[%i] : memref<401408xf32>
      %tail0 = arith.addf %affine, %other0 : f32
      %t1_r_p = arith.cmpf ole, %tail0, %k1_f0 : f32
      %tail1 = arith.select %t1_r_p, %k1_f0, %tail0 : f32
      memref.store %tail1, %y[%i] : memref<401408xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @to_nhwc(%input: memref<401408xf32>, %nhwc: memref<401408xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %pixels = arith.constant 3136 : index
    %bstride = arith.constant 200704 : index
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
          %x = memref.load %input[%addr] : memref<401408xf32>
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
        memref.store %v, %nhwc[%outidx] : memref<401408xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_pad(%x: memref<401408xf32>, %out: memref<430592xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c58 = arith.constant 58 : index
    %c2 = arith.constant 2 : index
    %c1 = arith.constant 1 : index
    %c57 = arith.constant 57 : index
    %c55 = arith.constant 55 : index
    %c56 = arith.constant 56 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %i32 = arith.index_castui %i : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %c = arith.remui %j, %c64 : index
      %r0 = arith.divui %j, %c64 : index
      %px = arith.remui %r0, %c58 : index
      %r1 = arith.divui %r0, %c58 : index
      %py = arith.remui %r1, %c58 : index
      %r2 = arith.divui %r1, %c58 : index
      %n = arith.remui %r2, %c2 : index
      %loy = arith.cmpi uge, %py, %c1 : index
      %hiy = arith.cmpi ult, %py, %c57 : index
      %iny = arith.andi %loy, %hiy : i1
      %sy = arith.addi %py, %c55 : index
      %cy = arith.remui %sy, %c56 : index
      %lox = arith.cmpi uge, %px, %c1 : index
      %hix = arith.cmpi ult, %px, %c57 : index
      %inx = arith.andi %lox, %hix : i1
      %sx = arith.addi %px, %c55 : index
      %cx = arith.remui %sx, %c56 : index
      %inside = arith.andi %iny, %inx : i1
      %nh = arith.muli %n, %c56 : index
      %ny = arith.addi %nh, %cy : index
      %yw = arith.muli %ny, %c56 : index
      %yx = arith.addi %yw, %cx : index
      %yc = arith.muli %yx, %c64 : index
      %address = arith.addi %yc, %c : index
      %xl = memref.load %x[%address] : memref<401408xf32>
      %xs = arith.select %inside, %xl, %f00000000 : f32
      memref.store %xs, %out[%i] : memref<430592xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_im2col(%x: memref<430592xf32>, %col: memref<958464xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c3 = arith.constant 3 : index
    %c28 = arith.constant 28 : index
    %c2 = arith.constant 2 : index
    %c1 = arith.constant 1 : index
    %c58 = arith.constant 58 : index
    %c64 = arith.constant 64 : index
    %c192 = arith.constant 192 : index
    scf.for %r = %zero to %rows step %one {
      %i32 = arith.index_castui %r : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %th = arith.remui %j, %c3 : index
      %pix = arith.divui %j, %c3 : index
      %ox = arith.remui %pix, %c28 : index
      %r2 = arith.divui %pix, %c28 : index
      %oy = arith.remui %r2, %c28 : index
      %r3 = arith.divui %r2, %c28 : index
      %n = arith.remui %r3, %c2 : index
      %y0 = arith.muli %oy, %c2 : index
      %yd = arith.muli %th, %c1 : index
      %py = arith.addi %y0, %yd : index
      %px = arith.muli %ox, %c2 : index
      %nh = arith.muli %n, %c58 : index
      %ny = arith.addi %nh, %py : index
      %yw = arith.muli %ny, %c58 : index
      %yx = arith.addi %yw, %px : index
      %base = arith.muli %yx, %c64 : index
      %obase = arith.muli %r, %c192 : index
      scf.for %c = %zero to %c192 step %one {
        %address = arith.addi %base, %c : index
        %xl = memref.load %x[%address] : memref<430592xf32>
        %oaddress = arith.addi %obase, %c : index
        memref.store %xl, %col[%oaddress] : memref<958464xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @conv_krsc(%w: memref<73728xf32>, %out: memref<73728xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c9 = arith.constant 9 : index
    scf.for %i = %zero to %count step %one {
      %i32 = arith.index_castui %i : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %c = arith.remui %j, %c64 : index
      %r = arith.divui %j, %c64 : index
      %tap = arith.remui %r, %c9 : index
      %o = arith.divui %r, %c9 : index
      %oi = arith.muli %o, %c64 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c9 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<73728xf32>
      memref.store %wl, %out[%i] : memref<73728xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials(%a: memref<958464xf32>, %b: memref<73728xf32>, %c: memref<1277952xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 576 : index
    %n = arith.constant 128 : index
    %pb = arith.constant 576 : index
    %rb = arith.constant 1664 : index
    %sb = arith.constant 96 : index
    %sa = arith.constant 96 : index
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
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
          %av = memref.load %a[%a_index] : memref<958464xf32>
          %bv = memref.load %b[%b_index] : memref<73728xf32>
          %xab = arith.bitcast %av : f32 to i32
          %xam = arith.andi %xab, %magnitude : i32
          %xan = arith.cmpi ugt, %xam, %infinity : i32
          %xaa = arith.addi %xab, %half : i32
          %xak = arith.andi %xaa, %keep : i32
          %xas = arith.select %xan, %canonical, %xak : i32
          %xa = arith.bitcast %xas : i32 to f32
          %xbb = arith.bitcast %bv : f32 to i32
          %xbm = arith.andi %xbb, %magnitude : i32
          %xbn = arith.cmpi ugt, %xbm, %infinity : i32
          %xba = arith.addi %xbb, %half : i32
          %xbk = arith.andi %xba, %keep : i32
          %xbs = arith.select %xbn, %canonical, %xbk : i32
          %xb = arith.bitcast %xbs : i32 to f32
          %next = math.fma %xa, %xb, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<1277952xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce(%w: memref<1277952xf32>, %out: memref<200704xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c212992 = arith.constant 212992 : index
    %c425984 = arith.constant 425984 : index
    %c638976 = arith.constant 638976 : index
    %c851968 = arith.constant 851968 : index
    %c1064960 = arith.constant 1064960 : index
    scf.for %i = %zero to %count step %one {
      %v0 = memref.load %w[%i] : memref<1277952xf32>
      %q1 = arith.addi %i, %c212992 : index
      %v1 = memref.load %w[%q1] : memref<1277952xf32>
      %s1 = arith.addf %v0, %v1 : f32
      %q2 = arith.addi %i, %c425984 : index
      %v2 = memref.load %w[%q2] : memref<1277952xf32>
      %s2 = arith.addf %s1, %v2 : f32
      %q3 = arith.addi %i, %c638976 : index
      %v3 = memref.load %w[%q3] : memref<1277952xf32>
      %s3 = arith.addf %s2, %v3 : f32
      %q4 = arith.addi %i, %c851968 : index
      %v4 = memref.load %w[%q4] : memref<1277952xf32>
      %s4 = arith.addf %s3, %v4 : f32
      %q5 = arith.addi %i, %c1064960 : index
      %v5 = memref.load %w[%q5] : memref<1277952xf32>
      %s5 = arith.addf %s4, %v5 : f32
      memref.store %s5, %out[%i] : memref<200704xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_stats(%x: memref<200704xf32>, %save_mean: memref<128xf32>, %save_invstd: memref<128xf32>, %variance: memref<128xf32>, %running_mean: memref<128xf32>, %running_var: memref<128xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 784 : index
    %chw = arith.constant 100352 : index
    %channels = arith.constant 128 : index
    %d = arith.constant 1568 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x44C40000 : f32
    %fdegrees = arith.constant 0x44C3E000 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      scf.for %slot = %zero to %one step %one {
        %sum = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %s_kc = arith.muli %k, %channels : index
          %s_a = arith.addi %s_kc, %channel : index
          %s_v = memref.load %x[%s_a] : memref<200704xf32>
          %s_next = arith.addf %acc, %s_v : f32
          scf.yield %s_next : f32
        } {kcert.id = "loop0.0.0"}
        %mean = arith.divf %sum, %fcount : f32
        %sq = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %q_kc = arith.muli %k, %channels : index
          %q_a = arith.addi %q_kc, %channel : index
          %q_v = memref.load %x[%q_a] : memref<200704xf32>
          %q_d = arith.subf %q_v, %mean : f32
          %q_p = arith.mulf %q_d, %q_d : f32
          %q_next = arith.addf %acc, %q_p : f32
          scf.yield %q_next : f32
        } {kcert.id = "loop0.0.1"}
        %var = arith.divf %sq, %fcount : f32
        %shifted = arith.addf %var, %feps : f32
        %root = math.sqrt %shifted : f32
        %invstd = arith.divf %fone, %root : f32
        %slot_index = arith.addi %channel, %slot : index
        memref.store %mean, %save_mean[%slot_index] : memref<128xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<128xf32>
        memref.store %var, %variance[%slot_index] : memref<128xf32>
        %total_var = arith.mulf %var, %fcount : f32
        %unbiased = arith.divf %total_var, %fdegrees : f32
        %old_mean = memref.load %running_mean[%slot_index] : memref<128xf32>
        %kept_mean = arith.mulf %old_mean, %fkeep : f32
        %moved_mean = arith.mulf %mean, %fmomentum : f32
        %new_mean = arith.addf %kept_mean, %moved_mean : f32
        memref.store %new_mean, %running_mean[%slot_index] : memref<128xf32>
        %old_var = memref.load %running_var[%slot_index] : memref<128xf32>
        %kept_var = arith.mulf %old_var, %fkeep : f32
        %moved_var = arith.mulf %unbiased, %fmomentum : f32
        %new_var = arith.addf %kept_var, %moved_var : f32
        memref.store %new_var, %running_var[%slot_index] : memref<128xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @bn_apply_2(%x: memref<200704xf32>, %save_mean: memref<128xf32>, %save_invstd: memref<128xf32>, %weight: memref<128xf32>, %bias: memref<128xf32>, %y: memref<200704xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 784 : index
    %channels = arith.constant 128 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %xv = memref.load %x[%i] : memref<200704xf32>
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
      memref.store %tail0, %y[%i] : memref<200704xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_pad_0(%x: memref<200704xf32>, %out: memref<230400xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c128 = arith.constant 128 : index
    %c30 = arith.constant 30 : index
    %c2 = arith.constant 2 : index
    %c1 = arith.constant 1 : index
    %c29 = arith.constant 29 : index
    %c27 = arith.constant 27 : index
    %c28 = arith.constant 28 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %i32 = arith.index_castui %i : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %c = arith.remui %j, %c128 : index
      %r0 = arith.divui %j, %c128 : index
      %px = arith.remui %r0, %c30 : index
      %r1 = arith.divui %r0, %c30 : index
      %py = arith.remui %r1, %c30 : index
      %r2 = arith.divui %r1, %c30 : index
      %n = arith.remui %r2, %c2 : index
      %loy = arith.cmpi uge, %py, %c1 : index
      %hiy = arith.cmpi ult, %py, %c29 : index
      %iny = arith.andi %loy, %hiy : i1
      %sy = arith.addi %py, %c27 : index
      %cy = arith.remui %sy, %c28 : index
      %lox = arith.cmpi uge, %px, %c1 : index
      %hix = arith.cmpi ult, %px, %c29 : index
      %inx = arith.andi %lox, %hix : i1
      %sx = arith.addi %px, %c27 : index
      %cx = arith.remui %sx, %c28 : index
      %inside = arith.andi %iny, %inx : i1
      %nh = arith.muli %n, %c28 : index
      %ny = arith.addi %nh, %cy : index
      %yw = arith.muli %ny, %c28 : index
      %yx = arith.addi %yw, %cx : index
      %yc = arith.muli %yx, %c128 : index
      %address = arith.addi %yc, %c : index
      %xl = memref.load %x[%address] : memref<200704xf32>
      %xs = arith.select %inside, %xl, %f00000000 : f32
      memref.store %xs, %out[%i] : memref<230400xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_im2col_0(%x: memref<230400xf32>, %col: memref<1916928xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c3 = arith.constant 3 : index
    %c28 = arith.constant 28 : index
    %c2 = arith.constant 2 : index
    %c1 = arith.constant 1 : index
    %c30 = arith.constant 30 : index
    %c128 = arith.constant 128 : index
    %c384 = arith.constant 384 : index
    scf.for %r = %zero to %rows step %one {
      %i32 = arith.index_castui %r : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %th = arith.remui %j, %c3 : index
      %pix = arith.divui %j, %c3 : index
      %ox = arith.remui %pix, %c28 : index
      %r2 = arith.divui %pix, %c28 : index
      %oy = arith.remui %r2, %c28 : index
      %r3 = arith.divui %r2, %c28 : index
      %n = arith.remui %r3, %c2 : index
      %y0 = arith.muli %oy, %c1 : index
      %yd = arith.muli %th, %c1 : index
      %py = arith.addi %y0, %yd : index
      %px = arith.muli %ox, %c1 : index
      %nh = arith.muli %n, %c30 : index
      %ny = arith.addi %nh, %py : index
      %yw = arith.muli %ny, %c30 : index
      %yx = arith.addi %yw, %px : index
      %base = arith.muli %yx, %c128 : index
      %obase = arith.muli %r, %c384 : index
      scf.for %c = %zero to %c384 step %one {
        %address = arith.addi %base, %c : index
        %xl = memref.load %x[%address] : memref<230400xf32>
        %oaddress = arith.addi %obase, %c : index
        memref.store %xl, %col[%oaddress] : memref<1916928xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @conv_krsc_0(%w: memref<147456xf32>, %out: memref<147456xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c128 = arith.constant 128 : index
    %c9 = arith.constant 9 : index
    scf.for %i = %zero to %count step %one {
      %i32 = arith.index_castui %i : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %c = arith.remui %j, %c128 : index
      %r = arith.divui %j, %c128 : index
      %tap = arith.remui %r, %c9 : index
      %o = arith.divui %r, %c9 : index
      %oi = arith.muli %o, %c128 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c9 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<147456xf32>
      memref.store %wl, %out[%i] : memref<147456xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_0(%a: memref<1916928xf32>, %b: memref<147456xf32>, %c: memref<1703936xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 1152 : index
    %n = arith.constant 128 : index
    %pb = arith.constant 1152 : index
    %rb = arith.constant 1664 : index
    %sb = arith.constant 144 : index
    %sa = arith.constant 144 : index
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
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
          %av = memref.load %a[%a_index] : memref<1916928xf32>
          %bv = memref.load %b[%b_index] : memref<147456xf32>
          %xab = arith.bitcast %av : f32 to i32
          %xam = arith.andi %xab, %magnitude : i32
          %xan = arith.cmpi ugt, %xam, %infinity : i32
          %xaa = arith.addi %xab, %half : i32
          %xak = arith.andi %xaa, %keep : i32
          %xas = arith.select %xan, %canonical, %xak : i32
          %xa = arith.bitcast %xas : i32 to f32
          %xbb = arith.bitcast %bv : f32 to i32
          %xbm = arith.andi %xbb, %magnitude : i32
          %xbn = arith.cmpi ugt, %xbm, %infinity : i32
          %xba = arith.addi %xbb, %half : i32
          %xbk = arith.andi %xba, %keep : i32
          %xbs = arith.select %xbn, %canonical, %xbk : i32
          %xb = arith.bitcast %xbs : i32 to f32
          %next = math.fma %xa, %xb, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<1703936xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce_0(%w: memref<1703936xf32>, %out: memref<200704xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c212992 = arith.constant 212992 : index
    %c425984 = arith.constant 425984 : index
    %c638976 = arith.constant 638976 : index
    %c851968 = arith.constant 851968 : index
    %c1064960 = arith.constant 1064960 : index
    %c1277952 = arith.constant 1277952 : index
    %c1490944 = arith.constant 1490944 : index
    scf.for %i = %zero to %count step %one {
      %v0 = memref.load %w[%i] : memref<1703936xf32>
      %q1 = arith.addi %i, %c212992 : index
      %v1 = memref.load %w[%q1] : memref<1703936xf32>
      %s1 = arith.addf %v0, %v1 : f32
      %q2 = arith.addi %i, %c425984 : index
      %v2 = memref.load %w[%q2] : memref<1703936xf32>
      %s2 = arith.addf %s1, %v2 : f32
      %q3 = arith.addi %i, %c638976 : index
      %v3 = memref.load %w[%q3] : memref<1703936xf32>
      %s3 = arith.addf %s2, %v3 : f32
      %q4 = arith.addi %i, %c851968 : index
      %v4 = memref.load %w[%q4] : memref<1703936xf32>
      %s4 = arith.addf %s3, %v4 : f32
      %q5 = arith.addi %i, %c1064960 : index
      %v5 = memref.load %w[%q5] : memref<1703936xf32>
      %s5 = arith.addf %s4, %v5 : f32
      %q6 = arith.addi %i, %c1277952 : index
      %v6 = memref.load %w[%q6] : memref<1703936xf32>
      %s6 = arith.addf %s5, %v6 : f32
      %q7 = arith.addi %i, %c1490944 : index
      %v7 = memref.load %w[%q7] : memref<1703936xf32>
      %s7 = arith.addf %s6, %v7 : f32
      memref.store %s7, %out[%i] : memref<200704xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_apply_3(%x: memref<200704xf32>, %save_mean: memref<128xf32>, %save_invstd: memref<128xf32>, %weight: memref<128xf32>, %bias: memref<128xf32>, %y: memref<200704xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 784 : index
    %channels = arith.constant 128 : index
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %xv = memref.load %x[%i] : memref<200704xf32>
      %mean = memref.load %save_mean[%channel] : memref<128xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<128xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<128xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<128xf32>
      %affine = arith.addf %scaled, %b : f32
      memref.store %affine, %y[%i] : memref<200704xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_im2col_1(%x: memref<401408xf32>, %col: memref<100352xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c28 = arith.constant 28 : index
    %c2 = arith.constant 2 : index
    %c56 = arith.constant 56 : index
    %c64 = arith.constant 64 : index
    scf.for %r = %zero to %rows step %one {
      %i32 = arith.index_castui %r : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %th = arith.remui %j, %c1 : index
      %pix = arith.divui %j, %c1 : index
      %ox = arith.remui %pix, %c28 : index
      %r2 = arith.divui %pix, %c28 : index
      %oy = arith.remui %r2, %c28 : index
      %r3 = arith.divui %r2, %c28 : index
      %n = arith.remui %r3, %c2 : index
      %y0 = arith.muli %oy, %c2 : index
      %yd = arith.muli %th, %c1 : index
      %py = arith.addi %y0, %yd : index
      %px = arith.muli %ox, %c2 : index
      %nh = arith.muli %n, %c56 : index
      %ny = arith.addi %nh, %py : index
      %yw = arith.muli %ny, %c56 : index
      %yx = arith.addi %yw, %px : index
      %base = arith.muli %yx, %c64 : index
      %obase = arith.muli %r, %c64 : index
      scf.for %c = %zero to %c64 step %one {
        %address = arith.addi %base, %c : index
        %xl = memref.load %x[%address] : memref<401408xf32>
        %oaddress = arith.addi %obase, %c : index
        memref.store %xl, %col[%oaddress] : memref<100352xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @conv_nhwc_gemm(%a: memref<100352xf32>, %b: memref<8192xf32>, %c: memref<200704xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 64 : index
    %n = arith.constant 128 : index
    %pb = arith.constant 64 : index
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<100352xf32>
          %bv = memref.load %b[%b_index] : memref<8192xf32>
          %arb = arith.bitcast %av : f32 to i32
          %arm = arith.andi %arb, %magnitude : i32
          %arn = arith.cmpi ugt, %arm, %infinity : i32
          %ara = arith.addi %arb, %half : i32
          %ark = arith.andi %ara, %keep : i32
          %ars = arith.select %arn, %canonical, %ark : i32
          %ar = arith.bitcast %ars : i32 to f32
          %brb = arith.bitcast %bv : f32 to i32
          %brm = arith.andi %brb, %magnitude : i32
          %brn = arith.cmpi ugt, %brm, %infinity : i32
          %bra = arith.addi %brb, %half : i32
          %brk = arith.andi %bra, %keep : i32
          %brs = arith.select %brn, %canonical, %brk : i32
          %br = arith.bitcast %brs : i32 to f32
          %next = math.fma %ar, %br, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<200704xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_4(%x: memref<200704xf32>, %save_mean: memref<128xf32>, %save_invstd: memref<128xf32>, %weight: memref<128xf32>, %bias: memref<128xf32>, %y: memref<200704xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 784 : index
    %channels = arith.constant 128 : index
    %k1_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %xv = memref.load %x[%i] : memref<200704xf32>
      %mean = memref.load %save_mean[%channel] : memref<128xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<128xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<128xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<128xf32>
      %affine = arith.addf %scaled, %b : f32
      %other0 = memref.load %y[%i] : memref<200704xf32>
      %tail0 = arith.addf %other0, %affine : f32
      %t1_r_p = arith.cmpf ole, %tail0, %k1_f0 : f32
      %tail1 = arith.select %t1_r_p, %k1_f0, %tail0 : f32
      memref.store %tail1, %y[%i] : memref<200704xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_apply_5(%x: memref<200704xf32>, %save_mean: memref<128xf32>, %save_invstd: memref<128xf32>, %weight: memref<128xf32>, %bias: memref<128xf32>, %operand0: memref<200704xf32>, %y: memref<200704xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 784 : index
    %channels = arith.constant 128 : index
    %k1_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %xv = memref.load %x[%i] : memref<200704xf32>
      %mean = memref.load %save_mean[%channel] : memref<128xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<128xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<128xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<128xf32>
      %affine = arith.addf %scaled, %b : f32
      %other0 = memref.load %operand0[%i] : memref<200704xf32>
      %tail0 = arith.addf %affine, %other0 : f32
      %t1_r_p = arith.cmpf ole, %tail0, %k1_f0 : f32
      %tail1 = arith.select %t1_r_p, %k1_f0, %tail0 : f32
      memref.store %tail1, %y[%i] : memref<200704xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_im2col_2(%x: memref<230400xf32>, %col: memref<589824xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c3 = arith.constant 3 : index
    %c14 = arith.constant 14 : index
    %c2 = arith.constant 2 : index
    %c1 = arith.constant 1 : index
    %c30 = arith.constant 30 : index
    %c128 = arith.constant 128 : index
    %c384 = arith.constant 384 : index
    scf.for %r = %zero to %rows step %one {
      %i32 = arith.index_castui %r : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %th = arith.remui %j, %c3 : index
      %pix = arith.divui %j, %c3 : index
      %ox = arith.remui %pix, %c14 : index
      %r2 = arith.divui %pix, %c14 : index
      %oy = arith.remui %r2, %c14 : index
      %r3 = arith.divui %r2, %c14 : index
      %n = arith.remui %r3, %c2 : index
      %y0 = arith.muli %oy, %c2 : index
      %yd = arith.muli %th, %c1 : index
      %py = arith.addi %y0, %yd : index
      %px = arith.muli %ox, %c2 : index
      %nh = arith.muli %n, %c30 : index
      %ny = arith.addi %nh, %py : index
      %yw = arith.muli %ny, %c30 : index
      %yx = arith.addi %yw, %px : index
      %base = arith.muli %yx, %c128 : index
      %obase = arith.muli %r, %c384 : index
      scf.for %c = %zero to %c384 step %one {
        %address = arith.addi %base, %c : index
        %xl = memref.load %x[%address] : memref<230400xf32>
        %oaddress = arith.addi %obase, %c : index
        memref.store %xl, %col[%oaddress] : memref<589824xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @conv_krsc_1(%w: memref<294912xf32>, %out: memref<294912xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c128 = arith.constant 128 : index
    %c9 = arith.constant 9 : index
    scf.for %i = %zero to %count step %one {
      %i32 = arith.index_castui %i : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %c = arith.remui %j, %c128 : index
      %r = arith.divui %j, %c128 : index
      %tap = arith.remui %r, %c9 : index
      %o = arith.divui %r, %c9 : index
      %oi = arith.muli %o, %c128 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c9 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<294912xf32>
      memref.store %wl, %out[%i] : memref<294912xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_1(%a: memref<589824xf32>, %b: memref<294912xf32>, %c: memref<1048576xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 1152 : index
    %n = arith.constant 256 : index
    %pb = arith.constant 1152 : index
    %rb = arith.constant 512 : index
    %sb = arith.constant 144 : index
    %sa = arith.constant 144 : index
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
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
          %av = memref.load %a[%a_index] : memref<589824xf32>
          %bv = memref.load %b[%b_index] : memref<294912xf32>
          %xab = arith.bitcast %av : f32 to i32
          %xam = arith.andi %xab, %magnitude : i32
          %xan = arith.cmpi ugt, %xam, %infinity : i32
          %xaa = arith.addi %xab, %half : i32
          %xak = arith.andi %xaa, %keep : i32
          %xas = arith.select %xan, %canonical, %xak : i32
          %xa = arith.bitcast %xas : i32 to f32
          %xbb = arith.bitcast %bv : f32 to i32
          %xbm = arith.andi %xbb, %magnitude : i32
          %xbn = arith.cmpi ugt, %xbm, %infinity : i32
          %xba = arith.addi %xbb, %half : i32
          %xbk = arith.andi %xba, %keep : i32
          %xbs = arith.select %xbn, %canonical, %xbk : i32
          %xb = arith.bitcast %xbs : i32 to f32
          %next = math.fma %xa, %xb, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<1048576xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce_1(%w: memref<1048576xf32>, %out: memref<100352xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c131072 = arith.constant 131072 : index
    %c262144 = arith.constant 262144 : index
    %c393216 = arith.constant 393216 : index
    %c524288 = arith.constant 524288 : index
    %c655360 = arith.constant 655360 : index
    %c786432 = arith.constant 786432 : index
    %c917504 = arith.constant 917504 : index
    scf.for %i = %zero to %count step %one {
      %v0 = memref.load %w[%i] : memref<1048576xf32>
      %q1 = arith.addi %i, %c131072 : index
      %v1 = memref.load %w[%q1] : memref<1048576xf32>
      %s1 = arith.addf %v0, %v1 : f32
      %q2 = arith.addi %i, %c262144 : index
      %v2 = memref.load %w[%q2] : memref<1048576xf32>
      %s2 = arith.addf %s1, %v2 : f32
      %q3 = arith.addi %i, %c393216 : index
      %v3 = memref.load %w[%q3] : memref<1048576xf32>
      %s3 = arith.addf %s2, %v3 : f32
      %q4 = arith.addi %i, %c524288 : index
      %v4 = memref.load %w[%q4] : memref<1048576xf32>
      %s4 = arith.addf %s3, %v4 : f32
      %q5 = arith.addi %i, %c655360 : index
      %v5 = memref.load %w[%q5] : memref<1048576xf32>
      %s5 = arith.addf %s4, %v5 : f32
      %q6 = arith.addi %i, %c786432 : index
      %v6 = memref.load %w[%q6] : memref<1048576xf32>
      %s6 = arith.addf %s5, %v6 : f32
      %q7 = arith.addi %i, %c917504 : index
      %v7 = memref.load %w[%q7] : memref<1048576xf32>
      %s7 = arith.addf %s6, %v7 : f32
      memref.store %s7, %out[%i] : memref<100352xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_stats_0(%x: memref<100352xf32>, %save_mean: memref<256xf32>, %save_invstd: memref<256xf32>, %variance: memref<256xf32>, %running_mean: memref<256xf32>, %running_var: memref<256xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 196 : index
    %chw = arith.constant 50176 : index
    %channels = arith.constant 256 : index
    %d = arith.constant 392 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x43C40000 : f32
    %fdegrees = arith.constant 0x43C38000 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      scf.for %slot = %zero to %one step %one {
        %sum = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %s_kc = arith.muli %k, %channels : index
          %s_a = arith.addi %s_kc, %channel : index
          %s_v = memref.load %x[%s_a] : memref<100352xf32>
          %s_next = arith.addf %acc, %s_v : f32
          scf.yield %s_next : f32
        } {kcert.id = "loop0.0.0"}
        %mean = arith.divf %sum, %fcount : f32
        %sq = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %q_kc = arith.muli %k, %channels : index
          %q_a = arith.addi %q_kc, %channel : index
          %q_v = memref.load %x[%q_a] : memref<100352xf32>
          %q_d = arith.subf %q_v, %mean : f32
          %q_p = arith.mulf %q_d, %q_d : f32
          %q_next = arith.addf %acc, %q_p : f32
          scf.yield %q_next : f32
        } {kcert.id = "loop0.0.1"}
        %var = arith.divf %sq, %fcount : f32
        %shifted = arith.addf %var, %feps : f32
        %root = math.sqrt %shifted : f32
        %invstd = arith.divf %fone, %root : f32
        %slot_index = arith.addi %channel, %slot : index
        memref.store %mean, %save_mean[%slot_index] : memref<256xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<256xf32>
        memref.store %var, %variance[%slot_index] : memref<256xf32>
        %total_var = arith.mulf %var, %fcount : f32
        %unbiased = arith.divf %total_var, %fdegrees : f32
        %old_mean = memref.load %running_mean[%slot_index] : memref<256xf32>
        %kept_mean = arith.mulf %old_mean, %fkeep : f32
        %moved_mean = arith.mulf %mean, %fmomentum : f32
        %new_mean = arith.addf %kept_mean, %moved_mean : f32
        memref.store %new_mean, %running_mean[%slot_index] : memref<256xf32>
        %old_var = memref.load %running_var[%slot_index] : memref<256xf32>
        %kept_var = arith.mulf %old_var, %fkeep : f32
        %moved_var = arith.mulf %unbiased, %fmomentum : f32
        %new_var = arith.addf %kept_var, %moved_var : f32
        memref.store %new_var, %running_var[%slot_index] : memref<256xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @bn_apply_6(%x: memref<100352xf32>, %save_mean: memref<256xf32>, %save_invstd: memref<256xf32>, %weight: memref<256xf32>, %bias: memref<256xf32>, %y: memref<100352xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 196 : index
    %channels = arith.constant 256 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %xv = memref.load %x[%i] : memref<100352xf32>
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
      memref.store %tail0, %y[%i] : memref<100352xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_pad_1(%x: memref<100352xf32>, %out: memref<131072xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c256 = arith.constant 256 : index
    %c16 = arith.constant 16 : index
    %c2 = arith.constant 2 : index
    %c1 = arith.constant 1 : index
    %c15 = arith.constant 15 : index
    %c13 = arith.constant 13 : index
    %c14 = arith.constant 14 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %i32 = arith.index_castui %i : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %c = arith.remui %j, %c256 : index
      %r0 = arith.divui %j, %c256 : index
      %px = arith.remui %r0, %c16 : index
      %r1 = arith.divui %r0, %c16 : index
      %py = arith.remui %r1, %c16 : index
      %r2 = arith.divui %r1, %c16 : index
      %n = arith.remui %r2, %c2 : index
      %loy = arith.cmpi uge, %py, %c1 : index
      %hiy = arith.cmpi ult, %py, %c15 : index
      %iny = arith.andi %loy, %hiy : i1
      %sy = arith.addi %py, %c13 : index
      %cy = arith.remui %sy, %c14 : index
      %lox = arith.cmpi uge, %px, %c1 : index
      %hix = arith.cmpi ult, %px, %c15 : index
      %inx = arith.andi %lox, %hix : i1
      %sx = arith.addi %px, %c13 : index
      %cx = arith.remui %sx, %c14 : index
      %inside = arith.andi %iny, %inx : i1
      %nh = arith.muli %n, %c14 : index
      %ny = arith.addi %nh, %cy : index
      %yw = arith.muli %ny, %c14 : index
      %yx = arith.addi %yw, %cx : index
      %yc = arith.muli %yx, %c256 : index
      %address = arith.addi %yc, %c : index
      %xl = memref.load %x[%address] : memref<100352xf32>
      %xs = arith.select %inside, %xl, %f00000000 : f32
      memref.store %xs, %out[%i] : memref<131072xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_im2col_3(%x: memref<131072xf32>, %col: memref<1179648xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c3 = arith.constant 3 : index
    %c14 = arith.constant 14 : index
    %c2 = arith.constant 2 : index
    %c1 = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    %c256 = arith.constant 256 : index
    %c768 = arith.constant 768 : index
    scf.for %r = %zero to %rows step %one {
      %i32 = arith.index_castui %r : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %th = arith.remui %j, %c3 : index
      %pix = arith.divui %j, %c3 : index
      %ox = arith.remui %pix, %c14 : index
      %r2 = arith.divui %pix, %c14 : index
      %oy = arith.remui %r2, %c14 : index
      %r3 = arith.divui %r2, %c14 : index
      %n = arith.remui %r3, %c2 : index
      %y0 = arith.muli %oy, %c1 : index
      %yd = arith.muli %th, %c1 : index
      %py = arith.addi %y0, %yd : index
      %px = arith.muli %ox, %c1 : index
      %nh = arith.muli %n, %c16 : index
      %ny = arith.addi %nh, %py : index
      %yw = arith.muli %ny, %c16 : index
      %yx = arith.addi %yw, %px : index
      %base = arith.muli %yx, %c256 : index
      %obase = arith.muli %r, %c768 : index
      scf.for %c = %zero to %c768 step %one {
        %address = arith.addi %base, %c : index
        %xl = memref.load %x[%address] : memref<131072xf32>
        %oaddress = arith.addi %obase, %c : index
        memref.store %xl, %col[%oaddress] : memref<1179648xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @conv_krsc_2(%w: memref<589824xf32>, %out: memref<589824xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c256 = arith.constant 256 : index
    %c9 = arith.constant 9 : index
    scf.for %i = %zero to %count step %one {
      %i32 = arith.index_castui %i : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %c = arith.remui %j, %c256 : index
      %r = arith.divui %j, %c256 : index
      %tap = arith.remui %r, %c9 : index
      %o = arith.divui %r, %c9 : index
      %oi = arith.muli %o, %c256 : index
      %oc = arith.addi %oi, %c : index
      %ot = arith.muli %oc, %c9 : index
      %address = arith.addi %ot, %tap : index
      %wl = memref.load %w[%address] : memref<589824xf32>
      memref.store %wl, %out[%i] : memref<589824xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_2(%a: memref<1179648xf32>, %b: memref<589824xf32>, %c: memref<1048576xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 2304 : index
    %n = arith.constant 256 : index
    %pb = arith.constant 2304 : index
    %rb = arith.constant 512 : index
    %sb = arith.constant 288 : index
    %sa = arith.constant 288 : index
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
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
          %av = memref.load %a[%a_index] : memref<1179648xf32>
          %bv = memref.load %b[%b_index] : memref<589824xf32>
          %xab = arith.bitcast %av : f32 to i32
          %xam = arith.andi %xab, %magnitude : i32
          %xan = arith.cmpi ugt, %xam, %infinity : i32
          %xaa = arith.addi %xab, %half : i32
          %xak = arith.andi %xaa, %keep : i32
          %xas = arith.select %xan, %canonical, %xak : i32
          %xa = arith.bitcast %xas : i32 to f32
          %xbb = arith.bitcast %bv : f32 to i32
          %xbm = arith.andi %xbb, %magnitude : i32
          %xbn = arith.cmpi ugt, %xbm, %infinity : i32
          %xba = arith.addi %xbb, %half : i32
          %xbk = arith.andi %xba, %keep : i32
          %xbs = arith.select %xbn, %canonical, %xbk : i32
          %xb = arith.bitcast %xbs : i32 to f32
          %next = math.fma %xa, %xb, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<1048576xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_7(%x: memref<100352xf32>, %save_mean: memref<256xf32>, %save_invstd: memref<256xf32>, %weight: memref<256xf32>, %bias: memref<256xf32>, %y: memref<100352xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 196 : index
    %channels = arith.constant 256 : index
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %xv = memref.load %x[%i] : memref<100352xf32>
      %mean = memref.load %save_mean[%channel] : memref<256xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<256xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<256xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<256xf32>
      %affine = arith.addf %scaled, %b : f32
      memref.store %affine, %y[%i] : memref<100352xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_nhwc_im2col_4(%x: memref<200704xf32>, %col: memref<65536xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1 = arith.constant 1 : index
    %c14 = arith.constant 14 : index
    %c2 = arith.constant 2 : index
    %c28 = arith.constant 28 : index
    %c128 = arith.constant 128 : index
    scf.for %r = %zero to %rows step %one {
      %i32 = arith.index_castui %r : index to i32
      %j = arith.index_castui %i32 : i32 to index
      %th = arith.remui %j, %c1 : index
      %pix = arith.divui %j, %c1 : index
      %ox = arith.remui %pix, %c14 : index
      %r2 = arith.divui %pix, %c14 : index
      %oy = arith.remui %r2, %c14 : index
      %r3 = arith.divui %r2, %c14 : index
      %n = arith.remui %r3, %c2 : index
      %y0 = arith.muli %oy, %c2 : index
      %yd = arith.muli %th, %c1 : index
      %py = arith.addi %y0, %yd : index
      %px = arith.muli %ox, %c2 : index
      %nh = arith.muli %n, %c28 : index
      %ny = arith.addi %nh, %py : index
      %yw = arith.muli %ny, %c28 : index
      %yx = arith.addi %yw, %px : index
      %base = arith.muli %yx, %c128 : index
      %obase = arith.muli %r, %c128 : index
      scf.for %c = %zero to %c128 step %one {
        %address = arith.addi %base, %c : index
        %xl = memref.load %x[%address] : memref<200704xf32>
        %oaddress = arith.addi %obase, %c : index
        memref.store %xl, %col[%oaddress] : memref<65536xf32>
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @split_partials_3(%a: memref<65536xf32>, %b: memref<32768xf32>, %c: memref<262144xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 128 : index
    %n = arith.constant 256 : index
    %pb = arith.constant 128 : index
    %rb = arith.constant 512 : index
    %sb = arith.constant 64 : index
    %sa = arith.constant 64 : index
    %magnitude = arith.constant 2147483647 : i32
    %infinity = arith.constant 2139095040 : i32
    %half = arith.constant 4096 : i32
    %keep = arith.constant -8192 : i32
    %canonical = arith.constant 2143289344 : i32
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
          %av = memref.load %a[%a_index] : memref<65536xf32>
          %bv = memref.load %b[%b_index] : memref<32768xf32>
          %xab = arith.bitcast %av : f32 to i32
          %xam = arith.andi %xab, %magnitude : i32
          %xan = arith.cmpi ugt, %xam, %infinity : i32
          %xaa = arith.addi %xab, %half : i32
          %xak = arith.andi %xaa, %keep : i32
          %xas = arith.select %xan, %canonical, %xak : i32
          %xa = arith.bitcast %xas : i32 to f32
          %xbb = arith.bitcast %bv : f32 to i32
          %xbm = arith.andi %xbb, %magnitude : i32
          %xbn = arith.cmpi ugt, %xbm, %infinity : i32
          %xba = arith.addi %xbb, %half : i32
          %xbk = arith.andi %xba, %keep : i32
          %xbs = arith.select %xbn, %canonical, %xbk : i32
          %xb = arith.bitcast %xbs : i32 to f32
          %next = math.fma %xa, %xb, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<262144xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_nhwc_reduce_2(%w: memref<262144xf32>, %out: memref<100352xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c131072 = arith.constant 131072 : index
    scf.for %i = %zero to %count step %one {
      %v0 = memref.load %w[%i] : memref<262144xf32>
      %q1 = arith.addi %i, %c131072 : index
      %v1 = memref.load %w[%q1] : memref<262144xf32>
      %s1 = arith.addf %v0, %v1 : f32
      memref.store %s1, %out[%i] : memref<100352xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_apply_8(%x: memref<100352xf32>, %save_mean: memref<256xf32>, %save_invstd: memref<256xf32>, %weight: memref<256xf32>, %bias: memref<256xf32>, %y: memref<100352xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 196 : index
    %channels = arith.constant 256 : index
    %k1_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %xv = memref.load %x[%i] : memref<100352xf32>
      %mean = memref.load %save_mean[%channel] : memref<256xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<256xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<256xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<256xf32>
      %affine = arith.addf %scaled, %b : f32
      %other0 = memref.load %y[%i] : memref<100352xf32>
      %tail0 = arith.addf %other0, %affine : f32
      %t1_r_p = arith.cmpf ole, %tail0, %k1_f0 : f32
      %tail1 = arith.select %t1_r_p, %k1_f0, %tail0 : f32
      memref.store %tail1, %y[%i] : memref<100352xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_apply_9(%x: memref<100352xf32>, %save_mean: memref<256xf32>, %save_invstd: memref<256xf32>, %weight: memref<256xf32>, %bias: memref<256xf32>, %operand0: memref<100352xf32>, %y: memref<100352xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 196 : index
    %channels = arith.constant 256 : index
    %k1_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %xv = memref.load %x[%i] : memref<100352xf32>
      %mean = memref.load %save_mean[%channel] : memref<256xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<256xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<256xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<256xf32>
      %affine = arith.addf %scaled, %b : f32
      %other0 = memref.load %operand0[%i] : memref<100352xf32>
      %tail0 = arith.addf %affine, %other0 : f32
      %t1_r_p = arith.cmpf ole, %tail0, %k1_f0 : f32
      %tail1 = arith.select %t1_r_p, %k1_f0, %tail0 : f32
      memref.store %tail1, %y[%i] : memref<100352xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @nhwc_to_nchw(%src: memref<100352xf32>, %dst: memref<100352xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %plane = arith.constant 196 : index
    %channels = arith.constant 256 : index
    scf.for %i = %zero to %count step %one {
      %pix = arith.remui %i, %plane : index
      %r1 = arith.divui %i, %plane : index
      %ch = arith.remui %r1, %channels : index
      %batch = arith.divui %r1, %channels : index
      %bp = arith.muli %batch, %plane : index
      %p_all = arith.addi %bp, %pix : index
      %pc = arith.muli %p_all, %channels : index
      %s_idx = arith.addi %pc, %ch : index
      %v = memref.load %src[%s_idx] : memref<100352xf32>
      memref.store %v, %dst[%i] : memref<100352xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_im2col(%input: memref<100352xf32>, %output: memref<294912xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c49 = arith.constant 49 : index
    %c2 = arith.constant 2 : index
    %c2304 = arith.constant 2304 : index
    %c7 = arith.constant 7 : index
    %c9 = arith.constant 9 : index
    %c3 = arith.constant 3 : index
    %c1 = arith.constant 1 : index
    %c15 = arith.constant 15 : index
    %c13 = arith.constant 13 : index
    %c14 = arith.constant 14 : index
    %c50176 = arith.constant 50176 : index
    %c196 = arith.constant 196 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %k = arith.remui %i, %c2304 : index
      %bp = arith.divui %i, %c2304 : index
      %bq = arith.divui %bp, %c49 : index
      %b = arith.remui %bq, %c2 : index
      %p = arith.remui %bp, %c49 : index
      %oh = arith.divui %p, %c7 : index
      %ow = arith.remui %p, %c7 : index
      %icl = arith.divui %k, %c9 : index
      %tap = arith.remui %k, %c9 : index
      %kh = arith.divui %tap, %c3 : index
      %kw = arith.remui %tap, %c3 : index
      %so_h = arith.muli %oh, %c2 : index
      %pc_h = arith.addi %so_h, %kh : index
      %lo_h = arith.cmpi uge, %pc_h, %c1 : index
      %hi_h = arith.cmpi ult, %pc_h, %c15 : index
      %in_h = arith.andi %lo_h, %hi_h : i1
      %sh_h = arith.addi %pc_h, %c13 : index
      %ic_h = arith.remui %sh_h, %c14 : index
      %so_w = arith.muli %ow, %c2 : index
      %pc_w = arith.addi %so_w, %kw : index
      %lo_w = arith.cmpi uge, %pc_w, %c1 : index
      %hi_w = arith.cmpi ult, %pc_w, %c15 : index
      %in_w = arith.andi %lo_w, %hi_w : i1
      %sh_w = arith.addi %pc_w, %c13 : index
      %ic_w = arith.remui %sh_w, %c14 : index
      %inside = arith.andi %in_h, %in_w : i1
      %bb = arith.muli %b, %c50176 : index
      %chan = arith.muli %icl, %c196 : index
      %rowo = arith.muli %ic_h, %c14 : index
      %a0 = arith.addi %bb, %chan : index
      %a1 = arith.addi %a0, %rowo : index
      %address = arith.addi %a1, %ic_w : index
      %xl = memref.load %input[%address] : memref<100352xf32>
      %x = arith.select %inside, %xl, %f00000000 : f32
      memref.store %x, %output[%i] : memref<294912xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_4(%a: memref<294912xf32>, %b: memref<1179648xf32>, %c: memref<524288xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 2304 : index
    %n = arith.constant 512 : index
    %pb = arith.constant 2304 : index
    %rb = arith.constant 128 : index
    %sb = arith.constant 288 : index
    %sa = arith.constant 288 : index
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
          %av = memref.load %a[%a_index] : memref<294912xf32>
          %bv = memref.load %b[%b_index] : memref<1179648xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<524288xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_reduce(%w: memref<524288xf32>, %out: memref<50176xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c512 = arith.constant 512 : index
    %c49 = arith.constant 49 : index
    %c65536 = arith.constant 65536 : index
    %c8 = arith.constant 8 : index
    scf.for %r = %zero to %rows step %one {
      %channel = arith.remui %r, %c512 : index
      %b = arith.divui %r, %c512 : index
      %bp0 = arith.muli %b, %c49 : index
      %obase = arith.muli %r, %c49 : index
      scf.for %p = %zero to %c49 step %one {
        %bp = arith.addi %bp0, %p : index
        %s0 = arith.muli %bp, %c512 : index
        %src = arith.addi %s0, %channel : index
        %total = scf.for %q = %zero to %c8 step %one iter_args(%acc = %f00000000) -> (f32) {
          %qo = arith.muli %q, %c65536 : index
          %qi = arith.addi %qo, %src : index
          %x = memref.load %w[%qi] : memref<524288xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %total, %out[%oidx] : memref<50176xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_2(%x: memref<50176xf32>, %partial: memref<3584xf32>, %partial2: memref<3584xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 49 : index
    %chw = arith.constant 25088 : index
    %chunk = arith.constant 14 : index
    %chunks = arith.constant 7 : index
    %per_plane = arith.constant 3 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      %out_base = arith.muli %channel, %chunks : index
      scf.for %s = %zero to %chunks step %one {
        %chunk_base = arith.muli %s, %chunk : index
        %center = memref.load %x[%plane] : memref<50176xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_n = arith.divui %p_k, %hw : index
          %p_r = arith.remui %p_k, %hw : index
          %p_nb = arith.muli %p_n, %chw : index
          %p_pb = arith.addi %p_nb, %plane : index
          %p_a = arith.addi %p_pb, %p_r : index
          %p_v = memref.load %x[%p_a] : memref<50176xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<3584xf32>
        memref.store %t2, %partial2[%out_index] : memref<3584xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_1(%x: memref<50176xf32>, %partial: memref<3584xf32>, %partial2: memref<3584xf32>, %save_mean: memref<512xf32>, %save_invstd: memref<512xf32>, %variance: memref<512xf32>, %running_mean: memref<512xf32>, %running_var: memref<512xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 7 : index
    %hw = arith.constant 49 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x42C40000 : f32
    %fdegrees = arith.constant 0x42C20000 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %row_base = arith.muli %channel, %chunks : index
      scf.for %slot = %zero to %one step %one {
        %plane = arith.muli %channel, %hw : index
        %shift = memref.load %x[%plane] : memref<50176xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<3584xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<3584xf32>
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
        memref.store %mean, %save_mean[%slot_index] : memref<512xf32>
        memref.store %invstd, %save_invstd[%slot_index] : memref<512xf32>
        memref.store %var, %variance[%slot_index] : memref<512xf32>
        %total_var = arith.mulf %var, %fcount : f32
        %unbiased = arith.divf %total_var, %fdegrees : f32
        %old_mean = memref.load %running_mean[%slot_index] : memref<512xf32>
        %kept_mean = arith.mulf %old_mean, %fkeep : f32
        %moved_mean = arith.mulf %mean, %fmomentum : f32
        %new_mean = arith.addf %kept_mean, %moved_mean : f32
        memref.store %new_mean, %running_mean[%slot_index] : memref<512xf32>
        %old_var = memref.load %running_var[%slot_index] : memref<512xf32>
        %kept_var = arith.mulf %old_var, %fkeep : f32
        %moved_var = arith.mulf %unbiased, %fmomentum : f32
        %new_var = arith.addf %kept_var, %moved_var : f32
        memref.store %new_var, %running_var[%slot_index] : memref<512xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_10(%x: memref<50176xf32>, %save_mean: memref<512xf32>, %save_invstd: memref<512xf32>, %weight: memref<512xf32>, %bias: memref<512xf32>, %y: memref<50176xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 49 : index
    %channels = arith.constant 512 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<50176xf32>
      %mean = memref.load %save_mean[%channel] : memref<512xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<512xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<512xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<512xf32>
      %affine = arith.addf %scaled, %b : f32
      %t0_r_p = arith.cmpf ole, %affine, %k0_f0 : f32
      %tail0 = arith.select %t0_r_p, %k0_f0, %affine : f32
      memref.store %tail0, %y[%i] : memref<50176xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_im2col_0(%input: memref<50176xf32>, %output: memref<589824xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c49 = arith.constant 49 : index
    %c2 = arith.constant 2 : index
    %c4608 = arith.constant 4608 : index
    %c7 = arith.constant 7 : index
    %c9 = arith.constant 9 : index
    %c3 = arith.constant 3 : index
    %c1 = arith.constant 1 : index
    %c8 = arith.constant 8 : index
    %c6 = arith.constant 6 : index
    %c25088 = arith.constant 25088 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %k = arith.remui %i, %c4608 : index
      %bp = arith.divui %i, %c4608 : index
      %bq = arith.divui %bp, %c49 : index
      %b = arith.remui %bq, %c2 : index
      %p = arith.remui %bp, %c49 : index
      %oh = arith.divui %p, %c7 : index
      %ow = arith.remui %p, %c7 : index
      %icl = arith.divui %k, %c9 : index
      %tap = arith.remui %k, %c9 : index
      %kh = arith.divui %tap, %c3 : index
      %kw = arith.remui %tap, %c3 : index
      %pc_h = arith.addi %oh, %kh : index
      %lo_h = arith.cmpi uge, %pc_h, %c1 : index
      %hi_h = arith.cmpi ult, %pc_h, %c8 : index
      %in_h = arith.andi %lo_h, %hi_h : i1
      %sh_h = arith.addi %pc_h, %c6 : index
      %ic_h = arith.remui %sh_h, %c7 : index
      %pc_w = arith.addi %ow, %kw : index
      %lo_w = arith.cmpi uge, %pc_w, %c1 : index
      %hi_w = arith.cmpi ult, %pc_w, %c8 : index
      %in_w = arith.andi %lo_w, %hi_w : i1
      %sh_w = arith.addi %pc_w, %c6 : index
      %ic_w = arith.remui %sh_w, %c7 : index
      %inside = arith.andi %in_h, %in_w : i1
      %bb = arith.muli %b, %c25088 : index
      %chan = arith.muli %icl, %c49 : index
      %rowo = arith.muli %ic_h, %c7 : index
      %a0 = arith.addi %bb, %chan : index
      %a1 = arith.addi %a0, %rowo : index
      %address = arith.addi %a1, %ic_w : index
      %xl = memref.load %input[%address] : memref<50176xf32>
      %x = arith.select %inside, %xl, %f00000000 : f32
      memref.store %x, %output[%i] : memref<589824xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_5(%a: memref<589824xf32>, %b: memref<2359296xf32>, %c: memref<524288xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 4608 : index
    %n = arith.constant 512 : index
    %pb = arith.constant 4608 : index
    %rb = arith.constant 128 : index
    %sb = arith.constant 576 : index
    %sa = arith.constant 576 : index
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
          %av = memref.load %a[%a_index] : memref<589824xf32>
          %bv = memref.load %b[%b_index] : memref<2359296xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<524288xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_11(%x: memref<50176xf32>, %save_mean: memref<512xf32>, %save_invstd: memref<512xf32>, %weight: memref<512xf32>, %bias: memref<512xf32>, %y: memref<50176xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 49 : index
    %channels = arith.constant 512 : index
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<50176xf32>
      %mean = memref.load %save_mean[%channel] : memref<512xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<512xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<512xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<512xf32>
      %affine = arith.addf %scaled, %b : f32
      memref.store %affine, %y[%i] : memref<50176xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_im2col_1(%input: memref<100352xf32>, %output: memref<32768xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c49 = arith.constant 49 : index
    %c2 = arith.constant 2 : index
    %c256 = arith.constant 256 : index
    %c7 = arith.constant 7 : index
    %c1 = arith.constant 1 : index
    %c50176 = arith.constant 50176 : index
    %c196 = arith.constant 196 : index
    %c14 = arith.constant 14 : index
    scf.for %i = %zero to %count step %one {
      %k = arith.remui %i, %c256 : index
      %bp = arith.divui %i, %c256 : index
      %bq = arith.divui %bp, %c49 : index
      %b = arith.remui %bq, %c2 : index
      %p = arith.remui %bp, %c49 : index
      %oh = arith.divui %p, %c7 : index
      %ow = arith.remui %p, %c7 : index
      %icl = arith.divui %k, %c1 : index
      %tap = arith.remui %k, %c1 : index
      %kh = arith.divui %tap, %c1 : index
      %kw = arith.remui %tap, %c1 : index
      %so_h = arith.muli %oh, %c2 : index
      %pc_h = arith.addi %so_h, %kh : index
      %so_w = arith.muli %ow, %c2 : index
      %pc_w = arith.addi %so_w, %kw : index
      %bb = arith.muli %b, %c50176 : index
      %chan = arith.muli %icl, %c196 : index
      %rowo = arith.muli %pc_h, %c14 : index
      %a0 = arith.addi %bb, %chan : index
      %a1 = arith.addi %a0, %rowo : index
      %address = arith.addi %a1, %pc_w : index
      %xl = memref.load %input[%address] : memref<100352xf32>
      memref.store %xl, %output[%i] : memref<32768xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_6(%a: memref<32768xf32>, %b: memref<131072xf32>, %c: memref<262144xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 256 : index
    %n = arith.constant 512 : index
    %pb = arith.constant 256 : index
    %rb = arith.constant 128 : index
    %sb = arith.constant 64 : index
    %sa = arith.constant 64 : index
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
          %av = memref.load %a[%a_index] : memref<32768xf32>
          %bv = memref.load %b[%b_index] : memref<131072xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<262144xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_reduce_0(%w: memref<262144xf32>, %out: memref<50176xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c512 = arith.constant 512 : index
    %c49 = arith.constant 49 : index
    %c65536 = arith.constant 65536 : index
    %c4 = arith.constant 4 : index
    scf.for %r = %zero to %rows step %one {
      %channel = arith.remui %r, %c512 : index
      %b = arith.divui %r, %c512 : index
      %bp0 = arith.muli %b, %c49 : index
      %obase = arith.muli %r, %c49 : index
      scf.for %p = %zero to %c49 step %one {
        %bp = arith.addi %bp0, %p : index
        %s0 = arith.muli %bp, %c512 : index
        %src = arith.addi %s0, %channel : index
        %total = scf.for %q = %zero to %c4 step %one iter_args(%acc = %f00000000) -> (f32) {
          %qo = arith.muli %q, %c65536 : index
          %qi = arith.addi %qo, %src : index
          %x = memref.load %w[%qi] : memref<262144xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %total, %out[%oidx] : memref<50176xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_12(%x: memref<50176xf32>, %save_mean: memref<512xf32>, %save_invstd: memref<512xf32>, %weight: memref<512xf32>, %bias: memref<512xf32>, %y: memref<50176xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 49 : index
    %channels = arith.constant 512 : index
    %k1_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<50176xf32>
      %mean = memref.load %save_mean[%channel] : memref<512xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<512xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<512xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<512xf32>
      %affine = arith.addf %scaled, %b : f32
      %other0 = memref.load %y[%i] : memref<50176xf32>
      %tail0 = arith.addf %other0, %affine : f32
      %t1_r_p = arith.cmpf ole, %tail0, %k1_f0 : f32
      %tail1 = arith.select %t1_r_p, %k1_f0, %tail0 : f32
      memref.store %tail1, %y[%i] : memref<50176xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_apply_13(%x: memref<50176xf32>, %save_mean: memref<512xf32>, %save_invstd: memref<512xf32>, %weight: memref<512xf32>, %bias: memref<512xf32>, %operand0: memref<50176xf32>, %y: memref<50176xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 49 : index
    %channels = arith.constant 512 : index
    %k1_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
      %xv = memref.load %x[%i] : memref<50176xf32>
      %mean = memref.load %save_mean[%channel] : memref<512xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<512xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<512xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<512xf32>
      %affine = arith.addf %scaled, %b : f32
      %other0 = memref.load %operand0[%i] : memref<50176xf32>
      %tail0 = arith.addf %affine, %other0 : f32
      %t1_r_p = arith.cmpf ole, %tail0, %k1_f0 : f32
      %tail1 = arith.select %t1_r_p, %k1_f0, %tail0 : f32
      memref.store %tail1, %y[%i] : memref<50176xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @pool_0(%input: memref<50176xf32>, %output: memref<1024xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %height = arith.constant 7 : index
    %width = arith.constant 7 : index
    %plane = arith.constant 49 : index
    %outputs = arith.constant 1 : index
    %inner = arith.constant 512 : index
    %outer_pitch = arith.constant 25088 : index
    %lane_major = arith.constant 7 : index
    %zero_float = arith.constant 0x00000000 : f32
    %divisor = arith.constant 0x42440000 : f32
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
          %loaded = memref.load %input[%address] : memref<50176xf32>
          %next = arith.addf %acc, %loaded : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %result = arith.divf %sum, %divisor : f32
        %out_index = arith.addi %out_base, %position : index
        memref.store %result, %output[%out_index] : memref<1024xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_0(%buf0: memref<1024xf32>, %buf1: memref<4096xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c1024 = arith.constant 1024 : index
    scf.for %i = %zero to %count step %one {
      %w = arith.remui %i, %c1024 : index
      %x0 = memref.load %buf0[%w] : memref<1024xf32>
      memref.store %x0, %buf1[%i] : memref<4096xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @l3_addmm(%a: memref<4096xf32>, %b: memref<512000xf32>, %c: memref<8000xf32>, %bias: memref<1000xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 512 : index
    %n = arith.constant 1000 : index
    %pb = arith.constant 512 : index
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<4096xf32>
          %bv = memref.load %b[%b_index] : memref<512000xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %e_b = memref.load %bias[%column] : memref<1000xf32>
        %e_v = arith.addf %dot, %e_b : f32
        %c_index = arith.addi %c_base, %column : index
        memref.store %e_v, %c[%c_index] : memref<8000xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @tensor_op_1(%buf0: memref<8000xf32>, %buf1: memref<2000xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    scf.for %i = %zero to %count step %one {
      %x0 = memref.load %buf0[%i] : memref<8000xf32>
      memref.store %x0, %buf1[%i] : memref<2000xf32>
    } {kcert.id = "elem"}
    return
  }
}
