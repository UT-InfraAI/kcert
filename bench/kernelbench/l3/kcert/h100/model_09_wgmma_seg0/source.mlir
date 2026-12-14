module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s122: memref<301056xf32>, %s0: memref<9408xf32>, %s64: memref<1xi64>, %s67: memref<1xi64>, %s70: memref<1xi64>, %s73: memref<1xi64>, %s76: memref<1xi64>, %s79: memref<1xi64>, %s82: memref<1xi64>, %s85: memref<1xi64>, %s88: memref<1xi64>, %s91: memref<1xi64>, %s94: memref<1xi64>, %s97: memref<1xi64>, %s100: memref<1xi64>, %s103: memref<1xi64>, %s106: memref<1xi64>, %s109: memref<1xi64>, %s112: memref<1xi64>, %s115: memref<1xi64>, %s118: memref<1xi64>, %s121: memref<1xi64>, %s62: memref<64xf32>, %s63: memref<64xf32>, %s1: memref<64xf32>, %s2: memref<64xf32>, %s3: memref<36864xf32>, %s65: memref<64xf32>, %s66: memref<64xf32>, %s4: memref<64xf32>, %s5: memref<64xf32>, %s6: memref<36864xf32>, %s68: memref<64xf32>, %s69: memref<64xf32>, %s7: memref<64xf32>, %s8: memref<64xf32>, %s9: memref<36864xf32>, %s71: memref<64xf32>, %s72: memref<64xf32>, %s10: memref<64xf32>, %s11: memref<64xf32>, %s12: memref<36864xf32>, %s74: memref<64xf32>, %s75: memref<64xf32>, %s13: memref<64xf32>, %s14: memref<64xf32>, %s15: memref<73728xf32>, %s77: memref<128xf32>, %s78: memref<128xf32>, %s16: memref<128xf32>, %s17: memref<128xf32>, %s18: memref<147456xf32>, %s80: memref<128xf32>, %s81: memref<128xf32>, %s19: memref<128xf32>, %s20: memref<128xf32>, %s21: memref<8192xf32>, %s83: memref<128xf32>, %s84: memref<128xf32>, %s22: memref<128xf32>, %s23: memref<128xf32>, %s24: memref<147456xf32>, %s86: memref<128xf32>, %s87: memref<128xf32>, %s25: memref<128xf32>, %s26: memref<128xf32>, %s27: memref<147456xf32>, %s89: memref<128xf32>, %s90: memref<128xf32>, %s28: memref<128xf32>, %s29: memref<128xf32>, %s30: memref<294912xf32>, %s92: memref<256xf32>, %s93: memref<256xf32>, %s31: memref<256xf32>, %s32: memref<256xf32>, %s33: memref<589824xf32>, %s95: memref<256xf32>, %s96: memref<256xf32>, %s34: memref<256xf32>, %s35: memref<256xf32>, %s36: memref<32768xf32>, %s98: memref<256xf32>, %s99: memref<256xf32>, %s37: memref<256xf32>, %s38: memref<256xf32>, %s39: memref<589824xf32>, %s101: memref<256xf32>, %s102: memref<256xf32>, %s40: memref<256xf32>, %s41: memref<256xf32>, %s42: memref<589824xf32>, %s104: memref<256xf32>, %s105: memref<256xf32>, %s43: memref<256xf32>, %s44: memref<256xf32>, %s45: memref<1179648xf32>, %s107: memref<512xf32>, %s108: memref<512xf32>, %s46: memref<512xf32>, %s47: memref<512xf32>, %s48: memref<2359296xf32>, %s110: memref<512xf32>, %s111: memref<512xf32>, %s49: memref<512xf32>, %s50: memref<512xf32>, %s51: memref<131072xf32>, %s113: memref<512xf32>, %s114: memref<512xf32>, %s52: memref<512xf32>, %s53: memref<512xf32>, %s54: memref<2359296xf32>, %s116: memref<512xf32>, %s117: memref<512xf32>, %s55: memref<512xf32>, %s56: memref<512xf32>, %s57: memref<2359296xf32>, %s119: memref<512xf32>, %s120: memref<512xf32>, %s58: memref<512xf32>, %s59: memref<512xf32>, %s60: memref<512000xf32>, %s61: memref<1000xf32>, %s226: memref<2000xf32>) {
    %c4014080 = arith.constant 4014080 : index
    %c10240 = arith.constant 10240 : index
    %c128 = arith.constant 128 : index
    %c1 = arith.constant 1 : index
    %c256 = arith.constant 256 : index
    %c64 = arith.constant 64 : index
    %c1605632 = arith.constant 1605632 : index
    %c401408 = arith.constant 401408 : index
    %c196 = arith.constant 196 : index
    %c200704 = arith.constant 200704 : index
    %c512 = arith.constant 512 : index
    %c100352 = arith.constant 100352 : index
    %c1024 = arith.constant 1024 : index
    %c50176 = arith.constant 50176 : index
    %c2 = arith.constant 2 : index
    %c4096 = arith.constant 4096 : index
    %c8 = arith.constant 8 : index
    %c1000 = arith.constant 1000 : index
    %c2000 = arith.constant 2000 : index
    %ws_stem_im2col_4014080_s0 = memref.alloc() : memref<4014080xf32>
    %ws_stem_wpad_10240_s0 = memref.alloc() : memref<10240xf32>
    %s123 = memref.alloc() : memref<1605632xf32>
    %ws_bn_16384_a_s2 = memref.alloc() : memref<16384xf32>
    %ws_bn_16384_b_s2 = memref.alloc() : memref<16384xf32>
    %s126 = memref.alloc() : memref<64xf32>
    %s127 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s2 = memref.alloc() : memref<64xf32>
    %s125 = memref.alloc() : memref<1605632xf32>
    %s128 = memref.alloc() : memref<401408xf32>
    %ws_conv_nhwc_krsc_36864_s6 = memref.alloc() : memref<36864xf32>
    %s130 = memref.alloc() : memref<401408xf32>
    %ws_bn_12544_a_s7 = memref.alloc() : memref<12544xf32>
    %ws_bn_12544_b_s7 = memref.alloc() : memref<12544xf32>
    %s133 = memref.alloc() : memref<64xf32>
    %s134 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s7 = memref.alloc() : memref<64xf32>
    %s132 = memref.alloc() : memref<401408xf32>
    %ws_conv_nhwc_krsc_36864_s10 = memref.alloc() : memref<36864xf32>
    %s135 = memref.alloc() : memref<401408xf32>
    %ws_bn_12544_a_s11 = memref.alloc() : memref<12544xf32>
    %ws_bn_12544_b_s11 = memref.alloc() : memref<12544xf32>
    %s138 = memref.alloc() : memref<64xf32>
    %s139 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s11 = memref.alloc() : memref<64xf32>
    %s137 = memref.alloc() : memref<401408xf32>
    %ws_conv_nhwc_krsc_36864_s15 = memref.alloc() : memref<36864xf32>
    %s140 = memref.alloc() : memref<401408xf32>
    %ws_bn_12544_a_s16 = memref.alloc() : memref<12544xf32>
    %ws_bn_12544_b_s16 = memref.alloc() : memref<12544xf32>
    %s143 = memref.alloc() : memref<64xf32>
    %s144 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s16 = memref.alloc() : memref<64xf32>
    %s142 = memref.alloc() : memref<401408xf32>
    %ws_conv_nhwc_krsc_36864_s19 = memref.alloc() : memref<36864xf32>
    %s145 = memref.alloc() : memref<401408xf32>
    %ws_bn_12544_a_s20 = memref.alloc() : memref<12544xf32>
    %ws_bn_12544_b_s20 = memref.alloc() : memref<12544xf32>
    %s148 = memref.alloc() : memref<64xf32>
    %s149 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s20 = memref.alloc() : memref<64xf32>
    %s147 = memref.alloc() : memref<401408xf32>
    %ws_conv_nhwc_krsc_73728_s24 = memref.alloc() : memref<73728xf32>
    %s150 = memref.alloc() : memref<200704xf32>
    %s153 = memref.alloc() : memref<128xf32>
    %s154 = memref.alloc() : memref<128xf32>
    %ws_bn_128_var_s25 = memref.alloc() : memref<128xf32>
    %s152 = memref.alloc() : memref<200704xf32>
    %ws_conv_nhwc_krsc_147456_s28 = memref.alloc() : memref<147456xf32>
    %s155 = memref.alloc() : memref<200704xf32>
    %s158 = memref.alloc() : memref<128xf32>
    %s159 = memref.alloc() : memref<128xf32>
    %ws_bn_128_var_s29 = memref.alloc() : memref<128xf32>
    %s157 = memref.alloc() : memref<200704xf32>
    %s160 = memref.alloc() : memref<200704xf32>
    %s163 = memref.alloc() : memref<128xf32>
    %s164 = memref.alloc() : memref<128xf32>
    %ws_bn_128_var_s32 = memref.alloc() : memref<128xf32>
    %ws_conv_nhwc_krsc_147456_s36 = memref.alloc() : memref<147456xf32>
    %s165 = memref.alloc() : memref<200704xf32>
    %s168 = memref.alloc() : memref<128xf32>
    %s169 = memref.alloc() : memref<128xf32>
    %ws_bn_128_var_s37 = memref.alloc() : memref<128xf32>
    %s167 = memref.alloc() : memref<200704xf32>
    %ws_conv_nhwc_krsc_147456_s40 = memref.alloc() : memref<147456xf32>
    %s170 = memref.alloc() : memref<200704xf32>
    %s173 = memref.alloc() : memref<128xf32>
    %s174 = memref.alloc() : memref<128xf32>
    %ws_bn_128_var_s41 = memref.alloc() : memref<128xf32>
    %s172 = memref.alloc() : memref<200704xf32>
    %ws_conv_nhwc_krsc_294912_s45 = memref.alloc() : memref<294912xf32>
    %s175 = memref.alloc() : memref<100352xf32>
    %s178 = memref.alloc() : memref<256xf32>
    %s179 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s46 = memref.alloc() : memref<256xf32>
    %s177 = memref.alloc() : memref<100352xf32>
    %ws_conv_nhwc_krsc_589824_s49 = memref.alloc() : memref<589824xf32>
    %s180 = memref.alloc() : memref<100352xf32>
    %s183 = memref.alloc() : memref<256xf32>
    %s184 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s50 = memref.alloc() : memref<256xf32>
    %s182 = memref.alloc() : memref<100352xf32>
    %s185 = memref.alloc() : memref<100352xf32>
    %s188 = memref.alloc() : memref<256xf32>
    %s189 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s53 = memref.alloc() : memref<256xf32>
    %ws_conv_nhwc_krsc_589824_s57 = memref.alloc() : memref<589824xf32>
    %s190 = memref.alloc() : memref<100352xf32>
    %s193 = memref.alloc() : memref<256xf32>
    %s194 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s58 = memref.alloc() : memref<256xf32>
    %s192 = memref.alloc() : memref<100352xf32>
    %ws_conv_nhwc_krsc_589824_s61 = memref.alloc() : memref<589824xf32>
    %s195 = memref.alloc() : memref<100352xf32>
    %s198 = memref.alloc() : memref<256xf32>
    %s199 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s62 = memref.alloc() : memref<256xf32>
    %s197 = memref.alloc() : memref<100352xf32>
    %ws_conv_nhwc_krsc_1179648_s66 = memref.alloc() : memref<1179648xf32>
    %s200 = memref.alloc() : memref<50176xf32>
    %s203 = memref.alloc() : memref<512xf32>
    %s204 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s67 = memref.alloc() : memref<512xf32>
    %s202 = memref.alloc() : memref<50176xf32>
    %ws_conv_nhwc_krsc_2359296_s70 = memref.alloc() : memref<2359296xf32>
    %s205 = memref.alloc() : memref<50176xf32>
    %s208 = memref.alloc() : memref<512xf32>
    %s209 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s71 = memref.alloc() : memref<512xf32>
    %s207 = memref.alloc() : memref<50176xf32>
    %s210 = memref.alloc() : memref<50176xf32>
    %s213 = memref.alloc() : memref<512xf32>
    %s214 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s74 = memref.alloc() : memref<512xf32>
    %ws_conv_nhwc_krsc_2359296_s78 = memref.alloc() : memref<2359296xf32>
    %s215 = memref.alloc() : memref<50176xf32>
    %s218 = memref.alloc() : memref<512xf32>
    %s219 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s79 = memref.alloc() : memref<512xf32>
    %s217 = memref.alloc() : memref<50176xf32>
    %ws_conv_nhwc_krsc_2359296_s82 = memref.alloc() : memref<2359296xf32>
    %s220 = memref.alloc() : memref<50176xf32>
    %s223 = memref.alloc() : memref<512xf32>
    %s224 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s83 = memref.alloc() : memref<512xf32>
    %s222 = memref.alloc() : memref<50176xf32>
    %ws_nchw_s222_v1 = memref.alloc() : memref<50176xf32>
    %s225 = memref.alloc() : memref<1024xf32>
    %ws_gemm_pad_a_4096_s88 = memref.alloc() : memref<4096xf32>
    %ws_gemm_pad_c_8000_s88 = memref.alloc() : memref<8000xf32>
    %conv_nhwc_splitk_602112 = memref.alloc() : memref<602112xf32>
    %conv_nhwc_splitk_802816 = memref.alloc() : memref<802816xf32>
    %conv_nhwc_splitk_802816_0 = memref.alloc() : memref<802816xf32>
    %conv_nhwc_splitk_802816_1 = memref.alloc() : memref<802816xf32>
    %conv_nhwc_splitk_903168 = memref.alloc() : memref<903168xf32>
    %conv_nhwc_splitk_903168_0 = memref.alloc() : memref<903168xf32>
    %conv_nhwc_splitk_903168_1 = memref.alloc() : memref<903168xf32>
    %conv_nhwc_splitk_903168_2 = memref.alloc() : memref<903168xf32>
    %conv_nhwc_splitk_602112_0 = memref.alloc() : memref<602112xf32>
    %conv_nhwc_splitk_802816_2 = memref.alloc() : memref<802816xf32>
    %conv_nhwc_splitk_100352 = memref.alloc() : memref<100352xf32>
    %conv_nhwc_splitk_802816_3 = memref.alloc() : memref<802816xf32>
    %conv_nhwc_splitk_802816_4 = memref.alloc() : memref<802816xf32>
    func.call @nchw_im2col_pad32(%s122, %ws_stem_im2col_4014080_s0, %c4014080) {kcert.stage = "s0_nhwc_stem_conv_wgmma_0"} : (memref<301056xf32>, memref<4014080xf32>, index) -> ()
    func.call @weight_pad32(%s0, %ws_stem_wpad_10240_s0, %c10240) {kcert.stage = "s0_nhwc_stem_conv_wgmma_1"} : (memref<9408xf32>, memref<10240xf32>, index) -> ()
    func.call @conv2d(%ws_stem_im2col_4014080_s0, %ws_stem_wpad_10240_s0, %s123, %c128) {kcert.stage = "s0_nhwc_stem_conv_wgmma_2"} : (memref<4014080xf32>, memref<10240xf32>, memref<1605632xf32>, index) -> ()
    func.call @tensor_op(%s64, %s67, %s70, %s73, %s76, %s79, %s82, %s85, %s88, %s91, %s94, %s97, %s100, %s103, %s106, %s109, %s112, %s115, %s118, %s121, %c1) {kcert.stage = "s1_archived_elementwise"} : (memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted(%s123, %ws_bn_16384_a_s2, %ws_bn_16384_b_s2, %c256) {kcert.stage = "s2_nhwc_bn_stats_0"} : (memref<1605632xf32>, memref<16384xf32>, memref<16384xf32>, index) -> ()
    func.call @bn_reduce_shifted(%s123, %ws_bn_16384_a_s2, %ws_bn_16384_b_s2, %s126, %s127, %ws_bn_64_var_s2, %s62, %s63, %c64) {kcert.stage = "s2_nhwc_bn_stats_1"} : (memref<1605632xf32>, memref<16384xf32>, memref<16384xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply(%s123, %s126, %s127, %s1, %s2, %s125, %c1605632) {kcert.stage = "s3_nhwc_bn_apply"} : (memref<1605632xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<1605632xf32>, index) -> ()
    func.call @nhwc_max_pool(%s125, %s128, %c401408) {kcert.stage = "s5_nhwc_max_pool"} : (memref<1605632xf32>, memref<401408xf32>, index) -> ()
    func.call @to_krsc(%s3, %ws_conv_nhwc_krsc_36864_s6) {kcert.stage = "s6_nhwc_conv_wgmma_0"} : (memref<36864xf32>, memref<36864xf32>) -> ()
    func.call @conv2d_0(%s128, %ws_conv_nhwc_krsc_36864_s6, %s130, %c128) {kcert.stage = "s6_nhwc_conv_wgmma_1"} : (memref<401408xf32>, memref<36864xf32>, memref<401408xf32>, index) -> ()
    func.call @bn_partials_shifted_0(%s130, %ws_bn_12544_a_s7, %ws_bn_12544_b_s7, %c196) {kcert.stage = "s7_nhwc_bn_stats_0"} : (memref<401408xf32>, memref<12544xf32>, memref<12544xf32>, index) -> ()
    func.call @bn_reduce_shifted_0(%s130, %ws_bn_12544_a_s7, %ws_bn_12544_b_s7, %s133, %s134, %ws_bn_64_var_s7, %s65, %s66, %c64) {kcert.stage = "s7_nhwc_bn_stats_1"} : (memref<401408xf32>, memref<12544xf32>, memref<12544xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply_0(%s130, %s133, %s134, %s4, %s5, %s132, %c401408) {kcert.stage = "s8_nhwc_bn_apply"} : (memref<401408xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<401408xf32>, index) -> ()
    func.call @to_krsc(%s6, %ws_conv_nhwc_krsc_36864_s10) {kcert.stage = "s10_nhwc_conv_wgmma_0"} : (memref<36864xf32>, memref<36864xf32>) -> ()
    func.call @conv2d_0(%s132, %ws_conv_nhwc_krsc_36864_s10, %s135, %c128) {kcert.stage = "s10_nhwc_conv_wgmma_1"} : (memref<401408xf32>, memref<36864xf32>, memref<401408xf32>, index) -> ()
    func.call @bn_partials_shifted_0(%s135, %ws_bn_12544_a_s11, %ws_bn_12544_b_s11, %c196) {kcert.stage = "s11_nhwc_bn_stats_0"} : (memref<401408xf32>, memref<12544xf32>, memref<12544xf32>, index) -> ()
    func.call @bn_reduce_shifted_0(%s135, %ws_bn_12544_a_s11, %ws_bn_12544_b_s11, %s138, %s139, %ws_bn_64_var_s11, %s68, %s69, %c64) {kcert.stage = "s11_nhwc_bn_stats_1"} : (memref<401408xf32>, memref<12544xf32>, memref<12544xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply_1(%s135, %s138, %s139, %s7, %s8, %s128, %s137, %c401408) {kcert.stage = "s12_nhwc_bn_apply"} : (memref<401408xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<401408xf32>, memref<401408xf32>, index) -> ()
    func.call @to_krsc(%s9, %ws_conv_nhwc_krsc_36864_s15) {kcert.stage = "s15_nhwc_conv_wgmma_0"} : (memref<36864xf32>, memref<36864xf32>) -> ()
    func.call @conv2d_0(%s137, %ws_conv_nhwc_krsc_36864_s15, %s140, %c128) {kcert.stage = "s15_nhwc_conv_wgmma_1"} : (memref<401408xf32>, memref<36864xf32>, memref<401408xf32>, index) -> ()
    func.call @bn_partials_shifted_0(%s140, %ws_bn_12544_a_s16, %ws_bn_12544_b_s16, %c196) {kcert.stage = "s16_nhwc_bn_stats_0"} : (memref<401408xf32>, memref<12544xf32>, memref<12544xf32>, index) -> ()
    func.call @bn_reduce_shifted_0(%s140, %ws_bn_12544_a_s16, %ws_bn_12544_b_s16, %s143, %s144, %ws_bn_64_var_s16, %s71, %s72, %c64) {kcert.stage = "s16_nhwc_bn_stats_1"} : (memref<401408xf32>, memref<12544xf32>, memref<12544xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply_0(%s140, %s143, %s144, %s10, %s11, %s142, %c401408) {kcert.stage = "s17_nhwc_bn_apply"} : (memref<401408xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<401408xf32>, index) -> ()
    func.call @to_krsc(%s12, %ws_conv_nhwc_krsc_36864_s19) {kcert.stage = "s19_nhwc_conv_wgmma_0"} : (memref<36864xf32>, memref<36864xf32>) -> ()
    func.call @conv2d_0(%s142, %ws_conv_nhwc_krsc_36864_s19, %s145, %c128) {kcert.stage = "s19_nhwc_conv_wgmma_1"} : (memref<401408xf32>, memref<36864xf32>, memref<401408xf32>, index) -> ()
    func.call @bn_partials_shifted_0(%s145, %ws_bn_12544_a_s20, %ws_bn_12544_b_s20, %c196) {kcert.stage = "s20_nhwc_bn_stats_0"} : (memref<401408xf32>, memref<12544xf32>, memref<12544xf32>, index) -> ()
    func.call @bn_reduce_shifted_0(%s145, %ws_bn_12544_a_s20, %ws_bn_12544_b_s20, %s148, %s149, %ws_bn_64_var_s20, %s74, %s75, %c64) {kcert.stage = "s20_nhwc_bn_stats_1"} : (memref<401408xf32>, memref<12544xf32>, memref<12544xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply_2(%s145, %s148, %s149, %s13, %s14, %s137, %s147, %c401408) {kcert.stage = "s21_nhwc_bn_apply"} : (memref<401408xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<401408xf32>, memref<401408xf32>, index) -> ()
    func.call @to_krsc_0(%s15, %ws_conv_nhwc_krsc_73728_s24) {kcert.stage = "s24_nhwc_conv_wgmma_0"} : (memref<73728xf32>, memref<73728xf32>) -> ()
    func.call @conv2d_1(%s147, %ws_conv_nhwc_krsc_73728_s24, %s150, %c256) {kcert.stage = "s24_nhwc_conv_wgmma_1"} : (memref<401408xf32>, memref<73728xf32>, memref<200704xf32>, index) -> ()
    func.call @bn_stats(%s150, %s153, %s154, %ws_bn_128_var_s25, %s77, %s78, %c128) {kcert.stage = "s25_nhwc_bn_stats_cta"} : (memref<200704xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_apply_3(%s150, %s153, %s154, %s16, %s17, %s152, %c200704) {kcert.stage = "s26_nhwc_bn_apply"} : (memref<200704xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<200704xf32>, index) -> ()
    func.call @to_krsc_1(%s18, %ws_conv_nhwc_krsc_147456_s28) {kcert.stage = "s28_nhwc_conv_wgmma_0"} : (memref<147456xf32>, memref<147456xf32>) -> ()
    func.call @conv2d_2(%s152, %ws_conv_nhwc_krsc_147456_s28, %s155, %c256) {kcert.stage = "s28_nhwc_conv_wgmma_1"} : (memref<200704xf32>, memref<147456xf32>, memref<200704xf32>, index) -> ()
    func.call @bn_stats(%s155, %s158, %s159, %ws_bn_128_var_s29, %s80, %s81, %c128) {kcert.stage = "s29_nhwc_bn_stats_cta"} : (memref<200704xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_apply_4(%s155, %s158, %s159, %s19, %s20, %s157, %c200704) {kcert.stage = "s30_nhwc_bn_apply"} : (memref<200704xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<200704xf32>, index) -> ()
    func.call @conv2d_3(%s147, %s21, %s160, %c256) {kcert.stage = "s31_nhwc_conv_wgmma"} : (memref<401408xf32>, memref<8192xf32>, memref<200704xf32>, index) -> ()
    func.call @bn_stats(%s160, %s163, %s164, %ws_bn_128_var_s32, %s83, %s84, %c128) {kcert.stage = "s32_nhwc_bn_stats_cta"} : (memref<200704xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_apply_5(%s160, %s163, %s164, %s22, %s23, %s157, %c200704) {kcert.stage = "s33_nhwc_bn_apply"} : (memref<200704xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<200704xf32>, index) -> ()
    func.call @to_krsc_1(%s24, %ws_conv_nhwc_krsc_147456_s36) {kcert.stage = "s36_nhwc_conv_wgmma_0"} : (memref<147456xf32>, memref<147456xf32>) -> ()
    func.call @conv2d_2(%s157, %ws_conv_nhwc_krsc_147456_s36, %s165, %c256) {kcert.stage = "s36_nhwc_conv_wgmma_1"} : (memref<200704xf32>, memref<147456xf32>, memref<200704xf32>, index) -> ()
    func.call @bn_stats(%s165, %s168, %s169, %ws_bn_128_var_s37, %s86, %s87, %c128) {kcert.stage = "s37_nhwc_bn_stats_cta"} : (memref<200704xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_apply_3(%s165, %s168, %s169, %s25, %s26, %s167, %c200704) {kcert.stage = "s38_nhwc_bn_apply"} : (memref<200704xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<200704xf32>, index) -> ()
    func.call @to_krsc_1(%s27, %ws_conv_nhwc_krsc_147456_s40) {kcert.stage = "s40_nhwc_conv_wgmma_0"} : (memref<147456xf32>, memref<147456xf32>) -> ()
    func.call @conv2d_2(%s167, %ws_conv_nhwc_krsc_147456_s40, %s170, %c256) {kcert.stage = "s40_nhwc_conv_wgmma_1"} : (memref<200704xf32>, memref<147456xf32>, memref<200704xf32>, index) -> ()
    func.call @bn_stats(%s170, %s173, %s174, %ws_bn_128_var_s41, %s89, %s90, %c128) {kcert.stage = "s41_nhwc_bn_stats_cta"} : (memref<200704xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_apply_6(%s170, %s173, %s174, %s28, %s29, %s157, %s172, %c200704) {kcert.stage = "s42_nhwc_bn_apply"} : (memref<200704xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<200704xf32>, memref<200704xf32>, index) -> ()
    func.call @to_krsc_2(%s30, %ws_conv_nhwc_krsc_294912_s45) {kcert.stage = "s45_nhwc_conv_wgmma_0"} : (memref<294912xf32>, memref<294912xf32>) -> ()
    func.call @conv2d_4(%s172, %ws_conv_nhwc_krsc_294912_s45, %s175, %c512) {kcert.stage = "s45_nhwc_conv_wgmma_1"} : (memref<200704xf32>, memref<294912xf32>, memref<100352xf32>, index) -> ()
    func.call @bn_stats_0(%s175, %s178, %s179, %ws_bn_256_var_s46, %s92, %s93, %c256) {kcert.stage = "s46_nhwc_bn_stats_cta"} : (memref<100352xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_7(%s175, %s178, %s179, %s31, %s32, %s177, %c100352) {kcert.stage = "s47_nhwc_bn_apply"} : (memref<100352xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<100352xf32>, index) -> ()
    func.call @to_krsc_3(%s33, %ws_conv_nhwc_krsc_589824_s49) {kcert.stage = "s49_nhwc_conv_wgmma_0"} : (memref<589824xf32>, memref<589824xf32>) -> ()
    func.call @conv2d_5(%s177, %ws_conv_nhwc_krsc_589824_s49, %s180, %c512) {kcert.stage = "s49_nhwc_conv_wgmma_1"} : (memref<100352xf32>, memref<589824xf32>, memref<100352xf32>, index) -> ()
    func.call @bn_stats_0(%s180, %s183, %s184, %ws_bn_256_var_s50, %s95, %s96, %c256) {kcert.stage = "s50_nhwc_bn_stats_cta"} : (memref<100352xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_8(%s180, %s183, %s184, %s34, %s35, %s182, %c100352) {kcert.stage = "s51_nhwc_bn_apply"} : (memref<100352xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<100352xf32>, index) -> ()
    func.call @conv2d_6(%s172, %s36, %s185, %c512) {kcert.stage = "s52_nhwc_conv_wgmma"} : (memref<200704xf32>, memref<32768xf32>, memref<100352xf32>, index) -> ()
    func.call @bn_stats_0(%s185, %s188, %s189, %ws_bn_256_var_s53, %s98, %s99, %c256) {kcert.stage = "s53_nhwc_bn_stats_cta"} : (memref<100352xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_9(%s185, %s188, %s189, %s37, %s38, %s182, %c100352) {kcert.stage = "s54_nhwc_bn_apply"} : (memref<100352xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<100352xf32>, index) -> ()
    func.call @to_krsc_3(%s39, %ws_conv_nhwc_krsc_589824_s57) {kcert.stage = "s57_nhwc_conv_wgmma_0"} : (memref<589824xf32>, memref<589824xf32>) -> ()
    func.call @conv2d_5(%s182, %ws_conv_nhwc_krsc_589824_s57, %s190, %c512) {kcert.stage = "s57_nhwc_conv_wgmma_1"} : (memref<100352xf32>, memref<589824xf32>, memref<100352xf32>, index) -> ()
    func.call @bn_stats_0(%s190, %s193, %s194, %ws_bn_256_var_s58, %s101, %s102, %c256) {kcert.stage = "s58_nhwc_bn_stats_cta"} : (memref<100352xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_7(%s190, %s193, %s194, %s40, %s41, %s192, %c100352) {kcert.stage = "s59_nhwc_bn_apply"} : (memref<100352xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<100352xf32>, index) -> ()
    func.call @to_krsc_3(%s42, %ws_conv_nhwc_krsc_589824_s61) {kcert.stage = "s61_nhwc_conv_wgmma_0"} : (memref<589824xf32>, memref<589824xf32>) -> ()
    func.call @conv2d_5(%s192, %ws_conv_nhwc_krsc_589824_s61, %s195, %c512) {kcert.stage = "s61_nhwc_conv_wgmma_1"} : (memref<100352xf32>, memref<589824xf32>, memref<100352xf32>, index) -> ()
    func.call @bn_stats_0(%s195, %s198, %s199, %ws_bn_256_var_s62, %s104, %s105, %c256) {kcert.stage = "s62_nhwc_bn_stats_cta"} : (memref<100352xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_10(%s195, %s198, %s199, %s43, %s44, %s182, %s197, %c100352) {kcert.stage = "s63_nhwc_bn_apply"} : (memref<100352xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<100352xf32>, memref<100352xf32>, index) -> ()
    func.call @to_krsc_4(%s45, %ws_conv_nhwc_krsc_1179648_s66) {kcert.stage = "s66_nhwc_conv_wgmma_0"} : (memref<1179648xf32>, memref<1179648xf32>) -> ()
    func.call @conv2d_7(%s197, %ws_conv_nhwc_krsc_1179648_s66, %s200, %c1024) {kcert.stage = "s66_nhwc_conv_wgmma_1"} : (memref<100352xf32>, memref<1179648xf32>, memref<50176xf32>, index) -> ()
    func.call @bn_stats_1(%s200, %s203, %s204, %ws_bn_512_var_s67, %s107, %s108, %c512) {kcert.stage = "s67_nhwc_bn_stats_cta"} : (memref<50176xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_11(%s200, %s203, %s204, %s46, %s47, %s202, %c50176) {kcert.stage = "s68_nhwc_bn_apply"} : (memref<50176xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<50176xf32>, index) -> ()
    func.call @to_krsc_5(%s48, %ws_conv_nhwc_krsc_2359296_s70) {kcert.stage = "s70_nhwc_conv_wgmma_0"} : (memref<2359296xf32>, memref<2359296xf32>) -> ()
    func.call @conv2d_8(%s202, %ws_conv_nhwc_krsc_2359296_s70, %s205, %c1024) {kcert.stage = "s70_nhwc_conv_wgmma_1"} : (memref<50176xf32>, memref<2359296xf32>, memref<50176xf32>, index) -> ()
    func.call @bn_stats_1(%s205, %s208, %s209, %ws_bn_512_var_s71, %s110, %s111, %c512) {kcert.stage = "s71_nhwc_bn_stats_cta"} : (memref<50176xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_12(%s205, %s208, %s209, %s49, %s50, %s207, %c50176) {kcert.stage = "s72_nhwc_bn_apply"} : (memref<50176xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<50176xf32>, index) -> ()
    func.call @conv2d_9(%s197, %s51, %s210, %c1024) {kcert.stage = "s73_nhwc_conv_wgmma"} : (memref<100352xf32>, memref<131072xf32>, memref<50176xf32>, index) -> ()
    func.call @bn_stats_1(%s210, %s213, %s214, %ws_bn_512_var_s74, %s113, %s114, %c512) {kcert.stage = "s74_nhwc_bn_stats_cta"} : (memref<50176xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_13(%s210, %s213, %s214, %s52, %s53, %s207, %c50176) {kcert.stage = "s75_nhwc_bn_apply"} : (memref<50176xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<50176xf32>, index) -> ()
    func.call @to_krsc_5(%s54, %ws_conv_nhwc_krsc_2359296_s78) {kcert.stage = "s78_nhwc_conv_wgmma_0"} : (memref<2359296xf32>, memref<2359296xf32>) -> ()
    func.call @conv2d_8(%s207, %ws_conv_nhwc_krsc_2359296_s78, %s215, %c1024) {kcert.stage = "s78_nhwc_conv_wgmma_1"} : (memref<50176xf32>, memref<2359296xf32>, memref<50176xf32>, index) -> ()
    func.call @bn_stats_1(%s215, %s218, %s219, %ws_bn_512_var_s79, %s116, %s117, %c512) {kcert.stage = "s79_nhwc_bn_stats_cta"} : (memref<50176xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_11(%s215, %s218, %s219, %s55, %s56, %s217, %c50176) {kcert.stage = "s80_nhwc_bn_apply"} : (memref<50176xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<50176xf32>, index) -> ()
    func.call @to_krsc_5(%s57, %ws_conv_nhwc_krsc_2359296_s82) {kcert.stage = "s82_nhwc_conv_wgmma_0"} : (memref<2359296xf32>, memref<2359296xf32>) -> ()
    func.call @conv2d_8(%s217, %ws_conv_nhwc_krsc_2359296_s82, %s220, %c1024) {kcert.stage = "s82_nhwc_conv_wgmma_1"} : (memref<50176xf32>, memref<2359296xf32>, memref<50176xf32>, index) -> ()
    func.call @bn_stats_1(%s220, %s223, %s224, %ws_bn_512_var_s83, %s119, %s120, %c512) {kcert.stage = "s83_nhwc_bn_stats_cta"} : (memref<50176xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_14(%s220, %s223, %s224, %s58, %s59, %s207, %s222, %c50176) {kcert.stage = "s84_nhwc_bn_apply"} : (memref<50176xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<50176xf32>, memref<50176xf32>, index) -> ()
    func.call @nhwc_to_nchw(%s222, %ws_nchw_s222_v1, %c50176) {kcert.stage = "s87_archived_pool_0"} : (memref<50176xf32>, memref<50176xf32>, index) -> ()
    func.call @pool(%ws_nchw_s222_v1, %s225, %c2) {kcert.stage = "s87_archived_pool_1"} : (memref<50176xf32>, memref<1024xf32>, index) -> ()
    func.call @tensor_op_0(%s225, %ws_gemm_pad_a_4096_s88, %c4096) {kcert.stage = "s88_archived_gemm_padded_0"} : (memref<1024xf32>, memref<4096xf32>, index) -> ()
    func.call @l3_addmm(%ws_gemm_pad_a_4096_s88, %s60, %ws_gemm_pad_c_8000_s88, %s61, %c8, %c1000, %c512) {kcert.stage = "s88_archived_gemm_padded_1"} : (memref<4096xf32>, memref<512000xf32>, memref<8000xf32>, memref<1000xf32>, index, index, index) -> ()
    func.call @tensor_op_1(%ws_gemm_pad_c_8000_s88, %s226, %c2000) {kcert.stage = "s88_archived_gemm_padded_2"} : (memref<8000xf32>, memref<2000xf32>, index) -> ()
    return
  }

  func.func @nchw_im2col_pad32(%x: memref<301056xf32>, %col: memref<4014080xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c160 = arith.constant 160 : index
    %c147 = arith.constant 147 : index
    %c49 = arith.constant 49 : index
    %c7 = arith.constant 7 : index
    %c112 = arith.constant 112 : index
    %c2 = arith.constant 2 : index
    %c1 = arith.constant 1 : index
    %c3 = arith.constant 3 : index
    %c227 = arith.constant 227 : index
    %c221 = arith.constant 221 : index
    %c224 = arith.constant 224 : index
    %c150528 = arith.constant 150528 : index
    %c50176 = arith.constant 50176 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %k = arith.remui %i, %c160 : index
      %pix = arith.divui %i, %c160 : index
      %k_ok = arith.cmpi ult, %k, %c147 : index
      %kc = arith.remui %k, %c147 : index
      %c_idx = arith.divui %kc, %c49 : index
      %rem_k = arith.remui %kc, %c49 : index
      %kh_i = arith.divui %rem_k, %c7 : index
      %kw_i = arith.remui %rem_k, %c7 : index
      %ox = arith.remui %pix, %c112 : index
      %r1 = arith.divui %pix, %c112 : index
      %oy = arith.remui %r1, %c112 : index
      %nb = arith.divui %r1, %c112 : index
      %y0 = arith.muli %oy, %c2 : index
      %yd = arith.muli %kh_i, %c1 : index
      %py = arith.addi %y0, %yd : index
      %x0 = arith.muli %ox, %c2 : index
      %xd = arith.muli %kw_i, %c1 : index
      %px = arith.addi %x0, %xd : index
      %loy = arith.cmpi uge, %py, %c3 : index
      %hiy = arith.cmpi ult, %py, %c227 : index
      %iny = arith.andi %loy, %hiy : i1
      %sy = arith.addi %py, %c221 : index
      %iy = arith.remui %sy, %c224 : index
      %lox = arith.cmpi uge, %px, %c3 : index
      %hix = arith.cmpi ult, %px, %c227 : index
      %inx = arith.andi %lox, %hix : i1
      %sx = arith.addi %px, %c221 : index
      %ix = arith.remui %sx, %c224 : index
      %in_xy = arith.andi %iny, %inx : i1
      %in_b = arith.andi %k_ok, %in_xy : i1
      %b_off = arith.muli %nb, %c150528 : index
      %c_off = arith.muli %c_idx, %c50176 : index
      %bc = arith.addi %b_off, %c_off : index
      %y_off = arith.muli %iy, %c224 : index
      %yx = arith.addi %y_off, %ix : index
      %addr = arith.addi %bc, %yx : index
      %ld = memref.load %x[%addr] : memref<301056xf32>
      %v = arith.select %in_b, %ld, %f00000000 : f32
      memref.store %v, %col[%i] : memref<4014080xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @weight_pad32(%w: memref<9408xf32>, %wp: memref<10240xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c160 = arith.constant 160 : index
    %c147 = arith.constant 147 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %k = arith.remui %i, %c160 : index
      %o = arith.divui %i, %c160 : index
      %ok = arith.cmpi ult, %k, %c147 : index
      %kc = arith.remui %k, %c147 : index
      %ob = arith.muli %o, %c147 : index
      %addr = arith.addi %ob, %kc : index
      %ld = memref.load %w[%addr] : memref<9408xf32>
      %v = arith.select %ok, %ld, %f00000000 : f32
      memref.store %v, %wp[%i] : memref<10240xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d(%input: memref<4014080xf32>, %weight: memref<10240xf32>, %output: memref<1605632xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 2007040 : index
    %batch_stride = arith.constant 2007040 : index
    %out_length = arith.constant 12544 : index
    %terms = arith.constant 160 : index
    %taps = arith.constant 160 : index
    %kernel_w = arith.constant 160 : index
    %out_w = arith.constant 112 : index
    %stride_h = arith.constant 17920 : index
    %step_w = arith.constant 160 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 64 : index
    %store_capacity = arith.constant 1605632 : index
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
          %scaled_w = arith.muli %ow, %step_w : index
          %cw = arith.addi %scaled_w, %kw : index
          %offset_h = arith.muli %ch, %stride_h : index
          %column = arith.addi %offset_h, %cw : index
          %local = arith.addi %row, %column : index
          %address = arith.addi %base, %local : index
          %x = memref.load %input[%address] : memref<4014080xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<10240xf32>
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
        %same = arith.cmpf ogt, %sum, %sum : f32
        %stored = arith.select %same, %sum, %sum : f32
        %out_index = arith.addi %out_base, %position : index
        %store_column = arith.remui %out_index, %out_length : index
        %height_index = arith.remui %out_index, %one : index
        %store_row = arith.divui %out_index, %out_length : index
        %image = arith.divui %store_row, %store_channels : index
        %store_channel = arith.remui %store_row, %store_channels : index
        %image_base = arith.muli %image, %out_length : index
        %pixel = arith.addi %image_base, %store_column : index
        %pixel_base = arith.muli %pixel, %store_channels : index
        %address_raw = arith.addi %pixel_base, %store_channel : index
        %store_address = arith.remui %address_raw, %store_capacity : index
        %height_ok = arith.cmpi ult, %height_index, %one : index
        %column_ok = arith.cmpi ult, %store_column, %out_length : index
        %live = arith.andi %height_ok, %column_ok : i1
        scf.if %live {
          memref.store %stored, %output[%store_address] : memref<1605632xf32>
          scf.yield
        } else {
          scf.yield
        }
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
    %channels = arith.constant 64 : index
    %chunk = arith.constant 98 : index
    %chunks = arith.constant 256 : index
    %per_plane = arith.constant 128 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %s = %zero to %count step %one {
      %chunk_base = arith.muli %s, %chunk : index
      %out_base = arith.muli %s, %channels : index
      scf.for %channel = %zero to %channels step %one {
        %center = memref.load %x[%channel] : memref<1605632xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_m = arith.muli %k, %chunks : index
          %p_k = arith.addi %p_m, %s : index
          %p_kc = arith.muli %p_k, %channels : index
          %p_a = arith.addi %p_kc, %channel : index
          %p_v = memref.load %x[%p_a] : memref<1605632xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %channel : index
        memref.store %t, %partial[%out_index] : memref<16384xf32>
        memref.store %t2, %partial2[%out_index] : memref<16384xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted(%x: memref<1605632xf32>, %partial: memref<16384xf32>, %partial2: memref<16384xf32>, %save_mean: memref<64xf32>, %save_invstd: memref<64xf32>, %variance: memref<64xf32>, %running_mean: memref<64xf32>, %running_var: memref<64xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 256 : index
    %hw = arith.constant 12544 : index
    %channels = arith.constant 64 : index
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
        %shift = memref.load %x[%channel] : memref<1605632xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_kc = arith.muli %k, %channels : index
          %r_index = arith.addi %r_kc, %channel : index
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

  func.func @bn_apply(%x: memref<1605632xf32>, %save_mean: memref<64xf32>, %save_invstd: memref<64xf32>, %weight: memref<64xf32>, %bias: memref<64xf32>, %y: memref<1605632xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 12544 : index
    %channels = arith.constant 64 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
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

  func.func @nhwc_max_pool(%x: memref<1605632xf32>, %out: memref<401408xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c64 = arith.constant 64 : index
    %c56 = arith.constant 56 : index
    %c112 = arith.constant 112 : index
    %c2 = arith.constant 2 : index
    %c1 = arith.constant 1 : index
    %c113 = arith.constant 113 : index
    %c111 = arith.constant 111 : index
    %neg_inf = arith.constant 0xFF800000 : f32
    scf.for %i = %zero to %count step %one {
      %ch = arith.remui %i, %c64 : index
      %pix = arith.divui %i, %c64 : index
      %ox = arith.remui %pix, %c56 : index
      %r1 = arith.divui %pix, %c56 : index
      %oy = arith.remui %r1, %c56 : index
      %b = arith.divui %r1, %c56 : index
      %b_h = arith.muli %b, %c112 : index
      %h0 = arith.muli %oy, %c2 : index
      %w0 = arith.muli %ox, %c2 : index
      %py_0 = arith.addi %h0, %zero : index
      %loy_0 = arith.cmpi uge, %py_0, %c1 : index
      %hiy_0 = arith.cmpi ult, %py_0, %c113 : index
      %iny_0 = arith.andi %loy_0, %hiy_0 : i1
      %sy_0 = arith.addi %py_0, %c111 : index
      %cy_0 = arith.remui %sy_0, %c112 : index
      %bh_0 = arith.addi %b_h, %cy_0 : index
      %bhw_0 = arith.muli %bh_0, %c112 : index
      %px_0_0 = arith.addi %w0, %zero : index
      %lox_0_0 = arith.cmpi uge, %px_0_0, %c1 : index
      %hix_0_0 = arith.cmpi ult, %px_0_0, %c113 : index
      %inx_0_0 = arith.andi %lox_0_0, %hix_0_0 : i1
      %sx_0_0 = arith.addi %px_0_0, %c111 : index
      %cx_0_0 = arith.remui %sx_0_0, %c112 : index
      %in_0_0 = arith.andi %iny_0, %inx_0_0 : i1
      %p_0_0 = arith.addi %bhw_0, %cx_0_0 : index
      %pc_0_0 = arith.muli %p_0_0, %c64 : index
      %addr_0_0 = arith.addi %pc_0_0, %ch : index
      %ld_0_0 = memref.load %x[%addr_0_0] : memref<1605632xf32>
      %v_0_0 = arith.select %in_0_0, %ld_0_0, %neg_inf : f32
      %px_0_1 = arith.addi %w0, %c1 : index
      %lox_0_1 = arith.cmpi uge, %px_0_1, %c1 : index
      %hix_0_1 = arith.cmpi ult, %px_0_1, %c113 : index
      %inx_0_1 = arith.andi %lox_0_1, %hix_0_1 : i1
      %sx_0_1 = arith.addi %px_0_1, %c111 : index
      %cx_0_1 = arith.remui %sx_0_1, %c112 : index
      %in_0_1 = arith.andi %iny_0, %inx_0_1 : i1
      %p_0_1 = arith.addi %bhw_0, %cx_0_1 : index
      %pc_0_1 = arith.muli %p_0_1, %c64 : index
      %addr_0_1 = arith.addi %pc_0_1, %ch : index
      %ld_0_1 = memref.load %x[%addr_0_1] : memref<1605632xf32>
      %v_0_1 = arith.select %in_0_1, %ld_0_1, %neg_inf : f32
      %gt_0_1 = arith.cmpf ogt, %v_0_1, %v_0_0 : f32
      %m_0_1 = arith.select %gt_0_1, %v_0_1, %v_0_0 : f32
      %px_0_2 = arith.addi %w0, %c2 : index
      %lox_0_2 = arith.cmpi uge, %px_0_2, %c1 : index
      %hix_0_2 = arith.cmpi ult, %px_0_2, %c113 : index
      %inx_0_2 = arith.andi %lox_0_2, %hix_0_2 : i1
      %sx_0_2 = arith.addi %px_0_2, %c111 : index
      %cx_0_2 = arith.remui %sx_0_2, %c112 : index
      %in_0_2 = arith.andi %iny_0, %inx_0_2 : i1
      %p_0_2 = arith.addi %bhw_0, %cx_0_2 : index
      %pc_0_2 = arith.muli %p_0_2, %c64 : index
      %addr_0_2 = arith.addi %pc_0_2, %ch : index
      %ld_0_2 = memref.load %x[%addr_0_2] : memref<1605632xf32>
      %v_0_2 = arith.select %in_0_2, %ld_0_2, %neg_inf : f32
      %gt_0_2 = arith.cmpf ogt, %v_0_2, %m_0_1 : f32
      %m_0_2 = arith.select %gt_0_2, %v_0_2, %m_0_1 : f32
      %py_1 = arith.addi %h0, %c1 : index
      %loy_1 = arith.cmpi uge, %py_1, %c1 : index
      %hiy_1 = arith.cmpi ult, %py_1, %c113 : index
      %iny_1 = arith.andi %loy_1, %hiy_1 : i1
      %sy_1 = arith.addi %py_1, %c111 : index
      %cy_1 = arith.remui %sy_1, %c112 : index
      %bh_1 = arith.addi %b_h, %cy_1 : index
      %bhw_1 = arith.muli %bh_1, %c112 : index
      %px_1_0 = arith.addi %w0, %zero : index
      %lox_1_0 = arith.cmpi uge, %px_1_0, %c1 : index
      %hix_1_0 = arith.cmpi ult, %px_1_0, %c113 : index
      %inx_1_0 = arith.andi %lox_1_0, %hix_1_0 : i1
      %sx_1_0 = arith.addi %px_1_0, %c111 : index
      %cx_1_0 = arith.remui %sx_1_0, %c112 : index
      %in_1_0 = arith.andi %iny_1, %inx_1_0 : i1
      %p_1_0 = arith.addi %bhw_1, %cx_1_0 : index
      %pc_1_0 = arith.muli %p_1_0, %c64 : index
      %addr_1_0 = arith.addi %pc_1_0, %ch : index
      %ld_1_0 = memref.load %x[%addr_1_0] : memref<1605632xf32>
      %v_1_0 = arith.select %in_1_0, %ld_1_0, %neg_inf : f32
      %gt_1_0 = arith.cmpf ogt, %v_1_0, %m_0_2 : f32
      %m_1_0 = arith.select %gt_1_0, %v_1_0, %m_0_2 : f32
      %px_1_1 = arith.addi %w0, %c1 : index
      %lox_1_1 = arith.cmpi uge, %px_1_1, %c1 : index
      %hix_1_1 = arith.cmpi ult, %px_1_1, %c113 : index
      %inx_1_1 = arith.andi %lox_1_1, %hix_1_1 : i1
      %sx_1_1 = arith.addi %px_1_1, %c111 : index
      %cx_1_1 = arith.remui %sx_1_1, %c112 : index
      %in_1_1 = arith.andi %iny_1, %inx_1_1 : i1
      %p_1_1 = arith.addi %bhw_1, %cx_1_1 : index
      %pc_1_1 = arith.muli %p_1_1, %c64 : index
      %addr_1_1 = arith.addi %pc_1_1, %ch : index
      %ld_1_1 = memref.load %x[%addr_1_1] : memref<1605632xf32>
      %v_1_1 = arith.select %in_1_1, %ld_1_1, %neg_inf : f32
      %gt_1_1 = arith.cmpf ogt, %v_1_1, %m_1_0 : f32
      %m_1_1 = arith.select %gt_1_1, %v_1_1, %m_1_0 : f32
      %px_1_2 = arith.addi %w0, %c2 : index
      %lox_1_2 = arith.cmpi uge, %px_1_2, %c1 : index
      %hix_1_2 = arith.cmpi ult, %px_1_2, %c113 : index
      %inx_1_2 = arith.andi %lox_1_2, %hix_1_2 : i1
      %sx_1_2 = arith.addi %px_1_2, %c111 : index
      %cx_1_2 = arith.remui %sx_1_2, %c112 : index
      %in_1_2 = arith.andi %iny_1, %inx_1_2 : i1
      %p_1_2 = arith.addi %bhw_1, %cx_1_2 : index
      %pc_1_2 = arith.muli %p_1_2, %c64 : index
      %addr_1_2 = arith.addi %pc_1_2, %ch : index
      %ld_1_2 = memref.load %x[%addr_1_2] : memref<1605632xf32>
      %v_1_2 = arith.select %in_1_2, %ld_1_2, %neg_inf : f32
      %gt_1_2 = arith.cmpf ogt, %v_1_2, %m_1_1 : f32
      %m_1_2 = arith.select %gt_1_2, %v_1_2, %m_1_1 : f32
      %py_2 = arith.addi %h0, %c2 : index
      %loy_2 = arith.cmpi uge, %py_2, %c1 : index
      %hiy_2 = arith.cmpi ult, %py_2, %c113 : index
      %iny_2 = arith.andi %loy_2, %hiy_2 : i1
      %sy_2 = arith.addi %py_2, %c111 : index
      %cy_2 = arith.remui %sy_2, %c112 : index
      %bh_2 = arith.addi %b_h, %cy_2 : index
      %bhw_2 = arith.muli %bh_2, %c112 : index
      %px_2_0 = arith.addi %w0, %zero : index
      %lox_2_0 = arith.cmpi uge, %px_2_0, %c1 : index
      %hix_2_0 = arith.cmpi ult, %px_2_0, %c113 : index
      %inx_2_0 = arith.andi %lox_2_0, %hix_2_0 : i1
      %sx_2_0 = arith.addi %px_2_0, %c111 : index
      %cx_2_0 = arith.remui %sx_2_0, %c112 : index
      %in_2_0 = arith.andi %iny_2, %inx_2_0 : i1
      %p_2_0 = arith.addi %bhw_2, %cx_2_0 : index
      %pc_2_0 = arith.muli %p_2_0, %c64 : index
      %addr_2_0 = arith.addi %pc_2_0, %ch : index
      %ld_2_0 = memref.load %x[%addr_2_0] : memref<1605632xf32>
      %v_2_0 = arith.select %in_2_0, %ld_2_0, %neg_inf : f32
      %gt_2_0 = arith.cmpf ogt, %v_2_0, %m_1_2 : f32
      %m_2_0 = arith.select %gt_2_0, %v_2_0, %m_1_2 : f32
      %px_2_1 = arith.addi %w0, %c1 : index
      %lox_2_1 = arith.cmpi uge, %px_2_1, %c1 : index
      %hix_2_1 = arith.cmpi ult, %px_2_1, %c113 : index
      %inx_2_1 = arith.andi %lox_2_1, %hix_2_1 : i1
      %sx_2_1 = arith.addi %px_2_1, %c111 : index
      %cx_2_1 = arith.remui %sx_2_1, %c112 : index
      %in_2_1 = arith.andi %iny_2, %inx_2_1 : i1
      %p_2_1 = arith.addi %bhw_2, %cx_2_1 : index
      %pc_2_1 = arith.muli %p_2_1, %c64 : index
      %addr_2_1 = arith.addi %pc_2_1, %ch : index
      %ld_2_1 = memref.load %x[%addr_2_1] : memref<1605632xf32>
      %v_2_1 = arith.select %in_2_1, %ld_2_1, %neg_inf : f32
      %gt_2_1 = arith.cmpf ogt, %v_2_1, %m_2_0 : f32
      %m_2_1 = arith.select %gt_2_1, %v_2_1, %m_2_0 : f32
      %px_2_2 = arith.addi %w0, %c2 : index
      %lox_2_2 = arith.cmpi uge, %px_2_2, %c1 : index
      %hix_2_2 = arith.cmpi ult, %px_2_2, %c113 : index
      %inx_2_2 = arith.andi %lox_2_2, %hix_2_2 : i1
      %sx_2_2 = arith.addi %px_2_2, %c111 : index
      %cx_2_2 = arith.remui %sx_2_2, %c112 : index
      %in_2_2 = arith.andi %iny_2, %inx_2_2 : i1
      %p_2_2 = arith.addi %bhw_2, %cx_2_2 : index
      %pc_2_2 = arith.muli %p_2_2, %c64 : index
      %addr_2_2 = arith.addi %pc_2_2, %ch : index
      %ld_2_2 = memref.load %x[%addr_2_2] : memref<1605632xf32>
      %v_2_2 = arith.select %in_2_2, %ld_2_2, %neg_inf : f32
      %gt_2_2 = arith.cmpf ogt, %v_2_2, %m_2_1 : f32
      %m_2_2 = arith.select %gt_2_2, %v_2_2, %m_2_1 : f32
      memref.store %m_2_2, %out[%i] : memref<401408xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @to_krsc(%weight: memref<36864xf32>, %krsc: memref<36864xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %count = arith.constant 36864 : index
    %channels = arith.constant 64 : index
    %taps = arith.constant 9 : index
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
      memref.store %w, %krsc[%i] : memref<36864xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_0(%input: memref<401408xf32>, %weight: memref<36864xf32>, %output: memref<401408xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 64 : index
    %plane = arith.constant 200704 : index
    %batch_stride = arith.constant 200704 : index
    %out_length = arith.constant 3136 : index
    %terms = arith.constant 576 : index
    %taps = arith.constant 576 : index
    %kernel_w = arith.constant 192 : index
    %out_w = arith.constant 56 : index
    %stride_h = arith.constant 3584 : index
    %step_w = arith.constant 64 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 56 : index
    %extent_h = arith.constant 56 : index
    %shift_h = arith.constant 55 : index
    %pad_w = arith.constant 64 : index
    %limit_w = arith.constant 3647 : index
    %extent_w = arith.constant 3584 : index
    %shift_w = arith.constant 3520 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 64 : index
    %store_capacity = arith.constant 401408 : index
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
        %same = arith.cmpf ogt, %sum, %sum : f32
        %stored = arith.select %same, %sum, %sum : f32
        %out_index = arith.addi %out_base, %position : index
        %store_column = arith.remui %out_index, %out_length : index
        %height_index = arith.remui %out_index, %one : index
        %store_row = arith.divui %out_index, %out_length : index
        %image = arith.divui %store_row, %store_channels : index
        %store_channel = arith.remui %store_row, %store_channels : index
        %image_base = arith.muli %image, %out_length : index
        %pixel = arith.addi %image_base, %store_column : index
        %pixel_base = arith.muli %pixel, %store_channels : index
        %address_raw = arith.addi %pixel_base, %store_channel : index
        %store_address = arith.remui %address_raw, %store_capacity : index
        %height_ok = arith.cmpi ult, %height_index, %one : index
        %column_ok = arith.cmpi ult, %store_column, %out_length : index
        %live = arith.andi %height_ok, %column_ok : i1
        scf.if %live {
          memref.store %stored, %output[%store_address] : memref<401408xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_0(%x: memref<401408xf32>, %partial: memref<12544xf32>, %partial2: memref<12544xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %chw = arith.constant 200704 : index
    %channels = arith.constant 64 : index
    %chunk = arith.constant 32 : index
    %chunks = arith.constant 196 : index
    %per_plane = arith.constant 98 : index
    %fzero = arith.constant 0x00000000 : f32
    scf.for %s = %zero to %count step %one {
      %chunk_base = arith.muli %s, %chunk : index
      %out_base = arith.muli %s, %channels : index
      scf.for %channel = %zero to %channels step %one {
        %center = memref.load %x[%channel] : memref<401408xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_k = arith.addi %chunk_base, %k : index
          %p_kc = arith.muli %p_k, %channels : index
          %p_a = arith.addi %p_kc, %channel : index
          %p_v = memref.load %x[%p_a] : memref<401408xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %channel : index
        memref.store %t, %partial[%out_index] : memref<12544xf32>
        memref.store %t2, %partial2[%out_index] : memref<12544xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_0(%x: memref<401408xf32>, %partial: memref<12544xf32>, %partial2: memref<12544xf32>, %save_mean: memref<64xf32>, %save_invstd: memref<64xf32>, %variance: memref<64xf32>, %running_mean: memref<64xf32>, %running_var: memref<64xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 196 : index
    %hw = arith.constant 3136 : index
    %channels = arith.constant 64 : index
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
        %shift = memref.load %x[%channel] : memref<401408xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_kc = arith.muli %k, %channels : index
          %r_index = arith.addi %r_kc, %channel : index
          %r_v = memref.load %partial[%r_index] : memref<12544xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<12544xf32>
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

  func.func @bn_apply_0(%x: memref<401408xf32>, %save_mean: memref<64xf32>, %save_invstd: memref<64xf32>, %weight: memref<64xf32>, %bias: memref<64xf32>, %y: memref<401408xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %channels = arith.constant 64 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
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

  func.func @bn_apply_1(%x: memref<401408xf32>, %save_mean: memref<64xf32>, %save_invstd: memref<64xf32>, %weight: memref<64xf32>, %bias: memref<64xf32>, %operand0: memref<401408xf32>, %y: memref<401408xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %channels = arith.constant 64 : index
    %k1_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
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

  func.func @bn_apply_2(%x: memref<401408xf32>, %save_mean: memref<64xf32>, %save_invstd: memref<64xf32>, %weight: memref<64xf32>, %bias: memref<64xf32>, %operand0: memref<401408xf32>, %y: memref<401408xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %channels = arith.constant 64 : index
    %k1_f0 = arith.constant 0x00000000 : f32
    %rna_mag = arith.constant 2147483647 : i32
    %rna_inf = arith.constant 2139095040 : i32
    %rna_half = arith.constant 4096 : i32
    %rna_keep = arith.constant -8192 : i32
    %rna_canon = arith.constant 2143289344 : i32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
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
      %rna_b = arith.bitcast %tail1 : f32 to i32
      %rna_m = arith.andi %rna_b, %rna_mag : i32
      %rna_n = arith.cmpi ugt, %rna_m, %rna_inf : i32
      %rna_a = arith.addi %rna_b, %rna_half : i32
      %rna_k = arith.andi %rna_a, %rna_keep : i32
      %rna_s = arith.select %rna_n, %rna_canon, %rna_k : i32
      %rna_r = arith.bitcast %rna_s : i32 to f32
      memref.store %rna_r, %y[%i] : memref<401408xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @to_krsc_0(%weight: memref<73728xf32>, %krsc: memref<73728xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %count = arith.constant 73728 : index
    %channels = arith.constant 64 : index
    %taps = arith.constant 9 : index
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %rest = arith.divui %i, %channels : index
      %tap = arith.remui %rest, %taps : index
      %oc = arith.divui %rest, %taps : index
      %row0 = arith.muli %oc, %channels : index
      %row = arith.addi %row0, %channel : index
      %base = arith.muli %row, %taps : index
      %index = arith.addi %base, %tap : index
      %w = memref.load %weight[%index] : memref<73728xf32>
      memref.store %w, %krsc[%i] : memref<73728xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_1(%input: memref<401408xf32>, %weight: memref<73728xf32>, %output: memref<200704xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %plane = arith.constant 200704 : index
    %batch_stride = arith.constant 200704 : index
    %out_length = arith.constant 784 : index
    %terms = arith.constant 576 : index
    %taps = arith.constant 576 : index
    %kernel_w = arith.constant 192 : index
    %out_w = arith.constant 28 : index
    %stride_h = arith.constant 3584 : index
    %step_h = arith.constant 2 : index
    %step_w = arith.constant 128 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 56 : index
    %extent_h = arith.constant 56 : index
    %shift_h = arith.constant 55 : index
    %pad_w = arith.constant 64 : index
    %limit_w = arith.constant 3647 : index
    %extent_w = arith.constant 3584 : index
    %shift_w = arith.constant 3520 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 128 : index
    %store_capacity = arith.constant 200704 : index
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
          %x = memref.load %input[%address] : memref<401408xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<73728xf32>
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
        %same = arith.cmpf ogt, %sum, %sum : f32
        %stored = arith.select %same, %sum, %sum : f32
        %out_index = arith.addi %out_base, %position : index
        %store_column = arith.remui %out_index, %out_length : index
        %height_index = arith.remui %out_index, %one : index
        %store_row = arith.divui %out_index, %out_length : index
        %image = arith.divui %store_row, %store_channels : index
        %store_channel = arith.remui %store_row, %store_channels : index
        %image_base = arith.muli %image, %out_length : index
        %pixel = arith.addi %image_base, %store_column : index
        %pixel_base = arith.muli %pixel, %store_channels : index
        %address_raw = arith.addi %pixel_base, %store_channel : index
        %store_address = arith.remui %address_raw, %store_capacity : index
        %height_ok = arith.cmpi ult, %height_index, %one : index
        %column_ok = arith.cmpi ult, %store_column, %out_length : index
        %live = arith.andi %height_ok, %column_ok : i1
        scf.if %live {
          memref.store %stored, %output[%store_address] : memref<200704xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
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

  func.func @bn_apply_3(%x: memref<200704xf32>, %save_mean: memref<128xf32>, %save_invstd: memref<128xf32>, %weight: memref<128xf32>, %bias: memref<128xf32>, %y: memref<200704xf32>, %count: index) {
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

  func.func @to_krsc_1(%weight: memref<147456xf32>, %krsc: memref<147456xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %count = arith.constant 147456 : index
    %channels = arith.constant 128 : index
    %taps = arith.constant 9 : index
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %rest = arith.divui %i, %channels : index
      %tap = arith.remui %rest, %taps : index
      %oc = arith.divui %rest, %taps : index
      %row0 = arith.muli %oc, %channels : index
      %row = arith.addi %row0, %channel : index
      %base = arith.muli %row, %taps : index
      %index = arith.addi %base, %tap : index
      %w = memref.load %weight[%index] : memref<147456xf32>
      memref.store %w, %krsc[%i] : memref<147456xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_2(%input: memref<200704xf32>, %weight: memref<147456xf32>, %output: memref<200704xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %plane = arith.constant 100352 : index
    %batch_stride = arith.constant 100352 : index
    %out_length = arith.constant 784 : index
    %terms = arith.constant 1152 : index
    %taps = arith.constant 1152 : index
    %kernel_w = arith.constant 384 : index
    %out_w = arith.constant 28 : index
    %stride_h = arith.constant 3584 : index
    %step_w = arith.constant 128 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 28 : index
    %extent_h = arith.constant 28 : index
    %shift_h = arith.constant 27 : index
    %pad_w = arith.constant 128 : index
    %limit_w = arith.constant 3711 : index
    %extent_w = arith.constant 3584 : index
    %shift_w = arith.constant 3456 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 128 : index
    %store_capacity = arith.constant 200704 : index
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
          %x = memref.load %input[%address] : memref<200704xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<147456xf32>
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
        %same = arith.cmpf ogt, %sum, %sum : f32
        %stored = arith.select %same, %sum, %sum : f32
        %out_index = arith.addi %out_base, %position : index
        %store_column = arith.remui %out_index, %out_length : index
        %height_index = arith.remui %out_index, %one : index
        %store_row = arith.divui %out_index, %out_length : index
        %image = arith.divui %store_row, %store_channels : index
        %store_channel = arith.remui %store_row, %store_channels : index
        %image_base = arith.muli %image, %out_length : index
        %pixel = arith.addi %image_base, %store_column : index
        %pixel_base = arith.muli %pixel, %store_channels : index
        %address_raw = arith.addi %pixel_base, %store_channel : index
        %store_address = arith.remui %address_raw, %store_capacity : index
        %height_ok = arith.cmpi ult, %height_index, %one : index
        %column_ok = arith.cmpi ult, %store_column, %out_length : index
        %live = arith.andi %height_ok, %column_ok : i1
        scf.if %live {
          memref.store %stored, %output[%store_address] : memref<200704xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_4(%x: memref<200704xf32>, %save_mean: memref<128xf32>, %save_invstd: memref<128xf32>, %weight: memref<128xf32>, %bias: memref<128xf32>, %y: memref<200704xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 784 : index
    %channels = arith.constant 128 : index
    %rna_mag = arith.constant 2147483647 : i32
    %rna_inf = arith.constant 2139095040 : i32
    %rna_half = arith.constant 4096 : i32
    %rna_keep = arith.constant -8192 : i32
    %rna_canon = arith.constant 2143289344 : i32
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
      %rna_b = arith.bitcast %affine : f32 to i32
      %rna_m = arith.andi %rna_b, %rna_mag : i32
      %rna_n = arith.cmpi ugt, %rna_m, %rna_inf : i32
      %rna_a = arith.addi %rna_b, %rna_half : i32
      %rna_k = arith.andi %rna_a, %rna_keep : i32
      %rna_s = arith.select %rna_n, %rna_canon, %rna_k : i32
      %rna_r = arith.bitcast %rna_s : i32 to f32
      memref.store %rna_r, %y[%i] : memref<200704xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_3(%input: memref<401408xf32>, %weight: memref<8192xf32>, %output: memref<200704xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 128 : index
    %plane = arith.constant 200704 : index
    %batch_stride = arith.constant 200704 : index
    %out_length = arith.constant 784 : index
    %terms = arith.constant 64 : index
    %taps = arith.constant 64 : index
    %kernel_w = arith.constant 64 : index
    %out_w = arith.constant 28 : index
    %stride_h = arith.constant 3584 : index
    %step_h = arith.constant 2 : index
    %step_w = arith.constant 128 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 128 : index
    %store_capacity = arith.constant 200704 : index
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
          %ch = arith.addi %scaled_h, %kh : index
          %scaled_w = arith.muli %ow, %step_w : index
          %cw = arith.addi %scaled_w, %kw : index
          %offset_h = arith.muli %ch, %stride_h : index
          %column = arith.addi %offset_h, %cw : index
          %local = arith.addi %row, %column : index
          %address = arith.addi %base, %local : index
          %x = memref.load %input[%address] : memref<401408xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<8192xf32>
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
        %same = arith.cmpf ogt, %sum, %sum : f32
        %stored = arith.select %same, %sum, %sum : f32
        %out_index = arith.addi %out_base, %position : index
        %store_column = arith.remui %out_index, %out_length : index
        %height_index = arith.remui %out_index, %one : index
        %store_row = arith.divui %out_index, %out_length : index
        %image = arith.divui %store_row, %store_channels : index
        %store_channel = arith.remui %store_row, %store_channels : index
        %image_base = arith.muli %image, %out_length : index
        %pixel = arith.addi %image_base, %store_column : index
        %pixel_base = arith.muli %pixel, %store_channels : index
        %address_raw = arith.addi %pixel_base, %store_channel : index
        %store_address = arith.remui %address_raw, %store_capacity : index
        %height_ok = arith.cmpi ult, %height_index, %one : index
        %column_ok = arith.cmpi ult, %store_column, %out_length : index
        %live = arith.andi %height_ok, %column_ok : i1
        scf.if %live {
          memref.store %stored, %output[%store_address] : memref<200704xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_5(%x: memref<200704xf32>, %save_mean: memref<128xf32>, %save_invstd: memref<128xf32>, %weight: memref<128xf32>, %bias: memref<128xf32>, %y: memref<200704xf32>, %count: index) {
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

  func.func @bn_apply_6(%x: memref<200704xf32>, %save_mean: memref<128xf32>, %save_invstd: memref<128xf32>, %weight: memref<128xf32>, %bias: memref<128xf32>, %operand0: memref<200704xf32>, %y: memref<200704xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 784 : index
    %channels = arith.constant 128 : index
    %k1_f0 = arith.constant 0x00000000 : f32
    %rna_mag = arith.constant 2147483647 : i32
    %rna_inf = arith.constant 2139095040 : i32
    %rna_half = arith.constant 4096 : i32
    %rna_keep = arith.constant -8192 : i32
    %rna_canon = arith.constant 2143289344 : i32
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
      %rna_b = arith.bitcast %tail1 : f32 to i32
      %rna_m = arith.andi %rna_b, %rna_mag : i32
      %rna_n = arith.cmpi ugt, %rna_m, %rna_inf : i32
      %rna_a = arith.addi %rna_b, %rna_half : i32
      %rna_k = arith.andi %rna_a, %rna_keep : i32
      %rna_s = arith.select %rna_n, %rna_canon, %rna_k : i32
      %rna_r = arith.bitcast %rna_s : i32 to f32
      memref.store %rna_r, %y[%i] : memref<200704xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @to_krsc_2(%weight: memref<294912xf32>, %krsc: memref<294912xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %count = arith.constant 294912 : index
    %channels = arith.constant 128 : index
    %taps = arith.constant 9 : index
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %rest = arith.divui %i, %channels : index
      %tap = arith.remui %rest, %taps : index
      %oc = arith.divui %rest, %taps : index
      %row0 = arith.muli %oc, %channels : index
      %row = arith.addi %row0, %channel : index
      %base = arith.muli %row, %taps : index
      %index = arith.addi %base, %tap : index
      %w = memref.load %weight[%index] : memref<294912xf32>
      memref.store %w, %krsc[%i] : memref<294912xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_4(%input: memref<200704xf32>, %weight: memref<294912xf32>, %output: memref<100352xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 256 : index
    %plane = arith.constant 100352 : index
    %batch_stride = arith.constant 100352 : index
    %out_length = arith.constant 196 : index
    %terms = arith.constant 1152 : index
    %taps = arith.constant 1152 : index
    %kernel_w = arith.constant 384 : index
    %out_w = arith.constant 14 : index
    %stride_h = arith.constant 3584 : index
    %step_h = arith.constant 2 : index
    %step_w = arith.constant 256 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 28 : index
    %extent_h = arith.constant 28 : index
    %shift_h = arith.constant 27 : index
    %pad_w = arith.constant 128 : index
    %limit_w = arith.constant 3711 : index
    %extent_w = arith.constant 3584 : index
    %shift_w = arith.constant 3456 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 256 : index
    %store_capacity = arith.constant 100352 : index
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
          %x = memref.load %input[%address] : memref<200704xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<294912xf32>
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
        %same = arith.cmpf ogt, %sum, %sum : f32
        %stored = arith.select %same, %sum, %sum : f32
        %out_index = arith.addi %out_base, %position : index
        %store_column = arith.remui %out_index, %out_length : index
        %height_index = arith.remui %out_index, %one : index
        %store_row = arith.divui %out_index, %out_length : index
        %image = arith.divui %store_row, %store_channels : index
        %store_channel = arith.remui %store_row, %store_channels : index
        %image_base = arith.muli %image, %out_length : index
        %pixel = arith.addi %image_base, %store_column : index
        %pixel_base = arith.muli %pixel, %store_channels : index
        %address_raw = arith.addi %pixel_base, %store_channel : index
        %store_address = arith.remui %address_raw, %store_capacity : index
        %height_ok = arith.cmpi ult, %height_index, %one : index
        %column_ok = arith.cmpi ult, %store_column, %out_length : index
        %live = arith.andi %height_ok, %column_ok : i1
        scf.if %live {
          memref.store %stored, %output[%store_address] : memref<100352xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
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

  func.func @bn_apply_7(%x: memref<100352xf32>, %save_mean: memref<256xf32>, %save_invstd: memref<256xf32>, %weight: memref<256xf32>, %bias: memref<256xf32>, %y: memref<100352xf32>, %count: index) {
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

  func.func @to_krsc_3(%weight: memref<589824xf32>, %krsc: memref<589824xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %count = arith.constant 589824 : index
    %channels = arith.constant 256 : index
    %taps = arith.constant 9 : index
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %rest = arith.divui %i, %channels : index
      %tap = arith.remui %rest, %taps : index
      %oc = arith.divui %rest, %taps : index
      %row0 = arith.muli %oc, %channels : index
      %row = arith.addi %row0, %channel : index
      %base = arith.muli %row, %taps : index
      %index = arith.addi %base, %tap : index
      %w = memref.load %weight[%index] : memref<589824xf32>
      memref.store %w, %krsc[%i] : memref<589824xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_5(%input: memref<100352xf32>, %weight: memref<589824xf32>, %output: memref<100352xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 256 : index
    %plane = arith.constant 50176 : index
    %batch_stride = arith.constant 50176 : index
    %out_length = arith.constant 196 : index
    %terms = arith.constant 2304 : index
    %taps = arith.constant 2304 : index
    %kernel_w = arith.constant 768 : index
    %out_w = arith.constant 14 : index
    %stride_h = arith.constant 3584 : index
    %step_w = arith.constant 256 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 14 : index
    %extent_h = arith.constant 14 : index
    %shift_h = arith.constant 13 : index
    %pad_w = arith.constant 256 : index
    %limit_w = arith.constant 3839 : index
    %extent_w = arith.constant 3584 : index
    %shift_w = arith.constant 3328 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 256 : index
    %store_capacity = arith.constant 100352 : index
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
          %x = memref.load %input[%address] : memref<100352xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<589824xf32>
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
        %same = arith.cmpf ogt, %sum, %sum : f32
        %stored = arith.select %same, %sum, %sum : f32
        %out_index = arith.addi %out_base, %position : index
        %store_column = arith.remui %out_index, %out_length : index
        %height_index = arith.remui %out_index, %one : index
        %store_row = arith.divui %out_index, %out_length : index
        %image = arith.divui %store_row, %store_channels : index
        %store_channel = arith.remui %store_row, %store_channels : index
        %image_base = arith.muli %image, %out_length : index
        %pixel = arith.addi %image_base, %store_column : index
        %pixel_base = arith.muli %pixel, %store_channels : index
        %address_raw = arith.addi %pixel_base, %store_channel : index
        %store_address = arith.remui %address_raw, %store_capacity : index
        %height_ok = arith.cmpi ult, %height_index, %one : index
        %column_ok = arith.cmpi ult, %store_column, %out_length : index
        %live = arith.andi %height_ok, %column_ok : i1
        scf.if %live {
          memref.store %stored, %output[%store_address] : memref<100352xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_8(%x: memref<100352xf32>, %save_mean: memref<256xf32>, %save_invstd: memref<256xf32>, %weight: memref<256xf32>, %bias: memref<256xf32>, %y: memref<100352xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 196 : index
    %channels = arith.constant 256 : index
    %rna_mag = arith.constant 2147483647 : i32
    %rna_inf = arith.constant 2139095040 : i32
    %rna_half = arith.constant 4096 : i32
    %rna_keep = arith.constant -8192 : i32
    %rna_canon = arith.constant 2143289344 : i32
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
      %rna_b = arith.bitcast %affine : f32 to i32
      %rna_m = arith.andi %rna_b, %rna_mag : i32
      %rna_n = arith.cmpi ugt, %rna_m, %rna_inf : i32
      %rna_a = arith.addi %rna_b, %rna_half : i32
      %rna_k = arith.andi %rna_a, %rna_keep : i32
      %rna_s = arith.select %rna_n, %rna_canon, %rna_k : i32
      %rna_r = arith.bitcast %rna_s : i32 to f32
      memref.store %rna_r, %y[%i] : memref<100352xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_6(%input: memref<200704xf32>, %weight: memref<32768xf32>, %output: memref<100352xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 256 : index
    %plane = arith.constant 100352 : index
    %batch_stride = arith.constant 100352 : index
    %out_length = arith.constant 196 : index
    %terms = arith.constant 128 : index
    %taps = arith.constant 128 : index
    %kernel_w = arith.constant 128 : index
    %out_w = arith.constant 14 : index
    %stride_h = arith.constant 3584 : index
    %step_h = arith.constant 2 : index
    %step_w = arith.constant 256 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 256 : index
    %store_capacity = arith.constant 100352 : index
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
          %ch = arith.addi %scaled_h, %kh : index
          %scaled_w = arith.muli %ow, %step_w : index
          %cw = arith.addi %scaled_w, %kw : index
          %offset_h = arith.muli %ch, %stride_h : index
          %column = arith.addi %offset_h, %cw : index
          %local = arith.addi %row, %column : index
          %address = arith.addi %base, %local : index
          %x = memref.load %input[%address] : memref<200704xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<32768xf32>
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
        %same = arith.cmpf ogt, %sum, %sum : f32
        %stored = arith.select %same, %sum, %sum : f32
        %out_index = arith.addi %out_base, %position : index
        %store_column = arith.remui %out_index, %out_length : index
        %height_index = arith.remui %out_index, %one : index
        %store_row = arith.divui %out_index, %out_length : index
        %image = arith.divui %store_row, %store_channels : index
        %store_channel = arith.remui %store_row, %store_channels : index
        %image_base = arith.muli %image, %out_length : index
        %pixel = arith.addi %image_base, %store_column : index
        %pixel_base = arith.muli %pixel, %store_channels : index
        %address_raw = arith.addi %pixel_base, %store_channel : index
        %store_address = arith.remui %address_raw, %store_capacity : index
        %height_ok = arith.cmpi ult, %height_index, %one : index
        %column_ok = arith.cmpi ult, %store_column, %out_length : index
        %live = arith.andi %height_ok, %column_ok : i1
        scf.if %live {
          memref.store %stored, %output[%store_address] : memref<100352xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_9(%x: memref<100352xf32>, %save_mean: memref<256xf32>, %save_invstd: memref<256xf32>, %weight: memref<256xf32>, %bias: memref<256xf32>, %y: memref<100352xf32>, %count: index) {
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

  func.func @bn_apply_10(%x: memref<100352xf32>, %save_mean: memref<256xf32>, %save_invstd: memref<256xf32>, %weight: memref<256xf32>, %bias: memref<256xf32>, %operand0: memref<100352xf32>, %y: memref<100352xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 196 : index
    %channels = arith.constant 256 : index
    %k1_f0 = arith.constant 0x00000000 : f32
    %rna_mag = arith.constant 2147483647 : i32
    %rna_inf = arith.constant 2139095040 : i32
    %rna_half = arith.constant 4096 : i32
    %rna_keep = arith.constant -8192 : i32
    %rna_canon = arith.constant 2143289344 : i32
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
      %rna_b = arith.bitcast %tail1 : f32 to i32
      %rna_m = arith.andi %rna_b, %rna_mag : i32
      %rna_n = arith.cmpi ugt, %rna_m, %rna_inf : i32
      %rna_a = arith.addi %rna_b, %rna_half : i32
      %rna_k = arith.andi %rna_a, %rna_keep : i32
      %rna_s = arith.select %rna_n, %rna_canon, %rna_k : i32
      %rna_r = arith.bitcast %rna_s : i32 to f32
      memref.store %rna_r, %y[%i] : memref<100352xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @to_krsc_4(%weight: memref<1179648xf32>, %krsc: memref<1179648xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %count = arith.constant 1179648 : index
    %channels = arith.constant 256 : index
    %taps = arith.constant 9 : index
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %rest = arith.divui %i, %channels : index
      %tap = arith.remui %rest, %taps : index
      %oc = arith.divui %rest, %taps : index
      %row0 = arith.muli %oc, %channels : index
      %row = arith.addi %row0, %channel : index
      %base = arith.muli %row, %taps : index
      %index = arith.addi %base, %tap : index
      %w = memref.load %weight[%index] : memref<1179648xf32>
      memref.store %w, %krsc[%i] : memref<1179648xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_7(%input: memref<100352xf32>, %weight: memref<1179648xf32>, %output: memref<50176xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 512 : index
    %plane = arith.constant 50176 : index
    %batch_stride = arith.constant 50176 : index
    %out_length = arith.constant 49 : index
    %terms = arith.constant 2304 : index
    %taps = arith.constant 2304 : index
    %kernel_w = arith.constant 768 : index
    %out_w = arith.constant 7 : index
    %stride_h = arith.constant 3584 : index
    %step_h = arith.constant 2 : index
    %step_w = arith.constant 512 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 14 : index
    %extent_h = arith.constant 14 : index
    %shift_h = arith.constant 13 : index
    %pad_w = arith.constant 256 : index
    %limit_w = arith.constant 3839 : index
    %extent_w = arith.constant 3584 : index
    %shift_w = arith.constant 3328 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 512 : index
    %store_capacity = arith.constant 50176 : index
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
          %x = memref.load %input[%address] : memref<100352xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<1179648xf32>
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
        %same = arith.cmpf ogt, %sum, %sum : f32
        %stored = arith.select %same, %sum, %sum : f32
        %out_index = arith.addi %out_base, %position : index
        %store_column = arith.remui %out_index, %out_length : index
        %height_index = arith.remui %out_index, %one : index
        %store_row = arith.divui %out_index, %out_length : index
        %image = arith.divui %store_row, %store_channels : index
        %store_channel = arith.remui %store_row, %store_channels : index
        %image_base = arith.muli %image, %out_length : index
        %pixel = arith.addi %image_base, %store_column : index
        %pixel_base = arith.muli %pixel, %store_channels : index
        %address_raw = arith.addi %pixel_base, %store_channel : index
        %store_address = arith.remui %address_raw, %store_capacity : index
        %height_ok = arith.cmpi ult, %height_index, %one : index
        %column_ok = arith.cmpi ult, %store_column, %out_length : index
        %live = arith.andi %height_ok, %column_ok : i1
        scf.if %live {
          memref.store %stored, %output[%store_address] : memref<50176xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_stats_1(%x: memref<50176xf32>, %save_mean: memref<512xf32>, %save_invstd: memref<512xf32>, %variance: memref<512xf32>, %running_mean: memref<512xf32>, %running_var: memref<512xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 49 : index
    %chw = arith.constant 25088 : index
    %channels = arith.constant 512 : index
    %d = arith.constant 98 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x42C40000 : f32
    %fdegrees = arith.constant 0x42C20000 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %plane = arith.muli %channel, %hw : index
      scf.for %slot = %zero to %one step %one {
        %sum = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %s_kc = arith.muli %k, %channels : index
          %s_a = arith.addi %s_kc, %channel : index
          %s_v = memref.load %x[%s_a] : memref<50176xf32>
          %s_next = arith.addf %acc, %s_v : f32
          scf.yield %s_next : f32
        } {kcert.id = "loop0.0.0"}
        %mean = arith.divf %sum, %fcount : f32
        %sq = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %q_kc = arith.muli %k, %channels : index
          %q_a = arith.addi %q_kc, %channel : index
          %q_v = memref.load %x[%q_a] : memref<50176xf32>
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
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @bn_apply_11(%x: memref<50176xf32>, %save_mean: memref<512xf32>, %save_invstd: memref<512xf32>, %weight: memref<512xf32>, %bias: memref<512xf32>, %y: memref<50176xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 49 : index
    %channels = arith.constant 512 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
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

  func.func @to_krsc_5(%weight: memref<2359296xf32>, %krsc: memref<2359296xf32>) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %count = arith.constant 2359296 : index
    %channels = arith.constant 512 : index
    %taps = arith.constant 9 : index
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %rest = arith.divui %i, %channels : index
      %tap = arith.remui %rest, %taps : index
      %oc = arith.divui %rest, %taps : index
      %row0 = arith.muli %oc, %channels : index
      %row = arith.addi %row0, %channel : index
      %base = arith.muli %row, %taps : index
      %index = arith.addi %base, %tap : index
      %w = memref.load %weight[%index] : memref<2359296xf32>
      memref.store %w, %krsc[%i] : memref<2359296xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_8(%input: memref<50176xf32>, %weight: memref<2359296xf32>, %output: memref<50176xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 512 : index
    %plane = arith.constant 25088 : index
    %batch_stride = arith.constant 25088 : index
    %out_length = arith.constant 49 : index
    %terms = arith.constant 4608 : index
    %taps = arith.constant 4608 : index
    %kernel_w = arith.constant 1536 : index
    %out_w = arith.constant 7 : index
    %stride_h = arith.constant 3584 : index
    %step_w = arith.constant 512 : index
    %pad_h = arith.constant 1 : index
    %limit_h = arith.constant 7 : index
    %extent_h = arith.constant 7 : index
    %shift_h = arith.constant 6 : index
    %pad_w = arith.constant 512 : index
    %limit_w = arith.constant 4095 : index
    %extent_w = arith.constant 3584 : index
    %shift_w = arith.constant 3072 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 512 : index
    %store_capacity = arith.constant 50176 : index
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
          %x = memref.load %input[%address] : memref<50176xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<2359296xf32>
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
        %same = arith.cmpf ogt, %sum, %sum : f32
        %stored = arith.select %same, %sum, %sum : f32
        %out_index = arith.addi %out_base, %position : index
        %store_column = arith.remui %out_index, %out_length : index
        %height_index = arith.remui %out_index, %one : index
        %store_row = arith.divui %out_index, %out_length : index
        %image = arith.divui %store_row, %store_channels : index
        %store_channel = arith.remui %store_row, %store_channels : index
        %image_base = arith.muli %image, %out_length : index
        %pixel = arith.addi %image_base, %store_column : index
        %pixel_base = arith.muli %pixel, %store_channels : index
        %address_raw = arith.addi %pixel_base, %store_channel : index
        %store_address = arith.remui %address_raw, %store_capacity : index
        %height_ok = arith.cmpi ult, %height_index, %one : index
        %column_ok = arith.cmpi ult, %store_column, %out_length : index
        %live = arith.andi %height_ok, %column_ok : i1
        scf.if %live {
          memref.store %stored, %output[%store_address] : memref<50176xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_12(%x: memref<50176xf32>, %save_mean: memref<512xf32>, %save_invstd: memref<512xf32>, %weight: memref<512xf32>, %bias: memref<512xf32>, %y: memref<50176xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 49 : index
    %channels = arith.constant 512 : index
    %rna_mag = arith.constant 2147483647 : i32
    %rna_inf = arith.constant 2139095040 : i32
    %rna_half = arith.constant 4096 : i32
    %rna_keep = arith.constant -8192 : i32
    %rna_canon = arith.constant 2143289344 : i32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
      %xv = memref.load %x[%i] : memref<50176xf32>
      %mean = memref.load %save_mean[%channel] : memref<512xf32>
      %centered = arith.subf %xv, %mean : f32
      %invstd = memref.load %save_invstd[%channel] : memref<512xf32>
      %normed = arith.mulf %centered, %invstd : f32
      %w = memref.load %weight[%channel] : memref<512xf32>
      %scaled = arith.mulf %normed, %w : f32
      %b = memref.load %bias[%channel] : memref<512xf32>
      %affine = arith.addf %scaled, %b : f32
      %rna_b = arith.bitcast %affine : f32 to i32
      %rna_m = arith.andi %rna_b, %rna_mag : i32
      %rna_n = arith.cmpi ugt, %rna_m, %rna_inf : i32
      %rna_a = arith.addi %rna_b, %rna_half : i32
      %rna_k = arith.andi %rna_a, %rna_keep : i32
      %rna_s = arith.select %rna_n, %rna_canon, %rna_k : i32
      %rna_r = arith.bitcast %rna_s : i32 to f32
      memref.store %rna_r, %y[%i] : memref<50176xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv2d_9(%input: memref<100352xf32>, %weight: memref<131072xf32>, %output: memref<50176xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %out_channels = arith.constant 512 : index
    %plane = arith.constant 50176 : index
    %batch_stride = arith.constant 50176 : index
    %out_length = arith.constant 49 : index
    %terms = arith.constant 256 : index
    %taps = arith.constant 256 : index
    %kernel_w = arith.constant 256 : index
    %out_w = arith.constant 7 : index
    %stride_h = arith.constant 3584 : index
    %step_h = arith.constant 2 : index
    %step_w = arith.constant 512 : index
    %zero_float = arith.constant 0.0 : f32
    %store_channels = arith.constant 512 : index
    %store_capacity = arith.constant 50176 : index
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
          %ch = arith.addi %scaled_h, %kh : index
          %scaled_w = arith.muli %ow, %step_w : index
          %cw = arith.addi %scaled_w, %kw : index
          %offset_h = arith.muli %ch, %stride_h : index
          %column = arith.addi %offset_h, %cw : index
          %local = arith.addi %row, %column : index
          %address = arith.addi %base, %local : index
          %x = memref.load %input[%address] : memref<100352xf32>
          %weight_index = arith.addi %weight_base, %t : index
          %w = memref.load %weight[%weight_index] : memref<131072xf32>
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
        %same = arith.cmpf ogt, %sum, %sum : f32
        %stored = arith.select %same, %sum, %sum : f32
        %out_index = arith.addi %out_base, %position : index
        %store_column = arith.remui %out_index, %out_length : index
        %height_index = arith.remui %out_index, %one : index
        %store_row = arith.divui %out_index, %out_length : index
        %image = arith.divui %store_row, %store_channels : index
        %store_channel = arith.remui %store_row, %store_channels : index
        %image_base = arith.muli %image, %out_length : index
        %pixel = arith.addi %image_base, %store_column : index
        %pixel_base = arith.muli %pixel, %store_channels : index
        %address_raw = arith.addi %pixel_base, %store_channel : index
        %store_address = arith.remui %address_raw, %store_capacity : index
        %height_ok = arith.cmpi ult, %height_index, %one : index
        %column_ok = arith.cmpi ult, %store_column, %out_length : index
        %live = arith.andi %height_ok, %column_ok : i1
        scf.if %live {
          memref.store %stored, %output[%store_address] : memref<50176xf32>
          scf.yield
        } else {
          scf.yield
        }
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_13(%x: memref<50176xf32>, %save_mean: memref<512xf32>, %save_invstd: memref<512xf32>, %weight: memref<512xf32>, %bias: memref<512xf32>, %y: memref<50176xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 49 : index
    %channels = arith.constant 512 : index
    %k1_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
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

  func.func @bn_apply_14(%x: memref<50176xf32>, %save_mean: memref<512xf32>, %save_invstd: memref<512xf32>, %weight: memref<512xf32>, %bias: memref<512xf32>, %operand0: memref<50176xf32>, %y: memref<50176xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 49 : index
    %channels = arith.constant 512 : index
    %k1_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %channel = arith.remui %i, %channels : index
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

  func.func @nhwc_to_nchw(%src: memref<50176xf32>, %dst: memref<50176xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %plane = arith.constant 49 : index
    %channels = arith.constant 512 : index
    scf.for %i = %zero to %count step %one {
      %pix = arith.remui %i, %plane : index
      %r1 = arith.divui %i, %plane : index
      %ch = arith.remui %r1, %channels : index
      %batch = arith.divui %r1, %channels : index
      %bp = arith.muli %batch, %plane : index
      %p_all = arith.addi %bp, %pix : index
      %pc = arith.muli %p_all, %channels : index
      %s_idx = arith.addi %pc, %ch : index
      %v = memref.load %src[%s_idx] : memref<50176xf32>
      memref.store %v, %dst[%i] : memref<50176xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @pool(%input: memref<50176xf32>, %output: memref<1024xf32>, %count: index) {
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
