module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%s122: memref<301056xf32>, %s0: memref<9408xf32>, %s64: memref<1xi64>, %s67: memref<1xi64>, %s70: memref<1xi64>, %s73: memref<1xi64>, %s76: memref<1xi64>, %s79: memref<1xi64>, %s82: memref<1xi64>, %s85: memref<1xi64>, %s88: memref<1xi64>, %s91: memref<1xi64>, %s94: memref<1xi64>, %s97: memref<1xi64>, %s100: memref<1xi64>, %s103: memref<1xi64>, %s106: memref<1xi64>, %s109: memref<1xi64>, %s112: memref<1xi64>, %s115: memref<1xi64>, %s118: memref<1xi64>, %s121: memref<1xi64>, %s62: memref<64xf32>, %s63: memref<64xf32>, %s1: memref<64xf32>, %s2: memref<64xf32>, %s3: memref<36864xf32>, %s65: memref<64xf32>, %s66: memref<64xf32>, %s4: memref<64xf32>, %s5: memref<64xf32>, %s6: memref<36864xf32>, %s68: memref<64xf32>, %s69: memref<64xf32>, %s7: memref<64xf32>, %s8: memref<64xf32>, %s9: memref<36864xf32>, %s71: memref<64xf32>, %s72: memref<64xf32>, %s10: memref<64xf32>, %s11: memref<64xf32>, %s12: memref<36864xf32>, %s74: memref<64xf32>, %s75: memref<64xf32>, %s13: memref<64xf32>, %s14: memref<64xf32>, %s15: memref<73728xf32>, %s77: memref<128xf32>, %s78: memref<128xf32>, %s16: memref<128xf32>, %s17: memref<128xf32>, %s18: memref<147456xf32>, %s80: memref<128xf32>, %s81: memref<128xf32>, %s19: memref<128xf32>, %s20: memref<128xf32>, %s21: memref<8192xf32>, %s83: memref<128xf32>, %s84: memref<128xf32>, %s22: memref<128xf32>, %s23: memref<128xf32>, %s24: memref<147456xf32>, %s86: memref<128xf32>, %s87: memref<128xf32>, %s25: memref<128xf32>, %s26: memref<128xf32>, %s27: memref<147456xf32>, %s89: memref<128xf32>, %s90: memref<128xf32>, %s28: memref<128xf32>, %s29: memref<128xf32>, %s30: memref<294912xf32>, %s92: memref<256xf32>, %s93: memref<256xf32>, %s31: memref<256xf32>, %s32: memref<256xf32>, %s33: memref<589824xf32>, %s95: memref<256xf32>, %s96: memref<256xf32>, %s34: memref<256xf32>, %s35: memref<256xf32>, %s36: memref<32768xf32>, %s98: memref<256xf32>, %s99: memref<256xf32>, %s37: memref<256xf32>, %s38: memref<256xf32>, %s39: memref<589824xf32>, %s101: memref<256xf32>, %s102: memref<256xf32>, %s40: memref<256xf32>, %s41: memref<256xf32>, %s42: memref<589824xf32>, %s104: memref<256xf32>, %s105: memref<256xf32>, %s43: memref<256xf32>, %s44: memref<256xf32>, %s45: memref<1179648xf32>, %s107: memref<512xf32>, %s108: memref<512xf32>, %s46: memref<512xf32>, %s47: memref<512xf32>, %s48: memref<2359296xf32>, %s110: memref<512xf32>, %s111: memref<512xf32>, %s49: memref<512xf32>, %s50: memref<512xf32>, %s51: memref<131072xf32>, %s113: memref<512xf32>, %s114: memref<512xf32>, %s52: memref<512xf32>, %s53: memref<512xf32>, %s54: memref<2359296xf32>, %s116: memref<512xf32>, %s117: memref<512xf32>, %s55: memref<512xf32>, %s56: memref<512xf32>, %s57: memref<2359296xf32>, %s119: memref<512xf32>, %s120: memref<512xf32>, %s58: memref<512xf32>, %s59: memref<512xf32>, %s60: memref<512000xf32>, %s61: memref<1000xf32>, %s226: memref<2000xf32>) {
    %c3687936 = arith.constant 3687936 : index
    %c25088 = arith.constant 25088 : index
    %c64 = arith.constant 64 : index
    %c147 = arith.constant 147 : index
    %c1605632 = arith.constant 1605632 : index
    %c1 = arith.constant 1 : index
    %c128 = arith.constant 128 : index
    %c65536 = arith.constant 65536 : index
    %c1024 = arith.constant 1024 : index
    %c1568 = arith.constant 1568 : index
    %c401408 = arith.constant 401408 : index
    %c921600 = arith.constant 921600 : index
    %c3200 = arith.constant 3200 : index
    %c288 = arith.constant 288 : index
    %c256 = arith.constant 256 : index
    %c200704 = arith.constant 200704 : index
    %c262144 = arith.constant 262144 : index
    %c802816 = arith.constant 802816 : index
    %c2048 = arith.constant 2048 : index
    %c392 = arith.constant 392 : index
    %c100352 = arith.constant 100352 : index
    %c516096 = arith.constant 516096 : index
    %c1792 = arith.constant 1792 : index
    %c512 = arith.constant 512 : index
    %c1048576 = arith.constant 1048576 : index
    %c4096 = arith.constant 4096 : index
    %c98 = arith.constant 98 : index
    %c50176 = arith.constant 50176 : index
    %c784 = arith.constant 784 : index
    %c294912 = arith.constant 294912 : index
    %c4194304 = arith.constant 4194304 : index
    %c8192 = arith.constant 8192 : index
    %c32 = arith.constant 32 : index
    %c26624 = arith.constant 26624 : index
    %c832 = arith.constant 832 : index
    %c2 = arith.constant 2 : index
    %c8 = arith.constant 8 : index
    %c1000 = arith.constant 1000 : index
    %c2000 = arith.constant 2000 : index
    %ws_conv_col_3687936_s0 = memref.alloc() : memref<3687936xf32>
    %ws_conv_part_1605632_s0 = memref.alloc() : memref<1605632xf32>
    %s123 = memref.alloc() : memref<1605632xf32>
    %ws_bn_16384_a_s2 = memref.alloc() : memref<16384xf32>
    %ws_bn_16384_b_s2 = memref.alloc() : memref<16384xf32>
    %s126 = memref.alloc() : memref<64xf32>
    %s127 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s2 = memref.alloc() : memref<64xf32>
    %s125 = memref.alloc() : memref<1605632xf32>
    %s128 = memref.alloc() : memref<401408xf32>
    %ws_conv_wgg_u_65536_s6 = memref.alloc() : memref<65536xf32>
    %ws_conv_wgg_v_1605632_s6 = memref.alloc() : memref<1605632xf32>
    %ws_conv_wgg_m_1605632_s6 = memref.alloc() : memref<1605632xf32>
    %s130 = memref.alloc() : memref<401408xf32>
    %ws_bn_4096_a_s7 = memref.alloc() : memref<4096xf32>
    %ws_bn_4096_b_s7 = memref.alloc() : memref<4096xf32>
    %s133 = memref.alloc() : memref<64xf32>
    %s134 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s7 = memref.alloc() : memref<64xf32>
    %s132 = memref.alloc() : memref<401408xf32>
    %ws_conv_wgg_u_65536_s10 = memref.alloc() : memref<65536xf32>
    %ws_conv_wgg_v_1605632_s10 = memref.alloc() : memref<1605632xf32>
    %ws_conv_wgg_m_1605632_s10 = memref.alloc() : memref<1605632xf32>
    %s135 = memref.alloc() : memref<401408xf32>
    %ws_bn_4096_a_s11 = memref.alloc() : memref<4096xf32>
    %ws_bn_4096_b_s11 = memref.alloc() : memref<4096xf32>
    %s138 = memref.alloc() : memref<64xf32>
    %s139 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s11 = memref.alloc() : memref<64xf32>
    %s137 = memref.alloc() : memref<401408xf32>
    %ws_conv_wgg_u_65536_s15 = memref.alloc() : memref<65536xf32>
    %ws_conv_wgg_v_1605632_s15 = memref.alloc() : memref<1605632xf32>
    %ws_conv_wgg_m_1605632_s15 = memref.alloc() : memref<1605632xf32>
    %s140 = memref.alloc() : memref<401408xf32>
    %ws_bn_4096_a_s16 = memref.alloc() : memref<4096xf32>
    %ws_bn_4096_b_s16 = memref.alloc() : memref<4096xf32>
    %s143 = memref.alloc() : memref<64xf32>
    %s144 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s16 = memref.alloc() : memref<64xf32>
    %s142 = memref.alloc() : memref<401408xf32>
    %ws_conv_wgg_u_65536_s19 = memref.alloc() : memref<65536xf32>
    %ws_conv_wgg_v_1605632_s19 = memref.alloc() : memref<1605632xf32>
    %ws_conv_wgg_m_1605632_s19 = memref.alloc() : memref<1605632xf32>
    %s145 = memref.alloc() : memref<401408xf32>
    %ws_bn_4096_a_s20 = memref.alloc() : memref<4096xf32>
    %ws_bn_4096_b_s20 = memref.alloc() : memref<4096xf32>
    %s148 = memref.alloc() : memref<64xf32>
    %s149 = memref.alloc() : memref<64xf32>
    %ws_bn_64_var_s20 = memref.alloc() : memref<64xf32>
    %s147 = memref.alloc() : memref<401408xf32>
    %ws_conv_col_921600_s24 = memref.alloc() : memref<921600xf32>
    %ws_conv_part_409600_s24 = memref.alloc() : memref<409600xf32>
    %s150 = memref.alloc() : memref<200704xf32>
    %ws_bn_4096_a_s25 = memref.alloc() : memref<4096xf32>
    %ws_bn_4096_b_s25 = memref.alloc() : memref<4096xf32>
    %s153 = memref.alloc() : memref<128xf32>
    %s154 = memref.alloc() : memref<128xf32>
    %ws_bn_128_var_s25 = memref.alloc() : memref<128xf32>
    %s152 = memref.alloc() : memref<200704xf32>
    %ws_conv_wgg_u_262144_s28 = memref.alloc() : memref<262144xf32>
    %ws_conv_wgg_v_802816_s28 = memref.alloc() : memref<802816xf32>
    %ws_conv_wgg_m_802816_s28 = memref.alloc() : memref<802816xf32>
    %s155 = memref.alloc() : memref<200704xf32>
    %ws_bn_4096_a_s29 = memref.alloc() : memref<4096xf32>
    %ws_bn_4096_b_s29 = memref.alloc() : memref<4096xf32>
    %s158 = memref.alloc() : memref<128xf32>
    %s159 = memref.alloc() : memref<128xf32>
    %ws_bn_128_var_s29 = memref.alloc() : memref<128xf32>
    %s157 = memref.alloc() : memref<200704xf32>
    %ws_conv_col_100352_s31 = memref.alloc() : memref<100352xf32>
    %ws_conv_part_200704_s31 = memref.alloc() : memref<200704xf32>
    %s160 = memref.alloc() : memref<200704xf32>
    %ws_bn_4096_a_s32 = memref.alloc() : memref<4096xf32>
    %ws_bn_4096_b_s32 = memref.alloc() : memref<4096xf32>
    %s163 = memref.alloc() : memref<128xf32>
    %s164 = memref.alloc() : memref<128xf32>
    %ws_bn_128_var_s32 = memref.alloc() : memref<128xf32>
    %ws_conv_wgg_u_262144_s36 = memref.alloc() : memref<262144xf32>
    %ws_conv_wgg_v_802816_s36 = memref.alloc() : memref<802816xf32>
    %ws_conv_wgg_m_802816_s36 = memref.alloc() : memref<802816xf32>
    %s165 = memref.alloc() : memref<200704xf32>
    %ws_bn_4096_a_s37 = memref.alloc() : memref<4096xf32>
    %ws_bn_4096_b_s37 = memref.alloc() : memref<4096xf32>
    %s168 = memref.alloc() : memref<128xf32>
    %s169 = memref.alloc() : memref<128xf32>
    %ws_bn_128_var_s37 = memref.alloc() : memref<128xf32>
    %s167 = memref.alloc() : memref<200704xf32>
    %ws_conv_wgg_u_262144_s40 = memref.alloc() : memref<262144xf32>
    %ws_conv_wgg_v_802816_s40 = memref.alloc() : memref<802816xf32>
    %ws_conv_wgg_m_802816_s40 = memref.alloc() : memref<802816xf32>
    %s170 = memref.alloc() : memref<200704xf32>
    %ws_bn_4096_a_s41 = memref.alloc() : memref<4096xf32>
    %ws_bn_4096_b_s41 = memref.alloc() : memref<4096xf32>
    %s173 = memref.alloc() : memref<128xf32>
    %s174 = memref.alloc() : memref<128xf32>
    %ws_bn_128_var_s41 = memref.alloc() : memref<128xf32>
    %s172 = memref.alloc() : memref<200704xf32>
    %ws_conv_col_516096_s45 = memref.alloc() : memref<516096xf32>
    %ws_conv_part_458752_s45 = memref.alloc() : memref<458752xf32>
    %s175 = memref.alloc() : memref<100352xf32>
    %s178 = memref.alloc() : memref<256xf32>
    %s179 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s46 = memref.alloc() : memref<256xf32>
    %s177 = memref.alloc() : memref<100352xf32>
    %ws_conv_wgg_u_1048576_s49 = memref.alloc() : memref<1048576xf32>
    %ws_conv_wgg_v_401408_s49 = memref.alloc() : memref<401408xf32>
    %ws_conv_wgg_m_401408_s49 = memref.alloc() : memref<401408xf32>
    %s180 = memref.alloc() : memref<100352xf32>
    %s183 = memref.alloc() : memref<256xf32>
    %s184 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s50 = memref.alloc() : memref<256xf32>
    %s182 = memref.alloc() : memref<100352xf32>
    %ws_conv_col_50176_s52 = memref.alloc() : memref<50176xf32>
    %ws_conv_part_200704_s52 = memref.alloc() : memref<200704xf32>
    %s185 = memref.alloc() : memref<100352xf32>
    %s188 = memref.alloc() : memref<256xf32>
    %s189 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s53 = memref.alloc() : memref<256xf32>
    %ws_conv_wgg_u_1048576_s57 = memref.alloc() : memref<1048576xf32>
    %ws_conv_wgg_v_401408_s57 = memref.alloc() : memref<401408xf32>
    %ws_conv_wgg_m_401408_s57 = memref.alloc() : memref<401408xf32>
    %s190 = memref.alloc() : memref<100352xf32>
    %s193 = memref.alloc() : memref<256xf32>
    %s194 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s58 = memref.alloc() : memref<256xf32>
    %s192 = memref.alloc() : memref<100352xf32>
    %ws_conv_wgg_u_1048576_s61 = memref.alloc() : memref<1048576xf32>
    %ws_conv_wgg_v_401408_s61 = memref.alloc() : memref<401408xf32>
    %ws_conv_wgg_m_401408_s61 = memref.alloc() : memref<401408xf32>
    %s195 = memref.alloc() : memref<100352xf32>
    %s198 = memref.alloc() : memref<256xf32>
    %s199 = memref.alloc() : memref<256xf32>
    %ws_bn_256_var_s62 = memref.alloc() : memref<256xf32>
    %s197 = memref.alloc() : memref<100352xf32>
    %ws_conv_col_294912_s66 = memref.alloc() : memref<294912xf32>
    %ws_conv_part_524288_s66 = memref.alloc() : memref<524288xf32>
    %s200 = memref.alloc() : memref<50176xf32>
    %s203 = memref.alloc() : memref<512xf32>
    %s204 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s67 = memref.alloc() : memref<512xf32>
    %s202 = memref.alloc() : memref<50176xf32>
    %ws_conv_wgg_u_4194304_s70 = memref.alloc() : memref<4194304xf32>
    %ws_conv_wgg_v_262144_s70 = memref.alloc() : memref<262144xf32>
    %ws_conv_wgg_m_262144_s70 = memref.alloc() : memref<262144xf32>
    %s205 = memref.alloc() : memref<50176xf32>
    %s208 = memref.alloc() : memref<512xf32>
    %s209 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s71 = memref.alloc() : memref<512xf32>
    %s207 = memref.alloc() : memref<50176xf32>
    %ws_conv_col_26624_s73 = memref.alloc() : memref<26624xf32>
    %ws_conv_part_425984_s73 = memref.alloc() : memref<425984xf32>
    %s210 = memref.alloc() : memref<50176xf32>
    %s213 = memref.alloc() : memref<512xf32>
    %s214 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s74 = memref.alloc() : memref<512xf32>
    %ws_conv_wgg_u_4194304_s78 = memref.alloc() : memref<4194304xf32>
    %ws_conv_wgg_v_262144_s78 = memref.alloc() : memref<262144xf32>
    %ws_conv_wgg_m_262144_s78 = memref.alloc() : memref<262144xf32>
    %s215 = memref.alloc() : memref<50176xf32>
    %s218 = memref.alloc() : memref<512xf32>
    %s219 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s79 = memref.alloc() : memref<512xf32>
    %s217 = memref.alloc() : memref<50176xf32>
    %ws_conv_wgg_u_4194304_s82 = memref.alloc() : memref<4194304xf32>
    %ws_conv_wgg_v_262144_s82 = memref.alloc() : memref<262144xf32>
    %ws_conv_wgg_m_262144_s82 = memref.alloc() : memref<262144xf32>
    %s220 = memref.alloc() : memref<50176xf32>
    %s223 = memref.alloc() : memref<512xf32>
    %s224 = memref.alloc() : memref<512xf32>
    %ws_bn_512_var_s83 = memref.alloc() : memref<512xf32>
    %s222 = memref.alloc() : memref<50176xf32>
    %s225 = memref.alloc() : memref<1024xf32>
    %ws_gemm_pad_a_4096_s88 = memref.alloc() : memref<4096xf32>
    %ws_gemm_pad_c_8000_s88 = memref.alloc() : memref<8000xf32>
    func.call @conv_im2col(%s122, %ws_conv_col_3687936_s0, %c3687936) {kcert.stage = "s0_archived_conv_gemm_0"} : (memref<301056xf32>, memref<3687936xf32>, index) -> ()
    func.call @split_partials(%ws_conv_col_3687936_s0, %s0, %ws_conv_part_1605632_s0, %c25088, %c64, %c147) {kcert.stage = "s0_archived_conv_gemm_1"} : (memref<3687936xf32>, memref<9408xf32>, memref<1605632xf32>, index, index, index) -> ()
    func.call @conv_reduce(%ws_conv_part_1605632_s0, %s123, %c1605632) {kcert.stage = "s0_archived_conv_gemm_2"} : (memref<1605632xf32>, memref<1605632xf32>, index) -> ()
    func.call @tensor_op(%s64, %s67, %s70, %s73, %s76, %s79, %s82, %s85, %s88, %s91, %s94, %s97, %s100, %s103, %s106, %s109, %s112, %s115, %s118, %s121, %c1) {kcert.stage = "s1_archived_elementwise"} : (memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, memref<1xi64>, index) -> ()
    func.call @bn_partials_shifted(%s123, %ws_bn_16384_a_s2, %ws_bn_16384_b_s2, %c64) {kcert.stage = "s2_archived_bn_stats_0"} : (memref<1605632xf32>, memref<16384xf32>, memref<16384xf32>, index) -> ()
    func.call @bn_reduce_shifted(%s123, %ws_bn_16384_a_s2, %ws_bn_16384_b_s2, %s126, %s127, %ws_bn_64_var_s2, %c64) {kcert.stage = "s2_archived_bn_stats_1"} : (memref<1605632xf32>, memref<16384xf32>, memref<16384xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_update(%s62, %s63, %s126, %ws_bn_64_var_s2, %c64) {kcert.stage = "s2_archived_bn_stats_2"} : (memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply(%s123, %s126, %s127, %s1, %s2, %s125, %c1605632) {kcert.stage = "s3_archived_bn_apply"} : (memref<1605632xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<1605632xf32>, index) -> ()
    func.call @pool(%s125, %s128, %c128) {kcert.stage = "s5_archived_pool"} : (memref<1605632xf32>, memref<401408xf32>, index) -> ()
    func.call @conv_wgg_weight(%s3, %ws_conv_wgg_u_65536_s6, %c65536) {kcert.stage = "s6_archived_conv_winograd_gemm_0"} : (memref<36864xf32>, memref<65536xf32>, index) -> ()
    func.call @conv_wgg_input(%s128, %ws_conv_wgg_v_1605632_s6, %c1605632) {kcert.stage = "s6_archived_conv_winograd_gemm_1"} : (memref<401408xf32>, memref<1605632xf32>, index) -> ()
    func.call @conv_wgg_gemm(%ws_conv_wgg_u_65536_s6, %ws_conv_wgg_v_1605632_s6, %ws_conv_wgg_m_1605632_s6, %c1024, %c1568, %c64) {kcert.stage = "s6_archived_conv_winograd_gemm_2"} : (memref<65536xf32>, memref<1605632xf32>, memref<1605632xf32>, index, index, index) -> ()
    func.call @conv_wgg_output(%ws_conv_wgg_m_1605632_s6, %s130, %c401408) {kcert.stage = "s6_archived_conv_winograd_gemm_3"} : (memref<1605632xf32>, memref<401408xf32>, index) -> ()
    func.call @bn_partials_shifted_0(%s130, %ws_bn_4096_a_s7, %ws_bn_4096_b_s7, %c64) {kcert.stage = "s7_archived_bn_stats_0"} : (memref<401408xf32>, memref<4096xf32>, memref<4096xf32>, index) -> ()
    func.call @bn_reduce_shifted_0(%s130, %ws_bn_4096_a_s7, %ws_bn_4096_b_s7, %s133, %s134, %ws_bn_64_var_s7, %c64) {kcert.stage = "s7_archived_bn_stats_1"} : (memref<401408xf32>, memref<4096xf32>, memref<4096xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_update_0(%s65, %s66, %s133, %ws_bn_64_var_s7, %c64) {kcert.stage = "s7_archived_bn_stats_2"} : (memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply_0(%s130, %s133, %s134, %s4, %s5, %s132, %c401408) {kcert.stage = "s8_archived_bn_apply"} : (memref<401408xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<401408xf32>, index) -> ()
    func.call @conv_wgg_weight(%s6, %ws_conv_wgg_u_65536_s10, %c65536) {kcert.stage = "s10_archived_conv_winograd_gemm_0"} : (memref<36864xf32>, memref<65536xf32>, index) -> ()
    func.call @conv_wgg_input(%s132, %ws_conv_wgg_v_1605632_s10, %c1605632) {kcert.stage = "s10_archived_conv_winograd_gemm_1"} : (memref<401408xf32>, memref<1605632xf32>, index) -> ()
    func.call @conv_wgg_gemm(%ws_conv_wgg_u_65536_s10, %ws_conv_wgg_v_1605632_s10, %ws_conv_wgg_m_1605632_s10, %c1024, %c1568, %c64) {kcert.stage = "s10_archived_conv_winograd_gemm_2"} : (memref<65536xf32>, memref<1605632xf32>, memref<1605632xf32>, index, index, index) -> ()
    func.call @conv_wgg_output(%ws_conv_wgg_m_1605632_s10, %s135, %c401408) {kcert.stage = "s10_archived_conv_winograd_gemm_3"} : (memref<1605632xf32>, memref<401408xf32>, index) -> ()
    func.call @bn_partials_shifted_0(%s135, %ws_bn_4096_a_s11, %ws_bn_4096_b_s11, %c64) {kcert.stage = "s11_archived_bn_stats_0"} : (memref<401408xf32>, memref<4096xf32>, memref<4096xf32>, index) -> ()
    func.call @bn_reduce_shifted_0(%s135, %ws_bn_4096_a_s11, %ws_bn_4096_b_s11, %s138, %s139, %ws_bn_64_var_s11, %c64) {kcert.stage = "s11_archived_bn_stats_1"} : (memref<401408xf32>, memref<4096xf32>, memref<4096xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_update_0(%s68, %s69, %s138, %ws_bn_64_var_s11, %c64) {kcert.stage = "s11_archived_bn_stats_2"} : (memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply_1(%s135, %s138, %s139, %s7, %s8, %s128, %s137, %c401408) {kcert.stage = "s12_archived_bn_apply"} : (memref<401408xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<401408xf32>, memref<401408xf32>, index) -> ()
    func.call @conv_wgg_weight(%s9, %ws_conv_wgg_u_65536_s15, %c65536) {kcert.stage = "s15_archived_conv_winograd_gemm_0"} : (memref<36864xf32>, memref<65536xf32>, index) -> ()
    func.call @conv_wgg_input(%s137, %ws_conv_wgg_v_1605632_s15, %c1605632) {kcert.stage = "s15_archived_conv_winograd_gemm_1"} : (memref<401408xf32>, memref<1605632xf32>, index) -> ()
    func.call @conv_wgg_gemm(%ws_conv_wgg_u_65536_s15, %ws_conv_wgg_v_1605632_s15, %ws_conv_wgg_m_1605632_s15, %c1024, %c1568, %c64) {kcert.stage = "s15_archived_conv_winograd_gemm_2"} : (memref<65536xf32>, memref<1605632xf32>, memref<1605632xf32>, index, index, index) -> ()
    func.call @conv_wgg_output(%ws_conv_wgg_m_1605632_s15, %s140, %c401408) {kcert.stage = "s15_archived_conv_winograd_gemm_3"} : (memref<1605632xf32>, memref<401408xf32>, index) -> ()
    func.call @bn_partials_shifted_0(%s140, %ws_bn_4096_a_s16, %ws_bn_4096_b_s16, %c64) {kcert.stage = "s16_archived_bn_stats_0"} : (memref<401408xf32>, memref<4096xf32>, memref<4096xf32>, index) -> ()
    func.call @bn_reduce_shifted_0(%s140, %ws_bn_4096_a_s16, %ws_bn_4096_b_s16, %s143, %s144, %ws_bn_64_var_s16, %c64) {kcert.stage = "s16_archived_bn_stats_1"} : (memref<401408xf32>, memref<4096xf32>, memref<4096xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_update_0(%s71, %s72, %s143, %ws_bn_64_var_s16, %c64) {kcert.stage = "s16_archived_bn_stats_2"} : (memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply_0(%s140, %s143, %s144, %s10, %s11, %s142, %c401408) {kcert.stage = "s17_archived_bn_apply"} : (memref<401408xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<401408xf32>, index) -> ()
    func.call @conv_wgg_weight(%s12, %ws_conv_wgg_u_65536_s19, %c65536) {kcert.stage = "s19_archived_conv_winograd_gemm_0"} : (memref<36864xf32>, memref<65536xf32>, index) -> ()
    func.call @conv_wgg_input(%s142, %ws_conv_wgg_v_1605632_s19, %c1605632) {kcert.stage = "s19_archived_conv_winograd_gemm_1"} : (memref<401408xf32>, memref<1605632xf32>, index) -> ()
    func.call @conv_wgg_gemm(%ws_conv_wgg_u_65536_s19, %ws_conv_wgg_v_1605632_s19, %ws_conv_wgg_m_1605632_s19, %c1024, %c1568, %c64) {kcert.stage = "s19_archived_conv_winograd_gemm_2"} : (memref<65536xf32>, memref<1605632xf32>, memref<1605632xf32>, index, index, index) -> ()
    func.call @conv_wgg_output(%ws_conv_wgg_m_1605632_s19, %s145, %c401408) {kcert.stage = "s19_archived_conv_winograd_gemm_3"} : (memref<1605632xf32>, memref<401408xf32>, index) -> ()
    func.call @bn_partials_shifted_0(%s145, %ws_bn_4096_a_s20, %ws_bn_4096_b_s20, %c64) {kcert.stage = "s20_archived_bn_stats_0"} : (memref<401408xf32>, memref<4096xf32>, memref<4096xf32>, index) -> ()
    func.call @bn_reduce_shifted_0(%s145, %ws_bn_4096_a_s20, %ws_bn_4096_b_s20, %s148, %s149, %ws_bn_64_var_s20, %c64) {kcert.stage = "s20_archived_bn_stats_1"} : (memref<401408xf32>, memref<4096xf32>, memref<4096xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_update_0(%s74, %s75, %s148, %ws_bn_64_var_s20, %c64) {kcert.stage = "s20_archived_bn_stats_2"} : (memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, index) -> ()
    func.call @bn_apply_1(%s145, %s148, %s149, %s13, %s14, %s137, %s147, %c401408) {kcert.stage = "s21_archived_bn_apply"} : (memref<401408xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<64xf32>, memref<401408xf32>, memref<401408xf32>, index) -> ()
    func.call @conv_im2col_0(%s147, %ws_conv_col_921600_s24, %c921600) {kcert.stage = "s24_archived_conv_gemm_0"} : (memref<401408xf32>, memref<921600xf32>, index) -> ()
    func.call @split_partials_0(%ws_conv_col_921600_s24, %s15, %ws_conv_part_409600_s24, %c3200, %c128, %c288) {kcert.stage = "s24_archived_conv_gemm_1"} : (memref<921600xf32>, memref<73728xf32>, memref<409600xf32>, index, index, index) -> ()
    func.call @conv_reduce_0(%ws_conv_part_409600_s24, %s150, %c256) {kcert.stage = "s24_archived_conv_gemm_2"} : (memref<409600xf32>, memref<200704xf32>, index) -> ()
    func.call @bn_partials_shifted_1(%s150, %ws_bn_4096_a_s25, %ws_bn_4096_b_s25, %c128) {kcert.stage = "s25_archived_bn_stats_0"} : (memref<200704xf32>, memref<4096xf32>, memref<4096xf32>, index) -> ()
    func.call @bn_reduce_shifted_1(%s150, %ws_bn_4096_a_s25, %ws_bn_4096_b_s25, %s153, %s154, %ws_bn_128_var_s25, %c128) {kcert.stage = "s25_archived_bn_stats_1"} : (memref<200704xf32>, memref<4096xf32>, memref<4096xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_update_1(%s77, %s78, %s153, %ws_bn_128_var_s25, %c128) {kcert.stage = "s25_archived_bn_stats_2"} : (memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_apply_2(%s150, %s153, %s154, %s16, %s17, %s152, %c200704) {kcert.stage = "s26_archived_bn_apply"} : (memref<200704xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<200704xf32>, index) -> ()
    func.call @conv_wgg_weight_0(%s18, %ws_conv_wgg_u_262144_s28, %c262144) {kcert.stage = "s28_archived_conv_winograd_gemm_0"} : (memref<147456xf32>, memref<262144xf32>, index) -> ()
    func.call @conv_wgg_input_0(%s152, %ws_conv_wgg_v_802816_s28, %c802816) {kcert.stage = "s28_archived_conv_winograd_gemm_1"} : (memref<200704xf32>, memref<802816xf32>, index) -> ()
    func.call @conv_wgg_gemm_0(%ws_conv_wgg_u_262144_s28, %ws_conv_wgg_v_802816_s28, %ws_conv_wgg_m_802816_s28, %c2048, %c392, %c128) {kcert.stage = "s28_archived_conv_winograd_gemm_2"} : (memref<262144xf32>, memref<802816xf32>, memref<802816xf32>, index, index, index) -> ()
    func.call @conv_wgg_output_0(%ws_conv_wgg_m_802816_s28, %s155, %c200704) {kcert.stage = "s28_archived_conv_winograd_gemm_3"} : (memref<802816xf32>, memref<200704xf32>, index) -> ()
    func.call @bn_partials_shifted_1(%s155, %ws_bn_4096_a_s29, %ws_bn_4096_b_s29, %c128) {kcert.stage = "s29_archived_bn_stats_0"} : (memref<200704xf32>, memref<4096xf32>, memref<4096xf32>, index) -> ()
    func.call @bn_reduce_shifted_1(%s155, %ws_bn_4096_a_s29, %ws_bn_4096_b_s29, %s158, %s159, %ws_bn_128_var_s29, %c128) {kcert.stage = "s29_archived_bn_stats_1"} : (memref<200704xf32>, memref<4096xf32>, memref<4096xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_update_1(%s80, %s81, %s158, %ws_bn_128_var_s29, %c128) {kcert.stage = "s29_archived_bn_stats_2"} : (memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_apply_3(%s155, %s158, %s159, %s19, %s20, %s157, %c200704) {kcert.stage = "s30_archived_bn_apply"} : (memref<200704xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<200704xf32>, index) -> ()
    func.call @conv_im2col_1(%s147, %ws_conv_col_100352_s31, %c100352) {kcert.stage = "s31_archived_conv_gemm_0"} : (memref<401408xf32>, memref<100352xf32>, index) -> ()
    func.call @split_partials_1(%ws_conv_col_100352_s31, %s21, %ws_conv_part_200704_s31, %c1568, %c128, %c64) {kcert.stage = "s31_archived_conv_gemm_1"} : (memref<100352xf32>, memref<8192xf32>, memref<200704xf32>, index, index, index) -> ()
    func.call @conv_reduce_1(%ws_conv_part_200704_s31, %s160, %c200704) {kcert.stage = "s31_archived_conv_gemm_2"} : (memref<200704xf32>, memref<200704xf32>, index) -> ()
    func.call @bn_partials_shifted_1(%s160, %ws_bn_4096_a_s32, %ws_bn_4096_b_s32, %c128) {kcert.stage = "s32_archived_bn_stats_0"} : (memref<200704xf32>, memref<4096xf32>, memref<4096xf32>, index) -> ()
    func.call @bn_reduce_shifted_1(%s160, %ws_bn_4096_a_s32, %ws_bn_4096_b_s32, %s163, %s164, %ws_bn_128_var_s32, %c128) {kcert.stage = "s32_archived_bn_stats_1"} : (memref<200704xf32>, memref<4096xf32>, memref<4096xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_update_1(%s83, %s84, %s163, %ws_bn_128_var_s32, %c128) {kcert.stage = "s32_archived_bn_stats_2"} : (memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_apply_4(%s160, %s163, %s164, %s22, %s23, %s157, %c200704) {kcert.stage = "s33_archived_bn_apply"} : (memref<200704xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<200704xf32>, index) -> ()
    func.call @conv_wgg_weight_0(%s24, %ws_conv_wgg_u_262144_s36, %c262144) {kcert.stage = "s36_archived_conv_winograd_gemm_0"} : (memref<147456xf32>, memref<262144xf32>, index) -> ()
    func.call @conv_wgg_input_0(%s157, %ws_conv_wgg_v_802816_s36, %c802816) {kcert.stage = "s36_archived_conv_winograd_gemm_1"} : (memref<200704xf32>, memref<802816xf32>, index) -> ()
    func.call @conv_wgg_gemm_0(%ws_conv_wgg_u_262144_s36, %ws_conv_wgg_v_802816_s36, %ws_conv_wgg_m_802816_s36, %c2048, %c392, %c128) {kcert.stage = "s36_archived_conv_winograd_gemm_2"} : (memref<262144xf32>, memref<802816xf32>, memref<802816xf32>, index, index, index) -> ()
    func.call @conv_wgg_output_0(%ws_conv_wgg_m_802816_s36, %s165, %c200704) {kcert.stage = "s36_archived_conv_winograd_gemm_3"} : (memref<802816xf32>, memref<200704xf32>, index) -> ()
    func.call @bn_partials_shifted_1(%s165, %ws_bn_4096_a_s37, %ws_bn_4096_b_s37, %c128) {kcert.stage = "s37_archived_bn_stats_0"} : (memref<200704xf32>, memref<4096xf32>, memref<4096xf32>, index) -> ()
    func.call @bn_reduce_shifted_1(%s165, %ws_bn_4096_a_s37, %ws_bn_4096_b_s37, %s168, %s169, %ws_bn_128_var_s37, %c128) {kcert.stage = "s37_archived_bn_stats_1"} : (memref<200704xf32>, memref<4096xf32>, memref<4096xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_update_1(%s86, %s87, %s168, %ws_bn_128_var_s37, %c128) {kcert.stage = "s37_archived_bn_stats_2"} : (memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_apply_2(%s165, %s168, %s169, %s25, %s26, %s167, %c200704) {kcert.stage = "s38_archived_bn_apply"} : (memref<200704xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<200704xf32>, index) -> ()
    func.call @conv_wgg_weight_0(%s27, %ws_conv_wgg_u_262144_s40, %c262144) {kcert.stage = "s40_archived_conv_winograd_gemm_0"} : (memref<147456xf32>, memref<262144xf32>, index) -> ()
    func.call @conv_wgg_input_0(%s167, %ws_conv_wgg_v_802816_s40, %c802816) {kcert.stage = "s40_archived_conv_winograd_gemm_1"} : (memref<200704xf32>, memref<802816xf32>, index) -> ()
    func.call @conv_wgg_gemm_0(%ws_conv_wgg_u_262144_s40, %ws_conv_wgg_v_802816_s40, %ws_conv_wgg_m_802816_s40, %c2048, %c392, %c128) {kcert.stage = "s40_archived_conv_winograd_gemm_2"} : (memref<262144xf32>, memref<802816xf32>, memref<802816xf32>, index, index, index) -> ()
    func.call @conv_wgg_output_0(%ws_conv_wgg_m_802816_s40, %s170, %c200704) {kcert.stage = "s40_archived_conv_winograd_gemm_3"} : (memref<802816xf32>, memref<200704xf32>, index) -> ()
    func.call @bn_partials_shifted_1(%s170, %ws_bn_4096_a_s41, %ws_bn_4096_b_s41, %c128) {kcert.stage = "s41_archived_bn_stats_0"} : (memref<200704xf32>, memref<4096xf32>, memref<4096xf32>, index) -> ()
    func.call @bn_reduce_shifted_1(%s170, %ws_bn_4096_a_s41, %ws_bn_4096_b_s41, %s173, %s174, %ws_bn_128_var_s41, %c128) {kcert.stage = "s41_archived_bn_stats_1"} : (memref<200704xf32>, memref<4096xf32>, memref<4096xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_update_1(%s89, %s90, %s173, %ws_bn_128_var_s41, %c128) {kcert.stage = "s41_archived_bn_stats_2"} : (memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, index) -> ()
    func.call @bn_apply_5(%s170, %s173, %s174, %s28, %s29, %s157, %s172, %c200704) {kcert.stage = "s42_archived_bn_apply"} : (memref<200704xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<128xf32>, memref<200704xf32>, memref<200704xf32>, index) -> ()
    func.call @conv_im2col_2(%s172, %ws_conv_col_516096_s45, %c516096) {kcert.stage = "s45_archived_conv_gemm_0"} : (memref<200704xf32>, memref<516096xf32>, index) -> ()
    func.call @split_partials_2(%ws_conv_col_516096_s45, %s30, %ws_conv_part_458752_s45, %c1792, %c256, %c288) {kcert.stage = "s45_archived_conv_gemm_1"} : (memref<516096xf32>, memref<294912xf32>, memref<458752xf32>, index, index, index) -> ()
    func.call @conv_reduce_2(%ws_conv_part_458752_s45, %s175, %c512) {kcert.stage = "s45_archived_conv_gemm_2"} : (memref<458752xf32>, memref<100352xf32>, index) -> ()
    func.call @bn_stats(%s175, %s178, %s179, %ws_bn_256_var_s46, %c256) {kcert.stage = "s46_archived_bn_stats_0"} : (memref<100352xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_update_2(%s92, %s93, %s178, %ws_bn_256_var_s46, %c256) {kcert.stage = "s46_archived_bn_stats_1"} : (memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_6(%s175, %s178, %s179, %s31, %s32, %s177, %c100352) {kcert.stage = "s47_archived_bn_apply"} : (memref<100352xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<100352xf32>, index) -> ()
    func.call @conv_wgg_weight_1(%s33, %ws_conv_wgg_u_1048576_s49, %c1048576) {kcert.stage = "s49_archived_conv_winograd_gemm_0"} : (memref<589824xf32>, memref<1048576xf32>, index) -> ()
    func.call @conv_wgg_input_1(%s177, %ws_conv_wgg_v_401408_s49, %c401408) {kcert.stage = "s49_archived_conv_winograd_gemm_1"} : (memref<100352xf32>, memref<401408xf32>, index) -> ()
    func.call @conv_wgg_gemm_1(%ws_conv_wgg_u_1048576_s49, %ws_conv_wgg_v_401408_s49, %ws_conv_wgg_m_401408_s49, %c4096, %c98, %c256) {kcert.stage = "s49_archived_conv_winograd_gemm_2"} : (memref<1048576xf32>, memref<401408xf32>, memref<401408xf32>, index, index, index) -> ()
    func.call @conv_wgg_output_1(%ws_conv_wgg_m_401408_s49, %s180, %c100352) {kcert.stage = "s49_archived_conv_winograd_gemm_3"} : (memref<401408xf32>, memref<100352xf32>, index) -> ()
    func.call @bn_stats(%s180, %s183, %s184, %ws_bn_256_var_s50, %c256) {kcert.stage = "s50_archived_bn_stats_0"} : (memref<100352xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_update_2(%s95, %s96, %s183, %ws_bn_256_var_s50, %c256) {kcert.stage = "s50_archived_bn_stats_1"} : (memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_7(%s180, %s183, %s184, %s34, %s35, %s182, %c100352) {kcert.stage = "s51_archived_bn_apply"} : (memref<100352xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<100352xf32>, index) -> ()
    func.call @conv_im2col_3(%s172, %ws_conv_col_50176_s52, %c50176) {kcert.stage = "s52_archived_conv_gemm_0"} : (memref<200704xf32>, memref<50176xf32>, index) -> ()
    func.call @split_partials_3(%ws_conv_col_50176_s52, %s36, %ws_conv_part_200704_s52, %c784, %c256, %c64) {kcert.stage = "s52_archived_conv_gemm_1"} : (memref<50176xf32>, memref<32768xf32>, memref<200704xf32>, index, index, index) -> ()
    func.call @conv_reduce_3(%ws_conv_part_200704_s52, %s185, %c512) {kcert.stage = "s52_archived_conv_gemm_2"} : (memref<200704xf32>, memref<100352xf32>, index) -> ()
    func.call @bn_stats(%s185, %s188, %s189, %ws_bn_256_var_s53, %c256) {kcert.stage = "s53_archived_bn_stats_0"} : (memref<100352xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_update_2(%s98, %s99, %s188, %ws_bn_256_var_s53, %c256) {kcert.stage = "s53_archived_bn_stats_1"} : (memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_8(%s185, %s188, %s189, %s37, %s38, %s182, %c100352) {kcert.stage = "s54_archived_bn_apply"} : (memref<100352xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<100352xf32>, index) -> ()
    func.call @conv_wgg_weight_1(%s39, %ws_conv_wgg_u_1048576_s57, %c1048576) {kcert.stage = "s57_archived_conv_winograd_gemm_0"} : (memref<589824xf32>, memref<1048576xf32>, index) -> ()
    func.call @conv_wgg_input_1(%s182, %ws_conv_wgg_v_401408_s57, %c401408) {kcert.stage = "s57_archived_conv_winograd_gemm_1"} : (memref<100352xf32>, memref<401408xf32>, index) -> ()
    func.call @conv_wgg_gemm_1(%ws_conv_wgg_u_1048576_s57, %ws_conv_wgg_v_401408_s57, %ws_conv_wgg_m_401408_s57, %c4096, %c98, %c256) {kcert.stage = "s57_archived_conv_winograd_gemm_2"} : (memref<1048576xf32>, memref<401408xf32>, memref<401408xf32>, index, index, index) -> ()
    func.call @conv_wgg_output_1(%ws_conv_wgg_m_401408_s57, %s190, %c100352) {kcert.stage = "s57_archived_conv_winograd_gemm_3"} : (memref<401408xf32>, memref<100352xf32>, index) -> ()
    func.call @bn_stats(%s190, %s193, %s194, %ws_bn_256_var_s58, %c256) {kcert.stage = "s58_archived_bn_stats_0"} : (memref<100352xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_update_2(%s101, %s102, %s193, %ws_bn_256_var_s58, %c256) {kcert.stage = "s58_archived_bn_stats_1"} : (memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_6(%s190, %s193, %s194, %s40, %s41, %s192, %c100352) {kcert.stage = "s59_archived_bn_apply"} : (memref<100352xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<100352xf32>, index) -> ()
    func.call @conv_wgg_weight_1(%s42, %ws_conv_wgg_u_1048576_s61, %c1048576) {kcert.stage = "s61_archived_conv_winograd_gemm_0"} : (memref<589824xf32>, memref<1048576xf32>, index) -> ()
    func.call @conv_wgg_input_1(%s192, %ws_conv_wgg_v_401408_s61, %c401408) {kcert.stage = "s61_archived_conv_winograd_gemm_1"} : (memref<100352xf32>, memref<401408xf32>, index) -> ()
    func.call @conv_wgg_gemm_1(%ws_conv_wgg_u_1048576_s61, %ws_conv_wgg_v_401408_s61, %ws_conv_wgg_m_401408_s61, %c4096, %c98, %c256) {kcert.stage = "s61_archived_conv_winograd_gemm_2"} : (memref<1048576xf32>, memref<401408xf32>, memref<401408xf32>, index, index, index) -> ()
    func.call @conv_wgg_output_1(%ws_conv_wgg_m_401408_s61, %s195, %c100352) {kcert.stage = "s61_archived_conv_winograd_gemm_3"} : (memref<401408xf32>, memref<100352xf32>, index) -> ()
    func.call @bn_stats(%s195, %s198, %s199, %ws_bn_256_var_s62, %c256) {kcert.stage = "s62_archived_bn_stats_0"} : (memref<100352xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_update_2(%s104, %s105, %s198, %ws_bn_256_var_s62, %c256) {kcert.stage = "s62_archived_bn_stats_1"} : (memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @bn_apply_9(%s195, %s198, %s199, %s43, %s44, %s182, %s197, %c100352) {kcert.stage = "s63_archived_bn_apply"} : (memref<100352xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<256xf32>, memref<100352xf32>, memref<100352xf32>, index) -> ()
    func.call @conv_im2col_4(%s197, %ws_conv_col_294912_s66, %c294912) {kcert.stage = "s66_archived_conv_gemm_0"} : (memref<100352xf32>, memref<294912xf32>, index) -> ()
    func.call @split_partials_4(%ws_conv_col_294912_s66, %s45, %ws_conv_part_524288_s66, %c1024, %c512, %c288) {kcert.stage = "s66_archived_conv_gemm_1"} : (memref<294912xf32>, memref<1179648xf32>, memref<524288xf32>, index, index, index) -> ()
    func.call @conv_reduce_4(%ws_conv_part_524288_s66, %s200, %c1024) {kcert.stage = "s66_archived_conv_gemm_2"} : (memref<524288xf32>, memref<50176xf32>, index) -> ()
    func.call @bn_stats_0(%s200, %s203, %s204, %ws_bn_512_var_s67, %c512) {kcert.stage = "s67_archived_bn_stats_0"} : (memref<50176xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_update_3(%s107, %s108, %s203, %ws_bn_512_var_s67, %c512) {kcert.stage = "s67_archived_bn_stats_1"} : (memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_10(%s200, %s203, %s204, %s46, %s47, %s202, %c50176) {kcert.stage = "s68_archived_bn_apply"} : (memref<50176xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<50176xf32>, index) -> ()
    func.call @conv_wgg_weight_2(%s48, %ws_conv_wgg_u_4194304_s70, %c4194304) {kcert.stage = "s70_archived_conv_winograd_gemm_0"} : (memref<2359296xf32>, memref<4194304xf32>, index) -> ()
    func.call @conv_wgg_input_2(%s202, %ws_conv_wgg_v_262144_s70, %c262144) {kcert.stage = "s70_archived_conv_winograd_gemm_1"} : (memref<50176xf32>, memref<262144xf32>, index) -> ()
    func.call @conv_wgg_gemm_2(%ws_conv_wgg_u_4194304_s70, %ws_conv_wgg_v_262144_s70, %ws_conv_wgg_m_262144_s70, %c8192, %c32, %c512) {kcert.stage = "s70_archived_conv_winograd_gemm_2"} : (memref<4194304xf32>, memref<262144xf32>, memref<262144xf32>, index, index, index) -> ()
    func.call @conv_wgg_output_2(%ws_conv_wgg_m_262144_s70, %s205, %c50176) {kcert.stage = "s70_archived_conv_winograd_gemm_3"} : (memref<262144xf32>, memref<50176xf32>, index) -> ()
    func.call @bn_stats_0(%s205, %s208, %s209, %ws_bn_512_var_s71, %c512) {kcert.stage = "s71_archived_bn_stats_0"} : (memref<50176xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_update_3(%s110, %s111, %s208, %ws_bn_512_var_s71, %c512) {kcert.stage = "s71_archived_bn_stats_1"} : (memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_11(%s205, %s208, %s209, %s49, %s50, %s207, %c50176) {kcert.stage = "s72_archived_bn_apply"} : (memref<50176xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<50176xf32>, index) -> ()
    func.call @conv_im2col_5(%s197, %ws_conv_col_26624_s73, %c26624) {kcert.stage = "s73_archived_conv_gemm_0"} : (memref<100352xf32>, memref<26624xf32>, index) -> ()
    func.call @split_partials_5(%ws_conv_col_26624_s73, %s51, %ws_conv_part_425984_s73, %c832, %c512, %c32) {kcert.stage = "s73_archived_conv_gemm_1"} : (memref<26624xf32>, memref<131072xf32>, memref<425984xf32>, index, index, index) -> ()
    func.call @conv_reduce_5(%ws_conv_part_425984_s73, %s210, %c1024) {kcert.stage = "s73_archived_conv_gemm_2"} : (memref<425984xf32>, memref<50176xf32>, index) -> ()
    func.call @bn_stats_0(%s210, %s213, %s214, %ws_bn_512_var_s74, %c512) {kcert.stage = "s74_archived_bn_stats_0"} : (memref<50176xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_update_3(%s113, %s114, %s213, %ws_bn_512_var_s74, %c512) {kcert.stage = "s74_archived_bn_stats_1"} : (memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_12(%s210, %s213, %s214, %s52, %s53, %s207, %c50176) {kcert.stage = "s75_archived_bn_apply"} : (memref<50176xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<50176xf32>, index) -> ()
    func.call @conv_wgg_weight_2(%s54, %ws_conv_wgg_u_4194304_s78, %c4194304) {kcert.stage = "s78_archived_conv_winograd_gemm_0"} : (memref<2359296xf32>, memref<4194304xf32>, index) -> ()
    func.call @conv_wgg_input_2(%s207, %ws_conv_wgg_v_262144_s78, %c262144) {kcert.stage = "s78_archived_conv_winograd_gemm_1"} : (memref<50176xf32>, memref<262144xf32>, index) -> ()
    func.call @conv_wgg_gemm_2(%ws_conv_wgg_u_4194304_s78, %ws_conv_wgg_v_262144_s78, %ws_conv_wgg_m_262144_s78, %c8192, %c32, %c512) {kcert.stage = "s78_archived_conv_winograd_gemm_2"} : (memref<4194304xf32>, memref<262144xf32>, memref<262144xf32>, index, index, index) -> ()
    func.call @conv_wgg_output_2(%ws_conv_wgg_m_262144_s78, %s215, %c50176) {kcert.stage = "s78_archived_conv_winograd_gemm_3"} : (memref<262144xf32>, memref<50176xf32>, index) -> ()
    func.call @bn_stats_0(%s215, %s218, %s219, %ws_bn_512_var_s79, %c512) {kcert.stage = "s79_archived_bn_stats_0"} : (memref<50176xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_update_3(%s116, %s117, %s218, %ws_bn_512_var_s79, %c512) {kcert.stage = "s79_archived_bn_stats_1"} : (memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_10(%s215, %s218, %s219, %s55, %s56, %s217, %c50176) {kcert.stage = "s80_archived_bn_apply"} : (memref<50176xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<50176xf32>, index) -> ()
    func.call @conv_wgg_weight_2(%s57, %ws_conv_wgg_u_4194304_s82, %c4194304) {kcert.stage = "s82_archived_conv_winograd_gemm_0"} : (memref<2359296xf32>, memref<4194304xf32>, index) -> ()
    func.call @conv_wgg_input_2(%s217, %ws_conv_wgg_v_262144_s82, %c262144) {kcert.stage = "s82_archived_conv_winograd_gemm_1"} : (memref<50176xf32>, memref<262144xf32>, index) -> ()
    func.call @conv_wgg_gemm_2(%ws_conv_wgg_u_4194304_s82, %ws_conv_wgg_v_262144_s82, %ws_conv_wgg_m_262144_s82, %c8192, %c32, %c512) {kcert.stage = "s82_archived_conv_winograd_gemm_2"} : (memref<4194304xf32>, memref<262144xf32>, memref<262144xf32>, index, index, index) -> ()
    func.call @conv_wgg_output_2(%ws_conv_wgg_m_262144_s82, %s220, %c50176) {kcert.stage = "s82_archived_conv_winograd_gemm_3"} : (memref<262144xf32>, memref<50176xf32>, index) -> ()
    func.call @bn_stats_0(%s220, %s223, %s224, %ws_bn_512_var_s83, %c512) {kcert.stage = "s83_archived_bn_stats_0"} : (memref<50176xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_update_3(%s119, %s120, %s223, %ws_bn_512_var_s83, %c512) {kcert.stage = "s83_archived_bn_stats_1"} : (memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, index) -> ()
    func.call @bn_apply_13(%s220, %s223, %s224, %s58, %s59, %s207, %s222, %c50176) {kcert.stage = "s84_archived_bn_apply"} : (memref<50176xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<512xf32>, memref<50176xf32>, memref<50176xf32>, index) -> ()
    func.call @pool_0(%s222, %s225, %c2) {kcert.stage = "s87_archived_pool"} : (memref<50176xf32>, memref<1024xf32>, index) -> ()
    func.call @tensor_op_0(%s225, %ws_gemm_pad_a_4096_s88, %c4096) {kcert.stage = "s88_archived_gemm_padded_0"} : (memref<1024xf32>, memref<4096xf32>, index) -> ()
    func.call @l3_addmm(%ws_gemm_pad_a_4096_s88, %s60, %ws_gemm_pad_c_8000_s88, %s61, %c8, %c1000, %c512) {kcert.stage = "s88_archived_gemm_padded_1"} : (memref<4096xf32>, memref<512000xf32>, memref<8000xf32>, memref<1000xf32>, index, index, index) -> ()
    func.call @tensor_op_1(%ws_gemm_pad_c_8000_s88, %s226, %c2000) {kcert.stage = "s88_archived_gemm_padded_2"} : (memref<8000xf32>, memref<2000xf32>, index) -> ()
    return
  }

  func.func @conv_im2col(%input: memref<301056xf32>, %output: memref<3687936xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c12544 = arith.constant 12544 : index
    %c147 = arith.constant 147 : index
    %c112 = arith.constant 112 : index
    %c49 = arith.constant 49 : index
    %c7 = arith.constant 7 : index
    %c2 = arith.constant 2 : index
    %c3 = arith.constant 3 : index
    %c227 = arith.constant 227 : index
    %c221 = arith.constant 221 : index
    %c224 = arith.constant 224 : index
    %c150528 = arith.constant 150528 : index
    %c50176 = arith.constant 50176 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %k = arith.remui %i, %c147 : index
      %bp = arith.divui %i, %c147 : index
      %b = arith.divui %bp, %c12544 : index
      %p = arith.remui %bp, %c12544 : index
      %oh = arith.divui %p, %c112 : index
      %ow = arith.remui %p, %c112 : index
      %icl = arith.divui %k, %c49 : index
      %tap = arith.remui %k, %c49 : index
      %kh = arith.divui %tap, %c7 : index
      %kw = arith.remui %tap, %c7 : index
      %so_h = arith.muli %oh, %c2 : index
      %pc_h = arith.addi %so_h, %kh : index
      %lo_h = arith.cmpi uge, %pc_h, %c3 : index
      %hi_h = arith.cmpi ult, %pc_h, %c227 : index
      %in_h = arith.andi %lo_h, %hi_h : i1
      %sh_h = arith.addi %pc_h, %c221 : index
      %ic_h = arith.remui %sh_h, %c224 : index
      %so_w = arith.muli %ow, %c2 : index
      %pc_w = arith.addi %so_w, %kw : index
      %lo_w = arith.cmpi uge, %pc_w, %c3 : index
      %hi_w = arith.cmpi ult, %pc_w, %c227 : index
      %in_w = arith.andi %lo_w, %hi_w : i1
      %sh_w = arith.addi %pc_w, %c221 : index
      %ic_w = arith.remui %sh_w, %c224 : index
      %inside = arith.andi %in_h, %in_w : i1
      %bb = arith.muli %b, %c150528 : index
      %chan = arith.muli %icl, %c50176 : index
      %rowo = arith.muli %ic_h, %c224 : index
      %a0 = arith.addi %bb, %chan : index
      %a1 = arith.addi %a0, %rowo : index
      %address = arith.addi %a1, %ic_w : index
      %xl = memref.load %input[%address] : memref<301056xf32>
      %x = arith.select %inside, %xl, %f00000000 : f32
      memref.store %x, %output[%i] : memref<3687936xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials(%a: memref<3687936xf32>, %b: memref<9408xf32>, %c: memref<1605632xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 147 : index
    %n = arith.constant 64 : index
    %pb = arith.constant 147 : index
    %rb = arith.constant 25088 : index
    %sb = arith.constant 147 : index
    %sa = arith.constant 147 : index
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
          %av = memref.load %a[%a_index] : memref<3687936xf32>
          %bv = memref.load %b[%b_index] : memref<9408xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<1605632xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_reduce(%w: memref<1605632xf32>, %out: memref<1605632xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c12544 = arith.constant 12544 : index
    %c64 = arith.constant 64 : index
    scf.for %i = %zero to %count step %one {
      %p = arith.remui %i, %c12544 : index
      %r = arith.divui %i, %c12544 : index
      %channel = arith.remui %r, %c64 : index
      %b = arith.divui %r, %c64 : index
      %bp0 = arith.muli %b, %c12544 : index
      %bp = arith.addi %bp0, %p : index
      %s0 = arith.muli %bp, %c64 : index
      %src = arith.addi %s0, %channel : index
      %v = memref.load %w[%src] : memref<1605632xf32>
      memref.store %v, %out[%i] : memref<1605632xf32>
    } {kcert.id = "elem"}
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

  func.func @conv_wgg_weight(%w: memref<36864xf32>, %u: memref<65536xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c3 = arith.constant 3 : index
    %c4096 = arith.constant 4096 : index
    %c4 = arith.constant 4 : index
    %c9 = arith.constant 9 : index
    %c5 = arith.constant 5 : index
    %c6 = arith.constant 6 : index
    %c7 = arith.constant 7 : index
    %c8 = arith.constant 8 : index
    %f3f000000 = arith.constant 0x3F000000 : f32
    scf.for %i = %zero to %count step %one {
      %xi = arith.divui %i, %c4096 : index
      %elem = arith.remui %i, %c4096 : index
      %a = arith.divui %xi, %c4 : index
      %b_xi = arith.remui %xi, %c4 : index
      %wb = arith.muli %elem, %c9 : index
      %eq0_a = arith.cmpi eq, %a, %c0 : index
      %eq2_a = arith.cmpi eq, %a, %c2 : index
      %eq3_a = arith.cmpi eq, %a, %c3 : index
      %eq0_b = arith.cmpi eq, %b_xi, %c0 : index
      %eq2_b = arith.cmpi eq, %b_xi, %c2 : index
      %eq3_b = arith.cmpi eq, %b_xi, %c3 : index
      %g00 = memref.load %w[%wb] : memref<36864xf32>
      %ga01 = arith.addi %wb, %c1 : index
      %g01 = memref.load %w[%ga01] : memref<36864xf32>
      %ga02 = arith.addi %wb, %c2 : index
      %g02 = memref.load %w[%ga02] : memref<36864xf32>
      %ga10 = arith.addi %wb, %c3 : index
      %g10 = memref.load %w[%ga10] : memref<36864xf32>
      %ga11 = arith.addi %wb, %c4 : index
      %g11 = memref.load %w[%ga11] : memref<36864xf32>
      %ga12 = arith.addi %wb, %c5 : index
      %g12 = memref.load %w[%ga12] : memref<36864xf32>
      %ga20 = arith.addi %wb, %c6 : index
      %g20 = memref.load %w[%ga20] : memref<36864xf32>
      %ga21 = arith.addi %wb, %c7 : index
      %g21 = memref.load %w[%ga21] : memref<36864xf32>
      %ga22 = arith.addi %wb, %c8 : index
      %g22 = memref.load %w[%ga22] : memref<36864xf32>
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
      memref.store %u_res, %u[%i] : memref<65536xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_input(%x: memref<401408xf32>, %v: memref<1605632xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c100352 = arith.constant 100352 : index
    %c4 = arith.constant 4 : index
    %c1568 = arith.constant 1568 : index
    %c28 = arith.constant 28 : index
    %c64 = arith.constant 64 : index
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
      %xi = arith.divui %i, %c100352 : index
      %elem = arith.remui %i, %c100352 : index
      %a = arith.divui %xi, %c4 : index
      %b_xi = arith.remui %xi, %c4 : index
      %t = arith.remui %elem, %c1568 : index
      %ic = arith.divui %elem, %c1568 : index
      %tw = arith.remui %t, %c28 : index
      %r1 = arith.divui %t, %c28 : index
      %th = arith.remui %r1, %c28 : index
      %b = arith.divui %r1, %c28 : index
      %bc0 = arith.muli %b, %c64 : index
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
      %ld_11 = memref.load %x[%addr_11] : memref<401408xf32>
      %d_11 = arith.select %in_11, %ld_11, %f00000000 : f32
      %in_12 = arith.andi %inh1, %inw2 : i1
      %off_12 = arith.addi %oh1, %cw2 : index
      %addr_12 = arith.addi %base, %off_12 : index
      %ld_12 = memref.load %x[%addr_12] : memref<401408xf32>
      %d_12 = arith.select %in_12, %ld_12, %f00000000 : f32
      %in_21 = arith.andi %inh2, %inw1 : i1
      %off_21 = arith.addi %oh2, %cw1 : index
      %addr_21 = arith.addi %base, %off_21 : index
      %ld_21 = memref.load %x[%addr_21] : memref<401408xf32>
      %d_21 = arith.select %in_21, %ld_21, %f00000000 : f32
      %in_22 = arith.andi %inh2, %inw2 : i1
      %off_22 = arith.addi %oh2, %cw2 : index
      %addr_22 = arith.addi %base, %off_22 : index
      %ld_22 = memref.load %x[%addr_22] : memref<401408xf32>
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
      memref.store %v_res, %v[%i] : memref<1605632xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_gemm(%a: memref<65536xf32>, %b: memref<1605632xf32>, %c: memref<1605632xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 64 : index
    %n = arith.constant 1568 : index
    %rb = arith.constant 64 : index
    %sb = arith.constant 100352 : index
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
          %av = memref.load %a[%a_index] : memref<65536xf32>
          %bv = memref.load %b[%b_index] : memref<1605632xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<1605632xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_wgg_output(%mws: memref<1605632xf32>, %out: memref<401408xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c56 = arith.constant 56 : index
    %c64 = arith.constant 64 : index
    %c2 = arith.constant 2 : index
    %c28 = arith.constant 28 : index
    %c1568 = arith.constant 1568 : index
    %c100352 = arith.constant 100352 : index
    %c200704 = arith.constant 200704 : index
    %c301056 = arith.constant 301056 : index
    %c401408 = arith.constant 401408 : index
    %c501760 = arith.constant 501760 : index
    %c602112 = arith.constant 602112 : index
    %c702464 = arith.constant 702464 : index
    %c802816 = arith.constant 802816 : index
    %c903168 = arith.constant 903168 : index
    %c1003520 = arith.constant 1003520 : index
    %c1103872 = arith.constant 1103872 : index
    %c1204224 = arith.constant 1204224 : index
    %c1304576 = arith.constant 1304576 : index
    %c1404928 = arith.constant 1404928 : index
    %c1505280 = arith.constant 1505280 : index
    scf.for %i = %zero to %count step %one {
      %ow = arith.remui %i, %c56 : index
      %r1 = arith.divui %i, %c56 : index
      %oh = arith.remui %r1, %c56 : index
      %r2 = arith.divui %r1, %c56 : index
      %ch = arith.remui %r2, %c64 : index
      %b = arith.divui %r2, %c64 : index
      %th = arith.divui %oh, %c2 : index
      %tw = arith.divui %ow, %c2 : index
      %t0 = arith.muli %b, %c28 : index
      %t1 = arith.addi %t0, %th : index
      %t2 = arith.muli %t1, %c28 : index
      %t = arith.addi %t2, %tw : index
      %mo = arith.muli %ch, %c1568 : index
      %mb = arith.addi %mo, %t : index
      %m00 = memref.load %mws[%mb] : memref<1605632xf32>
      %ma01 = arith.addi %mb, %c100352 : index
      %m01 = memref.load %mws[%ma01] : memref<1605632xf32>
      %ma02 = arith.addi %mb, %c200704 : index
      %m02 = memref.load %mws[%ma02] : memref<1605632xf32>
      %ma03 = arith.addi %mb, %c301056 : index
      %m03 = memref.load %mws[%ma03] : memref<1605632xf32>
      %ma10 = arith.addi %mb, %c401408 : index
      %m10 = memref.load %mws[%ma10] : memref<1605632xf32>
      %ma11 = arith.addi %mb, %c501760 : index
      %m11 = memref.load %mws[%ma11] : memref<1605632xf32>
      %ma12 = arith.addi %mb, %c602112 : index
      %m12 = memref.load %mws[%ma12] : memref<1605632xf32>
      %ma13 = arith.addi %mb, %c702464 : index
      %m13 = memref.load %mws[%ma13] : memref<1605632xf32>
      %ma20 = arith.addi %mb, %c802816 : index
      %m20 = memref.load %mws[%ma20] : memref<1605632xf32>
      %ma21 = arith.addi %mb, %c903168 : index
      %m21 = memref.load %mws[%ma21] : memref<1605632xf32>
      %ma22 = arith.addi %mb, %c1003520 : index
      %m22 = memref.load %mws[%ma22] : memref<1605632xf32>
      %ma23 = arith.addi %mb, %c1103872 : index
      %m23 = memref.load %mws[%ma23] : memref<1605632xf32>
      %ma30 = arith.addi %mb, %c1204224 : index
      %m30 = memref.load %mws[%ma30] : memref<1605632xf32>
      %ma31 = arith.addi %mb, %c1304576 : index
      %m31 = memref.load %mws[%ma31] : memref<1605632xf32>
      %ma32 = arith.addi %mb, %c1404928 : index
      %m32 = memref.load %mws[%ma32] : memref<1605632xf32>
      %ma33 = arith.addi %mb, %c1505280 : index
      %m33 = memref.load %mws[%ma33] : memref<1605632xf32>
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
      memref.store %y, %out[%i] : memref<401408xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_partials_shifted_0(%x: memref<401408xf32>, %partial: memref<4096xf32>, %partial2: memref<4096xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 3136 : index
    %chw = arith.constant 200704 : index
    %chunk = arith.constant 98 : index
    %chunks = arith.constant 64 : index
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
        memref.store %t, %partial[%out_index] : memref<4096xf32>
        memref.store %t2, %partial2[%out_index] : memref<4096xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_0(%x: memref<401408xf32>, %partial: memref<4096xf32>, %partial2: memref<4096xf32>, %save_mean: memref<64xf32>, %save_invstd: memref<64xf32>, %variance: memref<64xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 64 : index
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
          %r_v = memref.load %partial[%r_index] : memref<4096xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<4096xf32>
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

  func.func @conv_im2col_0(%input: memref<401408xf32>, %output: memref<921600xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c784 = arith.constant 784 : index
    %c2 = arith.constant 2 : index
    %c576 = arith.constant 576 : index
    %c28 = arith.constant 28 : index
    %c9 = arith.constant 9 : index
    %c3 = arith.constant 3 : index
    %c1 = arith.constant 1 : index
    %c57 = arith.constant 57 : index
    %c55 = arith.constant 55 : index
    %c56 = arith.constant 56 : index
    %c200704 = arith.constant 200704 : index
    %c3136 = arith.constant 3136 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %k = arith.remui %i, %c576 : index
      %bp = arith.divui %i, %c576 : index
      %bq = arith.divui %bp, %c784 : index
      %b = arith.remui %bq, %c2 : index
      %p = arith.remui %bp, %c784 : index
      %oh = arith.divui %p, %c28 : index
      %ow = arith.remui %p, %c28 : index
      %icl = arith.divui %k, %c9 : index
      %tap = arith.remui %k, %c9 : index
      %kh = arith.divui %tap, %c3 : index
      %kw = arith.remui %tap, %c3 : index
      %so_h = arith.muli %oh, %c2 : index
      %pc_h = arith.addi %so_h, %kh : index
      %lo_h = arith.cmpi uge, %pc_h, %c1 : index
      %hi_h = arith.cmpi ult, %pc_h, %c57 : index
      %in_h = arith.andi %lo_h, %hi_h : i1
      %sh_h = arith.addi %pc_h, %c55 : index
      %ic_h = arith.remui %sh_h, %c56 : index
      %so_w = arith.muli %ow, %c2 : index
      %pc_w = arith.addi %so_w, %kw : index
      %lo_w = arith.cmpi uge, %pc_w, %c1 : index
      %hi_w = arith.cmpi ult, %pc_w, %c57 : index
      %in_w = arith.andi %lo_w, %hi_w : i1
      %sh_w = arith.addi %pc_w, %c55 : index
      %ic_w = arith.remui %sh_w, %c56 : index
      %inside = arith.andi %in_h, %in_w : i1
      %bb = arith.muli %b, %c200704 : index
      %chan = arith.muli %icl, %c3136 : index
      %rowo = arith.muli %ic_h, %c56 : index
      %a0 = arith.addi %bb, %chan : index
      %a1 = arith.addi %a0, %rowo : index
      %address = arith.addi %a1, %ic_w : index
      %xl = memref.load %input[%address] : memref<401408xf32>
      %x = arith.select %inside, %xl, %f00000000 : f32
      memref.store %x, %output[%i] : memref<921600xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_0(%a: memref<921600xf32>, %b: memref<73728xf32>, %c: memref<409600xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 576 : index
    %n = arith.constant 128 : index
    %pb = arith.constant 576 : index
    %rb = arith.constant 1600 : index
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
          %av = memref.load %a[%a_index] : memref<921600xf32>
          %bv = memref.load %b[%b_index] : memref<73728xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<409600xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_reduce_0(%w: memref<409600xf32>, %out: memref<200704xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c128 = arith.constant 128 : index
    %c784 = arith.constant 784 : index
    %c204800 = arith.constant 204800 : index
    %c2 = arith.constant 2 : index
    scf.for %r = %zero to %rows step %one {
      %channel = arith.remui %r, %c128 : index
      %b = arith.divui %r, %c128 : index
      %bp0 = arith.muli %b, %c784 : index
      %obase = arith.muli %r, %c784 : index
      scf.for %p = %zero to %c784 step %one {
        %bp = arith.addi %bp0, %p : index
        %s0 = arith.muli %bp, %c128 : index
        %src = arith.addi %s0, %channel : index
        %total = scf.for %q = %zero to %c2 step %one iter_args(%acc = %f00000000) -> (f32) {
          %qo = arith.muli %q, %c204800 : index
          %qi = arith.addi %qo, %src : index
          %x = memref.load %w[%qi] : memref<409600xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %total, %out[%oidx] : memref<200704xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_partials_shifted_1(%x: memref<200704xf32>, %partial: memref<4096xf32>, %partial2: memref<4096xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 784 : index
    %chw = arith.constant 100352 : index
    %chunk = arith.constant 49 : index
    %chunks = arith.constant 32 : index
    %per_plane = arith.constant 16 : index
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
        %center = memref.load %x[%plane] : memref<200704xf32>
        %t, %t2 = scf.for %k = %zero to %chunk step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %p_a = arith.addi %chunk_address, %k : index
          %p_v = memref.load %x[%p_a] : memref<200704xf32>
          %p_d = arith.subf %p_v, %center : f32
          %p_p = arith.mulf %p_d, %p_d : f32
          %p_next = arith.addf %acc, %p_d : f32
          %p_next2 = arith.addf %acc2, %p_p : f32
          scf.yield %p_next, %p_next2 : f32, f32
        } {kcert.id = "k"}
        %out_index = arith.addi %out_base, %s : index
        memref.store %t, %partial[%out_index] : memref<4096xf32>
        memref.store %t2, %partial2[%out_index] : memref<4096xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_reduce_shifted_1(%x: memref<200704xf32>, %partial: memref<4096xf32>, %partial2: memref<4096xf32>, %save_mean: memref<128xf32>, %save_invstd: memref<128xf32>, %variance: memref<128xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %chunks = arith.constant 32 : index
    %hw = arith.constant 784 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x44C40000 : f32
    %fdegrees = arith.constant 0x44C3E000 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %channel = %zero to %count step %one {
      %row_base = arith.muli %channel, %chunks : index
      scf.for %slot = %zero to %one step %one {
        %plane = arith.muli %channel, %hw : index
        %shift = memref.load %x[%plane] : memref<200704xf32>
        %u, %u2 = scf.for %k = %zero to %chunks step %one iter_args(%acc = %fzero, %acc2 = %fzero) -> (f32, f32) {
          %r_index = arith.addi %row_base, %k : index
          %r_v = memref.load %partial[%r_index] : memref<4096xf32>
          %r_next = arith.addf %acc, %r_v : f32
          %r_v2 = memref.load %partial2[%r_index] : memref<4096xf32>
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

  func.func @bn_update_1(%running_mean: memref<128xf32>, %running_var: memref<128xf32>, %save_mean: memref<128xf32>, %variance: memref<128xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x44C40000 : f32
    %fdegrees = arith.constant 0x44C3E000 : f32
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

  func.func @bn_apply_2(%x: memref<200704xf32>, %save_mean: memref<128xf32>, %save_invstd: memref<128xf32>, %weight: memref<128xf32>, %bias: memref<128xf32>, %y: memref<200704xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 784 : index
    %channels = arith.constant 128 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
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

  func.func @conv_wgg_weight_0(%w: memref<147456xf32>, %u: memref<262144xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c3 = arith.constant 3 : index
    %c16384 = arith.constant 16384 : index
    %c4 = arith.constant 4 : index
    %c9 = arith.constant 9 : index
    %c5 = arith.constant 5 : index
    %c6 = arith.constant 6 : index
    %c7 = arith.constant 7 : index
    %c8 = arith.constant 8 : index
    %f3f000000 = arith.constant 0x3F000000 : f32
    scf.for %i = %zero to %count step %one {
      %xi = arith.divui %i, %c16384 : index
      %elem = arith.remui %i, %c16384 : index
      %a = arith.divui %xi, %c4 : index
      %b_xi = arith.remui %xi, %c4 : index
      %wb = arith.muli %elem, %c9 : index
      %eq0_a = arith.cmpi eq, %a, %c0 : index
      %eq2_a = arith.cmpi eq, %a, %c2 : index
      %eq3_a = arith.cmpi eq, %a, %c3 : index
      %eq0_b = arith.cmpi eq, %b_xi, %c0 : index
      %eq2_b = arith.cmpi eq, %b_xi, %c2 : index
      %eq3_b = arith.cmpi eq, %b_xi, %c3 : index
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
      memref.store %u_res, %u[%i] : memref<262144xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_input_0(%x: memref<200704xf32>, %v: memref<802816xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c50176 = arith.constant 50176 : index
    %c4 = arith.constant 4 : index
    %c392 = arith.constant 392 : index
    %c14 = arith.constant 14 : index
    %c128 = arith.constant 128 : index
    %c784 = arith.constant 784 : index
    %c2 = arith.constant 2 : index
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c3 = arith.constant 3 : index
    %c29 = arith.constant 29 : index
    %c27 = arith.constant 27 : index
    %c28 = arith.constant 28 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %xi = arith.divui %i, %c50176 : index
      %elem = arith.remui %i, %c50176 : index
      %a = arith.divui %xi, %c4 : index
      %b_xi = arith.remui %xi, %c4 : index
      %t = arith.remui %elem, %c392 : index
      %ic = arith.divui %elem, %c392 : index
      %tw = arith.remui %t, %c14 : index
      %r1 = arith.divui %t, %c14 : index
      %th = arith.remui %r1, %c14 : index
      %b = arith.divui %r1, %c14 : index
      %bc0 = arith.muli %b, %c128 : index
      %bc = arith.addi %bc0, %ic : index
      %base = arith.muli %bc, %c784 : index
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
      %hih1 = arith.cmpi ult, %ph1, %c29 : index
      %inh1 = arith.andi %loh1, %hih1 : i1
      %sh1 = arith.addi %ph1, %c27 : index
      %ch1 = arith.remui %sh1, %c28 : index
      %oh1 = arith.muli %ch1, %c28 : index
      %ph2 = arith.addi %h0, %i2_h : index
      %loh2 = arith.cmpi uge, %ph2, %c1 : index
      %hih2 = arith.cmpi ult, %ph2, %c29 : index
      %inh2 = arith.andi %loh2, %hih2 : i1
      %sh2 = arith.addi %ph2, %c27 : index
      %ch2 = arith.remui %sh2, %c28 : index
      %oh2 = arith.muli %ch2, %c28 : index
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
      %hiw1 = arith.cmpi ult, %pw1, %c29 : index
      %inw1 = arith.andi %low1, %hiw1 : i1
      %sw1 = arith.addi %pw1, %c27 : index
      %cw1 = arith.remui %sw1, %c28 : index
      %pw2 = arith.addi %w0, %i2_w : index
      %low2 = arith.cmpi uge, %pw2, %c1 : index
      %hiw2 = arith.cmpi ult, %pw2, %c29 : index
      %inw2 = arith.andi %low2, %hiw2 : i1
      %sw2 = arith.addi %pw2, %c27 : index
      %cw2 = arith.remui %sw2, %c28 : index
      %in_11 = arith.andi %inh1, %inw1 : i1
      %off_11 = arith.addi %oh1, %cw1 : index
      %addr_11 = arith.addi %base, %off_11 : index
      %ld_11 = memref.load %x[%addr_11] : memref<200704xf32>
      %d_11 = arith.select %in_11, %ld_11, %f00000000 : f32
      %in_12 = arith.andi %inh1, %inw2 : i1
      %off_12 = arith.addi %oh1, %cw2 : index
      %addr_12 = arith.addi %base, %off_12 : index
      %ld_12 = memref.load %x[%addr_12] : memref<200704xf32>
      %d_12 = arith.select %in_12, %ld_12, %f00000000 : f32
      %in_21 = arith.andi %inh2, %inw1 : i1
      %off_21 = arith.addi %oh2, %cw1 : index
      %addr_21 = arith.addi %base, %off_21 : index
      %ld_21 = memref.load %x[%addr_21] : memref<200704xf32>
      %d_21 = arith.select %in_21, %ld_21, %f00000000 : f32
      %in_22 = arith.andi %inh2, %inw2 : i1
      %off_22 = arith.addi %oh2, %cw2 : index
      %addr_22 = arith.addi %base, %off_22 : index
      %ld_22 = memref.load %x[%addr_22] : memref<200704xf32>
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
      memref.store %v_res, %v[%i] : memref<802816xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_gemm_0(%a: memref<262144xf32>, %b: memref<802816xf32>, %c: memref<802816xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 128 : index
    %n = arith.constant 392 : index
    %rb = arith.constant 128 : index
    %sb = arith.constant 50176 : index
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
          %bv = memref.load %b[%b_index] : memref<802816xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<802816xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_wgg_output_0(%mws: memref<802816xf32>, %out: memref<200704xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c28 = arith.constant 28 : index
    %c128 = arith.constant 128 : index
    %c2 = arith.constant 2 : index
    %c14 = arith.constant 14 : index
    %c392 = arith.constant 392 : index
    %c50176 = arith.constant 50176 : index
    %c100352 = arith.constant 100352 : index
    %c150528 = arith.constant 150528 : index
    %c200704 = arith.constant 200704 : index
    %c250880 = arith.constant 250880 : index
    %c301056 = arith.constant 301056 : index
    %c351232 = arith.constant 351232 : index
    %c401408 = arith.constant 401408 : index
    %c451584 = arith.constant 451584 : index
    %c501760 = arith.constant 501760 : index
    %c551936 = arith.constant 551936 : index
    %c602112 = arith.constant 602112 : index
    %c652288 = arith.constant 652288 : index
    %c702464 = arith.constant 702464 : index
    %c752640 = arith.constant 752640 : index
    scf.for %i = %zero to %count step %one {
      %ow = arith.remui %i, %c28 : index
      %r1 = arith.divui %i, %c28 : index
      %oh = arith.remui %r1, %c28 : index
      %r2 = arith.divui %r1, %c28 : index
      %ch = arith.remui %r2, %c128 : index
      %b = arith.divui %r2, %c128 : index
      %th = arith.divui %oh, %c2 : index
      %tw = arith.divui %ow, %c2 : index
      %t0 = arith.muli %b, %c14 : index
      %t1 = arith.addi %t0, %th : index
      %t2 = arith.muli %t1, %c14 : index
      %t = arith.addi %t2, %tw : index
      %mo = arith.muli %ch, %c392 : index
      %mb = arith.addi %mo, %t : index
      %m00 = memref.load %mws[%mb] : memref<802816xf32>
      %ma01 = arith.addi %mb, %c50176 : index
      %m01 = memref.load %mws[%ma01] : memref<802816xf32>
      %ma02 = arith.addi %mb, %c100352 : index
      %m02 = memref.load %mws[%ma02] : memref<802816xf32>
      %ma03 = arith.addi %mb, %c150528 : index
      %m03 = memref.load %mws[%ma03] : memref<802816xf32>
      %ma10 = arith.addi %mb, %c200704 : index
      %m10 = memref.load %mws[%ma10] : memref<802816xf32>
      %ma11 = arith.addi %mb, %c250880 : index
      %m11 = memref.load %mws[%ma11] : memref<802816xf32>
      %ma12 = arith.addi %mb, %c301056 : index
      %m12 = memref.load %mws[%ma12] : memref<802816xf32>
      %ma13 = arith.addi %mb, %c351232 : index
      %m13 = memref.load %mws[%ma13] : memref<802816xf32>
      %ma20 = arith.addi %mb, %c401408 : index
      %m20 = memref.load %mws[%ma20] : memref<802816xf32>
      %ma21 = arith.addi %mb, %c451584 : index
      %m21 = memref.load %mws[%ma21] : memref<802816xf32>
      %ma22 = arith.addi %mb, %c501760 : index
      %m22 = memref.load %mws[%ma22] : memref<802816xf32>
      %ma23 = arith.addi %mb, %c551936 : index
      %m23 = memref.load %mws[%ma23] : memref<802816xf32>
      %ma30 = arith.addi %mb, %c602112 : index
      %m30 = memref.load %mws[%ma30] : memref<802816xf32>
      %ma31 = arith.addi %mb, %c652288 : index
      %m31 = memref.load %mws[%ma31] : memref<802816xf32>
      %ma32 = arith.addi %mb, %c702464 : index
      %m32 = memref.load %mws[%ma32] : memref<802816xf32>
      %ma33 = arith.addi %mb, %c752640 : index
      %m33 = memref.load %mws[%ma33] : memref<802816xf32>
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
      memref.store %y, %out[%i] : memref<200704xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_apply_3(%x: memref<200704xf32>, %save_mean: memref<128xf32>, %save_invstd: memref<128xf32>, %weight: memref<128xf32>, %bias: memref<128xf32>, %y: memref<200704xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 784 : index
    %channels = arith.constant 128 : index
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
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

  func.func @conv_im2col_1(%input: memref<401408xf32>, %output: memref<100352xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c784 = arith.constant 784 : index
    %c64 = arith.constant 64 : index
    %c28 = arith.constant 28 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c200704 = arith.constant 200704 : index
    %c3136 = arith.constant 3136 : index
    %c56 = arith.constant 56 : index
    scf.for %i = %zero to %count step %one {
      %k = arith.remui %i, %c64 : index
      %bp = arith.divui %i, %c64 : index
      %b = arith.divui %bp, %c784 : index
      %p = arith.remui %bp, %c784 : index
      %oh = arith.divui %p, %c28 : index
      %ow = arith.remui %p, %c28 : index
      %icl = arith.divui %k, %c1 : index
      %tap = arith.remui %k, %c1 : index
      %kh = arith.divui %tap, %c1 : index
      %kw = arith.remui %tap, %c1 : index
      %so_h = arith.muli %oh, %c2 : index
      %pc_h = arith.addi %so_h, %kh : index
      %so_w = arith.muli %ow, %c2 : index
      %pc_w = arith.addi %so_w, %kw : index
      %bb = arith.muli %b, %c200704 : index
      %chan = arith.muli %icl, %c3136 : index
      %rowo = arith.muli %pc_h, %c56 : index
      %a0 = arith.addi %bb, %chan : index
      %a1 = arith.addi %a0, %rowo : index
      %address = arith.addi %a1, %pc_w : index
      %xl = memref.load %input[%address] : memref<401408xf32>
      memref.store %xl, %output[%i] : memref<100352xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_1(%a: memref<100352xf32>, %b: memref<8192xf32>, %c: memref<200704xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 64 : index
    %n = arith.constant 128 : index
    %pb = arith.constant 64 : index
    %rb = arith.constant 1568 : index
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
          %av = memref.load %a[%a_index] : memref<100352xf32>
          %bv = memref.load %b[%b_index] : memref<8192xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<200704xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_reduce_1(%w: memref<200704xf32>, %out: memref<200704xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c784 = arith.constant 784 : index
    %c128 = arith.constant 128 : index
    scf.for %i = %zero to %count step %one {
      %p = arith.remui %i, %c784 : index
      %r = arith.divui %i, %c784 : index
      %channel = arith.remui %r, %c128 : index
      %b = arith.divui %r, %c128 : index
      %bp0 = arith.muli %b, %c784 : index
      %bp = arith.addi %bp0, %p : index
      %s0 = arith.muli %bp, %c128 : index
      %src = arith.addi %s0, %channel : index
      %v = memref.load %w[%src] : memref<200704xf32>
      memref.store %v, %out[%i] : memref<200704xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_apply_4(%x: memref<200704xf32>, %save_mean: memref<128xf32>, %save_invstd: memref<128xf32>, %weight: memref<128xf32>, %bias: memref<128xf32>, %y: memref<200704xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 784 : index
    %channels = arith.constant 128 : index
    %k1_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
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
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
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

  func.func @conv_im2col_2(%input: memref<200704xf32>, %output: memref<516096xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c196 = arith.constant 196 : index
    %c2 = arith.constant 2 : index
    %c1152 = arith.constant 1152 : index
    %c14 = arith.constant 14 : index
    %c9 = arith.constant 9 : index
    %c3 = arith.constant 3 : index
    %c1 = arith.constant 1 : index
    %c29 = arith.constant 29 : index
    %c27 = arith.constant 27 : index
    %c28 = arith.constant 28 : index
    %c100352 = arith.constant 100352 : index
    %c784 = arith.constant 784 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %k = arith.remui %i, %c1152 : index
      %bp = arith.divui %i, %c1152 : index
      %bq = arith.divui %bp, %c196 : index
      %b = arith.remui %bq, %c2 : index
      %p = arith.remui %bp, %c196 : index
      %oh = arith.divui %p, %c14 : index
      %ow = arith.remui %p, %c14 : index
      %icl = arith.divui %k, %c9 : index
      %tap = arith.remui %k, %c9 : index
      %kh = arith.divui %tap, %c3 : index
      %kw = arith.remui %tap, %c3 : index
      %so_h = arith.muli %oh, %c2 : index
      %pc_h = arith.addi %so_h, %kh : index
      %lo_h = arith.cmpi uge, %pc_h, %c1 : index
      %hi_h = arith.cmpi ult, %pc_h, %c29 : index
      %in_h = arith.andi %lo_h, %hi_h : i1
      %sh_h = arith.addi %pc_h, %c27 : index
      %ic_h = arith.remui %sh_h, %c28 : index
      %so_w = arith.muli %ow, %c2 : index
      %pc_w = arith.addi %so_w, %kw : index
      %lo_w = arith.cmpi uge, %pc_w, %c1 : index
      %hi_w = arith.cmpi ult, %pc_w, %c29 : index
      %in_w = arith.andi %lo_w, %hi_w : i1
      %sh_w = arith.addi %pc_w, %c27 : index
      %ic_w = arith.remui %sh_w, %c28 : index
      %inside = arith.andi %in_h, %in_w : i1
      %bb = arith.muli %b, %c100352 : index
      %chan = arith.muli %icl, %c784 : index
      %rowo = arith.muli %ic_h, %c28 : index
      %a0 = arith.addi %bb, %chan : index
      %a1 = arith.addi %a0, %rowo : index
      %address = arith.addi %a1, %ic_w : index
      %xl = memref.load %input[%address] : memref<200704xf32>
      %x = arith.select %inside, %xl, %f00000000 : f32
      memref.store %x, %output[%i] : memref<516096xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_2(%a: memref<516096xf32>, %b: memref<294912xf32>, %c: memref<458752xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 1152 : index
    %n = arith.constant 256 : index
    %pb = arith.constant 1152 : index
    %rb = arith.constant 448 : index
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
          %av = memref.load %a[%a_index] : memref<516096xf32>
          %bv = memref.load %b[%b_index] : memref<294912xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<458752xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_reduce_2(%w: memref<458752xf32>, %out: memref<100352xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c256 = arith.constant 256 : index
    %c196 = arith.constant 196 : index
    %c114688 = arith.constant 114688 : index
    %c4 = arith.constant 4 : index
    scf.for %r = %zero to %rows step %one {
      %channel = arith.remui %r, %c256 : index
      %b = arith.divui %r, %c256 : index
      %bp0 = arith.muli %b, %c196 : index
      %obase = arith.muli %r, %c196 : index
      scf.for %p = %zero to %c196 step %one {
        %bp = arith.addi %bp0, %p : index
        %s0 = arith.muli %bp, %c256 : index
        %src = arith.addi %s0, %channel : index
        %total = scf.for %q = %zero to %c4 step %one iter_args(%acc = %f00000000) -> (f32) {
          %qo = arith.muli %q, %c114688 : index
          %qi = arith.addi %qo, %src : index
          %x = memref.load %w[%qi] : memref<458752xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %total, %out[%oidx] : memref<100352xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_stats(%x: memref<100352xf32>, %save_mean: memref<256xf32>, %save_invstd: memref<256xf32>, %variance: memref<256xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 196 : index
    %chw = arith.constant 50176 : index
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
          %s_n = arith.divui %k, %hw : index
          %s_r = arith.remui %k, %hw : index
          %s_nb = arith.muli %s_n, %chw : index
          %s_pb = arith.addi %s_nb, %plane : index
          %s_a = arith.addi %s_pb, %s_r : index
          %s_v = memref.load %x[%s_a] : memref<100352xf32>
          %s_next = arith.addf %acc, %s_v : f32
          scf.yield %s_next : f32
        } {kcert.id = "loop0.0.0"}
        %mean = arith.divf %sum, %fcount : f32
        %sq = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %q_n = arith.divui %k, %hw : index
          %q_r = arith.remui %k, %hw : index
          %q_nb = arith.muli %q_n, %chw : index
          %q_pb = arith.addi %q_nb, %plane : index
          %q_a = arith.addi %q_pb, %q_r : index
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
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @bn_update_2(%running_mean: memref<256xf32>, %running_var: memref<256xf32>, %save_mean: memref<256xf32>, %variance: memref<256xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x43C40000 : f32
    %fdegrees = arith.constant 0x43C38000 : f32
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

  func.func @bn_apply_6(%x: memref<100352xf32>, %save_mean: memref<256xf32>, %save_invstd: memref<256xf32>, %weight: memref<256xf32>, %bias: memref<256xf32>, %y: memref<100352xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 196 : index
    %channels = arith.constant 256 : index
    %k0_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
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

  func.func @conv_wgg_weight_1(%w: memref<589824xf32>, %u: memref<1048576xf32>, %count: index) {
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

  func.func @conv_wgg_input_1(%x: memref<100352xf32>, %v: memref<401408xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c25088 = arith.constant 25088 : index
    %c4 = arith.constant 4 : index
    %c98 = arith.constant 98 : index
    %c7 = arith.constant 7 : index
    %c256 = arith.constant 256 : index
    %c196 = arith.constant 196 : index
    %c2 = arith.constant 2 : index
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c3 = arith.constant 3 : index
    %c15 = arith.constant 15 : index
    %c13 = arith.constant 13 : index
    %c14 = arith.constant 14 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %xi = arith.divui %i, %c25088 : index
      %elem = arith.remui %i, %c25088 : index
      %a = arith.divui %xi, %c4 : index
      %b_xi = arith.remui %xi, %c4 : index
      %t = arith.remui %elem, %c98 : index
      %ic = arith.divui %elem, %c98 : index
      %tw = arith.remui %t, %c7 : index
      %r1 = arith.divui %t, %c7 : index
      %th = arith.remui %r1, %c7 : index
      %b = arith.divui %r1, %c7 : index
      %bc0 = arith.muli %b, %c256 : index
      %bc = arith.addi %bc0, %ic : index
      %base = arith.muli %bc, %c196 : index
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
      %hih1 = arith.cmpi ult, %ph1, %c15 : index
      %inh1 = arith.andi %loh1, %hih1 : i1
      %sh1 = arith.addi %ph1, %c13 : index
      %ch1 = arith.remui %sh1, %c14 : index
      %oh1 = arith.muli %ch1, %c14 : index
      %ph2 = arith.addi %h0, %i2_h : index
      %loh2 = arith.cmpi uge, %ph2, %c1 : index
      %hih2 = arith.cmpi ult, %ph2, %c15 : index
      %inh2 = arith.andi %loh2, %hih2 : i1
      %sh2 = arith.addi %ph2, %c13 : index
      %ch2 = arith.remui %sh2, %c14 : index
      %oh2 = arith.muli %ch2, %c14 : index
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
      %hiw1 = arith.cmpi ult, %pw1, %c15 : index
      %inw1 = arith.andi %low1, %hiw1 : i1
      %sw1 = arith.addi %pw1, %c13 : index
      %cw1 = arith.remui %sw1, %c14 : index
      %pw2 = arith.addi %w0, %i2_w : index
      %low2 = arith.cmpi uge, %pw2, %c1 : index
      %hiw2 = arith.cmpi ult, %pw2, %c15 : index
      %inw2 = arith.andi %low2, %hiw2 : i1
      %sw2 = arith.addi %pw2, %c13 : index
      %cw2 = arith.remui %sw2, %c14 : index
      %in_11 = arith.andi %inh1, %inw1 : i1
      %off_11 = arith.addi %oh1, %cw1 : index
      %addr_11 = arith.addi %base, %off_11 : index
      %ld_11 = memref.load %x[%addr_11] : memref<100352xf32>
      %d_11 = arith.select %in_11, %ld_11, %f00000000 : f32
      %in_12 = arith.andi %inh1, %inw2 : i1
      %off_12 = arith.addi %oh1, %cw2 : index
      %addr_12 = arith.addi %base, %off_12 : index
      %ld_12 = memref.load %x[%addr_12] : memref<100352xf32>
      %d_12 = arith.select %in_12, %ld_12, %f00000000 : f32
      %in_21 = arith.andi %inh2, %inw1 : i1
      %off_21 = arith.addi %oh2, %cw1 : index
      %addr_21 = arith.addi %base, %off_21 : index
      %ld_21 = memref.load %x[%addr_21] : memref<100352xf32>
      %d_21 = arith.select %in_21, %ld_21, %f00000000 : f32
      %in_22 = arith.andi %inh2, %inw2 : i1
      %off_22 = arith.addi %oh2, %cw2 : index
      %addr_22 = arith.addi %base, %off_22 : index
      %ld_22 = memref.load %x[%addr_22] : memref<100352xf32>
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
      memref.store %v_res, %v[%i] : memref<401408xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_gemm_1(%a: memref<1048576xf32>, %b: memref<401408xf32>, %c: memref<401408xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 256 : index
    %n = arith.constant 98 : index
    %rb = arith.constant 256 : index
    %sb = arith.constant 25088 : index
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
          %bv = memref.load %b[%b_index] : memref<401408xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<401408xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_wgg_output_1(%mws: memref<401408xf32>, %out: memref<100352xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c14 = arith.constant 14 : index
    %c256 = arith.constant 256 : index
    %c2 = arith.constant 2 : index
    %c7 = arith.constant 7 : index
    %c98 = arith.constant 98 : index
    %c25088 = arith.constant 25088 : index
    %c50176 = arith.constant 50176 : index
    %c75264 = arith.constant 75264 : index
    %c100352 = arith.constant 100352 : index
    %c125440 = arith.constant 125440 : index
    %c150528 = arith.constant 150528 : index
    %c175616 = arith.constant 175616 : index
    %c200704 = arith.constant 200704 : index
    %c225792 = arith.constant 225792 : index
    %c250880 = arith.constant 250880 : index
    %c275968 = arith.constant 275968 : index
    %c301056 = arith.constant 301056 : index
    %c326144 = arith.constant 326144 : index
    %c351232 = arith.constant 351232 : index
    %c376320 = arith.constant 376320 : index
    scf.for %i = %zero to %count step %one {
      %ow = arith.remui %i, %c14 : index
      %r1 = arith.divui %i, %c14 : index
      %oh = arith.remui %r1, %c14 : index
      %r2 = arith.divui %r1, %c14 : index
      %ch = arith.remui %r2, %c256 : index
      %b = arith.divui %r2, %c256 : index
      %th = arith.divui %oh, %c2 : index
      %tw = arith.divui %ow, %c2 : index
      %t0 = arith.muli %b, %c7 : index
      %t1 = arith.addi %t0, %th : index
      %t2 = arith.muli %t1, %c7 : index
      %t = arith.addi %t2, %tw : index
      %mo = arith.muli %ch, %c98 : index
      %mb = arith.addi %mo, %t : index
      %m00 = memref.load %mws[%mb] : memref<401408xf32>
      %ma01 = arith.addi %mb, %c25088 : index
      %m01 = memref.load %mws[%ma01] : memref<401408xf32>
      %ma02 = arith.addi %mb, %c50176 : index
      %m02 = memref.load %mws[%ma02] : memref<401408xf32>
      %ma03 = arith.addi %mb, %c75264 : index
      %m03 = memref.load %mws[%ma03] : memref<401408xf32>
      %ma10 = arith.addi %mb, %c100352 : index
      %m10 = memref.load %mws[%ma10] : memref<401408xf32>
      %ma11 = arith.addi %mb, %c125440 : index
      %m11 = memref.load %mws[%ma11] : memref<401408xf32>
      %ma12 = arith.addi %mb, %c150528 : index
      %m12 = memref.load %mws[%ma12] : memref<401408xf32>
      %ma13 = arith.addi %mb, %c175616 : index
      %m13 = memref.load %mws[%ma13] : memref<401408xf32>
      %ma20 = arith.addi %mb, %c200704 : index
      %m20 = memref.load %mws[%ma20] : memref<401408xf32>
      %ma21 = arith.addi %mb, %c225792 : index
      %m21 = memref.load %mws[%ma21] : memref<401408xf32>
      %ma22 = arith.addi %mb, %c250880 : index
      %m22 = memref.load %mws[%ma22] : memref<401408xf32>
      %ma23 = arith.addi %mb, %c275968 : index
      %m23 = memref.load %mws[%ma23] : memref<401408xf32>
      %ma30 = arith.addi %mb, %c301056 : index
      %m30 = memref.load %mws[%ma30] : memref<401408xf32>
      %ma31 = arith.addi %mb, %c326144 : index
      %m31 = memref.load %mws[%ma31] : memref<401408xf32>
      %ma32 = arith.addi %mb, %c351232 : index
      %m32 = memref.load %mws[%ma32] : memref<401408xf32>
      %ma33 = arith.addi %mb, %c376320 : index
      %m33 = memref.load %mws[%ma33] : memref<401408xf32>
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
      memref.store %y, %out[%i] : memref<100352xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @bn_apply_7(%x: memref<100352xf32>, %save_mean: memref<256xf32>, %save_invstd: memref<256xf32>, %weight: memref<256xf32>, %bias: memref<256xf32>, %y: memref<100352xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 196 : index
    %channels = arith.constant 256 : index
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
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

  func.func @conv_im2col_3(%input: memref<200704xf32>, %output: memref<50176xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c196 = arith.constant 196 : index
    %c128 = arith.constant 128 : index
    %c14 = arith.constant 14 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c100352 = arith.constant 100352 : index
    %c784 = arith.constant 784 : index
    %c28 = arith.constant 28 : index
    scf.for %i = %zero to %count step %one {
      %k = arith.remui %i, %c128 : index
      %bp = arith.divui %i, %c128 : index
      %b = arith.divui %bp, %c196 : index
      %p = arith.remui %bp, %c196 : index
      %oh = arith.divui %p, %c14 : index
      %ow = arith.remui %p, %c14 : index
      %icl = arith.divui %k, %c1 : index
      %tap = arith.remui %k, %c1 : index
      %kh = arith.divui %tap, %c1 : index
      %kw = arith.remui %tap, %c1 : index
      %so_h = arith.muli %oh, %c2 : index
      %pc_h = arith.addi %so_h, %kh : index
      %so_w = arith.muli %ow, %c2 : index
      %pc_w = arith.addi %so_w, %kw : index
      %bb = arith.muli %b, %c100352 : index
      %chan = arith.muli %icl, %c784 : index
      %rowo = arith.muli %pc_h, %c28 : index
      %a0 = arith.addi %bb, %chan : index
      %a1 = arith.addi %a0, %rowo : index
      %address = arith.addi %a1, %pc_w : index
      %xl = memref.load %input[%address] : memref<200704xf32>
      memref.store %xl, %output[%i] : memref<50176xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_3(%a: memref<50176xf32>, %b: memref<32768xf32>, %c: memref<200704xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 128 : index
    %n = arith.constant 256 : index
    %pb = arith.constant 128 : index
    %rb = arith.constant 392 : index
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
          %av = memref.load %a[%a_index] : memref<50176xf32>
          %bv = memref.load %b[%b_index] : memref<32768xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<200704xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_reduce_3(%w: memref<200704xf32>, %out: memref<100352xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c256 = arith.constant 256 : index
    %c196 = arith.constant 196 : index
    %c100352 = arith.constant 100352 : index
    %c2 = arith.constant 2 : index
    scf.for %r = %zero to %rows step %one {
      %channel = arith.remui %r, %c256 : index
      %b = arith.divui %r, %c256 : index
      %bp0 = arith.muli %b, %c196 : index
      %obase = arith.muli %r, %c196 : index
      scf.for %p = %zero to %c196 step %one {
        %bp = arith.addi %bp0, %p : index
        %s0 = arith.muli %bp, %c256 : index
        %src = arith.addi %s0, %channel : index
        %total = scf.for %q = %zero to %c2 step %one iter_args(%acc = %f00000000) -> (f32) {
          %qo = arith.muli %q, %c100352 : index
          %qi = arith.addi %qo, %src : index
          %x = memref.load %w[%qi] : memref<200704xf32>
          %next = arith.addf %acc, %x : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %oidx = arith.addi %obase, %p : index
        memref.store %total, %out[%oidx] : memref<100352xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @bn_apply_8(%x: memref<100352xf32>, %save_mean: memref<256xf32>, %save_invstd: memref<256xf32>, %weight: memref<256xf32>, %bias: memref<256xf32>, %y: memref<100352xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 196 : index
    %channels = arith.constant 256 : index
    %k1_f0 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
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
      %plane_index = arith.divui %i, %hw : index
      %channel = arith.remui %plane_index, %channels : index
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

  func.func @conv_im2col_4(%input: memref<100352xf32>, %output: memref<294912xf32>, %count: index) {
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

  func.func @conv_reduce_4(%w: memref<524288xf32>, %out: memref<50176xf32>, %rows: index) {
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

  func.func @bn_stats_0(%x: memref<50176xf32>, %save_mean: memref<512xf32>, %save_invstd: memref<512xf32>, %variance: memref<512xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %hw = arith.constant 49 : index
    %chw = arith.constant 25088 : index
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
          %s_n = arith.divui %k, %hw : index
          %s_r = arith.remui %k, %hw : index
          %s_nb = arith.muli %s_n, %chw : index
          %s_pb = arith.addi %s_nb, %plane : index
          %s_a = arith.addi %s_pb, %s_r : index
          %s_v = memref.load %x[%s_a] : memref<50176xf32>
          %s_next = arith.addf %acc, %s_v : f32
          scf.yield %s_next : f32
        } {kcert.id = "loop0.0.0"}
        %mean = arith.divf %sum, %fcount : f32
        %sq = scf.for %k = %zero to %d step %one iter_args(%acc = %fzero) -> (f32) {
          %q_n = arith.divui %k, %hw : index
          %q_r = arith.remui %k, %hw : index
          %q_nb = arith.muli %q_n, %chw : index
          %q_pb = arith.addi %q_nb, %plane : index
          %q_a = arith.addi %q_pb, %q_r : index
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
      } {kcert.id = "loop0.0"}
    } {kcert.id = "loop0"}
    return
  }

  func.func @bn_update_3(%running_mean: memref<512xf32>, %running_var: memref<512xf32>, %save_mean: memref<512xf32>, %variance: memref<512xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %fzero = arith.constant 0x00000000 : f32
    %fone = arith.constant 0x3F800000 : f32
    %fcount = arith.constant 0x42C40000 : f32
    %fdegrees = arith.constant 0x42C20000 : f32
    %feps = arith.constant 0x3727C5AC : f32
    %fkeep = arith.constant 0x3F666666 : f32
    %fmomentum = arith.constant 0x3DCCCCCD : f32
    scf.for %i = %zero to %count step %one {
      %var = memref.load %variance[%i] : memref<512xf32>
      %mean = memref.load %save_mean[%i] : memref<512xf32>
      %total_var = arith.mulf %var, %fcount : f32
      %unbiased = arith.divf %total_var, %fdegrees : f32
      %old_mean = memref.load %running_mean[%i] : memref<512xf32>
      %kept_mean = arith.mulf %old_mean, %fkeep : f32
      %moved_mean = arith.mulf %mean, %fmomentum : f32
      %new_mean = arith.addf %kept_mean, %moved_mean : f32
      memref.store %new_mean, %running_mean[%i] : memref<512xf32>
      %old_var = memref.load %running_var[%i] : memref<512xf32>
      %kept_var = arith.mulf %old_var, %fkeep : f32
      %moved_var = arith.mulf %unbiased, %fmomentum : f32
      %new_var = arith.addf %kept_var, %moved_var : f32
      memref.store %new_var, %running_var[%i] : memref<512xf32>
    } {kcert.id = "elem"}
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

  func.func @conv_wgg_weight_2(%w: memref<2359296xf32>, %u: memref<4194304xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c3 = arith.constant 3 : index
    %c262144 = arith.constant 262144 : index
    %c4 = arith.constant 4 : index
    %c9 = arith.constant 9 : index
    %c5 = arith.constant 5 : index
    %c6 = arith.constant 6 : index
    %c7 = arith.constant 7 : index
    %c8 = arith.constant 8 : index
    %f3f000000 = arith.constant 0x3F000000 : f32
    scf.for %i = %zero to %count step %one {
      %xi = arith.divui %i, %c262144 : index
      %elem = arith.remui %i, %c262144 : index
      %a = arith.divui %xi, %c4 : index
      %b_xi = arith.remui %xi, %c4 : index
      %wb = arith.muli %elem, %c9 : index
      %eq0_a = arith.cmpi eq, %a, %c0 : index
      %eq2_a = arith.cmpi eq, %a, %c2 : index
      %eq3_a = arith.cmpi eq, %a, %c3 : index
      %eq0_b = arith.cmpi eq, %b_xi, %c0 : index
      %eq2_b = arith.cmpi eq, %b_xi, %c2 : index
      %eq3_b = arith.cmpi eq, %b_xi, %c3 : index
      %g00 = memref.load %w[%wb] : memref<2359296xf32>
      %ga01 = arith.addi %wb, %c1 : index
      %g01 = memref.load %w[%ga01] : memref<2359296xf32>
      %ga02 = arith.addi %wb, %c2 : index
      %g02 = memref.load %w[%ga02] : memref<2359296xf32>
      %ga10 = arith.addi %wb, %c3 : index
      %g10 = memref.load %w[%ga10] : memref<2359296xf32>
      %ga11 = arith.addi %wb, %c4 : index
      %g11 = memref.load %w[%ga11] : memref<2359296xf32>
      %ga12 = arith.addi %wb, %c5 : index
      %g12 = memref.load %w[%ga12] : memref<2359296xf32>
      %ga20 = arith.addi %wb, %c6 : index
      %g20 = memref.load %w[%ga20] : memref<2359296xf32>
      %ga21 = arith.addi %wb, %c7 : index
      %g21 = memref.load %w[%ga21] : memref<2359296xf32>
      %ga22 = arith.addi %wb, %c8 : index
      %g22 = memref.load %w[%ga22] : memref<2359296xf32>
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
      memref.store %u_res, %u[%i] : memref<4194304xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_input_2(%x: memref<50176xf32>, %v: memref<262144xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c16384 = arith.constant 16384 : index
    %c4 = arith.constant 4 : index
    %c32 = arith.constant 32 : index
    %c512 = arith.constant 512 : index
    %c49 = arith.constant 49 : index
    %c2 = arith.constant 2 : index
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c3 = arith.constant 3 : index
    %c8 = arith.constant 8 : index
    %c6 = arith.constant 6 : index
    %c7 = arith.constant 7 : index
    %f00000000 = arith.constant 0x00000000 : f32
    scf.for %i = %zero to %count step %one {
      %xi = arith.divui %i, %c16384 : index
      %elem = arith.remui %i, %c16384 : index
      %a = arith.divui %xi, %c4 : index
      %b_xi = arith.remui %xi, %c4 : index
      %t = arith.remui %elem, %c32 : index
      %ic = arith.divui %elem, %c32 : index
      %tw = arith.remui %t, %c4 : index
      %r1 = arith.divui %t, %c4 : index
      %th = arith.remui %r1, %c4 : index
      %b = arith.divui %r1, %c4 : index
      %bc0 = arith.muli %b, %c512 : index
      %bc = arith.addi %bc0, %ic : index
      %base = arith.muli %bc, %c49 : index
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
      %hih1 = arith.cmpi ult, %ph1, %c8 : index
      %inh1 = arith.andi %loh1, %hih1 : i1
      %sh1 = arith.addi %ph1, %c6 : index
      %ch1 = arith.remui %sh1, %c7 : index
      %oh1 = arith.muli %ch1, %c7 : index
      %ph2 = arith.addi %h0, %i2_h : index
      %loh2 = arith.cmpi uge, %ph2, %c1 : index
      %hih2 = arith.cmpi ult, %ph2, %c8 : index
      %inh2 = arith.andi %loh2, %hih2 : i1
      %sh2 = arith.addi %ph2, %c6 : index
      %ch2 = arith.remui %sh2, %c7 : index
      %oh2 = arith.muli %ch2, %c7 : index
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
      %hiw1 = arith.cmpi ult, %pw1, %c8 : index
      %inw1 = arith.andi %low1, %hiw1 : i1
      %sw1 = arith.addi %pw1, %c6 : index
      %cw1 = arith.remui %sw1, %c7 : index
      %pw2 = arith.addi %w0, %i2_w : index
      %low2 = arith.cmpi uge, %pw2, %c1 : index
      %hiw2 = arith.cmpi ult, %pw2, %c8 : index
      %inw2 = arith.andi %low2, %hiw2 : i1
      %sw2 = arith.addi %pw2, %c6 : index
      %cw2 = arith.remui %sw2, %c7 : index
      %in_11 = arith.andi %inh1, %inw1 : i1
      %off_11 = arith.addi %oh1, %cw1 : index
      %addr_11 = arith.addi %base, %off_11 : index
      %ld_11 = memref.load %x[%addr_11] : memref<50176xf32>
      %d_11 = arith.select %in_11, %ld_11, %f00000000 : f32
      %in_12 = arith.andi %inh1, %inw2 : i1
      %off_12 = arith.addi %oh1, %cw2 : index
      %addr_12 = arith.addi %base, %off_12 : index
      %ld_12 = memref.load %x[%addr_12] : memref<50176xf32>
      %d_12 = arith.select %in_12, %ld_12, %f00000000 : f32
      %in_21 = arith.andi %inh2, %inw1 : i1
      %off_21 = arith.addi %oh2, %cw1 : index
      %addr_21 = arith.addi %base, %off_21 : index
      %ld_21 = memref.load %x[%addr_21] : memref<50176xf32>
      %d_21 = arith.select %in_21, %ld_21, %f00000000 : f32
      %in_22 = arith.andi %inh2, %inw2 : i1
      %off_22 = arith.addi %oh2, %cw2 : index
      %addr_22 = arith.addi %base, %off_22 : index
      %ld_22 = memref.load %x[%addr_22] : memref<50176xf32>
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
      memref.store %v_res, %v[%i] : memref<262144xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @conv_wgg_gemm_2(%a: memref<4194304xf32>, %b: memref<262144xf32>, %c: memref<262144xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 512 : index
    %n = arith.constant 32 : index
    %rb = arith.constant 512 : index
    %sb = arith.constant 16384 : index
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
          %av = memref.load %a[%a_index] : memref<4194304xf32>
          %bv = memref.load %b[%b_index] : memref<262144xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<262144xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_wgg_output_2(%mws: memref<262144xf32>, %out: memref<50176xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c7 = arith.constant 7 : index
    %c512 = arith.constant 512 : index
    %c2 = arith.constant 2 : index
    %c4 = arith.constant 4 : index
    %c32 = arith.constant 32 : index
    %c16384 = arith.constant 16384 : index
    %c32768 = arith.constant 32768 : index
    %c49152 = arith.constant 49152 : index
    %c65536 = arith.constant 65536 : index
    %c81920 = arith.constant 81920 : index
    %c98304 = arith.constant 98304 : index
    %c114688 = arith.constant 114688 : index
    %c131072 = arith.constant 131072 : index
    %c147456 = arith.constant 147456 : index
    %c163840 = arith.constant 163840 : index
    %c180224 = arith.constant 180224 : index
    %c196608 = arith.constant 196608 : index
    %c212992 = arith.constant 212992 : index
    %c229376 = arith.constant 229376 : index
    %c245760 = arith.constant 245760 : index
    scf.for %i = %zero to %count step %one {
      %ow = arith.remui %i, %c7 : index
      %r1 = arith.divui %i, %c7 : index
      %oh = arith.remui %r1, %c7 : index
      %r2 = arith.divui %r1, %c7 : index
      %ch = arith.remui %r2, %c512 : index
      %b = arith.divui %r2, %c512 : index
      %th = arith.divui %oh, %c2 : index
      %tw = arith.divui %ow, %c2 : index
      %t0 = arith.muli %b, %c4 : index
      %t1 = arith.addi %t0, %th : index
      %t2 = arith.muli %t1, %c4 : index
      %t = arith.addi %t2, %tw : index
      %mo = arith.muli %ch, %c32 : index
      %mb = arith.addi %mo, %t : index
      %m00 = memref.load %mws[%mb] : memref<262144xf32>
      %ma01 = arith.addi %mb, %c16384 : index
      %m01 = memref.load %mws[%ma01] : memref<262144xf32>
      %ma02 = arith.addi %mb, %c32768 : index
      %m02 = memref.load %mws[%ma02] : memref<262144xf32>
      %ma03 = arith.addi %mb, %c49152 : index
      %m03 = memref.load %mws[%ma03] : memref<262144xf32>
      %ma10 = arith.addi %mb, %c65536 : index
      %m10 = memref.load %mws[%ma10] : memref<262144xf32>
      %ma11 = arith.addi %mb, %c81920 : index
      %m11 = memref.load %mws[%ma11] : memref<262144xf32>
      %ma12 = arith.addi %mb, %c98304 : index
      %m12 = memref.load %mws[%ma12] : memref<262144xf32>
      %ma13 = arith.addi %mb, %c114688 : index
      %m13 = memref.load %mws[%ma13] : memref<262144xf32>
      %ma20 = arith.addi %mb, %c131072 : index
      %m20 = memref.load %mws[%ma20] : memref<262144xf32>
      %ma21 = arith.addi %mb, %c147456 : index
      %m21 = memref.load %mws[%ma21] : memref<262144xf32>
      %ma22 = arith.addi %mb, %c163840 : index
      %m22 = memref.load %mws[%ma22] : memref<262144xf32>
      %ma23 = arith.addi %mb, %c180224 : index
      %m23 = memref.load %mws[%ma23] : memref<262144xf32>
      %ma30 = arith.addi %mb, %c196608 : index
      %m30 = memref.load %mws[%ma30] : memref<262144xf32>
      %ma31 = arith.addi %mb, %c212992 : index
      %m31 = memref.load %mws[%ma31] : memref<262144xf32>
      %ma32 = arith.addi %mb, %c229376 : index
      %m32 = memref.load %mws[%ma32] : memref<262144xf32>
      %ma33 = arith.addi %mb, %c245760 : index
      %m33 = memref.load %mws[%ma33] : memref<262144xf32>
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
      memref.store %y, %out[%i] : memref<50176xf32>
    } {kcert.id = "elem"}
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

  func.func @conv_im2col_5(%input: memref<100352xf32>, %output: memref<26624xf32>, %count: index) {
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
      memref.store %xl, %output[%i] : memref<26624xf32>
    } {kcert.id = "elem"}
    return
  }

  func.func @split_partials_5(%a: memref<26624xf32>, %b: memref<131072xf32>, %c: memref<425984xf32>, %active_m: index, %active_n: index, %active_k: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 256 : index
    %n = arith.constant 512 : index
    %pb = arith.constant 256 : index
    %rb = arith.constant 104 : index
    %sb = arith.constant 32 : index
    %sa = arith.constant 32 : index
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
          %av = memref.load %a[%a_index] : memref<26624xf32>
          %bv = memref.load %b[%b_index] : memref<131072xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        } {kcert.id = "k"}
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<425984xf32>
      } {kcert.id = "col"}
    } {kcert.id = "row"}
    return
  }

  func.func @conv_reduce_5(%w: memref<425984xf32>, %out: memref<50176xf32>, %rows: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %f00000000 = arith.constant 0x00000000 : f32
    %c512 = arith.constant 512 : index
    %c49 = arith.constant 49 : index
    %c53248 = arith.constant 53248 : index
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
          %qo = arith.muli %q, %c53248 : index
          %qi = arith.addi %qo, %src : index
          %x = memref.load %w[%qi] : memref<425984xf32>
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
